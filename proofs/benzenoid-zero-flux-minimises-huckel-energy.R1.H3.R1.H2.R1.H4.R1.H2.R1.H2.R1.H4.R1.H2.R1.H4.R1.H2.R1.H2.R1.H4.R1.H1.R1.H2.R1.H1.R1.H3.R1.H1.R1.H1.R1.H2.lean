import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1

import Mathlib

/- Exact original radial coefficient closure. Credit: @nlhoahiep (problem), merged reduction authors, @damred (proof). Original private source modules and prior positive Lean receipts preserved. -/

section

/- Original source BenzenoidTwoAdjacentDetFourV1 exact Git blob 52b0dacfed92b1cff5fb8e1245b77380286b2caa. -/

namespace Astra2.BenzenoidTwoAdjacent

open Matrix

/-  Literal four-by-four determinant expansion, used to authenticate the exact
    four-terminal Fourier gap table. -/
theorem det_four_literal (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det =
    M 0 0*(M 1 1*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 1*M 3 3-M 2 3*M 3 1)+M 1 3*(M 2 1*M 3 2-M 2 2*M 3 1)) -
    M 0 1*(M 1 0*(M 2 2*M 3 3-M 2 3*M 3 2)-M 1 2*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 2-M 2 2*M 3 0)) +
    M 0 2*(M 1 0*(M 2 1*M 3 3-M 2 3*M 3 1)-M 1 1*(M 2 0*M 3 3-M 2 3*M 3 0)+M 1 3*(M 2 0*M 3 1-M 2 1*M 3 0)) -
    M 0 3*(M 1 0*(M 2 1*M 3 2-M 2 2*M 3 1)-M 1 1*(M 2 0*M 3 2-M 2 2*M 3 0)+M 1 2*(M 2 0*M 3 1-M 2 1*M 3 0)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove] <;> ring


end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidThreeAdjacentDetFiveV1 exact Git blob 006bd43299cebc7b205500770930d97bdeb0cb4c. -/

namespace Astra2.BenzenoidThreeAdjacent
open Matrix
/-  Literal five-port determinant by the twenty signed double cofactors. -/
theorem det_five_literal (M : Matrix (Fin 5) (Fin 5) ℂ) :
    M.det = ((((((M 0 0) * ((M 1 1) * (((M 2 2) * (((M 3 3) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 3))))) + (((M 2 4) * (((M 3 2) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 2))))) + ((-1) * ((M 2 3) * (((M 3 2) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 2)))))))))) + (((-1) * (M 0 0)) * ((M 1 2) * (((M 2 1) * (((M 3 3) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 3))))) + (((M 2 4) * (((M 3 1) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 1))))) + ((-1) * ((M 2 3) * (((M 3 1) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 1))))))))))) + (((M 0 0) * ((M 1 3) * (((M 2 1) * (((M 3 2) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 2))))) + (((M 2 4) * (((M 3 1) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 1))))) + ((-1) * ((M 2 2) * (((M 3 1) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 1)))))))))) + ((((-1) * (M 0 0)) * ((M 1 4) * (((M 2 1) * (((M 3 2) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 2))))) + (((M 2 3) * (((M 3 1) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 1))))) + ((-1) * ((M 2 2) * (((M 3 1) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 1)))))))))) + (((-1) * (M 0 1)) * ((M 1 0) * (((M 2 2) * (((M 3 3) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 3))))) + (((M 2 4) * (((M 3 2) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 2))))) + ((-1) * ((M 2 3) * (((M 3 2) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 2))))))))))))) + ((((M 0 1) * ((M 1 2) * (((M 2 0) * (((M 3 3) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 3))))) + (((M 2 4) * (((M 3 0) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 0))))) + ((-1) * ((M 2 3) * (((M 3 0) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 0)))))))))) + (((-1) * (M 0 1)) * ((M 1 3) * (((M 2 0) * (((M 3 2) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 2))))) + (((M 2 4) * (((M 3 0) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 0))))) + ((-1) * ((M 2 2) * (((M 3 0) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 0))))))))))) + (((M 0 1) * ((M 1 4) * (((M 2 0) * (((M 3 2) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 2))))) + (((M 2 3) * (((M 3 0) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 0))))) + ((-1) * ((M 2 2) * (((M 3 0) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 0)))))))))) + (((M 0 2) * ((M 1 0) * (((M 2 1) * (((M 3 3) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 3))))) + (((M 2 4) * (((M 3 1) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 1))))) + ((-1) * ((M 2 3) * (((M 3 1) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 1)))))))))) + (((-1) * (M 0 2)) * ((M 1 1) * (((M 2 0) * (((M 3 3) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 3))))) + (((M 2 4) * (((M 3 0) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 0))))) + ((-1) * ((M 2 3) * (((M 3 0) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 0)))))))))))))) + (((((M 0 2) * ((M 1 3) * (((M 2 0) * (((M 3 1) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 1))))) + (((M 2 4) * (((M 3 0) * (M 4 1)) + ((-1) * ((M 3 1) * (M 4 0))))) + ((-1) * ((M 2 1) * (((M 3 0) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 0)))))))))) + (((-1) * (M 0 2)) * ((M 1 4) * (((M 2 0) * (((M 3 1) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 1))))) + (((M 2 3) * (((M 3 0) * (M 4 1)) + ((-1) * ((M 3 1) * (M 4 0))))) + ((-1) * ((M 2 1) * (((M 3 0) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 0))))))))))) + ((((-1) * (M 0 3)) * ((M 1 0) * (((M 2 1) * (((M 3 2) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 2))))) + (((M 2 4) * (((M 3 1) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 1))))) + ((-1) * ((M 2 2) * (((M 3 1) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 1)))))))))) + (((M 0 3) * ((M 1 1) * (((M 2 0) * (((M 3 2) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 2))))) + (((M 2 4) * (((M 3 0) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 0))))) + ((-1) * ((M 2 2) * (((M 3 0) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 0)))))))))) + (((-1) * (M 0 3)) * ((M 1 2) * (((M 2 0) * (((M 3 1) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 1))))) + (((M 2 4) * (((M 3 0) * (M 4 1)) + ((-1) * ((M 3 1) * (M 4 0))))) + ((-1) * ((M 2 1) * (((M 3 0) * (M 4 4)) + ((-1) * ((M 3 4) * (M 4 0))))))))))))) + ((((M 0 3) * ((M 1 4) * (((M 2 0) * (((M 3 1) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 1))))) + (((M 2 2) * (((M 3 0) * (M 4 1)) + ((-1) * ((M 3 1) * (M 4 0))))) + ((-1) * ((M 2 1) * (((M 3 0) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 0)))))))))) + ((M 0 4) * ((M 1 0) * (((M 2 1) * (((M 3 2) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 2))))) + (((M 2 3) * (((M 3 1) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 1))))) + ((-1) * ((M 2 2) * (((M 3 1) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 1))))))))))) + ((((-1) * (M 0 4)) * ((M 1 1) * (((M 2 0) * (((M 3 2) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 2))))) + (((M 2 3) * (((M 3 0) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 0))))) + ((-1) * ((M 2 2) * (((M 3 0) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 0)))))))))) + (((M 0 4) * ((M 1 2) * (((M 2 0) * (((M 3 1) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 1))))) + (((M 2 3) * (((M 3 0) * (M 4 1)) + ((-1) * ((M 3 1) * (M 4 0))))) + ((-1) * ((M 2 1) * (((M 3 0) * (M 4 3)) + ((-1) * ((M 3 3) * (M 4 0)))))))))) + (((-1) * (M 0 4)) * ((M 1 3) * (((M 2 0) * (((M 3 1) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 1))))) + (((M 2 2) * (((M 3 0) * (M 4 1)) + ((-1) * ((M 3 1) * (M 4 0))))) + ((-1) * ((M 2 1) * (((M 3 0) * (M 4 2)) + ((-1) * ((M 3 2) * (M 4 0))))))))))))))) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_five,Astra2.BenzenoidTwoAdjacent.det_four_literal,
    Matrix.submatrix_apply,Fin.succAbove] <;> ring
end Astra2.BenzenoidThreeAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarSparseMatrixV1 exact Git blob add9bd974cd4ebf5e293d52f1b1ef2be105c7e06. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
def starSparseMatrix (d u l : Fin 6 → ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  !![d 0, u 0, 0, 0, 0, l 5;
    l 0, d 1, u 1, 0, 0, 0;
    0, l 1, d 2, u 2, 0, 0;
    0, 0, l 2, d 3, u 3, 0;
    0, 0, 0, l 3, d 4, u 4;
    u 5, 0, 0, 0, l 4, d 5]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentRankOneDetV1 exact Git blob 548430afdfe6b491ff317ca6456ea0818d586dc1. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped BigOperators

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-  Add one constant scalar to every entry of precisely the selected rows. -/
def starAddRows (A : Matrix ι ι R) (s : Finset ι) (c : R) : Matrix ι ι R :=
  fun i j => A i j + if i ∈ s then c else 0

lemma starAddRows_nil (A : Matrix ι ι R) (c : R) : starAddRows A ∅ c = A := by
  ext i j
  simp [starAddRows]

lemma starAddRows_insert (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    starAddRows A (insert j s) c =
      (starAddRows A s c).updateRow j ((starAddRows A s c) j + c • (fun _ => 1)) := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [starAddRows,hj,Matrix.updateRow,Function.update,smul_eq_mul]
  · simp [starAddRows,h,Matrix.updateRow,Function.update,smul_eq_mul]

lemma starAddRows_constant_unchanged (A : Matrix ι ι R) (s : Finset ι) (i : ι) (c : R)
    (hi : i ∉ s) (hA : A i = fun _ => 1) : (starAddRows A s c).det = A.det := by
  induction s using Finset.induction_on with
  | empty => rw [starAddRows_nil]
  | insert j s hj ih =>
    have his : i ∉ s := fun hs => hi (Finset.mem_insert_of_mem hs)
    have hji : j ≠ i := by
      intro e
      apply hi
      rw [←e]
      exact Finset.mem_insert_self j s
    have Hrow : (starAddRows A s c) i = fun _ => 1 := by
      funext k
      simp [starAddRows,his,congrFun hA k]
    rw [starAddRows_insert A s j c hj,←Hrow,
      Matrix.det_updateRow_add_smul_self _ hji c,ih his]

lemma starAddRows_replace_comm (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    (starAddRows A s c).updateRow j (fun _ => 1) =
      starAddRows (A.updateRow j (fun _ => 1)) s c := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [starAddRows,hj,Matrix.updateRow,Function.update]
  · simp [starAddRows,h,Matrix.updateRow,Function.update]

/-  Universal rank-one determinant identity without any invertibility
hypothesis, obtained by genuine determinant multilinearity. -/
theorem starAddRows_det (A : Matrix ι ι R) (s : Finset ι) (c : R) :
    (starAddRows A s c).det =
      A.det+c*∑ i ∈ s, (A.updateRow i (fun _ => 1)).det := by
  induction s using Finset.induction_on with
  | empty => simp [starAddRows_nil]
  | insert j s hj ih =>
    rw [starAddRows_insert A s j c hj,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,
      Matrix.det_updateRow_smul,starAddRows_replace_comm A s j c hj]
    have H := starAddRows_constant_unchanged (A.updateRow j (fun _ => 1)) s j c hj (by simp)
    rw [H,ih,Finset.sum_insert hj]
    ring

def starConstMatrix (c : R) : Matrix ι ι R := fun _ _ => c

/-  All-row rank-one update, valid also for the singular sparse base. -/
theorem starRankOne_det (A : Matrix ι ι R) (c : R) :
    (A + starConstMatrix c).det =
      A.det+c*∑ i, (A.updateRow i (fun _ => 1)).det := by
  have E : A + starConstMatrix c = starAddRows A Finset.univ c := by
    ext i j
    simp [starAddRows,starConstMatrix,Matrix.add_apply]
  rw [E,starAddRows_det]

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFiveLaurentNarrowV1 exact Git blob 0d82eec0949161285efe6a1df043321b2c94c6da. -/

/-  Sparse determinant engine adapted to five phase coordinates from @yhay81,
actual public blob fd23e019309a3c76add4d9cdb9d6c917a3dc7569. -/
namespace Astra2.BenzenoidFive
open scoped BigOperators Matrix ComplexConjugate

-- ===== Part 3: Sparse determinant & cosine-polynomial engine =====

abbrev Exp5 := ℤ × ℤ × ℤ × ℤ × ℤ
abbrev LPoly := List (ℤ × Exp5)
abbrev UPoly := List (ℕ × LPoly)

inductive Entry
  | zero
  | diag (d : ℤ)
  | off (e : Exp5)
  deriving DecidableEq

def dotVec (v : Exp5) (φ : Fin 5 → ℝ) : ℝ :=
  (v.1 : ℝ) * φ 0 + (v.2.1 : ℝ) * φ 1 + (v.2.2.1 : ℝ) * φ 2 + (v.2.2.2.1 : ℝ) * φ 3 + (v.2.2.2.2 : ℝ) * φ 4

def addVec (a b : Exp5) : Exp5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def negVec (a : Exp5) : Exp5 :=
  (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2.1, -a.2.2.2.2)

def ltVec (a b : Exp5) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1
  else if a.2.2.2.1 != b.2.2.2.1 then a.2.2.2.1 < b.2.2.2.1
  else a.2.2.2.2 < b.2.2.2.2

def insertLP (c : ℤ) (v : Exp5) : LPoly → LPoly
  | [] => if c == 0 then [] else [(c, v)]
  | (c', v') :: rest =>
    if v == v' then
      let s := c + c'
      if s == 0 then rest else (s, v') :: rest
    else if ltVec v v' then
      if c == 0 then (c', v') :: rest else (c, v) :: (c', v') :: rest
    else
      (c', v') :: insertLP c v rest

def addLP (p q : LPoly) : LPoly :=
  p.foldl (fun acc x => insertLP x.1 x.2 acc) q

def insertUP (k : ℕ) (lp : LPoly) : UPoly → UPoly
  | [] => if lp.isEmpty then [] else [(k, lp)]
  | (k', lp') :: rest =>
    if k == k' then
      let s := addLP lp lp'
      if s.isEmpty then rest else (k', s) :: rest
    else if k < k' then
      if lp.isEmpty then (k', lp') :: rest else (k, lp) :: (k', lp') :: rest
    else
      (k', lp') :: insertUP k lp rest

def addUP (p q : UPoly) : UPoly :=
  p.foldl (fun acc x => insertUP x.1 x.2 acc) q

def negUP (p : UPoly) : UPoly :=
  p.map fun (k, lp) => (k, lp.map fun (c, v) => (-c, v))

def shiftScaleUP (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) : UPoly :=
  if sc == 0 then [] else
  p.map fun (k, lp) => (k + sh, lp.map fun (c, v) => (c * sc, addVec v e))

noncomputable def evalLP (φ : Fin 5 → ℝ) : LPoly → ℂ
  | [] => 0
  | (c, v) :: rest => (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ rest

noncomputable def evalUP (φ : Fin 5 → ℝ) (u : ℂ) : UPoly → ℂ
  | [] => 0
  | (k, lp) :: rest => u ^ k * evalLP φ lp + evalUP φ u rest

noncomputable def evalEntryOff (φ : Fin 5 → ℝ) : Entry → ℂ
  | Entry.zero => 0
  | Entry.diag d => (d : ℂ)
  | Entry.off e => Complex.exp (Complex.I * (dotVec e φ : ℝ))

noncomputable def evalEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) : ℂ :=
  match e with
  | Entry.zero => 0
  | Entry.diag d => 1 + u * (d : ℂ)
  | Entry.off v => u * Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma dotVec_add (a b : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (addVec a b) φ = dotVec a φ + dotVec b φ := by
  simp only [dotVec, addVec]; push_cast; ring

lemma dotVec_neg (a : Exp5) (φ : Fin 5 → ℝ) :
    dotVec (negVec a) φ = -dotVec a φ := by
  simp only [dotVec, negVec]; push_cast; ring

lemma dotVec_zero (φ : Fin 5 → ℝ) : dotVec (0, 0, 0, 0, 0) φ = 0 := by
  simp [dotVec]

lemma evalLP_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalLP φ (insertLP c v p) = (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℝ)) + evalLP φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c = 0
    · simp [hc, evalLP]
    · simp [hc, evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c', v'⟩
    unfold insertLP
    by_cases hv : v = v'
    · subst hv
      by_cases hs : c + c' = 0
      · simp [hs, evalLP]
        have : (c : ℂ) + (c' : ℂ) = 0 := by exact_mod_cast hs
        linear_combination -this * Complex.exp (Complex.I * (dotVec v φ : ℝ))
      · simp [hs, evalLP]; push_cast; ring
    · by_cases hlt : ltVec v v' = true
      · by_cases hc : c = 0
        · simp [hv, hlt, hc, evalLP]
        · simp [hv, hlt, hc, evalLP]
      · simp [hv, hlt, evalLP, ih]; ring

lemma evalLP_addLP (φ : Fin 5 → ℝ) (p q : LPoly) :
    evalLP φ (addLP p q) = evalLP φ p + evalLP φ q := by
  unfold addLP
  induction p generalizing q with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalLP_insertLP, evalLP]
    ring

lemma evalUP_insertUP (φ : Fin 5 → ℝ) (u : ℂ) (k : ℕ) (lp : LPoly) (p : UPoly) :
    evalUP φ u (insertUP k lp p) = u ^ k * evalLP φ lp + evalUP φ u p := by
  induction p with
  | nil =>
    unfold insertUP
    cases lp with
    | nil => simp [evalUP, evalLP]
    | cons hd tl => simp [evalUP]
  | cons hd tl ih =>
    rcases hd with ⟨k', lp'⟩
    unfold insertUP
    by_cases hk : k = k'
    · subst hk
      cases hs : addLP lp lp' with
      | nil =>
        have h0 : evalLP φ lp + evalLP φ lp' = 0 := by
          rw [← evalLP_addLP, hs]; rfl
        simp [hs, evalUP]
        linear_combination -u ^ k * h0
      | cons hd' tl' =>
        have h0 : evalLP φ (hd' :: tl') = evalLP φ lp + evalLP φ lp' := by
          rw [← hs, evalLP_addLP]
        simp [hs, evalUP, h0]; ring
    · by_cases hlt : k < k'
      · cases lp with
        | nil => simp [hk, hlt, evalUP, evalLP]
        | cons hd' tl' => simp [hk, hlt, evalUP]
      · simp [hk, hlt, evalUP, ih]; ring

lemma evalUP_addUP (φ : Fin 5 → ℝ) (u : ℂ) (p q : UPoly) :
    evalUP φ u (addUP p q) = evalUP φ u p + evalUP φ u q := by
  unfold addUP
  induction p generalizing q with
  | nil => simp [evalUP]
  | cons hd tl ih =>
    simp only [List.foldl_cons, ih, evalUP_insertUP, evalUP]
    ring

lemma evalLP_neg (φ : Fin 5 → ℝ) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (-c, v)) = -evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih => rcases hd with ⟨c, v⟩; simp [evalLP, ih]; ring

lemma evalUP_negUP (φ : Fin 5 → ℝ) (u : ℂ) (p : UPoly) :
    evalUP φ u (negUP p) = -evalUP φ u p := by
  unfold negUP
  induction p with
  | nil => simp [evalUP]
  | cons hd tl ih => rcases hd with ⟨k, lp⟩; simp [evalUP, evalLP_neg, ih]; ring

lemma evalLP_shiftScale (φ : Fin 5 → ℝ) (sc : ℤ) (e : Exp5) (p : LPoly) :
    evalLP φ (p.map fun (c, v) => (c * sc, addVec v e)) =
    (sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ)) * evalLP φ p := by
  induction p with
  | nil => simp [evalLP]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [List.map_cons, evalLP, ih, dotVec_add, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast; ring

lemma evalUP_shiftScaleUP (φ : Fin 5 → ℝ) (u : ℂ) (sh : ℕ) (sc : ℤ) (e : Exp5) (p : UPoly) :
    evalUP φ u (shiftScaleUP sh sc e p) =
    u ^ sh * ((sc : ℂ) * Complex.exp (Complex.I * (dotVec e φ : ℝ))) * evalUP φ u p := by
  unfold shiftScaleUP
  by_cases hsc : sc = 0
  · simp [hsc, evalUP]
  · simp only [beq_iff_eq, hsc, ↓reduceIte]
    induction p with
    | nil => simp [evalUP]
    | cons hd tl ih =>
      rcases hd with ⟨k, lp⟩
      simp only [List.map_cons, evalUP, evalLP_shiftScale, ih, pow_add]
      ring

def mulEntry (e : Entry) (p : UPoly) : UPoly :=
  match e with
  | Entry.zero => []
  | Entry.diag d => addUP p (shiftScaleUP 1 d (0, 0, 0, 0, 0) p)
  | Entry.off v => shiftScaleUP 1 1 v p

lemma evalUP_mulEntry (φ : Fin 5 → ℝ) (u : ℂ) (e : Entry) (p : UPoly) :
    evalUP φ u (mulEntry e p) = evalEntry φ u e * evalUP φ u p := by
  cases e with
  | zero => simp [mulEntry, evalUP, evalEntry]
  | diag d =>
    simp [mulEntry, evalUP_addUP, evalUP_shiftScaleUP, evalEntry, dotVec_zero]
    ring
  | off v =>
    simp [mulEntry, evalUP_shiftScaleUP, evalEntry]


def detAuxGo {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (j : ℕ) (pre : List (Fin m)) : List (Fin m) → UPoly
  | [] => []
  | r :: rest =>
    let tail := detAuxGo detRec M j (pre ++ [r]) rest
    let ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    match ent with
    | Entry.zero => tail
    | _ =>
      let term := mulEntry ent (detRec (pre ++ rest) (j + 1))
      let signed := if pre.length % 2 == 0 then term else negUP term
      addUP signed tail

def detFuel {m : ℕ} : ℕ → (Fin m → Fin m → Entry) → List (Fin m) → ℕ → UPoly
  | 0, _, _, _ => [(0, [(1, (0, 0, 0, 0, 0))])]
  | k + 1, M, rows, j => detAuxGo (detFuel k M) M j [] rows

lemma detAuxGo_eval {m : ℕ} (detRec : List (Fin m) → ℕ → UPoly) (M : Fin m → Fin m → Entry)
    (φ : Fin 5 → ℝ) (u : ℂ) (j : ℕ) (pre cur : List (Fin m)) :
    evalUP φ u (detAuxGo detRec M j pre cur) =
    ∑ a : Fin cur.length,
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M (cur.get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ cur.eraseIdx a.val) (j + 1)) := by
  induction cur generalizing pre with
  | nil => simp [detAuxGo, evalUP]
  | cons r rs ih =>
    simp only [detAuxGo]
    have hsum := Fin.sum_univ_succ (n := rs.length) (fun a : Fin (rs.length + 1) =>
      (-1 : ℂ) ^ (pre.length + a.val) *
      (if hj : j < m then evalEntry φ u (M ((r :: rs).get a) ⟨j, hj⟩) else 0) *
      evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.val) (j + 1)))
    change _ = ∑ a : Fin (rs.length + 1), _
    rw [hsum]
    have hih := ih (pre ++ [r])
    have htail :
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ ((pre ++ [r]).length + a.val) *
          (if hj : j < m then evalEntry φ u (M (rs.get a) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec ((pre ++ [r]) ++ rs.eraseIdx a.val) (j + 1))) =
        (∑ a : Fin rs.length,
          (-1 : ℂ) ^ (pre.length + a.succ.val) *
          (if hj : j < m then evalEntry φ u (M ((r :: rs).get a.succ) ⟨j, hj⟩) else 0) *
          evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx a.succ.val) (j + 1))) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp [List.length_append, List.eraseIdx_cons_succ, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    rw [htail] at hih
    have hhead :
        (-1 : ℂ) ^ (pre.length + (0 : Fin (rs.length + 1)).val) *
        (if hj : j < m then evalEntry φ u (M ((r :: rs).get 0) ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ (r :: rs).eraseIdx (0 : Fin (rs.length + 1)).val) (j + 1)) =
        (if pre.length % 2 == 0 then 1 else -1) *
        (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) *
        evalUP φ u (detRec (pre ++ rs) (j + 1)) := by
      simp only [Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero, List.eraseIdx_zero, List.tail_cons]
      rcases Nat.mod_two_eq_zero_or_one pre.length with h | h
      · simp [h, (Nat.even_iff.mpr h).neg_one_pow]
      · simp [h, (Nat.odd_iff.mpr h).neg_one_pow]
    rw [hhead]
    set ent := if hj : j < m then M r ⟨j, hj⟩ else Entry.zero
    have hent : (if hj : j < m then evalEntry φ u (M r ⟨j, hj⟩) else 0) = evalEntry φ u ent := by
      dsimp only [ent]; split_ifs <;> simp [evalEntry]
    rw [hent]
    cases ent with
    | zero => simp [evalEntry, hih]
    | diag d =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]
    | off v =>
      simp only [evalUP_addUP, hih]
      by_cases hp : pre.length % 2 == 0
      · simp [hp, evalUP_mulEntry]
      · simp [hp, evalUP_negUP, evalUP_mulEntry]

lemma detFuel_eval {m : ℕ} (k : ℕ) (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ) :
    ∀ (rows : List (Fin m)) (j : ℕ) (hlen : rows.length = k) (hj : j + k = m),
      evalUP φ u (detFuel k M rows j) =
      (Matrix.of fun (a b : Fin k) =>
        evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩)).det := by
  induction k with
  | zero =>
    intro rows j hlen hj
    have hr : rows = [] := List.eq_nil_of_length_eq_zero hlen
    subst hr
    simp [detFuel, evalUP, evalLP, dotVec_zero, Matrix.det_isEmpty]
  | succ k ih =>
    intro rows j hlen hj
    rw [detFuel, detAuxGo_eval]
    simp only [List.nil_append, List.length_nil, zero_add]
    have hdet := Matrix.det_succ_column_zero (Matrix.of fun (a b : Fin (k + 1)) =>
      evalEntry φ u (M (rows.get (a.cast hlen.symm)) ⟨j + b.val, by omega⟩))
    rw [hdet]
    refine Fintype.sum_equiv (finCongr hlen) _ _ fun a => ?_
    have hlen' : rows.length = k + 1 := hlen
    have ha_lt : a.val < rows.length := a.isLt
    have hsub_len : (rows.eraseIdx a.val).length = k := by
      rw [List.length_eraseIdx_of_lt ha_lt]; omega
    have hih := ih (rows.eraseIdx a.val) (j + 1) hsub_len (by omega)
    rw [hih]
    have hjlt : j < m := by omega
    simp only [hjlt, ↓reduceDIte, finCongr_apply, Fin.val_cast, Matrix.of_apply]
    have hrow : rows.get a = rows.get ((finCongr hlen' a).cast hlen'.symm) := by
      congr 1
    rw [hrow]
    congr 1
    congr 1
    ext r c
    simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.val_succ, add_assoc, Nat.add_comm 1 c.val]
    have hget : (rows.eraseIdx a.val).get (r.cast hsub_len.symm) =
        rows.get (((finCongr hlen' a).succAbove r).cast hlen'.symm) := by
      simp only [List.get_eq_getElem, Fin.val_cast, finCongr_apply]
      rw [List.getElem_eraseIdx]
      simp only [Fin.succAbove]
      by_cases hlt : r.val < a.val
      · have hlt' : r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
      · have hlt' : ¬ r.castSucc < a.cast hlen' := by simp [Fin.lt_def, hlt]
        simp [hlt, hlt']
    rw [hget]; rfl

lemma detFuel_eq_det {m : ℕ} (M : Fin m → Fin m → Entry) (φ : Fin 5 → ℝ) (u : ℂ)
    (A : Matrix (Fin m) (Fin m) ℂ)
    (hdiag : ∀ i : Fin m, ∃ d, M i i = Entry.diag d)
    (hno_diag : ∀ i k : Fin m, ∀ d, M i k = Entry.diag d → i = k)
    (hA : ∀ i k : Fin m, A i k = evalEntryOff φ (M i k)) :
    evalUP φ u (detFuel m M (List.finRange m) 0) =
    ((1 : Matrix (Fin m) (Fin m) ℂ) + u • A).det := by
  have hlen : (List.finRange m).length = m := List.length_finRange
  rw [detFuel_eval m M φ u (List.finRange m) 0 hlen (by omega)]
  congr 1
  ext i k
  simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    zero_add, List.get_eq_getElem, List.getElem_finRange, Fin.val_cast, Fin.cast_mk, hA i k]
  by_cases hik : i = k
  · subst hik
    have hdi : ∃ d, M i i = Entry.diag d := hdiag i
    obtain ⟨d, hd⟩ := hdi
    simp [hd, evalEntry, evalEntryOff]
  · cases hM : M i k with
    | zero => simp [evalEntry, evalEntryOff, hik]
    | diag d => exact (hik (hno_diag i k d hM)).elim
    | off v => simp [evalEntry, evalEntryOff, hik]

noncomputable def evalLPR (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c, v) :: rest => (c : ℝ) * Real.cos (dotVec v φ) + evalLPR φ rest

noncomputable def evalUPR (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) : ℝ :=
  match p with
  | [] => 0
  | (k, lp) :: rest => x ^ k * evalLPR φ lp + evalUPR φ rest x

lemma evalLP_re (φ : Fin 5 → ℝ) (lp : LPoly) :
    (evalLP φ lp).re = evalLPR φ lp := by
  induction lp with
  | nil => simp [evalLP, evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c, v⟩
    simp only [evalLP, evalLPR, Complex.add_re, ih]
    have h1 : Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        Complex.cos (dotVec v φ : ℂ) + Complex.sin (dotVec v φ : ℂ) * Complex.I := by
      rw [mul_comm, Complex.exp_mul_I]
    rw [show (c : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) =
        ((c : ℝ) : ℂ) * Complex.exp (Complex.I * (dotVec v φ : ℂ)) by push_cast; rfl]
    rw [Complex.re_ofReal_mul, h1, Complex.add_re, Complex.mul_I_re]
    simp [← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma evalUP_re (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) :
    (evalUP φ (x : ℂ) p).re = evalUPR φ p x := by
  induction p with
  | nil => simp [evalUP, evalUPR]
  | cons hd tl ih =>
    rcases hd with ⟨k, lp⟩
    simp only [evalUP, evalUPR, Complex.add_re, ih]
    rw [show (x : ℂ) ^ k = ((x ^ k : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, evalLP_re]

lemma evalUPR_le_of_rows (φ : Fin 5 → ℝ) (p : UPoly) (x : ℝ) (hx : 0 ≤ x)
    (h : ∀ q ∈ p, evalLPR φ q.2 ≤ evalLPR (fun _ => 0) q.2) :
    evalUPR φ p x ≤ evalUPR (fun _ => 0) p x := by
  induction p with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    simp only [evalUPR]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (h hd (List.mem_cons_self ..)) (pow_nonneg hx _)
    · exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)


end Astra2.BenzenoidFive

end

section

/- Original source BenzenoidFiveToolsNarrowV2 exact Git blob d30e7f164c68087fe8ec714413999a0b65ec6b89. -/

namespace Astra2.BenzenoidFive

lemma one_sub_cos_add_le_narrow (a b : ℝ) :
    1 - Real.cos (a + b) ≤ 2 * (1 - Real.cos a) + 2 * (1 - Real.cos b) := by
  have h1 : 1 - Real.cos (a + b) = 2 * Real.sin ((a + b) / 2) ^ 2 := by
    have := Real.cos_two_mul ((a + b) / 2)
    have hsq := Real.sin_sq_add_cos_sq ((a + b) / 2)
    rw [show 2 * ((a + b) / 2) = a + b by ring] at this
    linarith
  have h2 : 1 - Real.cos a = 2 * Real.sin (a / 2) ^ 2 := by
    have := Real.cos_two_mul (a / 2)
    have hsq := Real.sin_sq_add_cos_sq (a / 2)
    rw [show 2 * (a / 2) = a by ring] at this
    linarith
  have h3 : 1 - Real.cos b = 2 * Real.sin (b / 2) ^ 2 := by
    have := Real.cos_two_mul (b / 2)
    have hsq := Real.sin_sq_add_cos_sq (b / 2)
    rw [show 2 * (b / 2) = b by ring] at this
    linarith
  rw [h1, h2, h3, show (a + b) / 2 = a / 2 + b / 2 by ring, Real.sin_add]
  nlinarith [sq_nonneg (Real.sin (a / 2) * Real.cos (b / 2) - Real.cos (a / 2) * Real.sin (b / 2)),
    sq_nonneg (Real.sin (a / 2)), sq_nonneg (Real.sin (b / 2)),
    Real.cos_sq_le_one (a / 2), Real.cos_sq_le_one (b / 2)]



def zeroVec : Exp5 := (0,0,0,0,0)

noncomputable def gap (φ : Fin 5 → ℝ) (v : Exp5) : ℝ :=
  1 - Real.cos (dotVec v φ)

lemma gap_nonneg (φ : Fin 5 → ℝ) (v : Exp5) : 0 ≤ gap φ v :=
  sub_nonneg.mpr (Real.cos_le_one _)

lemma gap_zero (φ : Fin 5 → ℝ) : gap φ zeroVec = 0 := by
  simp [gap,zeroVec,dotVec_zero]

lemma gap_neg (φ : Fin 5 → ℝ) (v : Exp5) : gap φ (negVec v) = gap φ v := by
  simp [gap,dotVec_neg,Real.cos_neg]

lemma gap_add (φ : Fin 5 → ℝ) (a b : Exp5) :
    gap φ (addVec a b) ≤ 2*gap φ a + 2*gap φ b := by
  simpa [gap,dotVec_add] using one_sub_cos_add_le_narrow (dotVec a φ) (dotVec b φ)

noncomputable def evalGap (φ : Fin 5 → ℝ) : LPoly → ℝ
  | [] => 0
  | (c,v)::tl => (c:ℝ)*gap φ v + evalGap φ tl

lemma evalGap_insertLP (φ : Fin 5 → ℝ) (c : ℤ) (v : Exp5) (p : LPoly) :
    evalGap φ (insertLP c v p) = (c:ℝ)*gap φ v + evalGap φ p := by
  induction p with
  | nil =>
    unfold insertLP
    by_cases hc : c=0
    · simp [hc,evalGap]
    · simp [hc,evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c',v'⟩
    unfold insertLP
    by_cases hv : v=v'
    · subst hv
      by_cases hs : c+c'=0
      · simp [hs,evalGap]
        have H : (c:ℝ)+(c':ℝ)=0 := by exact_mod_cast hs
        linear_combination -H * gap φ v
      · simp [hs,evalGap];push_cast;ring
    · by_cases hlt : ltVec v v'=true
      · by_cases hc : c=0
        · simp [hv,hlt,hc,evalGap]
        · simp [hv,hlt,hc,evalGap]
      · simp [hv,hlt,evalGap,ih];ring

def gapCanon (v : Exp5) : Exp5 :=
  if ltVec v zeroVec then negVec v else v

lemma gapCanon_eq (φ : Fin 5 → ℝ) (v : Exp5) :
    gap φ (gapCanon v)=gap φ v := by
  unfold gapCanon
  split_ifs
  · exact gap_neg _ _
  · rfl

def normGapLP : LPoly → LPoly
  | [] => []
  | (c,v)::tl =>
    if v=zeroVec then normGapLP tl else insertLP c (gapCanon v) (normGapLP tl)

lemma evalGap_norm (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ (normGapLP p)=evalGap φ p := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    by_cases hv : v=zeroVec
    · simp [normGapLP,hv,evalGap,gap_zero,ih]
    · simp [normGapLP,hv,evalGap_insertLP,gapCanon_eq,evalGap,ih]

lemma evalGap_eq (φ : Fin 5 → ℝ) (p : LPoly) :
    evalGap φ p=evalLPR (fun _ => 0) p-evalLPR φ p := by
  induction p with
  | nil => simp [evalGap,evalLPR]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp [evalGap,evalLPR,gap,dotVec,ih]
    ring

abbrev CompList := List (ℕ × Exp5 × Exp5)
abbrev Residual := List (ℕ × Exp5)
abbrev CertRow := CompList × Residual

def compLP : CompList → Residual → LPoly
  | [], R => R.map fun (c,v) => ((c:ℤ),v)
  | (c,a,b)::cs, R =>
    (2*(c:ℤ),a)::(2*(c:ℤ),b)::(-(c:ℤ),addVec a b)::compLP cs R

lemma evalGap_residual (φ : Fin 5 → ℝ) (R : Residual) :
    0 ≤ evalGap φ (R.map fun (c,v) => ((c:ℤ),v)) := by
  induction R with
  | nil => simp [evalGap]
  | cons hd tl ih =>
    rcases hd with ⟨c,v⟩
    simp only [List.map_cons,evalGap,Int.cast_natCast]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (gap_nonneg _ _)) ih

lemma compLP_nonneg (φ : Fin 5 → ℝ) (C : CompList) (R : Residual) :
    0 ≤ evalGap φ (compLP C R) := by
  induction C with
  | nil => exact evalGap_residual φ R
  | cons hd tl ih =>
    rcases hd with ⟨c,a,b⟩
    simp only [compLP,evalGap,Int.cast_mul,Int.cast_ofNat,Int.cast_neg,Int.cast_natCast]
    have H := mul_le_mul_of_nonneg_left (gap_add φ a b) (Nat.cast_nonneg c : (0:ℝ)≤c)
    nlinarith [ih]

lemma evalLPR_le_cert (φ : Fin 5 → ℝ) (p : LPoly) (C : CertRow)
    (h : normGapLP p=normGapLP (compLP C.1 C.2)) :
    evalLPR φ p ≤ evalLPR (fun _=>0) p := by
  have H := congrArg (evalGap φ) h
  rw [evalGap_norm,evalGap_norm] at H
  have G := compLP_nonneg φ C.1 C.2
  rw [← H,evalGap_eq] at G
  linarith

def normUP (p : UPoly) : List LPoly := p.map fun r => normGapLP r.2

def normCert (C : List CertRow) : List LPoly :=
  C.map fun r => normGapLP (compLP r.1 r.2)

lemma evalUPR_le_cert (φ : Fin 5 → ℝ) (p : UPoly) (C : List CertRow) (x : ℝ) (hx : 0≤x)
    (h : normUP p=normCert C) :
    evalUPR φ p x ≤ evalUPR (fun _=>0) p x := by
  induction p generalizing C with
  | nil => simp [evalUPR]
  | cons hd tl ih =>
    cases C with
    | nil => simp [normUP,normCert] at h
    | cons cd ct =>
      have H : normGapLP hd.2::normUP tl = normGapLP (compLP cd.1 cd.2)::normCert ct := h
      obtain ⟨hp, ht⟩ := List.cons.inj H
      simp only [evalUPR]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (evalLPR_le_cert φ hd.2 cd hp) (pow_nonneg hx _))
        (ih ct ht)

end Astra2.BenzenoidFive


namespace Astra2.BenzenoidFive

open Finset
open scoped BigOperators Matrix ComplexConjugate

noncomputable def phaseEntry (φ : Fin 5 → ℝ) (v : Exp5) : ℂ :=
  Complex.exp (Complex.I * (dotVec v φ : ℝ))

lemma phaseEntry_mul_star (φ : Fin 5 → ℝ) (v w : Exp5) :
    phaseEntry φ v * star (phaseEntry φ w) = phaseEntry φ (addVec v (negVec w)) := by
  simp only [phaseEntry,Complex.star_def,← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [dotVec_add,dotVec_neg]
  ring

def common {m n : ℕ} (adj : Fin m → Fin n → Bool) (i k : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun j => adj i j = true ∧ adj k j = true

noncomputable def codedB {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) : Matrix (Fin m) (Fin n) ℂ :=
  fun i j => if adj i j=true then phaseEntry φ (vec i j) else 0

lemma BBH_sum {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k =
      ∑ j ∈ common adj i k, phaseEntry φ (addVec (vec i j) (negVec (vec k j))) := by
  classical
  rw [Matrix.mul_apply,common,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [codedB,Matrix.conjTranspose_apply]
  by_cases hi : adj i j=true <;> by_cases hk : adj k j=true <;> simp [hi,hk]
  exact phaseEntry_mul_star φ (vec i j) (vec k j)

lemma BBH_eq {m n : ℕ} (adj : Fin m → Fin n → Bool)
    (vec : Fin m → Fin n → Exp5) (M : Fin m → Fin m → Entry)
    (hd : ∀ i, M i i=Entry.diag ((common adj i i).card : ℤ))
    (hoff : ∀ i k, i≠k →
      (common adj i k=∅ ∧ M i k=Entry.zero) ∨
      ∃ j : Fin n, common adj i k={j} ∧ M i k=Entry.off (addVec (vec i j) (negVec (vec k j))))
    (φ : Fin 5 → ℝ) (i k : Fin m) :
    (codedB adj vec φ * (codedB adj vec φ)ᴴ) i k = evalEntryOff φ (M i k) := by
  rw [BBH_sum]
  by_cases h : i=k
  · subst k
    rw [hd]
    simp only [evalEntryOff]
    have E (j : Fin n) : phaseEntry φ (addVec (vec i j) (negVec (vec i j)))=1 := by
      simp only [phaseEntry,dotVec_add,dotVec_neg,add_neg_cancel,Complex.ofReal_zero,mul_zero,Complex.exp_zero]
    simp only [E,Finset.sum_const, nsmul_eq_mul, mul_one]
    norm_cast
  · rcases hoff i k h with ⟨he,hM⟩|⟨j,hj,hM⟩
    · simp [he,hM,evalEntryOff]
    · simp [hj,hM,evalEntryOff,phaseEntry]

end Astra2.BenzenoidFive

end

section

/- Original source BenzenoidOneInteriorCoreV2 exact Git blob 714d627505d2209aec600ace77cc12a74f4cebb2. -/

namespace Astra2.BenzenoidOneInterior

open Astra2.BenzenoidFive

noncomputable def rgap (φ : ℝ) : ℝ := 1 - Real.cos φ

lemma rgap_nonneg (φ : ℝ) : 0 ≤ rgap φ := by
  exact sub_nonneg.mpr (Real.cos_le_one _)

lemma rgap_add (a b : ℝ) : rgap (a + b) ≤ 2 * rgap a + 2 * rgap b := by
  simpa [rgap] using one_sub_cos_add_le_narrow a b

noncomputable def coreDet
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ) : ℝ :=
  d₁ * d₂ * d₃ -
    d₃ * (x^2 + b₁^2 - 2*x*b₁*Real.cos φ₁) -
    d₁ * (x^2 + b₂^2 - 2*x*b₂*Real.cos φ₂) -
    d₂ * (x^2 + b₃^2 - 2*x*b₃*Real.cos φ₃) +
  2 * (x^3 - x^2 * (b₁*Real.cos φ₁ + b₂*Real.cos φ₂ + b₃*Real.cos φ₃) +
    x * (b₁*b₂*Real.cos (φ₁+φ₂) + b₂*b₃*Real.cos (φ₂+φ₃) +
         b₃*b₁*Real.cos (φ₃+φ₁)) - b₁*b₂*b₃*Real.cos (φ₁+(φ₂+φ₃)))

/-  Actual expanded three-sector determinant difference, with quantitative
    strict residuals of the inner one-vertex compensation. -/
lemma core_align_quantitative
    (x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ : ℝ)
    (hx : 0 ≤ x) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hb₃ : 0 ≤ b₃)
    (hd₁ : x ≤ d₁) (hd₂ : x ≤ d₂) (hd₃ : x + 1 ≤ d₃)
    (hhalf : 2*b₁ ≤ x) (hcomp : x + 2*b₂*b₃ ≤ x*(d₃-x)) :
    2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
      x*b₃*(d₂-x)*rgap φ₃) ≤
    coreDet x d₁ d₂ d₃ b₁ b₂ b₃ 0 0 0 -
      coreDet x d₁ d₂ d₃ b₁ b₂ b₃ φ₁ φ₂ φ₃ := by
  have hB : 0 ≤ b₁*b₂*b₃ := by positivity
  have h1 : 0 ≤ x*b₁*(d₃-x) - 2*b₁*b₂*b₃ - x*b₁ := by
    calc
      0 ≤ x*(d₃-x)*b₁ - (x+2*b₂*b₃)*b₁ :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcomp hb₁)
      _ = _ := by ring
  have h23 : 0 ≤ x*b₂*b₃ - 2*b₁*b₂*b₃ := by
    calc
      0 ≤ x*(b₂*b₃) - (2*b₁)*(b₂*b₃) :=
        sub_nonneg.mpr (mul_le_mul_of_nonneg_right hhalf (mul_nonneg hb₂ hb₃))
      _ = _ := by ring
  have ha := mul_nonneg h1 (rgap_nonneg φ₁)
  have hc := mul_nonneg h23 (rgap_nonneg (φ₂+φ₃))
  have hd := mul_nonneg (mul_nonneg (mul_nonneg hx hb₁) hb₂) (rgap_nonneg (φ₁+φ₂))
  have he := mul_nonneg (mul_nonneg (mul_nonneg hx hb₃) hb₁) (rgap_nonneg (φ₃+φ₁))
  have hf := mul_nonneg hB (sub_nonneg.mpr (rgap_add φ₁ (φ₂+φ₃)))
  let R := (x*b₁*(d₃-x)-2*b₁*b₂*b₃-x*b₁)*rgap φ₁ +
      (x*b₂*b₃-2*b₁*b₂*b₃)*rgap (φ₂+φ₃) +
      (x*b₁*b₂)*rgap (φ₁+φ₂) + (x*b₃*b₁)*rgap (φ₃+φ₁) +
      (b₁*b₂*b₃)*(2*rgap φ₁+2*rgap (φ₂+φ₃)-rgap (φ₁+(φ₂+φ₃)))
  have hR : 0 ≤ R := add_nonneg (add_nonneg (add_nonneg (add_nonneg ha hc) hd) he) hf
  calc
    _ ≤ 2*(x*b₁*rgap φ₁ + x*b₂*(d₁-x)*rgap φ₂ +
        x*b₃*(d₂-x)*rgap φ₃) + 2*R :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hR)
    _ = _ := by
      unfold R coreDet rgap
      simp only [add_zero, Real.cos_zero]
      ring

/-  Actual real three-terminal Schur determinant after effective alignment. -/
lemma core_glue_det
    (x da db dc p q u v b : ℝ) :
    Matrix.det (!![da+u,x-b,p; x-b,db+v,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ) =
     Matrix.det (!![da,x,p; x,db,q; p,q,dc] : Matrix (Fin 3) (Fin 3) ℝ)
       + (db*dc-q^2)*u + (da*dc-p^2)*v + dc*(u*v-b^2) + 2*(x*dc-p*q)*b := by
  simp [Matrix.det_fin_three]
  ring

lemma core_glue_nonnegative_coefficient
    (x dc p q : ℝ) (hx : 0 ≤ x) (hd : x ≤ dc)
    (hp : 0 ≤ p) (hpp : p ≤ x) (hq : 0 ≤ q) (hqq : q ≤ x) :
    0 ≤ x*dc-p*q := by
  have h₁ := mul_le_mul_of_nonneg_right hpp hq
  have h₂ := mul_le_mul_of_nonneg_left hqq hx
  have h₃ := mul_le_mul_of_nonneg_left hd hx
  linarith


end Astra2.BenzenoidOneInterior

end

section

/- Original source BenzenoidTwoAdjacentBudgetV2 exact Git blob a8216c59c07080946ad9e1581e6b7c7cfd78768a. -/

namespace Astra2.BenzenoidTwoAdjacent

open Astra2.BenzenoidOneInterior

lemma rgap_neg (φ : ℝ) : rgap (-φ)=rgap φ := by simp [rgap]

lemma weighted_square_le (k l A B : ℝ) (hk : 1<k) (hl : (k-1)*(l-1)=1) :
    (A+B)^2≤k*A^2+l*B^2 := by
  have hh : 0≤(k-1)*(k*A^2+l*B^2-(A+B)^2) := by
    calc
      _ = ((k-1)*A-B)^2 + ((k-1)*(l-1)-1)*B^2 := by ring
      _ ≥ 0 := by rw [hl,sub_self,zero_mul,add_zero]; exact sq_nonneg _
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh (by linarith))

lemma rgap_weighted_add (k l u v : ℝ) (hk : 1<k) (hl : 1<l)
    (hrel : (k-1)*(l-1)=1) :
    rgap (u+v)≤k*rgap u+l*rgap v := by
  have h (x : ℝ) : rgap x=2*Real.sin (x/2)^2 := by
    have hc := Real.cos_two_mul (x/2)
    have hs := Real.sin_sq_add_cos_sq (x/2)
    rw [show 2*(x/2)=x by ring] at hc
    unfold rgap
    linarith
  rw [h,h,h,show (u+v)/2=u/2+v/2 by ring,Real.sin_add]
  have hw := weighted_square_le k l
      (Real.sin (u/2)*Real.cos (v/2)) (Real.cos (u/2)*Real.sin (v/2)) hk hrel
  have h₁ : (Real.sin (u/2)*Real.cos (v/2))^2≤Real.sin (u/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_left (Real.cos_sq_le_one (v/2)) (sq_nonneg (Real.sin (u/2)))
  have h₂ : (Real.cos (u/2)*Real.sin (v/2))^2≤Real.sin (v/2)^2 := by
    rw [mul_pow]
    simpa using mul_le_mul_of_nonneg_right (Real.cos_sq_le_one (u/2)) (sq_nonneg (Real.sin (v/2)))
  have h₃ := mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤k)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by linarith : 0≤l)
  linarith

noncomputable def centerA (x : ℝ) : ℝ := x/(1+x)
noncomputable def weightK (x : ℝ) : ℝ := max 2 (1+4/(1+x))
noncomputable def weightL (x : ℝ) : ℝ := weightK x/(weightK x-1)

lemma pair_budget_corner (x a l b e : ℝ) (hx : 0<x) (ha : 0≤a) (hl : 0≤l)
    (hl2 : l≤2) (hcorner : l*a*x≤a*x+x^2/4)
    (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2) :
    l*a*(b+e)≤a*x+b*e := by
  let G (u v : ℝ) := a*x-l*a*(u+v)+u*v
  have g00 : 0≤G 0 0 := by unfold G; simp; positivity
  have g10 : 0≤G (x/2) 0 := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g01 : 0≤G 0 (x/2) := by
    unfold G
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl2 ha) (by linarith : 0≤x/2)
    linarith
  have g11 : 0≤G (x/2) (x/2) := by unfold G; nlinarith only [hcorner]
  have hform : (x/2)^2*G b e =
      (x/2-b)*(x/2-e)*G 0 0 + b*(x/2-e)*G (x/2) 0 +
      (x/2-b)*e*G 0 (x/2) + b*e*G (x/2) (x/2) := by unfold G; ring
  have hh : 0≤(x/2)^2*G b e := by
    rw [hform]
    have h₁ := sub_nonneg.mpr hbb
    have h₂ := sub_nonneg.mpr hee
    positivity
  have hg := nonneg_of_mul_nonneg_right hh (by positivity : 0<(x/2)^2)
  unfold G at hg
  linarith

theorem weight_properties (x : ℝ) (hx : 0<x) :
    1<weightK x ∧ 1<weightL x ∧ weightL x≤2 ∧
    (weightK x-1)*(weightL x-1)=1 ∧ centerA x*weightK x≤2 ∧
    weightL x*centerA x*x≤centerA x*x+x^2/4 := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  have hden : 0<1+x := by linarith
  have hk2 : 2≤k := le_max_left _ _
  have hk : 1<k := by linarith
  have hkm : 0<k-1 := by linarith
  have hrel : (k-1)*(l-1)=1 := by
    change (k-1)*(k/(k-1)-1)=1
    field_simp [ne_of_gt hkm] <;> ring
  have hl : 1<l := by
    unfold l weightL
    exact (lt_div_iff₀ hkm).mpr (by linarith)
  have hl2 : l≤2 := by
    unfold l weightL
    exact (div_le_iff₀ hkm).mpr (by linarith)
  have ha0 : 0≤a := div_nonneg hx.le hden.le
  have ha1 : a≤1 := (div_le_iff₀ hden).mpr (by linarith)
  have hak : a*k≤2 := by
    by_cases h : 1+4/(1+x)≤2
    · have h' : k=2 := max_eq_left h
      rw [h']; linarith
    · have h' : k=1+4/(1+x) := max_eq_right (le_of_not_ge h)
      rw [h']; unfold a centerA
      -- Clear the positive denominator after combining fractions.
      field_simp [ne_of_gt hden]
      nlinarith only [sq_nonneg (x-1/2)]
  have hc : l*a*x≤a*x+x^2/4 := by
    by_cases h : 3≤x
    · have hk' : k=2 := by
        unfold k weightK
        apply max_eq_left
        have hh : 4/(1+x)≤1 := (div_le_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=2 := by unfold l weightL; rw [show weightK x=2 from hk']; norm_num
      rw [hl']
      have hax : a≤x/4 := by
        unfold a centerA
        apply (div_le_iff₀ hden).mpr
        have hp := mul_nonneg hx.le (sub_nonneg.mpr h)
        nlinarith only [hp]
      have hmul := mul_le_mul_of_nonneg_right hax hx.le
      linarith
    · have hk' : k=1+4/(1+x) := by
        unfold k weightK
        apply max_eq_right
        have hh : 1≤4/(1+x) := (le_div_iff₀ hden).mpr (by linarith)
        linarith
      have hl' : l=(5+x)/4 := by
        unfold l weightL
        rw [show weightK x=1+4/(1+x) from hk']
        field_simp [ne_of_gt hden]
        ring
      rw [hl']
      unfold a centerA
      field_simp [ne_of_gt hden]
      ring_nf
      linarith
  exact ⟨hk,hl,hl2,hrel,hak,hc⟩

/-  Entire compensation budget with exactly the two negative Fourier pairs.
The balanced rerouting produces the same single-angle coefficients on both
terminal pairs, independent of how much phase difference is reallocated. -/
theorem adjacent_negative_budget (x b e f g φ ψ η ξ : ℝ)
    (hx : 0<x) (hb : 0≤b) (hbb : b≤x/2) (he : 0≤e) (hee : e≤x/2)
    (hf : 0≤f) (hg : 0≤g) :
    centerA x*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ + 2*e*f*g*rgap ψ +
      centerA x*x*f*g*rgap (η-ξ) + b*e*f*g*rgap (φ-ψ-η+ξ) := by
  let a := centerA x
  let k := weightK x
  let l := weightL x
  let δ := η-ξ
  let ε := φ-ψ-δ
  obtain ⟨hk,hl,hl2,hrel,hak,hcorner⟩ := weight_properties x hx
  have ha : 0≤a := div_nonneg hx.le (by linarith)
  have hl0 : 0<l := by linarith
  have hcapacity := pair_budget_corner x a l b e hx ha hl0.le hl2 hcorner hb hbb he hee
  let h := max 0 (b+e-x/l)
  have hh0 : 0≤h := le_max_left _ _
  have hxl : x/2≤x/l := by
    apply (le_div_iff₀ hl0).mpr
    have hh := mul_le_mul_of_nonneg_left hl2 (by linarith : 0≤x/2)
    linarith
  have hhb : h≤b := max_le hb (by linarith)
  have hhe : h≤e := max_le he (by linarith)
  have hδ : l*(b+e-h)≤x := by
    have hh : b+e-h≤x/l := by have := le_max_right 0 (b+e-x/l); linarith
    have h' := (le_div_iff₀ hl0).mp hh
    simpa [mul_comm] using h'
  have hε : l*a*h≤b*e := by
    by_cases hz : b+e-x/l≤0
    · have hz' : h=0 := max_eq_left hz
      rw [hz',mul_zero]; positivity
    · have hz' : h=b+e-x/l := max_eq_right (le_of_not_ge hz)
      rw [hz']
      have hh : l*a*(b+e-x/l)=l*a*(b+e)-a*x := by
        field_simp [ne_of_gt hl0]
      rw [hh]
      linarith only [hcapacity]
  have haδ : rgap (φ-η+ξ)≤k*rgap φ+l*rgap δ := by
    rw [show φ-η+ξ=φ+(-δ) by unfold δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-δ) hk hl hrel
  have heδ : rgap (ψ+η-ξ)≤k*rgap ψ+l*rgap δ := by
    rw [show ψ+η-ξ=ψ+δ by unfold δ; ring]
    exact rgap_weighted_add k l ψ δ hk hl hrel
  have haε : rgap (φ-η+ξ)≤k*rgap ψ+l*rgap ε := by
    rw [show φ-η+ξ=ψ+ε by unfold ε δ; ring]
    exact rgap_weighted_add k l ψ ε hk hl hrel
  have heε : rgap (ψ+η-ξ)≤k*rgap φ+l*rgap ε := by
    rw [show ψ+η-ξ=φ+(-ε) by unfold ε δ; ring]
    simpa [rgap_neg] using rgap_weighted_add k l φ (-ε) hk hl hrel
  have ha₁ := mul_le_mul_of_nonneg_left haδ (show 0≤b-h/2 by linarith)
  have he₁ := mul_le_mul_of_nonneg_left heδ (show 0≤e-h/2 by linarith)
  have ha₂ := mul_le_mul_of_nonneg_left haε (show 0≤h/2 by linarith)
  have he₂ := mul_le_mul_of_nonneg_left heε (show 0≤h/2 by linarith)
  have hcombined : b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ) ≤
      k*(b*rgap φ+e*rgap ψ)+l*(b+e-h)*rgap δ+l*h*rgap ε := by
    linarith only [ha₁,he₁,ha₂,he₂]
  have hh := mul_le_mul_of_nonneg_left hcombined (mul_nonneg (mul_nonneg ha hf) hg)
  have hpφ := rgap_nonneg φ
  have hpψ := rgap_nonneg ψ
  have hpδ := rgap_nonneg δ
  have hpε := rgap_nonneg ε
  have hφ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤b*f*g*rgap φ)
  have hψ := mul_le_mul_of_nonneg_right hak (by positivity : 0≤e*f*g*rgap ψ)
  have hδ' := mul_le_mul_of_nonneg_right hδ (by positivity : 0≤a*f*g*rgap δ)
  have hε' := mul_le_mul_of_nonneg_right hε (by positivity : 0≤f*g*rgap ε)
  change a*f*g*(b*rgap (φ-η+ξ)+e*rgap (ψ+η-ξ)) ≤
      2*b*f*g*rgap φ+2*e*f*g*rgap ψ+a*x*f*g*rgap (η-ξ)+b*e*f*g*rgap (φ-ψ-η+ξ)
  rw [show η-ξ=δ from rfl,show φ-ψ-η+ξ=ε by unfold ε δ; ring]
  linarith only [hh,hφ,hψ,hδ',hε']


end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarAnglesV1 exact Git blob 9432107de73952aa56c09b275e8bb6e9f8c644da. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-  Weighted angular triangle bound; the exact coefficient is the sum
of positive weights divided by the particular weight. -/
lemma star_gap_two (a b u v : ℝ) (ha : 0<a) (hb : 0<b) :
    rgap (u+v)≤((a+b)/a)*rgap u+((a+b)/b)*rgap v := by
  apply rgap_weighted_add
  · exact (lt_div_iff₀ ha).mpr (by linarith)
  · exact (lt_div_iff₀ hb).mpr (by linarith)
  · field_simp [ha.ne', hb.ne'] <;> ring

/-  Genuine signed three-angle compensation uses the same weighted
Cauchy inequality, not an unweighted replacement. -/
lemma star_gap_three (a b c u v w : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    rgap (u+v+w)≤((a+b+c)/a)*rgap u+((a+b+c)/b)*rgap v+((a+b+c)/c)*rgap w := by
  have H := star_gap_two (a+b) c (u+v) w (by positivity) hc
  have G := star_gap_two a b u v ha hb
  have hp : 0≤(a+b+c)/(a+b) := by positivity
  calc
    _ ≤ _ := H
    _ ≤ ((a+b+c)/(a+b))*(((a+b)/a)*rgap u+((a+b)/b)*rgap v)+((a+b+c)/c)*rgap w :=
      add_le_add (mul_le_mul_of_nonneg_left G hp) le_rfl
    _ = _ := by
      have hab : a+b ≠ 0 := by positivity
      field_simp [ha.ne',hb.ne',hc.ne',hab] <;> ring

/-  Scale a donor with an exact real capacity and nonnegative gap. -/
lemma star_scaled_charge (n p c w z : ℝ) (hn : 0≤n) (hp : 0≤p) (hc : 0≤c)
    (hw : 0≤w) (h : n≤c*p) :
    w*n*rgap z ≤ (w*c)*p*rgap z := by
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hw) (rgap_nonneg z)
  simpa [mul_assoc] using g

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarTermV1 exact Git blob 9399b72896de77fe95116998a41ec0f5260e3c36. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent

/-  Exact normalized variables: X,a0,b0,a1,b1,a2,b2,s0,s1,s2,m0,m1,m2,p0,p1,p2.
p_i are nonnegative PSD gaps. Algebraic relation to a_i b_i-s_i² is
not required for this angular certificate; it is used separately. -/
structure StarScalarData where
  v : Fin 16 → ℝ
  nonneg : ∀ i, 0≤v i
  hs0 : v 7 ≤ 1/2
  hs1 : v 8 ≤ 1/2
  hs2 : v 9 ≤ 1/2
  hm0 : v 10 ≤ 1
  hm1 : v 11 ≤ 1
  hm2 : v 12 ≤ 1

noncomputable def starProd (v : Fin 16 → ℝ) : List (Fin 16) → ℝ
  | [] => 1
  | i::l => v i * starProd v l

lemma starProd_nonneg (d : StarScalarData) (l : List (Fin 16)) : 0≤ starProd d.v l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih => exact mul_nonneg (d.nonneg i) ih

noncomputable def starCap (d : StarScalarData) (i : Fin 16) : ℝ :=
  if 7 ≤ i.val ∧ i.val < 10 then 1/2 else if 10 ≤ i.val ∧ i.val < 13 then 1 else d.v i

lemma starCap_bound (d : StarScalarData) (i : Fin 16) : d.v i ≤ starCap d i := by
  fin_cases i <;> norm_num [starCap]
  all_goals first | exact d.hs0 | exact d.hs1 | exact d.hs2 | exact d.hm0 | exact d.hm1 | exact d.hm2

lemma starCap_nonneg (d : StarScalarData) (i : Fin 16) : 0≤ starCap d i :=
  (d.nonneg i).trans (starCap_bound d i)

lemma starProd_cap (d : StarScalarData) (l : List (Fin 16)) :
    starProd d.v l ≤ starProd (starCap d) l := by
  induction l with
  | nil => simp [starProd]
  | cons i l ih =>
    exact mul_le_mul (starCap_bound d i) ih (starProd_nonneg d l) (starCap_nonneg d i)

noncomputable def starAngle (θ : Fin 6 → ℝ) : List (Fin 6 × ℤ) → ℝ
  | [] => 0
  | (i,j)::l => (j:ℝ)*θ i + starAngle θ l

noncomputable def starTerm (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : ℝ :=
  starProd d.v l * rgap (starAngle θ q)

lemma starTerm_nonneg (d : StarScalarData) (θ : Fin 6 → ℝ)
    (l : List (Fin 16)) (q : List (Fin 6 × ℤ)) : 0≤ starTerm d θ l q :=
  mul_nonneg (starProd_nonneg d l) (rgap_nonneg _)

lemma starProduct_drop (d : StarScalarData) (l q e : List (Fin 16)) (c : ℝ)
    (h : starProd d.v l = starProd d.v q * starProd d.v e)
    (hc : starProd (starCap d) e ≤ c) :
    starProd d.v l ≤ c*starProd d.v q := by
  rw [h,mul_comm c]
  exact mul_le_mul_of_nonneg_left ((starProd_cap d e).trans hc) (starProd_nonneg d q)

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidTwoAdjacentFourierPage0V2 exact Git blob dd4cbe647869865c4547620fc8be8f1f10c6a2ac. -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_0 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) := by
  calc
    _ = (((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + (((d1 * (d2 * (e ^ 2))) * (v*V-1)) + ((((d1 * d3) * ((J ^ 2) * (g ^ 2))) * (y*Y-1)) + (((((((-2) * d1) * (e * (c ^ 2))) + (((V * d1) * (e * (c ^ 2))) + ((d1 * e) * (v * (c ^ 2))))) + ((((-2) * c) * (d1 * (d3 * g))) + ((((-2) * c) * (d1 * (e * g))) + ((2 * a) * (c * (d1 * g)))))) + ((((Y * c) * (d1 * (d3 * g))) + (((c * d1) * (d3 * (g * y))) + (((-1) * (Y * a)) * (c * (d1 * g))))) + ((((-1) * (a * c)) * (d1 * (g * y))) + (((V * (c * d1)) * (e * (g * y))) + ((Y * (c * d1)) * (e * (g * v))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidTwoAdjacentFourierPage1V2 exact Git blob 7d5102f4709c3ea7cd6ed5290ff7cc31c6b3993b. -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_1 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f)))))))))))) = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) := by
  calc
    _ = ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z)))))))))) + ((((((-1) * ((a ^ 2) * (b ^ 2))) + (d3 * (d4 * (b ^ 2)))) + (((V * a) * (e * (b ^ 2))) + (((a * e) * (v * (b ^ 2))) + (((-1) * V) * (v * ((b ^ 2) * (e ^ 2))))))) * (z*Z-1)) + ((((((-1) * ((a ^ 2) * (e ^ 2))) + ((-1) * ((b ^ 2) * (e ^ 2)))) + (((Z * a) * (b * (e ^ 2))) + ((a * b) * (z * (e ^ 2))))) * (v*V-1)) + (((((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (d4 * (c ^ 2)))) + ((((-1) * c) * (f * (a ^ 2))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * f) * (g * (a ^ 2)))))) + (((((-2) * b) * (e * (c ^ 2))) + (((2 * a) * (b * (c ^ 2))) + ((2 * a) * (e * (c ^ 2))))) + (((W * c) * (f * (a ^ 2))) + (((a * b) * (c * f)) + ((a * b) * (c * g)))))) + (((((a * b) * (f * g)) + ((a * c) * (d3 * g))) + (((a * c) * (d4 * f)) + (((a * c) * (e * f)) + ((a * c) * (e * g))))) + ((((a * e) * (f * g)) + (((b * d3) * (z * (c ^ 2))) + ((b * d4) * (z * (c ^ 2))))) + (((c * g) * (y * (a ^ 2))) + ((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * a) * (e * (v * (c ^ 2))))))))) + (((((((-1) * b) * (c * (d3 * g))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + ((((-1) * b) * (c * (e * g))) + (((-1) * b) * (e * (f * g)))))) + (((((-2) * a) * (b * (z * (c ^ 2)))) + (((V * b) * (e * (z * (c ^ 2)))) + ((W * f) * (g * (y * (a ^ 2)))))) + (((b * e) * (v * (z * (c ^ 2)))) + ((((-1) * (W * a)) * (c * (d4 * f))) + (((-1) * (a * c)) * (d3 * (g * y))))))) + (((((W * (b * c)) * (d4 * (f * z))) + ((b * (c * d3)) * (g * (y * z)))) + ((((-1) * (V * W)) * ((a * c) * (e * f))) + ((((-1) * (V * a)) * ((c * e) * (g * y))) + (((-1) * (W * a)) * ((b * c) * (f * z)))))) + (((((-1) * (a * b)) * ((c * g) * (y * z))) + (((V * (W * b)) * ((c * e) * (f * z))) + ((V * (b * c)) * ((e * g) * (y * z))))) + (((((-1) * V) * (W * a)) * ((e * f) * (g * y))) + (((((-1) * W) * (a * b)) * ((f * g) * (y * z))) + (((V * W) * (b * e)) * ((f * g) * (y * z))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidTwoAdjacentFourierPage2V2 exact Git blob 106fa1a600fc2beab056fd91ff2d128bfecf84f3. -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_2 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) := by
  calc
    _ = ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (f ^ 2))) + ((d2 * d4) * ((J ^ 2) * (f ^ 2)))) + ((((-1) * (Y * c)) * (g * ((J ^ 4) * (f ^ 2)))) + ((((-1) * (Y * y)) * ((J ^ 4) * ((f ^ 2) * (g ^ 2)))) + (((-1) * (c * g)) * (y * ((J ^ 4) * (f ^ 2))))))) * (w*W-1)) + (((((((-1) * (J ^ 4)) * ((c ^ 2) * (g ^ 2))) + (((-1) * (J ^ 4)) * ((f ^ 2) * (g ^ 2)))) + ((((-1) * (W * c)) * (f * ((J ^ 4) * (g ^ 2)))) + (((-1) * (c * f)) * (w * ((J ^ 4) * (g ^ 2)))))) * (y*Y-1)) + (((((((((-1) * (f * (c ^ 3))) + ((-1) * (g * (c ^ 3)))) + ((W * (f * (c ^ 3))) + (Y * (g * (c ^ 3))))) + (((a * (b * (c ^ 2))) + (a * (e * (c ^ 2)))) + ((f * ((J ^ 2) * (c ^ 3))) + ((g * ((J ^ 2) * (c ^ 3))) + (((-1) * b) * (d4 * (c ^ 2))))))) + ((((((-1) * b) * (e * (c ^ 2))) + (((-1) * c) * (f * (a ^ 2)))) + ((((-1) * c) * (g * (a ^ 2))) + (((-1) * d2) * (e * (c ^ 2))))) + (((((-1) * f) * (g * (a ^ 2))) + (((-3) * f) * (g * (c ^ 2)))) + ((((-2) * c) * (f * (g ^ 2))) + ((((-2) * c) * (g * (f ^ 2))) + ((W * c) * (f * (g ^ 2)))))))) + ((((((Y * c) * (g * (a ^ 2))) + ((Y * c) * (g * (f ^ 2)))) + (((Z * b) * (d4 * (c ^ 2))) + ((a * b) * (c * f)))) + ((((a * b) * (c * g)) + ((a * b) * (f * g))) + (((a * c) * (d2 * f)) + (((a * c) * (d4 * f)) + ((a * c) * (e * f)))))) + (((((a * c) * (e * g)) + ((a * e) * (f * g))) + (((c * f) * (w * (a ^ 2))) + ((c * f) * (w * (g ^ 2))))) + ((((c * g) * (y * (f ^ 2))) + ((d2 * e) * (v * (c ^ 2)))) + ((((-1) * W) * (f * ((J ^ 2) * (c ^ 3)))) + ((((-1) * Y) * (g * ((J ^ 2) * (c ^ 3)))) + (((-1) * Z) * (a * (b * (c ^ 2)))))))))) + ((((((((-1) * a) * (e * (v * (c ^ 2)))) + (((-1) * b) * (c * (d4 * f)))) + ((((-1) * b) * (c * (e * f))) + (((-1) * b) * (c * (e * g))))) + (((((-1) * b) * (e * (f * g))) + (((-1) * c) * (d2 * (e * f)))) + ((((-2) * c) * (d2 * (d4 * f))) + (((2 * c) * (f * ((J ^ 2) * (g ^ 2)))) + ((2 * c) * (g * ((J ^ 2) * (f ^ 2)))))))) + (((((3 * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((W * Y) * (f * (g * (c ^ 2))))) + (((W * c) * (d2 * (d4 * f))) + ((W * f) * (g * (y * (c ^ 2)))))) + ((((Y * f) * (g * (w * (a ^ 2)))) + ((Y * f) * (g * (w * (c ^ 2))))) + (((Z * b) * (e * (v * (c ^ 2)))) + (((c * d2) * (d4 * (f * w))) + (((-1) * (W * c)) * (f * ((J ^ 2) * (g ^ 2))))))))) + (((((((-1) * (Y * c)) * (g * ((J ^ 2) * (f ^ 2)))) + (((-1) * (a * c)) * (d2 * (f * w)))) + ((((-1) * (a * c)) * (d4 * (f * w))) + (((-1) * (c * f)) * (w * ((J ^ 2) * (g ^ 2)))))) + (((((-1) * (c * g)) * (y * ((J ^ 2) * (f ^ 2)))) + ((Z * (b * c)) * (d4 * (f * w)))) + (((c * (d2 * e)) * (f * (v * w))) + ((((-1) * (W * Y)) * ((f * g) * ((J ^ 2) * (c ^ 2)))) + (((-1) * (W * f)) * ((g * y) * ((J ^ 2) * (c ^ 2)))))))) + ((((((-1) * (Y * Z)) * ((a * b) * (c * g))) + (((-1) * (Y * a)) * ((c * e) * (g * v)))) + ((((-1) * (Y * f)) * ((g * w) * ((J ^ 2) * (c ^ 2)))) + ((((-1) * (Z * a)) * ((b * c) * (f * w))) + (((-1) * (a * c)) * ((e * f) * (v * w)))))) + ((((Y * (Z * b)) * ((c * e) * (g * v))) + ((Z * (b * c)) * ((e * f) * (v * w)))) + (((((-1) * Y) * (Z * a)) * ((b * f) * (g * w))) + (((((-1) * Y) * (a * e)) * ((f * g) * (v * w))) + (((Y * Z) * (b * e)) * ((f * g) * (v * w)))))))))) * (J^2+1)))) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidTwoAdjacentFourierPage3V2 exact Git blob 3ad198c091da2d5e6119fc484734b7b54406fd43. -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix
lemma fourier_page_3 (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))) = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) := by
  calc
    _ = ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))) + ((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (a * (b * (c ^ 2))))) + (((a * (e * (c ^ 2))) + (f * (g * (c ^ 2)))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3)))))) + ((((((-1) * b) * (d3 * (c ^ 2))) + (((-1) * b) * (e * (c ^ 2)))) + ((((-1) * d2) * (e * (c ^ 2))) + (((-1) * f) * ((J ^ 2) * (c ^ 3))))) + (((((-1) * g) * ((J ^ 2) * (c ^ 3))) + ((V * d2) * (e * (c ^ 2)))) + (((W * f) * ((J ^ 2) * (c ^ 3))) + ((Y * g) * ((J ^ 2) * (c ^ 3))))))) + (((((Z * b) * (d3 * (c ^ 2))) + (((a * c) * (d2 * f)) + ((a * c) * (d3 * g)))) + (((((-1) * V) * (a * (e * (c ^ 2)))) + (((-1) * Z) * (a * (b * (c ^ 2))))) + ((((-1) * b) * (c * (d3 * g))) + (((-1) * c) * (d2 * (e * f)))))) + ((((((-1) * f) * (g * ((J ^ 2) * (c ^ 2)))) + ((V * Z) * (b * (e * (c ^ 2))))) + ((((-1) * (W * Y)) * (f * (g * (c ^ 2)))) + (((-1) * (W * a)) * (c * (d2 * f))))) + (((((-1) * (Y * a)) * (c * (d3 * g))) + ((V * (W * c)) * (d2 * (e * f)))) + (((W * (Y * f)) * (g * ((J ^ 2) * (c ^ 2)))) + ((Y * (Z * b)) * (c * (d3 * g)))))))) * (J^2+1)) := by ring
    _ = _ := by
      simp only [hz,hv,hw,hy,hJ,sub_self,neg_add_cancel,zero_mul,mul_zero,add_zero,zero_add]

end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidTwoAdjacentFourierV6 exact Git blob dee5f8a9b9026183dbdb11b13d37129a29560781. -/

namespace Astra2.BenzenoidTwoAdjacent
open Matrix

/-  Join the independently checked four exact pages. -/
theorem four_terminal_fourier (a b e c f g d1 d2 d3 d4 z Z v V w W y Y J : ℂ)
    (hz : z*Z=1) (hv : v*V=1) (hw : w*W=1) (hy : y*Y=1) (hJ : J^2 = -1) :
    (!![d1, a - b, -J * (c + f), -J * c;
      a - b, d2, -J * c, -J * (c + g);
      -J * (c + f), -J * c, d3, a - e;
      -J * c, -J * (c + g), a - e, d4] : Matrix (Fin 4) (Fin 4) ℂ).det -
    (!![d1, a - b * z, -J * (c + f * w), -J * c;
      -Z * b + a, d2, -J * c, -J * (c + g * y);
      -J * (W * f + c), -J * c, d3, a - e * v;
      -J * c, -J * (Y * g + c), -V * e + a, d4] : Matrix (Fin 4) (Fin 4) ℂ).det =
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * (2 - y - Y) +
    (f * g * (a ^ 2 + c ^ 2)) * (2 - Y * w - W * y) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * (2 - w - W) +
    (-c * e * g * (a - d1)) * (2 - Y * v - V * y) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * (2 - v - V) +
    (-a * e * f * g) * (2 - Y * v * w - V * W * y) +
    (-c * e * f * (a - d2)) * (2 - v * w - V * W) +
    (b * c * e * f) * (2 - V * W * z - Z * v * w) +
    (b * e * f * g) * (2 - V * W * y * z - Y * Z * v * w) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - V * z - Z * v) +
    (b * c * e * g) * (2 - V * y * z - Y * Z * v) +
    (-b * c * f * (a - d4)) * (2 - W * z - Z * w) +
    (-a * b * f * g) * (2 - W * y * z - Y * Z * w) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * (2 - z - Z) +
    (-b * c * g * (a - d3)) * (2 - y * z - Y * Z) +
    (b * e * (a ^ 2 + c ^ 2)) * (2 - v * z - V * Z) := by
  rw [det_four_literal,det_four_literal]
  change ( (d1)*((d2)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))+(-J * (c + g))*((-J * c)*(a - e)-(d3)*(-J * (c + g)))) - (a - b)*((a - b)*((d3)*(d4)-(a - e)*(a - e))-(-J * c)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(a - e)-(d3)*(-J * c))) + (-J * (c + f))*((a - b)*((-J * c)*(d4)-(a - e)*(-J * (c + g)))-(d2)*((-J * (c + f))*(d4)-(a - e)*(-J * c))+(-J * (c + g))*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c))) - (-J * c)*((a - b)*((-J * c)*(a - e)-(d3)*(-J * (c + g)))-(d2)*((-J * (c + f))*(a - e)-(d3)*(-J * c))+(-J * c)*((-J * (c + f))*(-J * (c + g))-(-J * c)*(-J * c)))) - ( (d1)*((d2)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))+(-J * (c + g * y))*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))) - (a - b * z)*((-Z * b + a)*((d3)*(d4)-(a - e * v)*(-V * e + a))-(-J * c)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))) + (-J * (c + f * w))*((-Z * b + a)*((-J * c)*(d4)-(a - e * v)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(d4)-(a - e * v)*(-J * c))+(-J * (c + g * y))*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c))) - (-J * c)*((-Z * b + a)*((-J * c)*(-V * e + a)-(d3)*(-J * (Y * g + c)))-(d2)*((-J * (W * f + c))*(-V * e + a)-(d3)*(-J * c))+(-J * c)*((-J * (W * f + c))*(-J * (Y * g + c))-(-J * c)*(-J * c)))) = _
  calc
    _ = ((((d1 * ((d2 * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + g) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))))))) + ((-1) * (d1 * ((d2 * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4))))) + (((-1) * J) * ((c + (g * y)) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))))))))) + (((b + ((-1) * a)) * (((a + ((-1) * b)) * (((-1) * ((a + ((-1) * e)) ^ 2)) + (d3 * d4))) + ((J * (c * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f))))))))) + ((-1) * ((((-1) * a) + (b * z)) * (((a + ((-1) * (Z * b))) * ((d3 * d4) + ((-1) * ((a + ((-1) * (V * e))) * (a + ((-1) * (e * v))))))) + ((J * (c * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))))))))) + (((J * ((c + (f * w)) * (((a + ((-1) * (Z * b))) * ((J * ((a + ((-1) * (e * v))) * (c + (Y * g)))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * (e * v))))) + (((-1) * J) * (d4 * (c + (W * f))))))) + (((-1) * J) * ((c + (g * y)) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g))))))))))) + (((-1) * J) * ((c + f) * (((a + ((-1) * b)) * ((J * ((a + ((-1) * e)) * (c + g))) + (((-1) * J) * (c * d4)))) + (((-1) * (d2 * ((J * (c * (a + ((-1) * e)))) + (((-1) * J) * (d4 * (c + f)))))) + (((-1) * J) * ((c + g) * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g))))))))))) + ((J * (c * (((a + ((-1) * b)) * ((J * (d3 * (c + g))) + (((-1) * J) * (c * (a + ((-1) * e)))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * e)) * (c + f)))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + f) * (c + g)))))))))) + (((-1) * J) * (c * (((a + ((-1) * (Z * b))) * ((J * (d3 * (c + (Y * g)))) + (((-1) * J) * (c * (a + ((-1) * (V * e))))))) + (((-1) * (d2 * ((J * (c * d3)) + (((-1) * J) * ((a + ((-1) * (V * e))) * (c + (W * f))))))) + (((-1) * J) * (c * (((-1) * ((J ^ 2) * (c ^ 2))) + ((J ^ 2) * ((c + (W * f)) * (c + (Y * g)))))))))))))) := by ring
    _ = (((((((2 * d1) * (e * (c ^ 2))) + ((((-1) * V) * (d1 * (e * (c ^ 2)))) + (((-1) * d1) * (e * (v * (c ^ 2)))))) + (((((-2) * a) * (c * (d1 * g))) + ((2 * a) * (d1 * (d2 * e)))) + (((2 * c) * (d1 * (d3 * g))) + ((2 * c) * (d1 * (e * g)))))) + (((((Y * a) * (c * (d1 * g))) + ((a * c) * (d1 * (g * y)))) + ((((-1) * (V * a)) * (d1 * (d2 * e))) + (((-1) * (Y * c)) * (d1 * (d3 * g))))) + (((((-1) * (a * d1)) * (d2 * (e * v))) + (((-1) * (c * d1)) * (d3 * (g * y)))) + ((((-1) * (V * c)) * ((d1 * e) * (g * y))) + (((-1) * (Y * c)) * ((d1 * e) * (g * v))))))) + ((((((((-2) * (b * (a ^ 3))) + ((-2) * (e * (a ^ 3)))) + ((V * (e * (a ^ 3))) + (Z * (b * (a ^ 3))))) + (((b * (d3 * (c ^ 2))) + (b * (d4 * (c ^ 2)))) + ((b * (z * (a ^ 3))) + (c * (f * (a ^ 2)))))) + ((((c * (g * (a ^ 2))) + (e * (v * (a ^ 3)))) + ((f * (g * (a ^ 2))) + (((-2) * a) * (b * (c ^ 2))))) + (((((-2) * a) * (b * (e ^ 2))) + (((-2) * a) * (e * (b ^ 2)))) + ((((-2) * a) * (e * (c ^ 2))) + ((2 * b) * (e * (c ^ 2))))))) + ((((((4 * b) * (e * (a ^ 2))) + ((V * a) * (e * (b ^ 2)))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (e ^ 2))))) + ((((a * b) * (z * (e ^ 2))) + ((a * e) * (v * (b ^ 2)))) + (((a * e) * (v * (c ^ 2))) + ((b * c) * (d3 * g))))) + (((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g)))) + (((((-1) * W) * (c * (f * (a ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + ((((((((-1) * a) * (c * (d3 * g))) + (((-1) * a) * (c * (d4 * f)))) + ((((-1) * a) * (c * (e * f))) + (((-1) * a) * (c * (e * g))))) + (((((-1) * a) * (e * (f * g))) + (((-1) * b) * (d3 * (z * (c ^ 2))))) + ((((-1) * b) * (d4 * (z * (c ^ 2)))) + (((-1) * c) * (g * (y * (a ^ 2))))))) + (((((2 * a) * (b * (d3 * d4))) + ((2 * a) * (b * (z * (c ^ 2))))) + (((W * a) * (c * (d4 * f))) + ((a * c) * (d3 * (g * y))))) + (((((-1) * (V * Z)) * (b * (e * (a ^ 2)))) + (((-1) * (V * b)) * (e * (z * (a ^ 2))))) + ((((-1) * (V * b)) * (e * (z * (c ^ 2)))) + (((-1) * (W * f)) * (g * (y * (a ^ 2)))))))) + (((((((-1) * (Z * a)) * (b * (d3 * d4))) + (((-1) * (Z * b)) * (e * (v * (a ^ 2))))) + ((((-1) * (a * b)) * (d3 * (d4 * z))) + (((-1) * (b * e)) * (v * (z * (a ^ 2)))))) + (((((-1) * (b * e)) * (v * (z * (c ^ 2)))) + ((V * (W * a)) * (c * (e * f)))) + (((V * (a * c)) * (e * (g * y))) + ((W * (a * b)) * (c * (f * z)))))) + (((((a * (b * c)) * (g * (y * z))) + (((-1) * (W * b)) * ((c * d4) * (f * z)))) + ((((-1) * (b * c)) * ((d3 * g) * (y * z))) + ((V * (W * a)) * ((e * f) * (g * y))))) + ((((W * (a * b)) * ((f * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((c * e) * (f * z)))) + (((((-1) * V) * (b * c)) * ((e * g) * (y * z))) + ((((-1) * V) * (W * b)) * ((e * f) * (g * (y * z))))))))))) + (((((((f * (c ^ 3)) + ((g * (c ^ 3)) + (b * (d4 * (c ^ 2))))) + (((b * (e * (c ^ 2))) + (c * (f * (a ^ 2)))) + ((c * (g * (a ^ 2))) + (d2 * (e * (c ^ 2)))))) + (((f * (g * (a ^ 2))) + ((((-1) * W) * (f * (c ^ 3))) + (((-1) * Y) * (g * (c ^ 3))))) + (((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2)))) + (((2 * c) * (f * (g ^ 2))) + ((2 * c) * (g * (f ^ 2))))))) + (((((3 * f) * (g * (c ^ 2))) + (((Z * a) * (b * (c ^ 2))) + ((a * e) * (v * (c ^ 2))))) + ((((b * c) * (d4 * f)) + ((b * c) * (e * f))) + (((b * c) * (e * g)) + ((b * e) * (f * g))))) + (((((c * d2) * (e * f)) + (((-1) * W) * (c * (f * (g ^ 2))))) + ((((-1) * Y) * (c * (g * (a ^ 2)))) + (((-1) * Y) * (c * (g * (f ^ 2)))))) + (((((-1) * Z) * (b * (d4 * (c ^ 2)))) + (((-1) * a) * (b * (c * f)))) + ((((-1) * a) * (b * (c * g))) + (((-1) * a) * (b * (f * g)))))))) + (((((((-1) * a) * (c * (d2 * f))) + ((((-1) * a) * (c * (d4 * f))) + (((-1) * a) * (c * (e * f))))) + (((((-1) * a) * (c * (e * g))) + (((-1) * a) * (e * (f * g)))) + ((((-1) * c) * (f * (w * (a ^ 2)))) + (((-1) * c) * (f * (w * (g ^ 2))))))) + ((((((-1) * c) * (g * (y * (f ^ 2)))) + (((-1) * d2) * (e * (v * (c ^ 2))))) + (((2 * c) * (d2 * (d4 * f))) + ((a * c) * (d2 * (f * w))))) + ((((a * c) * (d4 * (f * w))) + (((-1) * (W * Y)) * (f * (g * (c ^ 2))))) + ((((-1) * (W * c)) * (d2 * (d4 * f))) + (((-1) * (W * f)) * (g * (y * (c ^ 2)))))))) + ((((((-1) * (Y * f)) * (g * (w * (a ^ 2)))) + ((((-1) * (Y * f)) * (g * (w * (c ^ 2)))) + (((-1) * (Z * b)) * (e * (v * (c ^ 2)))))) + (((((-1) * (c * d2)) * (d4 * (f * w))) + ((Y * (Z * a)) * (b * (c * g)))) + (((Y * (a * c)) * (e * (g * v))) + ((Z * (a * b)) * (c * (f * w)))))) + (((((a * (c * e)) * (f * (v * w))) + (((-1) * (Z * b)) * ((c * d4) * (f * w)))) + ((((-1) * (c * d2)) * ((e * f) * (v * w))) + ((Y * (Z * a)) * ((b * f) * (g * w))))) + ((((Y * (a * e)) * ((f * g) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((c * e) * (g * v)))) + (((((-1) * Z) * (b * c)) * ((e * f) * (v * w))) + ((((-1) * Y) * (Z * b)) * ((e * f) * (g * (v * w)))))))))) + ((((((-1) * (f * (c ^ 3))) + (((-1) * (g * (c ^ 3))) + (W * (f * (c ^ 3))))) + ((Y * (g * (c ^ 3))) + ((b * (d3 * (c ^ 2))) + (b * (e * (c ^ 2)))))) + (((d2 * (e * (c ^ 2))) + ((((-1) * a) * (b * (c ^ 2))) + (((-1) * a) * (e * (c ^ 2))))) + ((((-1) * f) * (g * (c ^ 2))) + (((V * a) * (e * (c ^ 2))) + ((Z * a) * (b * (c ^ 2))))))) + (((((b * c) * (d3 * g)) + (((c * d2) * (e * f)) + (((-1) * V) * (d2 * (e * (c ^ 2)))))) + ((((-1) * Z) * (b * (d3 * (c ^ 2)))) + ((((-1) * a) * (c * (d2 * f))) + (((-1) * a) * (c * (d3 * g)))))) + ((((W * Y) * (f * (g * (c ^ 2)))) + (((W * a) * (c * (d2 * f))) + ((Y * a) * (c * (d3 * g))))) + ((((-1) * (V * Z)) * (b * (e * (c ^ 2)))) + ((((-1) * (V * W)) * ((c * d2) * (e * f))) + (((-1) * (Y * Z)) * ((b * c) * (d3 * g)))))))))) := by
      rw [fourier_page_0 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_1 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_2 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ, fourier_page_3 a b e c f g d1 d2 d3 d4 z Z v V w W y Y J hz hv hw hy hJ]
    _ = _ := by ring

end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidTwoAdjacentPhaseV4 exact Git blob 160e32fbc9f0005f2251d30696a5b818b25cc9d7. -/

namespace Astra2.BenzenoidTwoAdjacent
open Astra2.BenzenoidOneInterior

noncomputable def phase (u : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I)
lemma phase_add (u v : ℝ) : phase (u+v)=phase u*phase v := by
  unfold phase
  rw [Complex.ofReal_add,add_mul,Complex.exp_add]
lemma phase_zero : phase 0=1 := by simp [phase]
lemma phase_unit (u : ℝ) : phase u*phase (-u)=1 := by
  rw [← phase_add,add_neg_cancel,phase_zero]
lemma phase_re (u : ℝ) : (phase u).re=Real.cos u := by simp [phase,Complex.exp_re,Complex.mul_re,Complex.mul_im]
lemma phase_im (u : ℝ) : (phase u).im=Real.sin u := by simp [phase,Complex.exp_im,Complex.mul_re,Complex.mul_im]
lemma phase_gap (u : ℝ) : (2:ℂ)-phase u-phase (-u)=((2*rgap u:ℝ):ℂ) := by
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.re_ofNat,phase_re,Real.cos_neg,Complex.ofReal_re,rgap]
    ring
  · simp only [Complex.sub_im,Complex.im_ofNat,phase_im,Real.sin_neg,Complex.ofReal_im]
    ring

noncomputable def coreMatrix (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
    !![(d1 : ℂ), (a : ℂ) - (b : ℂ) * phase (φ), -Complex.I * ((c : ℂ) + (f : ℂ) * phase (η)), -Complex.I * (c : ℂ);
      -phase (-φ) * (b : ℂ) + (a : ℂ), (d2 : ℂ), -Complex.I * (c : ℂ), -Complex.I * ((c : ℂ) + (g : ℂ) * phase (ξ));
      -Complex.I * (phase (-η) * (f : ℂ) + (c : ℂ)), -Complex.I * (c : ℂ), (d3 : ℂ), (a : ℂ) - (e : ℂ) * phase (ψ);
      -Complex.I * (c : ℂ), -Complex.I * (phase (-ξ) * (g : ℂ) + (c : ℂ)), -phase (-ψ) * (e : ℂ) + (a : ℂ), (d4 : ℂ)]

noncomputable def gapTable (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) : ℝ :=
    (c * g * (a ^ 2 - a * d1 - a * d3 + d1 * d3 + f ^ 2)) * rgap (ξ) +
    (f * g * (a ^ 2 + c ^ 2)) * rgap (η - ξ) +
    (c * f * (a ^ 2 - a * d2 - a * d4 + d2 * d4 + g ^ 2)) * rgap (η) +
    (-c * e * g * (a - d1)) * rgap (-ξ + ψ) +
    (-e * (a ^ 3 + a * b ^ 2 + 2 * a * c ^ 2 - a * d1 * d2 - c ^ 2 * d1 - c ^ 2 * d2)) * rgap (ψ) +
    (-a * e * f * g) * rgap (η - ξ + ψ) +
    (-c * e * f * (a - d2)) * rgap (η + ψ) +
    (b * c * e * f) * rgap (-η + φ - ψ) +
    (b * e * f * g) * rgap (-η + ξ + φ - ψ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ - ψ) +
    (b * c * e * g) * rgap (ξ + φ - ψ) +
    (-b * c * f * (a - d4)) * rgap (-η + φ) +
    (-a * b * f * g) * rgap (-η + ξ + φ) +
    (-b * (a ^ 3 + 2 * a * c ^ 2 - a * d3 * d4 + a * e ^ 2 - c ^ 2 * d3 - c ^ 2 * d4)) * rgap (φ) +
    (-b * c * g * (a - d3)) * rgap (ξ + φ) +
    (b * e * (a ^ 2 + c ^ 2)) * rgap (φ + ψ)

theorem four_terminal_real_gap (a b e c f g d1 d2 d3 d4 φ ψ η ξ : ℝ) :
    (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det.re -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det.re =
    2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ := by
  have H := four_terminal_fourier (a:ℂ) (b:ℂ) (e:ℂ) (c:ℂ) (f:ℂ) (g:ℂ)
    (d1:ℂ) (d2:ℂ) (d3:ℂ) (d4:ℂ)
    (phase φ) (phase (-φ)) (phase ψ) (phase (-ψ))
    (phase η) (phase (-η)) (phase ξ) (phase (-ξ)) Complex.I
    (phase_unit φ) (phase_unit ψ) (phase_unit η) (phase_unit ξ) Complex.I_sq
  have h0 : (2:ℂ)-phase (ξ)-phase (-ξ) = ((2*rgap (ξ):ℝ):ℂ) := by
    exact phase_gap (ξ)
  have h1 : (2:ℂ)-phase (-ξ) * phase (η)-phase (-η) * phase (ξ) = ((2*rgap (η - ξ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (η)=phase (η - ξ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-η) * phase (ξ)=phase (-(η - ξ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ)
  have h2 : (2:ℂ)-phase (η)-phase (-η) = ((2*rgap (η):ℝ):ℂ) := by
    exact phase_gap (η)
  have h3 : (2:ℂ)-phase (-ξ) * phase (ψ)-phase (-ψ) * phase (ξ) = ((2*rgap (-ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ)=phase (-ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (ξ)=phase (-(-ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-ξ + ψ)
  have h4 : (2:ℂ)-phase (ψ)-phase (-ψ) = ((2*rgap (ψ):ℝ):ℂ) := by
    exact phase_gap (ψ)
  have h5 : (2:ℂ)-phase (-ξ) * phase (ψ) * phase (η)-phase (-ψ) * phase (-η) * phase (ξ) = ((2*rgap (η - ξ + ψ):ℝ):ℂ) := by
    rw [show phase (-ξ) * phase (ψ) * phase (η)=phase (η - ξ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η) * phase (ξ)=phase (-(η - ξ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η - ξ + ψ)
  have h6 : (2:ℂ)-phase (ψ) * phase (η)-phase (-ψ) * phase (-η) = ((2*rgap (η + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (η)=phase (η + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-η)=phase (-(η + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (η + ψ)
  have h7 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (φ)-phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (φ)=phase (-η + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ - ψ)
  have h8 : (2:ℂ)-phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) * phase (η) = ((2*rgap (-η + ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ) * phase (η)=phase (-(-η + ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ - ψ)
  have h9 : (2:ℂ)-phase (-ψ) * phase (φ)-phase (-φ) * phase (ψ) = ((2*rgap (φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (φ)=phase (φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (ψ)=phase (-(φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ - ψ)
  have h10 : (2:ℂ)-phase (-ψ) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (ψ) = ((2*rgap (ξ + φ - ψ):ℝ):ℂ) := by
    rw [show phase (-ψ) * phase (ξ) * phase (φ)=phase (ξ + φ - ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (ψ)=phase (-(ξ + φ - ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ - ψ)
  have h11 : (2:ℂ)-phase (-η) * phase (φ)-phase (-φ) * phase (η) = ((2*rgap (-η + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (φ)=phase (-η + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-φ) * phase (η)=phase (-(-η + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + φ)
  have h12 : (2:ℂ)-phase (-η) * phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) * phase (η) = ((2*rgap (-η + ξ + φ):ℝ):ℂ) := by
    rw [show phase (-η) * phase (ξ) * phase (φ)=phase (-η + ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ) * phase (η)=phase (-(-η + ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (-η + ξ + φ)
  have h13 : (2:ℂ)-phase (φ)-phase (-φ) = ((2*rgap (φ):ℝ):ℂ) := by
    exact phase_gap (φ)
  have h14 : (2:ℂ)-phase (ξ) * phase (φ)-phase (-ξ) * phase (-φ) = ((2*rgap (ξ + φ):ℝ):ℂ) := by
    rw [show phase (ξ) * phase (φ)=phase (ξ + φ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ξ) * phase (-φ)=phase (-(ξ + φ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (ξ + φ)
  have h15 : (2:ℂ)-phase (ψ) * phase (φ)-phase (-ψ) * phase (-φ) = ((2*rgap (φ + ψ):ℝ):ℂ) := by
    rw [show phase (ψ) * phase (φ)=phase (φ + ψ) by
      simp only [← phase_add]
      try congr 1 <;> ring,
      show phase (-ψ) * phase (-φ)=phase (-(φ + ψ)) by
        simp only [← phase_add]
        try congr 1 <;> ring]
    exact phase_gap (φ + ψ)
  rw [h0] at H
  rw [h1] at H
  rw [h2] at H
  rw [h3] at H
  rw [h4] at H
  rw [h5] at H
  rw [h6] at H
  rw [h7] at H
  rw [h8] at H
  rw [h9] at H
  rw [h10] at H
  rw [h11] at H
  rw [h12] at H
  rw [h13] at H
  rw [h14] at H
  rw [h15] at H
  have HH : (coreMatrix a b e c f g d1 d2 d3 d4 0 0 0 0).det -
      (coreMatrix a b e c f g d1 d2 d3 d4 φ ψ η ξ).det =
      ((2*gapTable a b e c f g d1 d2 d3 d4 φ ψ η ξ:ℝ):ℂ) := by
    convert H using 1
    · congr 1
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp [coreMatrix,phase_zero] <;> ring
    · unfold gapTable
      push_cast
      ring
  simpa only [Complex.sub_re,Complex.ofReal_re] using congrArg Complex.re HH

end Astra2.BenzenoidTwoAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarNormalizedMatrixV1 exact Git blob be43cbeb90dbd2e55a9209a16a35bd822dc68258. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators

/-  Exact six-port cyclic diagonal: endpoint pairs (0,1),(2,3),(4,5),
and coincident middle sectors (1,2),(3,4),(5,0). -/
noncomputable def starNormalizedDiag (d : StarScalarData) : Fin 6 → ℂ :=
  ![1+(d.v 0:ℂ)*(1+(d.v 1:ℂ)+(d.v 12:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 2:ℂ)+(d.v 10:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 3:ℂ)+(d.v 10:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 4:ℂ)+(d.v 11:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 5:ℂ)+(d.v 11:ℂ)),
    1+(d.v 0:ℂ)*(1+(d.v 6:ℂ)+(d.v 12:ℂ))]

noncomputable def starNormalizedEdges (d : StarScalarData) (θ : Fin 6 → ℝ) : Fin 6 → ℂ :=
  ![(d.v 0:ℂ)*(1-(d.v 7:ℂ)*phase (θ 0)),
    (d.v 0:ℂ)*(d.v 10:ℂ)*phase (θ 1),
    (d.v 0:ℂ)*(1-(d.v 8:ℂ)*phase (θ 2)),
    (d.v 0:ℂ)*(d.v 11:ℂ)*phase (θ 3),
    (d.v 0:ℂ)*(1-(d.v 9:ℂ)*phase (θ 4)),
    (d.v 0:ℂ)*(d.v 12:ℂ)*phase (θ 5)]

noncomputable def starNormalizedBase (d : StarScalarData) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  starSparseMatrix (starNormalizedDiag d) (starNormalizedEdges d θ) (starNormalizedEdges d (-θ))

noncomputable def starNormalizedCore (d : StarScalarData) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  starNormalizedBase d θ + starConstMatrix (-(d.v 0:ℂ)^2/(1+3*(d.v 0:ℂ)))

/-  The exact denominator-cleared six-port gap is the difference of the
two sparse cyclic determinants and six actual row-replacement
determinants, with no residual rank-one powers or inverse assumptions. -/
theorem starNormalizedCore_gap_sparse (d : StarScalarData) (θ : Fin 6 → ℝ) :
    (1+3*(d.v 0:ℂ))*((starNormalizedCore d 0).det-(starNormalizedCore d θ).det) =
      (1+3*(d.v 0:ℂ))*((starNormalizedBase d 0).det-(starNormalizedBase d θ).det)-
      (d.v 0:ℂ)^2*(∑ i, ((starNormalizedBase d 0).updateRow i (fun _ => 1)).det -
        ∑ i, ((starNormalizedBase d θ).updateRow i (fun _ => 1)).det) := by
  have hr : 0 < 1+3*d.v 0 := by linarith [d.nonneg 0]
  have h : (1+3*(d.v 0:ℂ)) ≠ 0 := by
    exact_mod_cast hr.ne'
  unfold starNormalizedCore
  rw [starRankOne_det,starRankOne_det]
  field_simp [h] <;> ring

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarNormalizedLiteralV1 exact Git blob 59a92bb20fc1b0e56f3aee777f0ceaab11b16ee6. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
open Astra2.BenzenoidTwoAdjacent

/-  Literal cyclic physical six-port matrix, independent of all
private scalar structures. This is a useful exact statement boundary
for a future proof whose total source cannot fit one registration. -/
noncomputable def starLiteralMatrix (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X : ℂ := v 0
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
    X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
       else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e θ i
    else if i=j+1 then e (-θ) j else 0)-X^2/(1+3*X)

lemma starLiteralMatrix_eq (d : StarScalarData) (θ : Fin 6 → ℝ) :
    starLiteralMatrix d.v θ=starNormalizedCore d θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starLiteralMatrix,starNormalizedCore,starNormalizedBase,
      starNormalizedDiag,starNormalizedEdges,starSparseMatrix,starConstMatrix,
      phase,Matrix.add_apply] <;> push_cast <;> ring

/-  Exact literal determinant proposition. All bounds and PSD relations
are the original ones, without imposing extra symmetry or equal masses. -/
def StarScalarLiteralClaim : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    let X : ℂ := v 0
    let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
    let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
    let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
      X*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
         else b i*Complex.exp ((φ i:ℂ)*Complex.I))
    let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
      fun i j=>(if i=j then 1+X*(1+d i) else if j=i+1 then e φ i
        else if i=j+1 then e (-φ) j else 0)-X^2/(1+3*X)
    (M θ).det.re≤(M 0).det.re

theorem starScalarLiteral_from_alignment
    (h : ∀ (d : StarScalarData) (θ : Fin 6 → ℝ),
      d.v 1*d.v 2=d.v 13+(d.v 7)^2 → d.v 3*d.v 4=d.v 14+(d.v 8)^2 →
      d.v 5*d.v 6=d.v 15+(d.v 9)^2 →
      (starNormalizedCore d θ).det.re≤(starNormalizedCore d 0).det.re) :
    StarScalarLiteralClaim := by
  intro v θ hn h7 h8 h9 h10 h11 h12 ha hb hc
  let d : StarScalarData := ⟨v,hn,h7,h8,h9,h10,h11,h12⟩
  change (starLiteralMatrix d.v θ).det.re≤(starLiteralMatrix d.v 0).det.re
  rw [starLiteralMatrix_eq,starLiteralMatrix_eq]
  exact h d θ ha hb hc

theorem starScalarLiteral_to_alignment (h : StarScalarLiteralClaim)
    (d : StarScalarData) (θ : Fin 6 → ℝ)
    (ha : d.v 1*d.v 2=d.v 13+(d.v 7)^2) (hb : d.v 3*d.v 4=d.v 14+(d.v 8)^2)
    (hc : d.v 5*d.v 6=d.v 15+(d.v 9)^2) :
    (starNormalizedCore d θ).det.re≤(starNormalizedCore d 0).det.re := by
  have H := h d.v θ d.nonneg d.hs0 d.hs1 d.hs2 d.hm0 d.hm1 d.hm2 ha hb hc
  change (starLiteralMatrix d.v θ).det.re≤(starLiteralMatrix d.v 0).det.re at H
  simpa only [starLiteralMatrix_eq] using H

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarRadialDegreeReductionV5 exact Git blob b4a0d825ef1e5fb768e8d18c91e326e3bd04498b. -/

/- 
The exact six-port normalized star determinant comparison is decomposed
into nonnegative coefficients of the denominator-cleared polynomial in
the true radial variable. The three angular debt degrees 5,6,7 are
separated, and degrees 0–4 form the remaining low sector.
Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace Astra2.StarRadialDegreeReductionV5
open Matrix Polynomial
open scoped Matrix BigOperators

def H1 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    ∀ (A : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)),
      (∀ φ i j,
        let X : Polynomial ℂ := Polynomial.X
        let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
        let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
        let e (ψ : Fin 6 → ℝ) (i : Fin 6) :=
          X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((ψ i:ℂ)*Complex.I)
            else b i*Complex.exp ((ψ i:ℂ)*Complex.I))
        A φ i j = if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
          else if i=j+1 then e (-φ) j else 0) →
      ∀ (D : Polynomial ℂ),
        D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
          Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
            ∑ i, ((A θ).updateRow i (fun _=>1)).det) →
    ∀ n : ℕ,n≤4 → 0≤(D.coeff n).re

def H2 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    ∀ (A : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)),
      (∀ φ i j,
        let X : Polynomial ℂ := Polynomial.X
        let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
        let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
        let e (ψ : Fin 6 → ℝ) (i : Fin 6) :=
          X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((ψ i:ℂ)*Complex.I)
            else b i*Complex.exp ((ψ i:ℂ)*Complex.I))
        A φ i j = if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
          else if i=j+1 then e (-φ) j else 0) →
      ∀ (D : Polynomial ℂ),
        D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
          Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
            ∑ i, ((A θ).updateRow i (fun _=>1)).det) →
    0≤(D.coeff 5).re

def H3 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    ∀ (A : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)),
      (∀ φ i j,
        let X : Polynomial ℂ := Polynomial.X
        let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
        let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
        let e (ψ : Fin 6 → ℝ) (i : Fin 6) :=
          X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((ψ i:ℂ)*Complex.I)
            else b i*Complex.exp ((ψ i:ℂ)*Complex.I))
        A φ i j = if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
          else if i=j+1 then e (-φ) j else 0) →
      ∀ (D : Polynomial ℂ),
        D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
          Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
            ∑ i, ((A θ).updateRow i (fun _=>1)).det) →
    0≤(D.coeff 6).re

def H4 : Prop :=
  ∀ (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ), (∀ i,0≤ v i) →
    v 7≤1/2 → v 8≤1/2 → v 9≤1/2 → v 10≤1 → v 11≤1 → v 12≤1 →
    v 1*v 2=v 13+(v 7)^2 → v 3*v 4=v 14+(v 8)^2 → v 5*v 6=v 15+(v 9)^2 →
    ∀ (A : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)),
      (∀ φ i j,
        let X : Polynomial ℂ := Polynomial.X
        let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
        let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
        let e (ψ : Fin 6 → ℝ) (i : Fin 6) :=
          X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((ψ i:ℂ)*Complex.I)
            else b i*Complex.exp ((ψ i:ℂ)*Complex.I))
        A φ i j = if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
          else if i=j+1 then e (-φ) j else 0) →
      ∀ (D : Polynomial ℂ),
        D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
          Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
            ∑ i, ((A θ).updateRow i (fun _=>1)).det) →
    ∀ n : ℕ,7≤ n → 0≤(D.coeff n).re

/-  Elementary all-row rank-one update, including singular matrices. -/
lemma radial_rank_one_det {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) (c : R) :
    (A + Matrix.of (fun (_ _ : ι) => c)).det=A.det+c*∑ i,(A.updateRow i (fun _=>1)).det := by
  let ad (M : Matrix ι ι R) (s : Finset ι) : Matrix ι ι R :=
    fun i j=>M i j + if i∈s then c else 0
  have hn (M : Matrix ι ι R) : ad M ∅=M := by
    ext i j; simp [ad]
  have hi (M : Matrix ι ι R) (s : Finset ι) (j : ι) (hj : j∉s) :
      ad M (insert j s) = (ad M s).updateRow j ((ad M s) j+c • (fun _=>1)) := by
    ext i k
    by_cases h : i=j
    · subst i; simp [ad,hj,Matrix.updateRow,Function.update,smul_eq_mul]
    · simp [ad,h,Matrix.updateRow,Function.update]
  have hu (M : Matrix ι ι R) (s : Finset ι) (i : ι) (hs : i∉s)
      (hm : M i=fun _=>1) : (ad M s).det=M.det := by
    induction s using Finset.induction_on with
    | empty => rw [hn]
    | insert j s hj ih =>
      have his : i∉s := fun h=>hs (Finset.mem_insert_of_mem h)
      have hji : j≠i := by
        intro e
        apply hs
        rw [←e]
        exact Finset.mem_insert_self j s
      have Hrow : (ad M s) i=fun _=>1 := by
        funext k
        simp [ad,his,congrFun hm k]
      rw [hi M s j hj,←Hrow,Matrix.det_updateRow_add_smul_self _ hji c,ih his]
  have hc (M : Matrix ι ι R) (s : Finset ι) (j : ι) (hj : j∉s) :
      (ad M s).updateRow j (fun _=>1)=ad (M.updateRow j (fun _=>1)) s := by
    ext i k
    by_cases h : i=j
    · subst i; simp [ad,hj,Matrix.updateRow,Function.update]
    · simp [ad,h,Matrix.updateRow,Function.update]
  have hd (s : Finset ι) : (ad A s).det=A.det+c*∑ i∈s,(A.updateRow i (fun _=>1)).det := by
    induction s using Finset.induction_on with
    | empty => simp [hn]
    | insert j s hj ih =>
      rw [hi A s j hj,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,
        Matrix.det_updateRow_smul,hc A s j hj]
      have E := hu (A.updateRow j (fun _=>1)) s j hj (by simp)
      rw [E,ih,Finset.sum_insert hj]
      ring
  have E : A+Matrix.of (fun (_ _ : ι)=>c)=ad A Finset.univ := by
    ext i j; simp [ad,Matrix.add_apply,Matrix.of_apply]
  rw [E,hd]

lemma radial_eval_re_nonneg (p : Polynomial ℂ) (x : ℝ) (hx : 0≤ x)
    (h : ∀ n,0≤(p.coeff n).re) : 0≤(p.eval (x:ℂ)).re := by
  rw [Polynomial.eval_eq_sum]
  change 0≤(∑ n∈p.support,p.coeff n*(x:ℂ)^n).re
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro n hn
  rw [←Complex.ofReal_pow,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (h n) (pow_nonneg hx n)

lemma radial_map_row (x : ℂ) (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) (i : Fin 6) :
    (Polynomial.evalRingHom x).mapMatrix (A.updateRow i (fun _=>1)) =
      ((Polynomial.evalRingHom x).mapMatrix A).updateRow i (fun _=>1) := by
  ext j k
  by_cases h : j=i
  · subst j; simp [RingHom.mapMatrix_apply,Matrix.updateRow,Function.update]
  · simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.updateRow,Function.update,h]

lemma radial_gap_eval (x : ℂ) (A B : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) :
    ((1+3*Polynomial.X)*(A.det-B.det) -
      Polynomial.X^2*(∑ i, (A.updateRow i (fun _=>1)).det -
        ∑ i, (B.updateRow i (fun _=>1)).det)).eval x =
    (1+3*x)*(((Polynomial.evalRingHom x).mapMatrix A).det -
      ((Polynomial.evalRingHom x).mapMatrix B).det) -
      x^2*(∑ i, (((Polynomial.evalRingHom x).mapMatrix A).updateRow i (fun _=>1)).det -
        ∑ i, (((Polynomial.evalRingHom x).mapMatrix B).updateRow i (fun _=>1)).det) := by
  change (Polynomial.evalRingHom x) _ = _
  simp only [map_sub,map_mul,map_add,map_one,map_ofNat,map_pow,map_sum,
    RingHom.map_det,radial_map_row,Polynomial.coe_evalRingHom,Polynomial.eval_X]

theorem main : H1 → H2 → H3 → H4 → Astra2.BenzenoidFourAdjacent.StarScalarLiteralClaim := by
  intro h1 h2 h3 h4 v θ hn h7 h8 h9 h10 h11 h12 ha hb hc
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
    X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
      else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  let A (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
    fun i j=>if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
      else if i=j+1 then e (-φ) j else 0
  let D := (1+3*X)*((A 0).det-(A θ).det) -
    X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
      ∑ i, ((A θ).updateRow i (fun _=>1)).det)
  have HA : ∀ φ i j, A φ i j =
      (if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
        else if i=j+1 then e (-φ) j else 0) := by
    intro φ i j
    rfl
  have HD : D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
    Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
        ∑ i, ((A θ).updateRow i (fun _=>1)).det) := by rfl
  have Hlow := h1 v θ hn h7 h8 h9 h10 h11 h12 ha hb hc A HA D HD
  have Hfive := h2 v θ hn h7 h8 h9 h10 h11 h12 ha hb hc A HA D HD
  have Hsix := h3 v θ hn h7 h8 h9 h10 h11 h12 ha hb hc A HA D HD
  have Hhigh := h4 v θ hn h7 h8 h9 h10 h11 h12 ha hb hc A HA D HD
  have hcoeff (n : ℕ) : 0≤(D.coeff n).re := by
    by_cases h : n≤4
    · exact Hlow n h
    · by_cases h5 : n=5
      · subst n; exact Hfive
      · by_cases h6 : n=6
        · subst n; exact Hsix
        · exact Hhigh n (by omega)
  let x : ℂ := v 0
  let a (φ : Fin 6 → ℝ) (i : Fin 6) :=
    x*(if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
        else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  let C (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    fun i j=>if i=j then 1+x*(1+d i) else if j=i+1 then a φ i
      else if i=j+1 then a (-φ) j else 0
  let M (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
    fun i j=>(if i=j then 1+x*(1+d i) else if j=i+1 then a φ i
      else if i=j+1 then a (-φ) j else 0)-x^2/(1+3*x)
  change (M θ).det.re≤(M 0).det.re
  have E (φ : Fin 6 → ℝ) : (Polynomial.evalRingHom x).mapMatrix (A φ)=C φ := by
    ext i j
    change (A φ i j).eval x=C φ i j
    by_cases hij : i=j
    · simp only [A,C,if_pos hij, X, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
        Polynomial.eval_X, Polynomial.eval_C]
    · by_cases hji : j=i+1
      · simp only [A,C,if_neg hij,if_pos hji,e,a,X,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
      · by_cases h : i=j+1
        · simp only [A,C,if_neg hij,if_neg hji,if_pos h,e,a,X,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
        · simp only [A,C,if_neg hij,if_neg hji,if_neg h,Polynomial.eval_zero]
  have H := radial_eval_re_nonneg D (v 0) (hn 0) hcoeff
  change 0≤(D.eval x).re at H
  unfold D at H
  unfold X at H
  rw [radial_gap_eval,E,E] at H
  have hp : (0:ℝ)<1+3*v 0 := by linarith [hn 0]
  have hx : 1+3*x≠0 := by
    dsimp [x]
    exact_mod_cast hp.ne'
  have HM (φ : Fin 6 → ℝ) : M φ=C φ+Matrix.of (fun (_ _ : Fin 6)=> -x^2/(1+3*x)) := by
    ext i j
    change C φ i j-x^2/(1+3*x)=C φ i j+(-x^2/(1+3*x))
    rw [sub_eq_add_neg,neg_div]
  have G : (1+3*x)*((M 0).det-(M θ).det) =
      (1+3*x)*((C 0).det-(C θ).det) -
        x^2*(∑ i, ((C 0).updateRow i (fun _=>1)).det -
          ∑ i, ((C θ).updateRow i (fun _=>1)).det) := by
    rw [HM,HM,radial_rank_one_det,radial_rank_one_det]
    field_simp [hx] <;> ring
  rw [←G] at H
  have h : (0:ℝ)≤(1+3*v 0)*((M 0).det.re-(M θ).det.re) := by
    simpa [x,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,
      Complex.ofReal_re,Complex.ofReal_im] using H
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp h)

end Astra2.StarRadialDegreeReductionV5


end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthMatchingV1 exact Git blob 4c497e9b77c2c59ac4b473281c9bddebdea4f741. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
lemma starFourth_det_four_explicit (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.det =
    A 0 0*A 1 1*A 2 2*A 3 3
    -A 0 0*A 1 1*A 2 3*A 3 2
    -A 0 0*A 1 2*A 2 1*A 3 3
    +A 0 0*A 1 2*A 2 3*A 3 1
    +A 0 0*A 1 3*A 2 1*A 3 2
    -A 0 0*A 1 3*A 2 2*A 3 1
    -A 0 1*A 1 0*A 2 2*A 3 3
    +A 0 1*A 1 0*A 2 3*A 3 2
    +A 0 1*A 1 2*A 2 0*A 3 3
    -A 0 1*A 1 2*A 2 3*A 3 0
    -A 0 1*A 1 3*A 2 0*A 3 2
    +A 0 1*A 1 3*A 2 2*A 3 0
    +A 0 2*A 1 0*A 2 1*A 3 3
    -A 0 2*A 1 0*A 2 3*A 3 1
    -A 0 2*A 1 1*A 2 0*A 3 3
    +A 0 2*A 1 1*A 2 3*A 3 0
    +A 0 2*A 1 3*A 2 0*A 3 1
    -A 0 2*A 1 3*A 2 1*A 3 0
    -A 0 3*A 1 0*A 2 1*A 3 2
    +A 0 3*A 1 0*A 2 2*A 3 1
    +A 0 3*A 1 1*A 2 0*A 3 2
    -A 0 3*A 1 1*A 2 2*A 3 0
    -A 0 3*A 1 2*A 2 0*A 3 1
    +A 0 3*A 1 2*A 2 1*A 3 0 := by
  have h00 : (0:Fin 4).succAbove (0:Fin 3)=(1:Fin 4) := by decide
  have h01 : (0:Fin 4).succAbove (1:Fin 3)=(2:Fin 4) := by decide
  have h02 : (0:Fin 4).succAbove (2:Fin 3)=(3:Fin 4) := by decide
  have h10 : (1:Fin 4).succAbove (0:Fin 3)=(0:Fin 4) := by decide
  have h11 : (1:Fin 4).succAbove (1:Fin 3)=(2:Fin 4) := by decide
  have h12 : (1:Fin 4).succAbove (2:Fin 3)=(3:Fin 4) := by decide
  have h20 : (2:Fin 4).succAbove (0:Fin 3)=(0:Fin 4) := by decide
  have h21 : (2:Fin 4).succAbove (1:Fin 3)=(1:Fin 4) := by decide
  have h22 : (2:Fin 4).succAbove (2:Fin 3)=(3:Fin 4) := by decide
  have h30 : (3:Fin 4).succAbove (0:Fin 3)=(0:Fin 4) := by decide
  have h31 : (3:Fin 4).succAbove (1:Fin 3)=(1:Fin 4) := by decide
  have h32 : (3:Fin 4).succAbove (2:Fin 3)=(2:Fin 4) := by decide
  have s2 : (2:Fin 3).succ=(3:Fin 4) := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,s2,
    Matrix.det_fin_three,Matrix.submatrix_apply,Fin.val_zero,Fin.val_succ,Fin.val_eq_zero,
    h00,h01,h02,h10,h11,h12,h20,h21,h22,h30,h31,h32]
  norm_num <;> ring

/-  On a chordless support with no three- or four-cycle, the only nonzero
permutations are fixed points and disjoint edge transpositions. The
determinant is the three products of 2×2 principal minors minus twice the
diagonal product. -/
theorem starFourth_matching_formula (A : Matrix (Fin 4) (Fin 4) ℂ)
    (h3 : ∀ i j k : Fin 4, i≠j → j≠k → k≠i →
      A i j*A j k*A k i=0)
    (h4 : ∀ i j k l : Fin 4, i≠j → i≠k → i≠l → j≠k → j≠l → k≠l →
      A i j*A j k*A k l*A l i=0) :
    A.det =
      (A 0 0*A 1 1-A 0 1*A 1 0)*(A 2 2*A 3 3-A 2 3*A 3 2)+
      (A 0 0*A 2 2-A 0 2*A 2 0)*(A 1 1*A 3 3-A 1 3*A 3 1)+
      (A 0 0*A 3 3-A 0 3*A 3 0)*(A 1 1*A 2 2-A 1 2*A 2 1)-
      2*(A 0 0*A 1 1*A 2 2*A 3 3) := by
  rw [starFourth_det_four_explicit]
  have z03 : A 0 0*A 1 2*A 2 3*A 3 1=0 := by
    calc
      _=(A 1 2*A 2 3*A 3 1)*A 0 0 := by ring
      _=0 := by rw [h3 1 2 3 (by decide) (by decide) (by decide),zero_mul]
  have z04 : A 0 0*A 1 3*A 2 1*A 3 2=0 := by
    calc
      _=(A 1 3*A 3 2*A 2 1)*A 0 0 := by ring
      _=0 := by rw [h3 1 3 2 (by decide) (by decide) (by decide),zero_mul]
  have z08 : A 0 1*A 1 2*A 2 0*A 3 3=0 := by
    calc
      _=(A 0 1*A 1 2*A 2 0)*A 3 3 := by ring
      _=0 := by rw [h3 0 1 2 (by decide) (by decide) (by decide),zero_mul]
  have z09 : A 0 1*A 1 2*A 2 3*A 3 0=0 := by
    calc
      _=A 0 1*A 1 2*A 2 3*A 3 0 := by ring
      _=0 := h4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z10 : A 0 1*A 1 3*A 2 0*A 3 2=0 := by
    calc
      _=A 0 1*A 1 3*A 3 2*A 2 0 := by ring
      _=0 := h4 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z11 : A 0 1*A 1 3*A 2 2*A 3 0=0 := by
    calc
      _=(A 0 1*A 1 3*A 3 0)*A 2 2 := by ring
      _=0 := by rw [h3 0 1 3 (by decide) (by decide) (by decide),zero_mul]
  have z12 : A 0 2*A 1 0*A 2 1*A 3 3=0 := by
    calc
      _=(A 0 2*A 2 1*A 1 0)*A 3 3 := by ring
      _=0 := by rw [h3 0 2 1 (by decide) (by decide) (by decide),zero_mul]
  have z13 : A 0 2*A 1 0*A 2 3*A 3 1=0 := by
    calc
      _=A 0 2*A 2 3*A 3 1*A 1 0 := by ring
      _=0 := h4 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z15 : A 0 2*A 1 1*A 2 3*A 3 0=0 := by
    calc
      _=(A 0 2*A 2 3*A 3 0)*A 1 1 := by ring
      _=0 := by rw [h3 0 2 3 (by decide) (by decide) (by decide),zero_mul]
  have z17 : A 0 2*A 1 3*A 2 1*A 3 0=0 := by
    calc
      _=A 0 2*A 2 1*A 1 3*A 3 0 := by ring
      _=0 := h4 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z18 : A 0 3*A 1 0*A 2 1*A 3 2=0 := by
    calc
      _=A 0 3*A 3 2*A 2 1*A 1 0 := by ring
      _=0 := h4 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have z19 : A 0 3*A 1 0*A 2 2*A 3 1=0 := by
    calc
      _=(A 0 3*A 3 1*A 1 0)*A 2 2 := by ring
      _=0 := by rw [h3 0 3 1 (by decide) (by decide) (by decide),zero_mul]
  have z20 : A 0 3*A 1 1*A 2 0*A 3 2=0 := by
    calc
      _=(A 0 3*A 3 2*A 2 0)*A 1 1 := by ring
      _=0 := by rw [h3 0 3 2 (by decide) (by decide) (by decide),zero_mul]
  have z22 : A 0 3*A 1 2*A 2 0*A 3 1=0 := by
    calc
      _=A 0 3*A 3 1*A 1 2*A 2 0 := by ring
      _=0 := h4 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [z03,z04,z08,z09,z10,z11,z12,z13,z15,z17,z18,z19,z20,z22]
  ring
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveDetV1 exact Git blob e1c0e0b2bf883ca088722a3fd026269d1b904df8. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
lemma starWheel_det_fin_five_explicit (A : Matrix (Fin 5) (Fin 5) ℂ) :
    A.det =
    A 0 0*A 1 1*A 2 2*A 3 3*A 4 4
    -A 0 0*A 1 1*A 2 2*A 3 4*A 4 3
    -A 0 0*A 1 1*A 2 3*A 3 2*A 4 4
    +A 0 0*A 1 1*A 2 3*A 3 4*A 4 2
    +A 0 0*A 1 1*A 2 4*A 3 2*A 4 3
    -A 0 0*A 1 1*A 2 4*A 3 3*A 4 2
    -A 0 0*A 1 2*A 2 1*A 3 3*A 4 4
    +A 0 0*A 1 2*A 2 1*A 3 4*A 4 3
    +A 0 0*A 1 2*A 2 3*A 3 1*A 4 4
    -A 0 0*A 1 2*A 2 3*A 3 4*A 4 1
    -A 0 0*A 1 2*A 2 4*A 3 1*A 4 3
    +A 0 0*A 1 2*A 2 4*A 3 3*A 4 1
    +A 0 0*A 1 3*A 2 1*A 3 2*A 4 4
    -A 0 0*A 1 3*A 2 1*A 3 4*A 4 2
    -A 0 0*A 1 3*A 2 2*A 3 1*A 4 4
    +A 0 0*A 1 3*A 2 2*A 3 4*A 4 1
    +A 0 0*A 1 3*A 2 4*A 3 1*A 4 2
    -A 0 0*A 1 3*A 2 4*A 3 2*A 4 1
    -A 0 0*A 1 4*A 2 1*A 3 2*A 4 3
    +A 0 0*A 1 4*A 2 1*A 3 3*A 4 2
    +A 0 0*A 1 4*A 2 2*A 3 1*A 4 3
    -A 0 0*A 1 4*A 2 2*A 3 3*A 4 1
    -A 0 0*A 1 4*A 2 3*A 3 1*A 4 2
    +A 0 0*A 1 4*A 2 3*A 3 2*A 4 1
    -A 0 1*A 1 0*A 2 2*A 3 3*A 4 4
    +A 0 1*A 1 0*A 2 2*A 3 4*A 4 3
    +A 0 1*A 1 0*A 2 3*A 3 2*A 4 4
    -A 0 1*A 1 0*A 2 3*A 3 4*A 4 2
    -A 0 1*A 1 0*A 2 4*A 3 2*A 4 3
    +A 0 1*A 1 0*A 2 4*A 3 3*A 4 2
    +A 0 1*A 1 2*A 2 0*A 3 3*A 4 4
    -A 0 1*A 1 2*A 2 0*A 3 4*A 4 3
    -A 0 1*A 1 2*A 2 3*A 3 0*A 4 4
    +A 0 1*A 1 2*A 2 3*A 3 4*A 4 0
    +A 0 1*A 1 2*A 2 4*A 3 0*A 4 3
    -A 0 1*A 1 2*A 2 4*A 3 3*A 4 0
    -A 0 1*A 1 3*A 2 0*A 3 2*A 4 4
    +A 0 1*A 1 3*A 2 0*A 3 4*A 4 2
    +A 0 1*A 1 3*A 2 2*A 3 0*A 4 4
    -A 0 1*A 1 3*A 2 2*A 3 4*A 4 0
    -A 0 1*A 1 3*A 2 4*A 3 0*A 4 2
    +A 0 1*A 1 3*A 2 4*A 3 2*A 4 0
    +A 0 1*A 1 4*A 2 0*A 3 2*A 4 3
    -A 0 1*A 1 4*A 2 0*A 3 3*A 4 2
    -A 0 1*A 1 4*A 2 2*A 3 0*A 4 3
    +A 0 1*A 1 4*A 2 2*A 3 3*A 4 0
    +A 0 1*A 1 4*A 2 3*A 3 0*A 4 2
    -A 0 1*A 1 4*A 2 3*A 3 2*A 4 0
    +A 0 2*A 1 0*A 2 1*A 3 3*A 4 4
    -A 0 2*A 1 0*A 2 1*A 3 4*A 4 3
    -A 0 2*A 1 0*A 2 3*A 3 1*A 4 4
    +A 0 2*A 1 0*A 2 3*A 3 4*A 4 1
    +A 0 2*A 1 0*A 2 4*A 3 1*A 4 3
    -A 0 2*A 1 0*A 2 4*A 3 3*A 4 1
    -A 0 2*A 1 1*A 2 0*A 3 3*A 4 4
    +A 0 2*A 1 1*A 2 0*A 3 4*A 4 3
    +A 0 2*A 1 1*A 2 3*A 3 0*A 4 4
    -A 0 2*A 1 1*A 2 3*A 3 4*A 4 0
    -A 0 2*A 1 1*A 2 4*A 3 0*A 4 3
    +A 0 2*A 1 1*A 2 4*A 3 3*A 4 0
    +A 0 2*A 1 3*A 2 0*A 3 1*A 4 4
    -A 0 2*A 1 3*A 2 0*A 3 4*A 4 1
    -A 0 2*A 1 3*A 2 1*A 3 0*A 4 4
    +A 0 2*A 1 3*A 2 1*A 3 4*A 4 0
    +A 0 2*A 1 3*A 2 4*A 3 0*A 4 1
    -A 0 2*A 1 3*A 2 4*A 3 1*A 4 0
    -A 0 2*A 1 4*A 2 0*A 3 1*A 4 3
    +A 0 2*A 1 4*A 2 0*A 3 3*A 4 1
    +A 0 2*A 1 4*A 2 1*A 3 0*A 4 3
    -A 0 2*A 1 4*A 2 1*A 3 3*A 4 0
    -A 0 2*A 1 4*A 2 3*A 3 0*A 4 1
    +A 0 2*A 1 4*A 2 3*A 3 1*A 4 0
    -A 0 3*A 1 0*A 2 1*A 3 2*A 4 4
    +A 0 3*A 1 0*A 2 1*A 3 4*A 4 2
    +A 0 3*A 1 0*A 2 2*A 3 1*A 4 4
    -A 0 3*A 1 0*A 2 2*A 3 4*A 4 1
    -A 0 3*A 1 0*A 2 4*A 3 1*A 4 2
    +A 0 3*A 1 0*A 2 4*A 3 2*A 4 1
    +A 0 3*A 1 1*A 2 0*A 3 2*A 4 4
    -A 0 3*A 1 1*A 2 0*A 3 4*A 4 2
    -A 0 3*A 1 1*A 2 2*A 3 0*A 4 4
    +A 0 3*A 1 1*A 2 2*A 3 4*A 4 0
    +A 0 3*A 1 1*A 2 4*A 3 0*A 4 2
    -A 0 3*A 1 1*A 2 4*A 3 2*A 4 0
    -A 0 3*A 1 2*A 2 0*A 3 1*A 4 4
    +A 0 3*A 1 2*A 2 0*A 3 4*A 4 1
    +A 0 3*A 1 2*A 2 1*A 3 0*A 4 4
    -A 0 3*A 1 2*A 2 1*A 3 4*A 4 0
    -A 0 3*A 1 2*A 2 4*A 3 0*A 4 1
    +A 0 3*A 1 2*A 2 4*A 3 1*A 4 0
    +A 0 3*A 1 4*A 2 0*A 3 1*A 4 2
    -A 0 3*A 1 4*A 2 0*A 3 2*A 4 1
    -A 0 3*A 1 4*A 2 1*A 3 0*A 4 2
    +A 0 3*A 1 4*A 2 1*A 3 2*A 4 0
    +A 0 3*A 1 4*A 2 2*A 3 0*A 4 1
    -A 0 3*A 1 4*A 2 2*A 3 1*A 4 0
    +A 0 4*A 1 0*A 2 1*A 3 2*A 4 3
    -A 0 4*A 1 0*A 2 1*A 3 3*A 4 2
    -A 0 4*A 1 0*A 2 2*A 3 1*A 4 3
    +A 0 4*A 1 0*A 2 2*A 3 3*A 4 1
    +A 0 4*A 1 0*A 2 3*A 3 1*A 4 2
    -A 0 4*A 1 0*A 2 3*A 3 2*A 4 1
    -A 0 4*A 1 1*A 2 0*A 3 2*A 4 3
    +A 0 4*A 1 1*A 2 0*A 3 3*A 4 2
    +A 0 4*A 1 1*A 2 2*A 3 0*A 4 3
    -A 0 4*A 1 1*A 2 2*A 3 3*A 4 0
    -A 0 4*A 1 1*A 2 3*A 3 0*A 4 2
    +A 0 4*A 1 1*A 2 3*A 3 2*A 4 0
    +A 0 4*A 1 2*A 2 0*A 3 1*A 4 3
    -A 0 4*A 1 2*A 2 0*A 3 3*A 4 1
    -A 0 4*A 1 2*A 2 1*A 3 0*A 4 3
    +A 0 4*A 1 2*A 2 1*A 3 3*A 4 0
    +A 0 4*A 1 2*A 2 3*A 3 0*A 4 1
    -A 0 4*A 1 2*A 2 3*A 3 1*A 4 0
    -A 0 4*A 1 3*A 2 0*A 3 1*A 4 2
    +A 0 4*A 1 3*A 2 0*A 3 2*A 4 1
    +A 0 4*A 1 3*A 2 1*A 3 0*A 4 2
    -A 0 4*A 1 3*A 2 1*A 3 2*A 4 0
    -A 0 4*A 1 3*A 2 2*A 3 0*A 4 1
    +A 0 4*A 1 3*A 2 2*A 3 1*A 4 0 := by
  have h00 : (0:Fin 5).succAbove (0:Fin 4)=(1:Fin 5) := by decide
  have h01 : (0:Fin 5).succAbove (1:Fin 4)=(2:Fin 5) := by decide
  have h02 : (0:Fin 5).succAbove (2:Fin 4)=(3:Fin 5) := by decide
  have h03 : (0:Fin 5).succAbove (3:Fin 4)=(4:Fin 5) := by decide
  have h10 : (1:Fin 5).succAbove (0:Fin 4)=(0:Fin 5) := by decide
  have h11 : (1:Fin 5).succAbove (1:Fin 4)=(2:Fin 5) := by decide
  have h12 : (1:Fin 5).succAbove (2:Fin 4)=(3:Fin 5) := by decide
  have h13 : (1:Fin 5).succAbove (3:Fin 4)=(4:Fin 5) := by decide
  have h20 : (2:Fin 5).succAbove (0:Fin 4)=(0:Fin 5) := by decide
  have h21 : (2:Fin 5).succAbove (1:Fin 4)=(1:Fin 5) := by decide
  have h22 : (2:Fin 5).succAbove (2:Fin 4)=(3:Fin 5) := by decide
  have h23 : (2:Fin 5).succAbove (3:Fin 4)=(4:Fin 5) := by decide
  have h30 : (3:Fin 5).succAbove (0:Fin 4)=(0:Fin 5) := by decide
  have h31 : (3:Fin 5).succAbove (1:Fin 4)=(1:Fin 5) := by decide
  have h32 : (3:Fin 5).succAbove (2:Fin 4)=(2:Fin 5) := by decide
  have h33 : (3:Fin 5).succAbove (3:Fin 4)=(4:Fin 5) := by decide
  have h40 : (4:Fin 5).succAbove (0:Fin 4)=(0:Fin 5) := by decide
  have h41 : (4:Fin 5).succAbove (1:Fin 4)=(1:Fin 5) := by decide
  have h42 : (4:Fin 5).succAbove (2:Fin 4)=(2:Fin 5) := by decide
  have h43 : (4:Fin 5).succAbove (3:Fin 4)=(3:Fin 5) := by decide
  have s2 : (2:Fin 3).succ=(3:Fin 4) := rfl
  have s3 : (2:Fin 4).succ=(3:Fin 5) := rfl
  have s4 : (3:Fin 4).succ=(4:Fin 5) := rfl
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,s2,s3,s4,
    starFourth_det_four_explicit,Matrix.submatrix_apply,Fin.val_zero,Fin.val_succ,Fin.val_eq_zero,
    h00,h01,h02,h03,h10,h11,h12,h13,h20,h21,h22,h23,h30,h31,h32,h33,h40,h41,h42,h43]
  norm_num <;> ring
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDegreePolynomialBridgeV3 exact Git blob d3e1816d98f3bb70942c0a71d4b1aea5b7eb0caa. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
/-  The actual sparse six-port matrix, with the nonnegative central
radial parameter replaced by a formal polynomial variable. Every other
physical datum and every original phase stays fixed. -/
noncomputable def starDegreeBase (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
  let X : Polynomial ℂ := Polynomial.X
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
    X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
       else b i*Complex.exp ((φ i:ℂ)*Complex.I))
  fun i j=>if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e θ i
    else if i=j+1 then e (-θ) j else 0

/-  The exact denominator-cleared radial gap polynomial; the row-replacement
sum is the genuine rank-one determinant contribution. -/
noncomputable def starDegreeGap (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Polynomial ℂ :=
  let X : Polynomial ℂ := Polynomial.X
  let A (φ : Fin 6 → ℝ) := starDegreeBase v φ
  (1+3*X)*((A 0).det-(A θ).det) -
    X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
      ∑ i, ((A θ).updateRow i (fun _=>1)).det)

lemma starDegreeBase_eval (d : StarScalarData) (θ : Fin 6 → ℝ) :
    (Polynomial.evalRingHom (d.v 0:ℂ)).mapMatrix (starDegreeBase d.v θ) =
      starNormalizedBase d θ := by
  ext i j
  change (starDegreeBase d.v θ i j).eval (d.v 0:ℂ)=starNormalizedBase d θ i j
  fin_cases i <;> fin_cases j <;>
    simp [starDegreeBase, starNormalizedBase,
      starNormalizedDiag,starNormalizedEdges,starSparseMatrix,phase] <;> push_cast <;> ring <;> simp

lemma starDegreeRow_eval (d : StarScalarData) (θ : Fin 6 → ℝ) (i : Fin 6) :
    (Polynomial.evalRingHom (d.v 0:ℂ)).mapMatrix
      ((starDegreeBase d.v θ).updateRow i (fun _=>1)) =
      (starNormalizedBase d θ).updateRow i (fun _=>1) := by
  ext j k
  by_cases hj : j=i
  · subst j
    simp [RingHom.mapMatrix_apply,Matrix.updateRow, Function.update]
  · have E := congrArg (fun M : Matrix (Fin 6) (Fin 6) ℂ => M j k)
      (starDegreeBase_eval d θ)
    simpa [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.updateRow,Function.update,hj] using E

theorem starDegreeGap_eval (d : StarScalarData) (θ : Fin 6 → ℝ) :
    (starDegreeGap d.v θ).eval (d.v 0:ℂ) =
     (1+3*(d.v 0:ℂ))*((starNormalizedCore d 0).det-(starNormalizedCore d θ).det) := by
  change (Polynomial.evalRingHom (d.v 0:ℂ)) (starDegreeGap d.v θ)=_
  unfold starDegreeGap
  simp only [map_sub,map_mul,map_add,map_one,map_ofNat,map_pow,map_sum,
    RingHom.map_det,starDegreeBase_eval,starDegreeRow_eval,Polynomial.coe_evalRingHom,
    Polynomial.eval_X]
  exact (starNormalizedCore_gap_sparse d θ).symm

lemma starDegree_eval_re_nonneg (p : Polynomial ℂ) (x : ℝ) (hx : 0≤x)
    (h : ∀ n, 0≤(p.coeff n).re) : 0≤(p.eval (x:ℂ)).re := by
  rw [Polynomial.eval_eq_sum]
  change 0≤(∑ n ∈ p.support, p.coeff n * (x:ℂ)^n).re
  rw [Complex.re_sum]
  apply Finset.sum_nonneg
  intro n hn
  rw [←Complex.ofReal_pow,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg (h n) (pow_nonneg hx n)

theorem star_scalar_align_from_radial_coefficients (d : StarScalarData) (θ : Fin 6 → ℝ)
    (h : ∀ n,0≤((starDegreeGap d.v θ).coeff n).re) :
    (starNormalizedCore d θ).det.re≤(starNormalizedCore d 0).det.re := by
  have E := starDegree_eval_re_nonneg _ (d.v 0) (d.nonneg 0) h
  rw [starDegreeGap_eval] at E
  have hp : (0:ℝ)<1+3*d.v 0 := by linarith [d.nonneg 0]
  have HE : (0:ℝ)≤(1+3*d.v 0)*((starNormalizedCore d 0).det.re-(starNormalizedCore d θ).det.re) := by
    simpa [Complex.mul_re,Complex.add_re,Complex.sub_re,Complex.mul_im,Complex.ofReal_re,
      Complex.ofReal_im] using E
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hp).mp HE)

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFirstOrderV2 exact Git blob 9e77665b7c75a18b6fd45b9f819de34b25287330. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Polynomial Matrix
open scoped Matrix BigOperators
noncomputable def starFirstOrderOff (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) (i : Fin 6) : ℂ :=
  let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
  if i.val%2=0 then 1-b i*phase (θ i) else b i*phase (θ i)

noncomputable def starFirstOrderMatrix (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
  fun i j=>if i=j then 1+d i else if j=i+1 then starFirstOrderOff v θ i
    else if i=j+1 then starFirstOrderOff v (-θ) j else 0

lemma starDegreeBase_firstOrder (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    starDegreeBase v θ = 1+(Polynomial.X:Polynomial ℂ) • (starFirstOrderMatrix v θ).map Polynomial.C := by
  apply Matrix.ext
  intro i j
  change starDegreeBase v θ i j = (1:Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) i j+
    Polynomial.X*Polynomial.C (starFirstOrderMatrix v θ i j)
  rw [Matrix.one_apply]
  unfold starDegreeBase starFirstOrderMatrix starFirstOrderOff phase
  dsimp only
  by_cases h : i=j
  · simp only [if_pos h,map_add,map_one]
  · by_cases hj : j=i+1
    · simp only [if_neg h,if_pos hj,zero_add]
    · by_cases hi : i=j+1
      · simp only [if_neg h,if_neg hj,if_pos hi,zero_add]
      · simp only [if_neg h,if_neg hj,if_neg hi,map_zero,mul_zero,zero_add]

lemma starPlainPhasePair (a u : ℝ) :
    (((a:ℂ)*phase u)*((a:ℂ)*phase (-u))).re = a^2 := by
  have E : ((a:ℂ)*phase u)*((a:ℂ)*phase (-u))=(a:ℂ)^2*(phase u*phase (-u)) := by ring
  rw [E,phase_unit,mul_one,←Complex.ofReal_pow,Complex.ofReal_re]

lemma starComplementPhasePair_real (a u : ℝ) :
    ((1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))).re =
      1-2*a*Real.cos u+a^2 := by
  have E : (1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))=
      1-(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2 := by
    calc
      _ = 1-(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2*(phase u*phase (-u)) := by ring
      _ = _ := by rw [phase_unit,mul_one]
  have H : ((a:ℂ)^2).re=a^2 := by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  rw [E]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    Complex.one_re,phase_re,Real.cos_neg,zero_mul,sub_zero,H]
  ring

lemma starComplementPhasePair_min (a u : ℝ) (ha : 0≤a) :
    ((1-(a:ℂ)*phase 0)*(1-(a:ℂ)*phase (-0))).re≤
      ((1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))).re := by
  rw [starComplementPhasePair_real,starComplementPhasePair_real]
  have H := mul_nonneg ha (sub_nonneg.mpr (Real.cos_le_one u))
  simp only [Real.cos_zero,mul_one]
  nlinarith

lemma starPlainPhasePair_min (a u : ℝ) :
    (((a:ℂ)*phase 0)*((a:ℂ)*phase (-0))).re≤
      (((a:ℂ)*phase u)*((a:ℂ)*phase (-u))).re := by
  rw [starPlainPhasePair,starPlainPhasePair]

lemma starFirstOrderOff_pair (v : Fin 16 → ℝ) (hv : ∀ i,0≤v i)
    (θ : Fin 6 → ℝ) (i : Fin 6) :
    (starFirstOrderOff v 0 i*starFirstOrderOff v (-0) i).re≤
      (starFirstOrderOff v θ i*starFirstOrderOff v (-θ) i).re := by
  fin_cases i
  · change ((1-(v 7:ℂ)*phase 0)*(1-(v 7:ℂ)*phase (-0))).re≤
      ((1-(v 7:ℂ)*phase (θ 0))*(1-(v 7:ℂ)*phase (-(θ 0)))).re
    exact starComplementPhasePair_min _ _ (hv 7)
  · change (((v 10:ℂ)*phase 0)*((v 10:ℂ)*phase (-0))).re≤
      (((v 10:ℂ)*phase (θ 1))*((v 10:ℂ)*phase (-(θ 1)))).re
    exact starPlainPhasePair_min _ _
  · change ((1-(v 8:ℂ)*phase 0)*(1-(v 8:ℂ)*phase (-0))).re≤
      ((1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))).re
    exact starComplementPhasePair_min _ _ (hv 8)
  · change (((v 11:ℂ)*phase 0)*((v 11:ℂ)*phase (-0))).re≤
      (((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))).re
    exact starPlainPhasePair_min _ _
  · change ((1-(v 9:ℂ)*phase 0)*(1-(v 9:ℂ)*phase (-0))).re≤
      ((1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))).re
    exact starComplementPhasePair_min _ _ (hv 9)
  · change (((v 12:ℂ)*phase 0)*((v 12:ℂ)*phase (-0))).re≤
      (((v 12:ℂ)*phase (θ 5))*((v 12:ℂ)*phase (-(θ 5)))).re
    exact starPlainPhasePair_min _ _

lemma starFirstOrder_minor_two (v : Fin 16 → ℝ) (hv : ∀ i,0≤v i)
    (θ : Fin 6 → ℝ) (i j : Fin 6) (hij : i≠j) :
    (starFirstOrderMatrix v θ i i*starFirstOrderMatrix v θ j j -
      starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re ≤
    (starFirstOrderMatrix v 0 i i*starFirstOrderMatrix v 0 j j -
      starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i).re := by
  have hc : ∀ i j : Fin 6,j=i+1→i≠j+1 := by decide
  by_cases hji : j=i+1
  · have hn := hc i j hji
    simp only [starFirstOrderMatrix,if_pos rfl,if_neg hij,if_neg (Ne.symm hij),if_pos hji,if_neg hn,Complex.sub_re]
    exact sub_le_sub_left (starFirstOrderOff_pair v hv θ i) _
  · by_cases hi : i=j+1
    · simp only [starFirstOrderMatrix,if_pos rfl,if_neg hij,if_neg (Ne.symm hij),if_pos hi,if_neg hji,Complex.sub_re]
      rw [mul_comm (starFirstOrderOff v (-θ) j),mul_comm (starFirstOrderOff v (-0) j)]
      exact sub_le_sub_left (starFirstOrderOff_pair v hv θ j) _
    · simp [starFirstOrderMatrix,hij,Ne.symm hij,hji,hi]

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectLowCoefficientsV3 exact Git blob 259685605800491e5af3869ea04d26cb2384c48f. -/

namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
lemma starFirstOrder_minor_finset_two (v : Fin 16 → ℝ) (hv : ∀ i,0≤v i)
    (θ : Fin 6 → ℝ) (s : Finset (Fin 6)) (hs : s.card=2) :
    (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re ≤
    (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re := by
  let e : Fin 2≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=2 by simpa using hs)).symm
  have hij : (e 0).val≠(e 1).val := by
    intro h
    exact (by decide : (0:Fin 2)≠1) (e.injective (Subtype.ext h))
  rw [←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
    ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.det_fin_two,Matrix.submatrix_apply]
  exact starFirstOrder_minor_two v hv θ (e 0).val (e 1).val hij

lemma starDegreeBase_coeff_two_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤v i) (θ : Fin 6→ℝ) :
    ((starDegreeBase v θ).det.coeff 2).re≤((starDegreeBase v 0).det.coeff 2).re := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Complex.re_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun s hs=>starFirstOrder_minor_finset_two v hv θ s
    (Finset.mem_powersetCard.mp hs).2

lemma starDegreeBase_eval_zero (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (Polynomial.evalRingHom (0:ℂ)).mapMatrix (starDegreeBase v θ)=1 := by
  rw [starDegreeBase_firstOrder]
  apply Matrix.ext
  intro i j
  change ((1+(Polynomial.X:Polynomial ℂ) • (starFirstOrderMatrix v θ).map Polynomial.C :
    Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) i j).eval 0=(1:Matrix (Fin 6) (Fin 6) ℂ) i j
  by_cases h : i=j <;> simp [Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
    smul_eq_mul,Matrix.one_apply,h]

lemma starDegreeBase_coeff_zero (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starDegreeBase v θ).det.coeff 0=1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (0:ℂ)) (starDegreeBase v θ).det=_
  rw [RingHom.map_det,starDegreeBase_eval_zero,Matrix.det_one]

lemma starDegreeBase_coeff_one_independent (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starDegreeBase v θ).det.coeff 1=(starDegreeBase v 0).det.coeff 1 := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_one,Matrix.coeff_det_one_add_X_smul_one]
  simp [Matrix.trace,Matrix.diag,starFirstOrderMatrix]

lemma starDegreeBase_row_coeff_zero (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i : Fin 6) :
    ((starDegreeBase v θ).updateRow i (fun _=>1)).det.coeff 0 =
      ((1:Matrix (Fin 6) (Fin 6) ℂ).updateRow i (fun _=>1)).det := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  change (Polynomial.evalRingHom (0:ℂ)) ((starDegreeBase v θ).updateRow i (fun _=>1)).det=_
  rw [RingHom.map_det,Astra2.StarRadialDegreeReductionV5.radial_map_row,starDegreeBase_eval_zero]

/-  Compact direct proof of the first three original radial coefficients;
uses no six-port Fourier/PSD debt allocation, only actual 2×2 minors. -/
theorem starDegreeGap_low_two_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤v i)
    (θ : Fin 6→ℝ) (n : ℕ) (hn : n≤2) : 0≤((starDegreeGap v θ).coeff n).re := by
  let Q := (starDegreeBase v 0).det-(starDegreeBase v θ).det
  let R := (∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det) -
    ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det
  have q0 : Q.coeff 0=0 := by simp [Q,starDegreeBase_coeff_zero]
  have q1 : Q.coeff 1=0 := by simp [Q,starDegreeBase_coeff_one_independent]
  have q2 : 0≤(Q.coeff 2).re := by
    rw [show Q.coeff 2=((starDegreeBase v 0).det.coeff 2)-((starDegreeBase v θ).det.coeff 2)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starDegreeBase_coeff_two_compare v hv θ)
  have r0 : R.coeff 0=0 := by
    simp [R,Polynomial.finsetSum_coeff,starDegreeBase_row_coeff_zero]
  have E : starDegreeGap v θ = Q + Polynomial.C 3*(Polynomial.X*Q)-Polynomial.X^2*R := by
    unfold starDegreeGap
    dsimp only
    change (1+3*Polynomial.X)*Q-Polynomial.X^2*R=_
    rw [Polynomial.C_ofNat]
    ring
  rw [E,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul']
  interval_cases n
  · simp [q0,Polynomial.coeff_X_mul_zero]
  · simp [q0,q1,Polynomial.coeff_X_mul]
  · simpa [q1,r0,Polynomial.coeff_X_mul] using q2
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectThirdMinorV1 exact Git blob 1ad2d891cf288b1d2d5ee1f29dc2ceddbb2e3960. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starRealDiagThird (v : Fin 16 → ℝ) : Fin 6 → ℝ :=
  ![1+v 1+v 12,1+v 2+v 10,1+v 3+v 10,1+v 4+v 11,1+v 5+v 11,1+v 6+v 12]

lemma starRealDiagThird_nonneg (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i) (i : Fin 6) :
    0≤ starRealDiagThird v i := by
  have h1:=hv 1; have h2:=hv 2; have h3:=hv 3; have h4:=hv 4
  have h5:=hv 5; have h6:=hv 6; have h10:=hv 10; have h11:=hv 11; have h12:=hv 12
  fin_cases i <;> simp [starRealDiagThird] <;> linarith

lemma starThird_diag (v : Fin 16 → ℝ) (φ : Fin 6 → ℝ) (i : Fin 6) :
    starFirstOrderMatrix v φ i i=(starRealDiagThird v i:ℂ) := by
  fin_cases i <;> simp [starFirstOrderMatrix,starRealDiagThird,Complex.ofReal_add] <;> ring

lemma starThird_off_far (v : Fin 16 → ℝ) (φ : Fin 6 → ℝ) (i j : Fin 6)
    (hij : i≠j) (h : ¬ (j=i+1 ∨ i=j+1)) :
    starFirstOrderMatrix v φ i j=0 := by
  have hn := not_or.mp h
  simp [starFirstOrderMatrix,hij,hn.1,hn.2]

lemma starThird_pair_gap (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i) (φ : Fin 6 → ℝ)
    (i j : Fin 6) (hij : i≠j) :
    (starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i).re ≤
      (starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j i).re := by
  have H := starFirstOrder_minor_two v hv φ i j hij
  simp only [Complex.sub_re,starThird_diag] at H
  linarith

lemma starThird_cycle_zero (v : Fin 16 → ℝ) (φ : Fin 6 → ℝ)
    (i j k : Fin 6) (hij : i≠j) (hjk : j≠k) (hki : k≠i) :
    starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j k*
      starFirstOrderMatrix v φ k i=0 := by
  have H : ∀ i j k : Fin 6, ¬ ((j=i+1∨i=j+1)∧(k=j+1∨j=k+1)∧(i=k+1∨k=i+1)) := by decide
  by_cases a : j=i+1∨i=j+1
  · by_cases b : k=j+1∨j=k+1
    · have c : ¬ (i=k+1∨k=i+1) := fun c=>H i j k ⟨a,b,c⟩
      rw [starThird_off_far v φ k i hki c,mul_zero]
    · rw [starThird_off_far v φ j k hjk b,mul_zero,zero_mul]
  · rw [starThird_off_far v φ i j hij a,zero_mul,zero_mul]

lemma starThird_principal_minor_compare (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (φ : Fin 6 → ℝ) (s : Finset (Fin 6)) (hs : s.card=3) :
    (((starFirstOrderMatrix v φ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re ≤
    (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re := by
  let e : Fin 3≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=3 by simpa using hs)).symm
  let i := (e 0).val
  let j := (e 1).val
  let k := (e 2).val
  have hij : i≠j := fun h=>(by decide : (0:Fin 3)≠1) (e.injective (Subtype.ext h))
  have hjk : j≠k := fun h=>(by decide : (1:Fin 3)≠2) (e.injective (Subtype.ext h))
  have hki : k≠i := fun h=>(by decide : (2:Fin 3)≠0) (e.injective (Subtype.ext h))
  rw [←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v φ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.det_fin_three,Matrix.submatrix_apply]
  change (starFirstOrderMatrix v φ i i*starFirstOrderMatrix v φ j j*starFirstOrderMatrix v φ k k
    -starFirstOrderMatrix v φ i i*starFirstOrderMatrix v φ j k*starFirstOrderMatrix v φ k j
    -starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j i*starFirstOrderMatrix v φ k k
    +starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j k*starFirstOrderMatrix v φ k i
    +starFirstOrderMatrix v φ i k*starFirstOrderMatrix v φ j i*starFirstOrderMatrix v φ k j
    -starFirstOrderMatrix v φ i k*starFirstOrderMatrix v φ j j*starFirstOrderMatrix v φ k i).re ≤
    (starFirstOrderMatrix v 0 i i*starFirstOrderMatrix v 0 j j*starFirstOrderMatrix v 0 k k
    -starFirstOrderMatrix v 0 i i*starFirstOrderMatrix v 0 j k*starFirstOrderMatrix v 0 k j
    -starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i*starFirstOrderMatrix v 0 k k
    +starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j k*starFirstOrderMatrix v 0 k i
    +starFirstOrderMatrix v 0 i k*starFirstOrderMatrix v 0 j i*starFirstOrderMatrix v 0 k j
    -starFirstOrderMatrix v 0 i k*starFirstOrderMatrix v 0 j j*starFirstOrderMatrix v 0 k i).re
  have cyc (ψ : Fin 6→ℝ) :
      starFirstOrderMatrix v ψ i k*starFirstOrderMatrix v ψ j i*starFirstOrderMatrix v ψ k j=0 := by
    calc
      _=starFirstOrderMatrix v ψ i k*starFirstOrderMatrix v ψ k j*starFirstOrderMatrix v ψ j i := by ring
      _=0:= starThird_cycle_zero v ψ i k j hki.symm hjk.symm hij.symm
  rw [starThird_cycle_zero v φ i j k hij hjk hki,starThird_cycle_zero v 0 i j k hij hjk hki,cyc φ,cyc 0]
  simp only [add_zero,starThird_diag,Complex.sub_re]
  have hi := starRealDiagThird_nonneg v hv i
  have hj := starRealDiagThird_nonneg v hv j
  have hk := starRealDiagThird_nonneg v hv k
  have H1 := mul_le_mul_of_nonneg_left (starThird_pair_gap v hv φ j k hjk) hi
  have H2 := mul_le_mul_of_nonneg_right (starThird_pair_gap v hv φ i j hij) hk
  have H3 := mul_le_mul_of_nonneg_left (starThird_pair_gap v hv φ i k hki.symm) hj
  have left (a : ℝ) (x y : ℂ) : ((a:ℂ)*x*y).re=a*(x*y).re := by
    rw [mul_assoc]
    simp [Complex.mul_re]
  have right (a : ℝ) (x y : ℂ) : (x*y*(a:ℂ)).re=(x*y).re*a := by
    simp [Complex.mul_re]
  have mid (a : ℝ) (x y : ℂ) : (x*(a:ℂ)*y).re=a*(x*y).re := by
    rw [mul_comm x (a:ℂ)]
    exact left a x y
  rw [left (starRealDiagThird v i) (starFirstOrderMatrix v φ j k) (starFirstOrderMatrix v φ k j),
      right (starRealDiagThird v k) (starFirstOrderMatrix v φ i j) (starFirstOrderMatrix v φ j i),
      mid (starRealDiagThird v j) (starFirstOrderMatrix v φ i k) (starFirstOrderMatrix v φ k i),
      left (starRealDiagThird v i) (starFirstOrderMatrix v 0 j k) (starFirstOrderMatrix v 0 k j),
      right (starRealDiagThird v k) (starFirstOrderMatrix v 0 i j) (starFirstOrderMatrix v 0 j i),
      mid (starRealDiagThird v j) (starFirstOrderMatrix v 0 i k) (starFirstOrderMatrix v 0 k i)]
  linarith

theorem starThird_det_coeff_compare (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    ((starDegreeBase v θ).det.coeff 3).re≤((starDegreeBase v 0).det.coeff 3).re := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Complex.re_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun s hs=>starThird_principal_minor_compare v hv θ s
    (Finset.mem_powersetCard.mp hs).2
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarReciprocalGenericReflectionV1 exact Git blob 45c7293e68e1a94edf6e83ac22135612a1500ff7. -/

open Matrix Polynomial Equiv.Perm
open scoped Matrix BigOperators
namespace Astra2.StarGenericReflectionV1
section
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
lemma reciprocalRows_nil (A : Matrix ι ι R) (c : R) : (Matrix.of (fun i k => A i k + if i ∈ (∅ : Finset ι) then c else 0) : Matrix ι ι R) = A := by
  ext i j
  simp []

lemma reciprocalRows_insert (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    (Matrix.of (fun i k => A i k + if i ∈ insert j s then c else 0) : Matrix ι ι R) =
      ((Matrix.of (fun i k => A i k + if i ∈ s then c else 0) : Matrix ι ι R)).updateRow j (((Matrix.of (fun i k => A i k + if i ∈ s then c else 0) : Matrix ι ι R)) j + c • (fun _ => 1)) := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [Matrix.of_apply,hj,Matrix.updateRow,Function.update,smul_eq_mul]
  · simp [Matrix.of_apply,h,Matrix.updateRow,Function.update,smul_eq_mul]

lemma reciprocalRows_constant_unchanged (A : Matrix ι ι R) (s : Finset ι) (i : ι) (c : R)
    (hi : i ∉ s) (hA : A i = fun _ => 1) : ((Matrix.of (fun i k => A i k + if i ∈ s then c else 0) : Matrix ι ι R)).det = A.det := by
  induction s using Finset.induction_on with
  | empty => rw [reciprocalRows_nil]
  | insert j s hj ih =>
    have his : i ∉ s := fun hs => hi (Finset.mem_insert_of_mem hs)
    have hji : j ≠ i := by
      intro e
      apply hi
      rw [←e]
      exact Finset.mem_insert_self j s
    have Hrow : ((Matrix.of (fun i k => A i k + if i ∈ s then c else 0) : Matrix ι ι R)) i = fun _ => 1 := by
      funext k
      simp [Matrix.of_apply,his,congrFun hA k]
    rw [reciprocalRows_insert A s j c hj,←Hrow,
      Matrix.det_updateRow_add_smul_self _ hji c,ih his]

lemma reciprocalRows_replace_comm (A : Matrix ι ι R) (s : Finset ι) (j : ι) (c : R) (hj : j ∉ s) :
    ((Matrix.of (fun i k => A i k + if i ∈ s then c else 0) : Matrix ι ι R)).updateRow j (fun _ => 1) =
      (Matrix.of (fun i k => (A.updateRow j (fun _=>1)) i k + if i ∈ s then c else 0) : Matrix ι ι R) := by
  ext i k
  by_cases h : i=j
  · subst i
    simp [Matrix.of_apply,hj,Matrix.updateRow,Function.update]
  · simp [Matrix.of_apply,h,Matrix.updateRow,Function.update]

/-  Universal rank-one determinant identity without any invertibility
hypothesis, obtained by genuine determinant multilinearity. -/
theorem reciprocalRows_det (A : Matrix ι ι R) (s : Finset ι) (c : R) :
    ((Matrix.of (fun i k => A i k + if i ∈ s then c else 0) : Matrix ι ι R)).det =
      A.det+c*∑ i ∈ s, (A.updateRow i (fun _ => 1)).det := by
  induction s using Finset.induction_on with
  | empty => rw [reciprocalRows_nil]; simp
  | insert j s hj ih =>
    rw [reciprocalRows_insert A s j c hj,Matrix.det_updateRow_add,Matrix.updateRow_eq_self,
      Matrix.det_updateRow_smul,reciprocalRows_replace_comm A s j c hj]
    have H := reciprocalRows_constant_unchanged (A.updateRow j (fun _ => 1)) s j c hj (by simp)
    rw [H,ih,Finset.sum_insert hj]
    ring


/-  All-row rank-one update, valid also for the singular sparse base. -/
theorem reciprocalRankOne_det (A : Matrix ι ι R) (c : R) :
    (A + (Matrix.of (fun _ _ => c) : Matrix ι ι R)).det =
      A.det+c*∑ i, (A.updateRow i (fun _ => 1)).det := by
  have E : A + (Matrix.of (fun _ _ => c) : Matrix ι ι R) = (Matrix.of (fun i k => A i k + if i ∈ Finset.univ then c else 0) : Matrix ι ι R) := by
    ext i j
    simp [Matrix.of_apply,Matrix.add_apply]
  rw [E,reciprocalRows_det]


end
lemma reciprocalPolynomialDet_colDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial ℂ)) (b : ι→ℕ)
    (h : ∀ i j,(A i j).natDegree≤ b j) : A.det.natDegree≤∑ j,b j := by
  rw [Matrix.det_apply]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Multiset.max_le_of_forall_le _ _ ?_
  simp only [forall_apply_eq_imp_iff,true_and,Function.comp_apply,
    Multiset.mem_map,exists_imp,Finset.mem_univ_val]
  intro g
  calc
    (Equiv.Perm.sign g • ∏ i : ι, A (g i) i).natDegree ≤
        (∏ i : ι,A (g i) i).natDegree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with sg|sg
      · rw [sg,one_smul]
      · rw [sg,Units.neg_smul,one_smul,Polynomial.natDegree_neg]
    _ ≤ ∑ i : ι,(A (g i) i).natDegree :=
      Polynomial.natDegree_prod_le Finset.univ _
    _ ≤ ∑ i : ι,b i := Finset.sum_le_sum fun i _=>h (g i) i

lemma reciprocalPolynomialDet_rowDegree {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial ℂ)) (b : ι→ℕ)
    (h : ∀ i j,(A i j).natDegree≤ b i) : A.det.natDegree≤∑ i,b i := by
  rw [←Matrix.det_transpose]
  exact reciprocalPolynomialDet_colDegree Aᵀ b fun i j=>h j i

lemma reciprocalMapRow (x : ℂ) (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) (i : Fin 6) :
    (Polynomial.evalRingHom x).mapMatrix (A.updateRow i (fun _=>1)) =
      ((Polynomial.evalRingHom x).mapMatrix A).updateRow i (fun _=>1) := by
  ext j k
  by_cases h : j=i
  · subst j; simp [RingHom.mapMatrix_apply,Matrix.updateRow,Function.update]
  · simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.updateRow,Function.update,h]
lemma reciprocalPolynomialCoeff_mul_nonneg (p q : Polynomial ℝ)
    (hp : ∀ n,0≤ p.coeff n) (hq : ∀ n,0≤ q.coeff n) (n : ℕ) :
    0≤(p*q).coeff n := by
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun a _=>mul_nonneg (hp a.1) (hq a.2)

lemma reciprocalPolynomialCoeff_pow_nonneg (p : Polynomial ℝ)
    (hp : ∀ n,0≤ p.coeff n) (k n : ℕ) : 0≤(p^k).coeff n := by
  induction k generalizing n with
  | zero => simp only [pow_zero,Polynomial.coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ]
    exact reciprocalPolynomialCoeff_mul_nonneg _ _ ih hp n

lemma reciprocalScale_coeff_nonneg (n : ℕ) :
    0≤(((Polynomial.X:Polynomial ℝ)+3)^5).coeff n := by
  apply reciprocalPolynomialCoeff_pow_nonneg
  intro k
  rw [← Polynomial.C_ofNat 3,Polynomial.coeff_add,Polynomial.coeff_X,Polynomial.coeff_C]
  split_ifs <;> norm_num


lemma reciprocalReflect_eval (q : Polynomial ℂ) (hq : q.natDegree ≤ 7)
    (r : ℂ) (hr : r ≠ 0) :
    (q.reflect 7).eval r = r^7*q.eval (1/r) := by
  letI : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr)
  have E := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) r⁻¹ 7 q hq
  rw [Polynomial.eval₂_id,Polynomial.eval₂_id,invOf_eq_inv,inv_inv,inv_pow,←div_eq_mul_inv] at E
  have H := (div_eq_iff (pow_ne_zero 7 hr)).mp E
  simpa only [one_div,mul_comm] using H

lemma reciprocalRowsDegree (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (hA : ∀ i j,(A i j).natDegree ≤ 1) :
    (∑ j, (A.updateRow j (fun _=>1)).det).natDegree ≤ 5 := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Multiset.max_le_of_forall_le _ _ ?_
  simp only [forall_apply_eq_imp_iff,true_and,Function.comp_apply,
    Multiset.mem_map,exists_imp,Finset.mem_univ_val]
  intro j
  have H := reciprocalPolynomialDet_rowDegree (A.updateRow j (fun _=>1))
      (fun i=>if i=j then 0 else 1) (by
        intro i k
        by_cases hi : i=j
        · subst i; simp [Matrix.updateRow,Function.update]
        · simpa [Matrix.updateRow,Function.update,hi] using hA i k)
  have E : (∑ i : Fin 6, if i=j then 0 else 1)=5 := by
    fin_cases j <;> decide
  omega

lemma reciprocalDet_degree (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (hA : ∀ i j,(A i j).natDegree ≤ 1) : A.det.natDegree ≤ 6 := by
  have H := reciprocalPolynomialDet_rowDegree A (fun _=>1) hA
  simpa using H

lemma reciprocalGap_degree (A B : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (hA : ∀ i j,(A i j).natDegree ≤ 1) (hB : ∀ i j,(B i j).natDegree ≤ 1) :
    ((1+3*Polynomial.X)*(A.det-B.det) - Polynomial.X^2*
      (∑ i,(A.updateRow i (fun _=>1)).det - ∑ i,(B.updateRow i (fun _=>1)).det)).natDegree ≤ 7 := by
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact Polynomial.natDegree_mul_le_of_le (m:=1) (n:=6)
      (by compute_degree) (Polynomial.natDegree_sub_le_of_le
        (reciprocalDet_degree A hA) (reciprocalDet_degree B hB))
  · exact Polynomial.natDegree_mul_le_of_le (m:=2) (n:=5)
      (by compute_degree) (Polynomial.natDegree_sub_le_of_le
        (reciprocalRowsDegree A hA) (reciprocalRowsDegree B hB))

lemma reciprocalMatrix_eval (A N : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (h : ∀ i j, ∃ a b : ℂ, A i j = Polynomial.C a+Polynomial.X*Polynomial.C b ∧
        N i j=(Polynomial.X+3)*(Polynomial.C b+Polynomial.X*Polynomial.C a)-1)
    (r : ℂ) (hr : r ≠ 0) :
    (Polynomial.evalRingHom r).mapMatrix N =
      (r*(r+3)) • (Polynomial.evalRingHom (1/r)).mapMatrix A +
        (Matrix.of (fun _ _=> -1) : Matrix (Fin 6) (Fin 6) ℂ) := by
  ext i j
  obtain ⟨a,b,ha,hb⟩ := h i j
  change (N i j).eval r = (r*(r+3))*(A i j).eval (1/r)+(-1)
  rw [ha,hb]
  simp only [Polynomial.eval_sub,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_one]
  field_simp [hr] <;> ring

lemma reciprocalDet_eval (A N : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (h : ∀ i j, ∃ a b : ℂ, A i j = Polynomial.C a+Polynomial.X*Polynomial.C b ∧
        N i j=(Polynomial.X+3)*(Polynomial.C b+Polynomial.X*Polynomial.C a)-1)
    (r : ℂ) (hr : r ≠ 0) (hr3 : r+3 ≠ 0) :
    N.det.eval r = (r*(r+3))^6*A.det.eval (1/r) -
      (r*(r+3))^5*∑ i, ((A.updateRow i (fun _=>1)).det).eval (1/r) := by
  let c := r*(r+3)
  let M := (Polynomial.evalRingHom (1/r)).mapMatrix A
  have hc : c ≠ 0 := mul_ne_zero hr hr3
  have hm := reciprocalMatrix_eval A N h r hr
  have hM : ((Polynomial.evalRingHom r).mapMatrix N) =
      c • (M + (Matrix.of (fun _ _=> -(1/c)) : Matrix (Fin 6) (Fin 6) ℂ)) := by
    rw [hm]
    ext i j
    change c*M i j + (-1) = c*(M i j + (-(1/c)))
    field_simp [hc] <;> ring
  change (Polynomial.evalRingHom r) N.det = _
  rw [RingHom.map_det,hM,Matrix.det_smul,Fintype.card_fin,reciprocalRankOne_det]
  have hD : M.det = A.det.eval (1/r) := by
    change ((Polynomial.evalRingHom (1/r)).mapMatrix A).det = (Polynomial.evalRingHom (1/r)) A.det
    rw [RingHom.map_det]
  have hR : ∀ i, (M.updateRow i (fun _=>1)).det = ((A.updateRow i (fun _=>1)).det).eval (1/r) := by
    intro i
    change ((Polynomial.evalRingHom (1/r)).mapMatrix A |>.updateRow i (fun _=>1)).det =
      (Polynomial.evalRingHom (1/r)) (A.updateRow i (fun _=>1)).det
    rw [RingHom.map_det,reciprocalMapRow]
  rw [hD]
  simp only [hR]
  change c^6*(A.det.eval (1/r)+ (-(1/c))*∑ i, ((A.updateRow i (fun _=>1)).det).eval (1/r)) =
    c^6*A.det.eval (1/r)-c^5*∑ i, ((A.updateRow i (fun _=>1)).det).eval (1/r)
  field_simp [hc] <;> ring

lemma reciprocalGap_reflect (A B M N : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (hA : ∀ i j, ∃ a b : ℂ, A i j = Polynomial.C a+Polynomial.X*Polynomial.C b ∧
        M i j=(Polynomial.X+3)*(Polynomial.C b+Polynomial.X*Polynomial.C a)-1)
    (hB : ∀ i j, ∃ a b : ℂ, B i j = Polynomial.C a+Polynomial.X*Polynomial.C b ∧
        N i j=(Polynomial.X+3)*(Polynomial.C b+Polynomial.X*Polynomial.C a)-1) :
    M.det-N.det = ((Polynomial.X:Polynomial ℂ)+3)^5 *
      ((1+3*Polynomial.X)*(A.det-B.det) - Polynomial.X^2*
        (∑ i,(A.updateRow i (fun _=>1)).det - ∑ i,(B.updateRow i (fun _=>1)).det)).reflect 7 := by
  have deg : ∀ C D : Matrix (Fin 6) (Fin 6) (Polynomial ℂ),
      (∀ i j, ∃ a b : ℂ, C i j = Polynomial.C a+Polynomial.X*Polynomial.C b ∧
        D i j=(Polynomial.X+3)*(Polynomial.C b+Polynomial.X*Polynomial.C a)-1) →
      ∀ i j,(C i j).natDegree ≤ 1 := by
    intro C D h i j
    obtain ⟨a,b,e,_⟩ := h i j
    rw [e]; compute_degree
  have hd := reciprocalGap_degree A B (deg A M hA) (deg B N hB)
  apply Polynomial.eq_of_infinite_eval_eq
  have hInf : Set.Infinite {r : ℂ | r ≠ 0 ∧ r+3 ≠ 0} := by
    have H : Set.Infinite (({(0:ℂ),-3} : Set ℂ)ᶜ) := (Set.toFinite _).infinite_compl
    apply H.mono
    intro r hr
    simp only [Set.mem_compl_iff,Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hr
    exact ⟨hr.1,by intro e; exact hr.2 (by linear_combination e)⟩
  apply hInf.mono
  intro r hr
  have h0 := hr.1
  have h3 := hr.2
  change (M.det-N.det).eval r = _
  rw [Polynomial.eval_sub,reciprocalDet_eval A M hA r h0 h3,
    reciprocalDet_eval B N hB r h0 h3,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_ofNat,reciprocalReflect_eval _ hd r h0]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_finset_sum]
  field_simp [h0] <;> ring

lemma reciprocalReflect_tail (p : Polynomial ℂ) (hp : p.natDegree ≤ 7)
    (L n : ℕ) (hn : 12 ≤ n+L) (hc : ∀ j≤L,0≤(p.coeff j).re) :
    0 ≤ (((((Polynomial.X:Polynomial ℂ)+3)^5) * p.reflect 7).coeff n).re := by
  rw [Polynomial.coeff_mul,Complex.re_sum]
  apply Finset.sum_nonneg
  intro a ha
  have Hsum : a.1+a.2=n := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
  have hs : ((Polynomial.X:Polynomial ℂ)+3)^5 =
      (((Polynomial.X:Polynomial ℝ)+3)^5).map Complex.ofRealHom := by simp
  rw [hs,Polynomial.coeff_map,Complex.mul_re]
  change 0 ≤ (((((Polynomial.X:Polynomial ℝ)+3)^5).coeff a.1 : ℝ):ℂ).re * ((p.reflect 7).coeff a.2).re - (((((Polynomial.X:Polynomial ℝ)+3)^5).coeff a.1 : ℝ):ℂ).im * ((p.reflect 7).coeff a.2).im
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  by_cases hi : a.1≤5
  · apply mul_nonneg (reciprocalScale_coeff_nonneg a.1)
    rw [Polynomial.coeff_reflect]
    by_cases hj : a.2≤7
    · rw [Polynomial.revAt_le hj]; exact hc (7-a.2) (by omega)
    · rw [Polynomial.revAt_eq_self_of_lt (by omega : 7<a.2)]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (by omega)),Complex.zero_re]
  · have hb : (((Polynomial.X:Polynomial ℝ)+3)^5).natDegree ≤ 5 := by
      apply Polynomial.natDegree_pow_le.trans
      rw [show (Polynomial.X:Polynomial ℝ)+3=Polynomial.X+Polynomial.C 3 from by simp [Polynomial.C_ofNat],
        Polynomial.natDegree_X_add_C]
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hb.trans_lt (by omega)),zero_mul]
end Astra2.StarGenericReflectionV1

end

section

/- Original source BenzenoidFourAdjacentStarDirectThirdRankV1 exact Git blob 13c98c26bba89e617bdedb07fd1cbcebe56ba50b. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial Astra2.StarGenericReflectionV1
open scoped Matrix BigOperators
lemma starThird_shifted_scalar_pair (c a u : ℝ) :
    (((c:ℂ)+(a:ℂ)*phase u)*((c:ℂ)+(a:ℂ)*phase (-u))).re =
      c^2+2*c*a*Real.cos u+a^2 := by
  have E : ((c:ℂ)+(a:ℂ)*phase u)*((c:ℂ)+(a:ℂ)*phase (-u))=
      (c:ℂ)^2+(c:ℂ)*(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2 := by
    calc
      _ = (c:ℂ)^2+(c:ℂ)*(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2*(phase u*phase (-u)) := by ring
      _ = _ := by rw [phase_unit,mul_one]
  have hc : ((c:ℂ)^2).re=c^2 := by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  have ha : ((a:ℂ)^2).re=a^2 := by rw [←Complex.ofReal_pow,Complex.ofReal_re]
  rw [E,←Complex.ofReal_mul]
  simp only [Complex.add_re,hc,ha,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_re,Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starThird_even_shift_pair (a u : ℝ) :
    (((1-(a:ℂ)*phase u)+1)*((1-(a:ℂ)*phase (-u))+1)).re -
      (((1-(a:ℂ)*phase 0)+1)*((1-(a:ℂ)*phase (-0))+1)).re =
    2*(((1-(a:ℂ)*phase u)*(1-(a:ℂ)*phase (-u))).re -
      ((1-(a:ℂ)*phase 0)*(1-(a:ℂ)*phase (-0))).re) := by
  have E (w : ℝ) : (((1-(a:ℂ)*phase w)+1)*((1-(a:ℂ)*phase (-w))+1)).re =
      (2:ℝ)^2+2*2*(-a)*Real.cos w+(-a)^2 := by
    rw [←starThird_shifted_scalar_pair 2 (-a) w]
    push_cast
    congr 1 <;> ring
  rw [E,E,starComplementPhasePair_real,starComplementPhasePair_real]
  ring

lemma starThird_odd_shift_pair (a u : ℝ) (ha : 0≤ a) :
    (((a:ℂ)*phase u+1)*((a:ℂ)*phase (-u)+1)).re -
      (((a:ℂ)*phase 0+1)*((a:ℂ)*phase (-0)+1)).re ≤
    2*((((a:ℂ)*phase u)*((a:ℂ)*phase (-u))).re -
      (((a:ℂ)*phase 0)*((a:ℂ)*phase (-0))).re) := by
  have E (w : ℝ) : (((a:ℂ)*phase w+1)*((a:ℂ)*phase (-w)+1)).re =
      (1:ℝ)^2+2*1*a*Real.cos w+a^2 := by
    rw [←starThird_shifted_scalar_pair 1 a w]
    push_cast
    congr 1 <;> ring
  rw [E,E,starPlainPhasePair,starPlainPhasePair]
  have H := mul_nonneg ha (sub_nonneg.mpr (Real.cos_le_one u))
  simp only [Real.cos_zero]
  nlinarith

lemma starThird_off_shift_bound (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6 → ℝ) (i : Fin 6) :
    ((starFirstOrderOff v θ i+1)*(starFirstOrderOff v (-θ) i+1)).re -
      ((starFirstOrderOff v 0 i+1)*(starFirstOrderOff v (-0) i+1)).re ≤
    2*((starFirstOrderOff v θ i*starFirstOrderOff v (-θ) i).re -
      (starFirstOrderOff v 0 i*starFirstOrderOff v (-0) i).re) := by
  fin_cases i
  · exact (starThird_even_shift_pair (v 7) (θ 0)).le
  · exact starThird_odd_shift_pair (v 10) (θ 1) (hv 10)
  · exact (starThird_even_shift_pair (v 8) (θ 2)).le
  · exact starThird_odd_shift_pair (v 11) (θ 3) (hv 11)
  · exact (starThird_even_shift_pair (v 9) (θ 4)).le
  · exact starThird_odd_shift_pair (v 12) (θ 5) (hv 12)

lemma starThird_pair_shift_bound (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6 → ℝ) (i j : Fin 6) (hij : i≠j) :
    ((starFirstOrderMatrix v θ i j+1)*(starFirstOrderMatrix v θ j i+1)).re -
      ((starFirstOrderMatrix v 0 i j+1)*(starFirstOrderMatrix v 0 j i+1)).re ≤
    2*((starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re -
        (starFirstOrderMatrix v 0 i j*starFirstOrderMatrix v 0 j i).re) := by
  have hc : ∀ i j : Fin 6,j=i+1→i≠j+1 := by decide
  by_cases hji : j=i+1
  · have hn := hc i j hji
    simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hji,if_neg hn]
    exact starThird_off_shift_bound v hv θ i
  · by_cases hi : i=j+1
    · simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hi,if_neg hji]
      simpa only [mul_comm] using starThird_off_shift_bound v hv θ j
    · simp [starFirstOrderMatrix,hij,Ne.symm hij,hji,hi]

noncomputable def starThirdShifted (C₀ : Matrix (Fin 6) (Fin 6) ℂ) : Matrix (Fin 6) (Fin 6) ℂ := C₀ + (Matrix.of (fun _ _ => (1:ℂ)) : Matrix (Fin 6) (Fin 6) ℂ)

lemma starThird_shift_minor_bound (v : Fin 16 → ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6→ℝ) (s : Finset (Fin 6)) (hs : s.card=2) :
    (((starThirdShifted (starFirstOrderMatrix v 0)).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re -
    (((starThirdShifted (starFirstOrderMatrix v θ)).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re ≤
    2*((((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re -
    (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re) := by
  let e : Fin 2≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=2 by simpa using hs)).symm
  have hij : (e 0).val≠(e 1).val := fun h=>(by decide : (0:Fin 2)≠1) (e.injective (Subtype.ext h))
  rw [←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v 0)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v θ)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.det_fin_two,Matrix.submatrix_apply,starThirdShifted,Matrix.add_apply,Matrix.of_apply,Complex.sub_re,starThird_diag]
  linarith [starThird_pair_shift_bound v hv θ (e 0).val (e 1).val hij]

noncomputable def starThirdShiftedPoly (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :=
  (1+(Polynomial.X:Polynomial ℂ) • (starThirdShifted (starFirstOrderMatrix v θ)).map Polynomial.C :
    Matrix (Fin 6) (Fin 6) (Polynomial ℂ))

lemma starThird_shift_coeff_bound (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    ((starThirdShiftedPoly v 0).det.coeff 2).re-((starThirdShiftedPoly v θ).det.coeff 2).re ≤
      2*(((starDegreeBase v 0).det.coeff 2).re-((starDegreeBase v θ).det.coeff 2).re) := by
  unfold starThirdShiftedPoly
  rw [starDegreeBase_firstOrder v 0,starDegreeBase_firstOrder v θ,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Complex.re_sum,Complex.re_sum,Complex.re_sum,Complex.re_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs=>starThird_shift_minor_bound v hv θ s (Finset.mem_powersetCard.mp hs).2

lemma starThird_shift_det (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starThirdShiftedPoly v θ).det =
      (starDegreeBase v θ).det+Polynomial.X*∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det := by
  have E : starThirdShiftedPoly v θ = starDegreeBase v θ+
      (Matrix.of (fun _ _ => (Polynomial.X : Polynomial ℂ)) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) := by
    rw [starDegreeBase_firstOrder]
    ext i j
    simp [starThirdShiftedPoly,starThirdShifted,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.of_apply,smul_eq_mul,Polynomial.C_add,mul_add,add_assoc]
  rw [E,reciprocalRankOne_det]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelBorderV1 exact Git blob 4ab73e355612755f5d5c1a8825acf00ea8160577. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.StarGenericReflectionV1 Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starWheelBorder (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) :
    Matrix (Fin 6 ⊕ Fin 1) (Fin 6 ⊕ Fin 1) (Polynomial ℂ) :=
  Matrix.fromBlocks A (Matrix.of fun _ _=>Polynomial.X)
    (Matrix.of fun _ _=>Polynomial.X) (Matrix.of fun _ _=>1+3*Polynomial.X)

lemma starWheelBorder_eval_det (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ))
    (r : ℂ) (hr : 1+3*r≠0) :
    (starWheelBorder A).det.eval r =
      (1+3*r)*(A.det.eval r)-r^2*∑ i, ((A.updateRow i (fun _=>1)).det).eval r := by
  let M := (Polynomial.evalRingHom r).mapMatrix A
  let L : Matrix (Fin 6) (Fin 1) ℂ := Matrix.of fun _ _=>r
  let R : Matrix (Fin 1) (Fin 6) ℂ := Matrix.of fun _ _=>r
  let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _=>1+3*r
  let E : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _=>(1+3*r)⁻¹
  have E1 : E*D=1 := by
    ext i j
    fin_cases i <;> fin_cases j
    simp [E,D,Matrix.mul_apply,Fin.sum_univ_one,hr]
  have E2 : D*E=1 := by
    ext i j
    fin_cases i <;> fin_cases j
    simp [E,D,Matrix.mul_apply,Fin.sum_univ_one,hr]
  letI : Invertible D := ⟨E,E1,E2⟩
  have H : (Polynomial.evalRingHom r).mapMatrix (starWheelBorder A)=Matrix.fromBlocks M L R D := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [starWheelBorder,M,L,R,D,RingHom.mapMatrix_apply,Matrix.of_apply]
  have Hd : D.det=1+3*r := by simp [D,Matrix.det_fin_one]
  have Hs : M-L*⅟D*R=M+(Matrix.of fun _ _=>-(r^2/(1+3*r)) : Matrix (Fin 6) (Fin 6) ℂ) := by
    change M-L*E*R=_
    ext i j
    simp [L,E,R,Matrix.sub_apply,Matrix.add_apply,Matrix.mul_apply,Fin.sum_univ_one,Matrix.of_apply]
    ring
  change (Polynomial.evalRingHom r) (starWheelBorder A).det=_
  rw [RingHom.map_det,H,Matrix.det_fromBlocks₂₂,Hd,Hs,reciprocalRankOne_det]
  have hm : M.det=A.det.eval r := by
    change ((Polynomial.evalRingHom r).mapMatrix A).det=(Polynomial.evalRingHom r) A.det
    rw [RingHom.map_det]
  have hrow (i : Fin 6) : (M.updateRow i (fun _=>1)).det=((A.updateRow i (fun _=>1)).det).eval r := by
    change ((Polynomial.evalRingHom r).mapMatrix A |>.updateRow i (fun _=>1)).det=
      (Polynomial.evalRingHom r) (A.updateRow i (fun _=>1)).det
    rw [RingHom.map_det,reciprocalMapRow]
  rw [hm]
  simp only [hrow]
  field_simp [hr] <;> ring

theorem starWheelBorder_det (A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) :
    (starWheelBorder A).det=(1+3*Polynomial.X)*A.det-
      Polynomial.X^2*∑ i, (A.updateRow i (fun _=>1)).det := by
  apply Polynomial.eq_of_infinite_eval_eq
  have H : Set.Infinite (({(-1/3:ℂ)} : Set ℂ)ᶜ) := (Set.toFinite _).infinite_compl
  apply H.mono
  intro r hr
  have h : 1+3*r≠0 := by
    intro e
    apply hr
    simp only [Set.mem_singleton_iff]
    linear_combination (1/3:ℂ)*e
  change (starWheelBorder A).det.eval r=_
  rw [starWheelBorder_eval_det A r h]
  simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_pow,Polynomial.eval_finsetSum]

theorem starWheelBorder_original_gap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    (starWheelBorder (starDegreeBase v 0)).det-
      (starWheelBorder (starDegreeBase v θ)).det=starDegreeGap v θ := by
  rw [starWheelBorder_det,starWheelBorder_det]
  unfold starDegreeGap
  dsimp only
  ring
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelPrincipalV1 exact Git blob 51d8f3f48aa1e7e64391c2184c4e296c779847f3. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starWheelFirstOrder (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    Matrix (Fin 6 ⊕ Fin 1) (Fin 6 ⊕ Fin 1) ℂ :=
  Matrix.fromBlocks (starFirstOrderMatrix v θ)
    (Matrix.of fun _ _=>1) (Matrix.of fun _ _=>1) (Matrix.of fun _ _=>3)

noncomputable def starWheelSeven (v : Fin 16→ℝ) (θ : Fin 6→ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  (starWheelFirstOrder v θ).submatrix (finSumFinEquiv : Fin 6⊕Fin 1≃Fin 7).symm
    (finSumFinEquiv : Fin 6⊕Fin 1≃Fin 7).symm

lemma starWheelBorder_firstOrder (v : Fin 16→ℝ) (θ : Fin 6→ℝ) :
    starWheelBorder (starDegreeBase v θ)=1+(Polynomial.X:Polynomial ℂ) • (starWheelFirstOrder v θ).map Polynomial.C := by
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · have H := congrArg (fun A : Matrix (Fin 6) (Fin 6) (Polynomial ℂ)=>A i j) (starDegreeBase_firstOrder v θ)
    by_cases h : i=j
    · simpa [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
        Matrix.one_apply,h,smul_eq_mul] using H
    · simpa [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
        Matrix.one_apply,h,smul_eq_mul] using H
  · simp [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.one_apply,smul_eq_mul]
  · simp [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.one_apply,smul_eq_mul]
  · fin_cases i <;> fin_cases j
    simp [starWheelBorder,starWheelFirstOrder,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,
      Matrix.one_apply,smul_eq_mul,Polynomial.C_ofNat] <;> ring

lemma starWheelBorder_coeff_principal (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (n : ℕ) :
    (starWheelBorder (starDegreeBase v θ)).det.coeff n =
    ∑ s ∈ (Finset.univ : Finset (Fin 7)).powersetCard n,
      ((starWheelSeven v θ).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det := by
  let e : Fin 7≃Fin 6⊕Fin 1 := (finSumFinEquiv : Fin 6⊕Fin 1≃Fin 7).symm
  have E : ((1+(Polynomial.X:Polynomial ℂ) • (starWheelFirstOrder v θ).map Polynomial.C :
      Matrix (Fin 6⊕Fin 1) (Fin 6⊕Fin 1) (Polynomial ℂ)).submatrix e e) =
      1+(Polynomial.X:Polynomial ℂ) • (starWheelSeven v θ).map Polynomial.C := by
    apply Matrix.ext
    intro i j
    change (1+(Polynomial.X:Polynomial ℂ) • (starWheelFirstOrder v θ).map Polynomial.C :
      Matrix (Fin 6⊕Fin 1) (Fin 6⊕Fin 1) (Polynomial ℂ)) (e i) (e j) = _
    by_cases hij : i=j
    · have h : e i=e j:=congrArg e hij
      simp [starWheelSeven,e,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,
        Matrix.submatrix_apply,hij,h,smul_eq_mul]
    · have h : e i≠e j := fun z=>hij (e.injective z)
      simp [starWheelSeven,e,Matrix.add_apply,Matrix.smul_apply,Matrix.map_apply,Matrix.one_apply,
        Matrix.submatrix_apply,hij,h,smul_eq_mul]
  rw [starWheelBorder_firstOrder,←Matrix.det_submatrix_equiv_self e,E,Matrix.coeff_det_one_add_X_smul_eq_sum_minors]

theorem starWheel_original_coeff_of_principal_compare (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (n : ℕ)
    (h : ∀ s ∈ (Finset.univ : Finset (Fin 7)).powersetCard n,
      (((starWheelSeven v θ).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det).re≤
      (((starWheelSeven v 0).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det).re) :
    0≤((starDegreeGap v θ).coeff n).re := by
  rw [←starWheelBorder_original_gap,Polynomial.coeff_sub,Complex.sub_re,
    starWheelBorder_coeff_principal,starWheelBorder_coeff_principal,Complex.re_sum,Complex.re_sum]
  exact sub_nonneg.mpr (Finset.sum_le_sum h)
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelGapTermV1 exact Git blob 1a7f858eb5108d2a1877e8ada78854f33a768102. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent
noncomputable def starWheelGapTerm (c a : ℝ) : ℂ := (c:ℂ)*(2-phase a-phase (-a))
lemma starWheelGapTerm_re (c a : ℝ) : (starWheelGapTerm c a).re=2*c*rgap a := by
  unfold starWheelGapTerm
  rw [phase_gap]
  simp [Complex.mul_re]
  ring
lemma starWheelGapTerm_nonneg (c a : ℝ) (hc : 0≤c) :
    0≤(starWheelGapTerm c a).re := by
  rw [starWheelGapTerm_re]
  exact mul_nonneg (mul_nonneg (by norm_num) hc) (rgap_nonneg a)

lemma starWheelDebt_two_paid (d c₁ c₂ u v : ℝ) (hd : 0≤d)
    (h₁ : 2*d≤c₁) (h₂ : 2*d≤c₂) :
    0≤2*c₁*rgap u+2*c₂*rgap v-2*d*rgap (u+v) := by
  have H := star_gap_two 1 1 u v (by norm_num) (by norm_num)
  norm_num at H
  have H0 := mul_le_mul_of_nonneg_left H hd
  have H1 := mul_le_mul_of_nonneg_right h₁ (rgap_nonneg u)
  have H2 := mul_le_mul_of_nonneg_right h₂ (rgap_nonneg v)
  linarith
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelSevenEntriesV1 exact Git blob fdda2da4076f4b5fc5087ffe958d8ccbd2227124. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
noncomputable def starWheelSevenExplicit (v : Fin 16→ℝ) (φ : Fin 6→ℝ) : Matrix (Fin 7) (Fin 7) ℂ :=
  !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0, 1;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, 0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 1, 1, 3]
lemma starWheelSeven_eq_explicit (v : Fin 16→ℝ) (φ : Fin 6→ℝ) :
    starWheelSeven v φ=starWheelSevenExplicit v φ := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first
  | rfl
  | change 1+((v 1:ℂ)+(v 12:ℂ))=1+(v 1:ℂ)+(v 12:ℂ); ring
  | change 1+((v 2:ℂ)+(v 10:ℂ))=1+(v 2:ℂ)+(v 10:ℂ); ring
  | change 1+((v 3:ℂ)+(v 10:ℂ))=1+(v 3:ℂ)+(v 10:ℂ); ring
  | change 1+((v 4:ℂ)+(v 11:ℂ))=1+(v 4:ℂ)+(v 11:ℂ); ring
  | change 1+((v 5:ℂ)+(v 11:ℂ))=1+(v 5:ℂ)+(v 11:ℂ); ring
  | change 1+((v 6:ℂ)+(v 12:ℂ))=1+(v 6:ℂ)+(v 12:ℂ); ring
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01234V1 exact Git blob 4229fa827b8c3223c07313aacd3ed1bc8c4a2697. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01234 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,2,3,4]
  let e : Fin 5≃({0,1,2,3,4}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 0;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3);
    0, 0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ)]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,4}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  let Q0 : ℂ := ((-1)*((v 7:ℂ))^2*(((-1)*(v 10:ℂ))+((-1)*(v 11:ℂ))+((-1)*(v 3:ℂ))+((-1)*(v 4:ℂ))+((-1)*((v 11:ℂ))^2)+((-1)*(v 10:ℂ)*(v 4:ℂ))+((-1)*(v 10:ℂ)*(v 5:ℂ))+((-1)*(v 10:ℂ)*((v 11:ℂ))^2)+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 3:ℂ)*(v 4:ℂ))+((-1)*(v 3:ℂ)*(v 5:ℂ))+((-1)*(v 3:ℂ)*((v 11:ℂ))^2)+((-1)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 8:ℂ)*phase (θ 2))+((-2)*(v 10:ℂ)*(v 11:ℂ))+((-2)*(v 11:ℂ)*(v 3:ℂ))+(phase (-(θ 2))*phase (θ 2)*((v 8:ℂ))^2)+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((-1)*(v 10:ℂ)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 10:ℂ)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 10:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 11:ℂ)*(v 3:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 3:ℂ)*(v 5:ℂ))+((-1)*(v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 11:ℂ)*(v 8:ℂ)*phase (θ 2))+((-1)*(v 3:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 5:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 5:ℂ)*(v 8:ℂ)*phase (θ 2))+((v 10:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((v 11:ℂ)*phase (-(θ 2))*phase (θ 2)*((v 8:ℂ))^2)+((v 3:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((v 5:ℂ)*phase (-(θ 2))*phase (θ 2)*((v 8:ℂ))^2)))
  let Q1 : ℂ := ((-1)*((v 10:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*((-1)+((-1)*(v 4:ℂ))+((-1)*(v 5:ℂ))+((-1)*((v 11:ℂ))^2)+((-2)*(v 11:ℂ))+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 5:ℂ))+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q2 : ℂ := (((v 8:ℂ))^2*(1+(v 11:ℂ)+(v 5:ℂ))*((v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 2:ℂ)+((-1)*((v 7:ℂ))^2)+((v 1:ℂ)*(v 10:ℂ))+((v 1:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 12:ℂ))+((v 12:ℂ)*(v 2:ℂ))+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))))
  let Q3 : ℂ := (((v 11:ℂ))^2*((v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 2:ℂ)+((-1)*((v 7:ℂ))^2)+((v 1:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 3:ℂ))+((v 12:ℂ)*(v 2:ℂ))+((v 12:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ))+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))+((-1)*(v 10:ℂ)*((v 7:ℂ))^2)+((-1)*(v 3:ℂ)*((v 7:ℂ))^2)+(2*(v 1:ℂ)*(v 10:ℂ))+(2*(v 10:ℂ)*(v 12:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 3:ℂ))+((v 1:ℂ)*(v 2:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 12:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 12:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 10:ℂ)*(v 7:ℂ)*phase (θ 0))+((v 12:ℂ)*(v 2:ℂ)*(v 3:ℂ))+((v 3:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 3:ℂ)*(v 7:ℂ)*phase (θ 0))))
  let Q6 : ℂ := ((-1)*(v 8:ℂ)*(1+(v 11:ℂ)+(v 5:ℂ))*((-2)+phase (-(θ 2))+phase (θ 2)))
  let Q7 : ℂ := ((-1)*(v 7:ℂ)*(1+(v 11:ℂ)+(v 5:ℂ))*((-2)+phase (-(θ 0))+phase (θ 0)))
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 8)*(1+(v 11)+(v 5))*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((θ 2))
    +starWheelGapTerm (((v 7)*(v 8)*(1+(v 11)+(v 5)))) ((θ 0)+(-(θ 2)))
    +starWheelGapTerm (((v 7)*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 4))+((v 10)*(v 5))+((v 11)*(v 14))+((v 11)*(v 4))+((v 11)*(v 5))+((v 14)*(v 5))+((v 3)*(v 5))+((v 4)*(v 5))+(2*(v 10)*(v 11))+(2*(v 11)*(v 3))+((v 10)*(v 11)*(v 4))+((v 10)*(v 11)*(v 5))+((v 10)*(v 4)*(v 5))+((v 11)*(v 3)*(v 5))))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 8)*(1+(v 11)+(v 5)))) ((θ 0)+(θ 2))
    +Q0*(phase (θ 0)*phase (-(θ 0))-1)
    +Q1*(phase (θ 1)*phase (-(θ 1))-1)
    +Q2*(phase (θ 2)*phase (-(θ 2))-1)
    +Q3*(phase (θ 3)*phase (-(θ 3))-1)
    +Q6*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)
    +Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,Q0,Q1,Q2,Q3,Q6,Q7,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simp only [R0,R1,R2,R3,R6,R7,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 8)*(1+(v 11)+(v 5))*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 7)*(v 8)*(1+(v 11)+(v 5))))*rgap ((θ 0)+(-(θ 2))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 7)*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 4))+((v 10)*(v 5))+((v 11)*(v 14))+((v 11)*(v 4))+((v 11)*(v 5))+((v 14)*(v 5))+((v 3)*(v 5))+((v 4)*(v 5))+(2*(v 10)*(v 11))+(2*(v 11)*(v 3))+((v 10)*(v 11)*(v 4))+((v 10)*(v 11)*(v 5))+((v 10)*(v 4)*(v 5))+((v 11)*(v 3)*(v 5)))))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 8)*(1+(v 11)+(v 5))))*rgap ((θ 0)+(θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01235V1 exact Git blob d88160977cbfd9cbeb72aa89504576a9d8147b97. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01235 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,2,3,5]
  let e : Fin 5≃({0,1,2,3,5}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, (v 12:ℂ)*phase (-(φ 5));
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), 0;
    (v 12:ℂ)*phase (φ 5), 0, 0, 0, 1+(v 6:ℂ)+(v 12:ℂ)]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,5}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  let Q0 : ℂ := ((-1)*((v 7:ℂ))^2*(1+(v 12:ℂ)+(v 6:ℂ))*(((-1)*(v 10:ℂ))+((-1)*(v 11:ℂ))+((-1)*(v 3:ℂ))+((-1)*(v 4:ℂ))+((-1)*(v 10:ℂ)*(v 11:ℂ))+((-1)*(v 10:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 3:ℂ))+((-1)*(v 3:ℂ)*(v 4:ℂ))+((-1)*(v 8:ℂ)*phase (-(θ 2)))+((-1)*(v 8:ℂ)*phase (θ 2))+(phase (-(θ 2))*phase (θ 2)*((v 8:ℂ))^2)))
  let Q1 : ℂ := ((-1)*((v 10:ℂ))^2*(1+(v 11:ℂ)+(v 4:ℂ))*((-1)+((-1)*(v 1:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 12:ℂ))^2)+((-2)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 6:ℂ))+(phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)))
  let Q2 : ℂ := (((v 8:ℂ))^2*((v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 2:ℂ)+((v 12:ℂ))^2+((-1)*((v 7:ℂ))^2)+((v 1:ℂ)*(v 10:ℂ))+((v 1:ℂ)*(v 12:ℂ))+((v 1:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 6:ℂ))+((v 10:ℂ)*(v 6:ℂ))+((v 10:ℂ)*((v 12:ℂ))^2)+((v 12:ℂ)*(v 6:ℂ))+((v 2:ℂ)*(v 6:ℂ))+((v 2:ℂ)*((v 12:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))+((-1)*(v 12:ℂ)*((v 7:ℂ))^2)+((-1)*(v 6:ℂ)*((v 7:ℂ))^2)+(2*(v 10:ℂ)*(v 12:ℂ))+(2*(v 12:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 12:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 6:ℂ))+((v 1:ℂ)*(v 12:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 2:ℂ)*(v 6:ℂ))+((v 10:ℂ)*(v 12:ℂ)*(v 6:ℂ))+((v 12:ℂ)*(v 2:ℂ)*(v 6:ℂ))+((v 12:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 12:ℂ)*(v 7:ℂ)*phase (θ 0))+((v 6:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 6:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((-1)*(v 10:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((-1)*(v 2:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)))
  let Q5 : ℂ := (((v 12:ℂ))^2*((v 10:ℂ)+(v 11:ℂ)+(v 3:ℂ)+(v 4:ℂ)+((-1)*((v 8:ℂ))^2)+((v 10:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 3:ℂ))+((v 11:ℂ)*(v 2:ℂ))+((v 11:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 4:ℂ))+((v 3:ℂ)*(v 4:ℂ))+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))+((-1)*(v 10:ℂ)*((v 8:ℂ))^2)+((-1)*(v 2:ℂ)*((v 8:ℂ))^2)+(2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 10:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 2:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 3:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 10:ℂ)*(v 8:ℂ)*phase (θ 2))+((v 11:ℂ)*(v 2:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ)*(v 4:ℂ))+((v 2:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 2:ℂ)*(v 8:ℂ)*phase (θ 2))))
  let Q6 : ℂ := ((-1)*(v 8:ℂ)*(1+(v 12:ℂ)+(v 6:ℂ))*((-2)+phase (-(θ 2))+phase (θ 2)))
  let Q7 : ℂ := ((-1)*(v 7:ℂ)*(1+(v 12:ℂ)+(v 6:ℂ))*((-2)+phase (-(θ 0))+phase (θ 0)))
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 8)*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 10))+((v 1)*(v 12))+((v 1)*(v 6))+((v 10)*(v 6))+((v 12)*(v 13))+((v 12)*(v 6))+((v 13)*(v 6))+((v 2)*(v 6))+(2*(v 10)*(v 12))+(2*(v 12)*(v 2))+((v 1)*(v 10)*(v 12))+((v 1)*(v 10)*(v 6))+((v 10)*(v 12)*(v 6))+((v 12)*(v 2)*(v 6))))) ((θ 2))
    +starWheelGapTerm (((v 7)*(v 8)*(1+(v 12)+(v 6)))) ((θ 0)+(-(θ 2)))
    +starWheelGapTerm (((v 7)*(1+(v 12)+(v 6))*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 8)*(1+(v 12)+(v 6)))) ((θ 0)+(θ 2))
    +Q0*(phase (θ 0)*phase (-(θ 0))-1)
    +Q1*(phase (θ 1)*phase (-(θ 1))-1)
    +Q2*(phase (θ 2)*phase (-(θ 2))-1)
    +Q5*(phase (θ 5)*phase (-(θ 5))-1)
    +Q6*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)
    +Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,Q0,Q1,Q2,Q5,Q6,Q7,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simp only [R0,R1,R2,R5,R6,R7,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 8)*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 10))+((v 1)*(v 12))+((v 1)*(v 6))+((v 10)*(v 6))+((v 12)*(v 13))+((v 12)*(v 6))+((v 13)*(v 6))+((v 2)*(v 6))+(2*(v 10)*(v 12))+(2*(v 12)*(v 2))+((v 1)*(v 10)*(v 12))+((v 1)*(v 10)*(v 6))+((v 10)*(v 12)*(v 6))+((v 12)*(v 2)*(v 6)))))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 7)*(v 8)*(1+(v 12)+(v 6))))*rgap ((θ 0)+(-(θ 2))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 7)*(1+(v 12)+(v 6))*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 8)*(1+(v 12)+(v 6))))*rgap ((θ 0)+(θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01236V1 exact Git blob ed23d5bd6c041822362dcdd881923c7062d9d23d. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01236 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,2,3,6]
  let e : Fin 5≃({0,1,2,3,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 1;
    0, 0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,3,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm ((2*(v 8)*(v 13))+((v 8)*(v 12))+((v 8)*(v 10))+(2*(v 8)*(v 10)*(v 12))+((v 2)*(v 8))+(2*(v 2)*(v 8)*(v 12))+((v 1)*(v 8))+(2*(v 1)*(v 8)*(v 10))) ((θ 2))
    +starWheelGapTerm (((v 10)*(v 11)*(v 12))+((v 4)*(v 10)*(v 12))+((v 1)*(v 10)*(v 11))+((v 1)*(v 4)*(v 10))) ((θ 1))
    +starWheelGapTerm (((v 8)*(v 10)*(v 12))+((v 1)*(v 8)*(v 10))) ((θ 1)+(θ 2))
    +starWheelGapTerm (((v 7)*(v 8))) ((θ 0)+(-(θ 2)))
    +starWheelGapTerm ((2*(v 7)*(v 14))+((v 7)*(v 11))+((v 7)*(v 10))+(2*(v 7)*(v 10)*(v 11))+((v 4)*(v 7))+(2*(v 4)*(v 7)*(v 10))+((v 3)*(v 7))+(2*(v 3)*(v 7)*(v 11))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 8))) ((θ 0)+(θ 2))
    +starWheelGapTerm (((v 7)*(v 10)*(v 11))+((v 4)*(v 7)*(v 10))) ((θ 0)+(θ 1))
    +starWheelGapTerm (((v 7)*(v 8)*(v 10))) ((θ 0)+(θ 1)+(θ 2))
    +((2*((v 7:ℂ))^2*(v 11:ℂ))+(2*((v 7:ℂ))^2*(v 10:ℂ))+(3*((v 7:ℂ))^2*(v 10:ℂ)*(v 11:ℂ))+(2*((v 7:ℂ))^2*(v 8:ℂ)*phase (-(θ 2)))+(2*((v 7:ℂ))^2*(v 8:ℂ)*phase (θ 2))-(3*((v 7:ℂ))^2*((v 8:ℂ))^2*phase (θ 2)*phase (-(θ 2)))+(2*(v 4:ℂ)*((v 7:ℂ))^2)+(3*(v 4:ℂ)*((v 7:ℂ))^2*(v 10:ℂ))+(2*(v 3:ℂ)*((v 7:ℂ))^2)+(3*(v 3:ℂ)*((v 7:ℂ))^2*(v 11:ℂ))+(3*(v 3:ℂ)*(v 4:ℂ)*((v 7:ℂ))^2))*(phase (θ 0)*phase (-(θ 0))-1)
    +((((v 10:ℂ))^2)+(2*((v 10:ℂ))^2*(v 12:ℂ))+(2*((v 10:ℂ))^2*(v 11:ℂ))+(3*((v 10:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*(v 4:ℂ)*((v 10:ℂ))^2)+(3*(v 4:ℂ)*((v 10:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 10:ℂ))^2)+(3*(v 1:ℂ)*((v 10:ℂ))^2*(v 11:ℂ))+(3*(v 1:ℂ)*(v 4:ℂ)*((v 10:ℂ))^2))*(phase (θ 1)*phase (-(θ 1))-1)
    +((2*((v 8:ℂ))^2*(v 12:ℂ))+(2*((v 8:ℂ))^2*(v 10:ℂ))+(3*((v 8:ℂ))^2*(v 10:ℂ)*(v 12:ℂ))+(2*(v 7:ℂ)*((v 8:ℂ))^2*phase (-(θ 0)))+(2*(v 7:ℂ)*((v 8:ℂ))^2*phase (θ 0))-(3*((v 7:ℂ))^2*((v 8:ℂ))^2)+(2*(v 2:ℂ)*((v 8:ℂ))^2)+(3*(v 2:ℂ)*((v 8:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 8:ℂ))^2)+(3*(v 1:ℂ)*((v 8:ℂ))^2*(v 10:ℂ))+(3*(v 1:ℂ)*(v 2:ℂ)*((v 8:ℂ))^2))*(phase (θ 2)*phase (-(θ 2))-1)
    +((4*(v 8:ℂ))-(2*(v 8:ℂ)*phase (-(θ 2)))-(2*(v 8:ℂ)*phase (θ 2)))*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)
    +((4*(v 7:ℂ))-(2*(v 7:ℂ)*phase (-(θ 0)))-(2*(v 7:ℂ)*phase (θ 0)))*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simp only [R0,R1,R2,R6,R7,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*((2*(v 8)*(v 13))+((v 8)*(v 12))+((v 8)*(v 10))+(2*(v 8)*(v 10)*(v 12))+((v 2)*(v 8))+(2*(v 2)*(v 8)*(v 12))+((v 1)*(v 8))+(2*(v 1)*(v 8)*(v 10)))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 10)*(v 11)*(v 12))+((v 4)*(v 10)*(v 12))+((v 1)*(v 10)*(v 11))+((v 1)*(v 4)*(v 10)))*rgap ((θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 8)*(v 10)*(v 12))+((v 1)*(v 8)*(v 10)))*rgap ((θ 1)+(θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 8)))*rgap ((θ 0)+(-(θ 2))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p4 : 0≤ 2*((2*(v 7)*(v 14))+((v 7)*(v 11))+((v 7)*(v 10))+(2*(v 7)*(v 10)*(v 11))+((v 4)*(v 7))+(2*(v 4)*(v 7)*(v 10))+((v 3)*(v 7))+(2*(v 3)*(v 7)*(v 11)))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p5 : 0≤ 2*(((v 7)*(v 8)))*rgap ((θ 0)+(θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p6 : 0≤ 2*(((v 7)*(v 10)*(v 11))+((v 4)*(v 7)*(v 10)))*rgap ((θ 0)+(θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p7 : 0≤ 2*(((v 7)*(v 8)*(v 10)))*rgap ((θ 0)+(θ 1)+(θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01245V1 exact Git blob 514002cac5d797a06dbb5f4cc76e7549419b21b4. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01245 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,2,4,5]
  let e : Fin 5≃({0,1,2,4,5}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, (v 12:ℂ)*phase (-(φ 5));
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 0, 0;
    0, 0, 0, 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4);
    (v 12:ℂ)*phase (φ 5), 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ)]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,4,5}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  let Q0 : ℂ := ((-1)*((v 7:ℂ))^2*(1+(v 10:ℂ)+(v 3:ℂ))*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ))+((-1)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)))
  let Q1 : ℂ := ((-1)*((v 10:ℂ))^2*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 12:ℂ))^2)+((-1)*(v 1:ℂ)*(v 11:ℂ))+((-1)*(v 1:ℂ)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 5:ℂ))+((-1)*(v 1:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*((v 12:ℂ))^2)+((-1)*(v 12:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*((v 12:ℂ))^2)+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+((-2)*(v 11:ℂ)*(v 12:ℂ))+((-2)*(v 12:ℂ)*(v 5:ℂ))+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+(phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((-1)*(v 1:ℂ)*(v 11:ℂ)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 1:ℂ)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 1:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 1:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 1:ℂ)*(v 9:ℂ)*phase (θ 4))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 12:ℂ)*(v 9:ℂ)*phase (θ 4))+((v 1:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 11:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((v 12:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 5:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)))
  let Q4 : ℂ := (((v 9:ℂ))^2*((v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 2:ℂ)+((-1)*((v 7:ℂ))^2)+((v 1:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 3:ℂ))+((v 12:ℂ)*(v 2:ℂ))+((v 12:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ))+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))+((-1)*(v 10:ℂ)*((v 7:ℂ))^2)+((-1)*(v 3:ℂ)*((v 7:ℂ))^2)+(2*(v 1:ℂ)*(v 10:ℂ))+(2*(v 10:ℂ)*(v 12:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 3:ℂ))+((v 1:ℂ)*(v 2:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 12:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 12:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 10:ℂ)*(v 7:ℂ)*phase (θ 0))+((v 12:ℂ)*(v 2:ℂ)*(v 3:ℂ))+((v 3:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 3:ℂ)*(v 7:ℂ)*phase (θ 0))))
  let Q5 : ℂ := (((v 12:ℂ))^2*(1+(v 11:ℂ)+(v 5:ℂ))*(1+(v 2:ℂ)+(v 3:ℂ)+(2*(v 10:ℂ))+((v 10:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ))))
  let Q6 : ℂ := ((-1)*(v 9:ℂ)*(1+(v 10:ℂ)+(v 3:ℂ))*((-2)+phase (-(θ 4))+phase (θ 4)))
  let Q8 : ℂ := ((-1)*(v 7:ℂ)*(1+(v 10:ℂ)+(v 3:ℂ))*((-2)+phase (-(θ 0))+phase (θ 0)))
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 9)*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 3))+((v 10)*(v 13))+((v 10)*(v 2))+((v 10)*(v 3))+((v 12)*(v 2))+((v 12)*(v 3))+((v 13)*(v 3))+((v 2)*(v 3))+(2*(v 1)*(v 10))+(2*(v 10)*(v 12))+((v 1)*(v 10)*(v 3))+((v 10)*(v 12)*(v 2))+((v 10)*(v 12)*(v 3))+((v 12)*(v 2)*(v 3))))) ((θ 4))
    +starWheelGapTerm (((v 7)*(v 9)*(1+(v 10)+(v 3)))) ((θ 0)+(-(θ 4)))
    +starWheelGapTerm (((v 7)*(1+(v 10)+(v 3))*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5))))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 9)*(1+(v 10)+(v 3)))) ((θ 0)+(θ 4))
    +Q0*(phase (θ 0)*phase (-(θ 0))-1)
    +Q1*(phase (θ 1)*phase (-(θ 1))-1)
    +Q4*(phase (θ 4)*phase (-(θ 4))-1)
    +Q5*(phase (θ 5)*phase (-(θ 5))-1)
    +Q6*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)
    +Q8*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,Q0,Q1,Q4,Q5,Q6,Q8,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simp only [R0,R1,R4,R5,R6,R8,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 9)*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 3))+((v 10)*(v 13))+((v 10)*(v 2))+((v 10)*(v 3))+((v 12)*(v 2))+((v 12)*(v 3))+((v 13)*(v 3))+((v 2)*(v 3))+(2*(v 1)*(v 10))+(2*(v 10)*(v 12))+((v 1)*(v 10)*(v 3))+((v 10)*(v 12)*(v 2))+((v 10)*(v 12)*(v 3))+((v 12)*(v 2)*(v 3)))))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 7)*(v 9)*(1+(v 10)+(v 3))))*rgap ((θ 0)+(-(θ 4))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 7)*(1+(v 10)+(v 3))*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5)))))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 9)*(1+(v 10)+(v 3))))*rgap ((θ 0)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01246V1 exact Git blob 816f5bc57e2fa60124072f4524ec7d6de7b7bb96. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01246 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,2,4,6]
  let e : Fin 5≃({0,1,2,4,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 0, 1;
    0, 0, 0, 1+(v 5:ℂ)+(v 11:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,4,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 10)*(v 12))+((v 10)*(v 11)*(v 12))+((v 5)*(v 10)*(v 12))+((v 1)*(v 10))+((v 1)*(v 10)*(v 11))+((v 1)*(v 5)*(v 10))) ((θ 1))
    +starWheelGapTerm (((v 7)*(v 11))+((v 7)*(v 10))+(2*(v 7)*(v 10)*(v 11))+((v 5)*(v 7))+(2*(v 5)*(v 7)*(v 10))+((v 3)*(v 7))+(2*(v 3)*(v 7)*(v 11))+(2*(v 3)*(v 5)*(v 7))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 10))+((v 7)*(v 10)*(v 11))+((v 5)*(v 7)*(v 10))) ((θ 0)+(θ 1))
    +((((v 7:ℂ))^2)+(2*((v 7:ℂ))^2*(v 11:ℂ))+(2*((v 7:ℂ))^2*(v 10:ℂ))+(3*((v 7:ℂ))^2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 5:ℂ)*((v 7:ℂ))^2)+(3*(v 5:ℂ)*((v 7:ℂ))^2*(v 10:ℂ))+(2*(v 3:ℂ)*((v 7:ℂ))^2)+(3*(v 3:ℂ)*((v 7:ℂ))^2*(v 11:ℂ))+(3*(v 3:ℂ)*(v 5:ℂ)*((v 7:ℂ))^2))*(phase (θ 0)*phase (-(θ 0))-1)
    +((((v 10:ℂ))^2)+(2*((v 10:ℂ))^2*(v 12:ℂ))+(2*((v 10:ℂ))^2*(v 11:ℂ))+(3*((v 10:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*(v 5:ℂ)*((v 10:ℂ))^2)+(3*(v 5:ℂ)*((v 10:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 10:ℂ))^2)+(3*(v 1:ℂ)*((v 10:ℂ))^2*(v 11:ℂ))+(3*(v 1:ℂ)*(v 5:ℂ)*((v 10:ℂ))^2))*(phase (θ 1)*phase (-(θ 1))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  simp only [R0,R1,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 10)*(v 12))+((v 10)*(v 11)*(v 12))+((v 5)*(v 10)*(v 12))+((v 1)*(v 10))+((v 1)*(v 10)*(v 11))+((v 1)*(v 5)*(v 10)))*rgap ((θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 7)*(v 11))+((v 7)*(v 10))+(2*(v 7)*(v 10)*(v 11))+((v 5)*(v 7))+(2*(v 5)*(v 7)*(v 10))+((v 3)*(v 7))+(2*(v 3)*(v 7)*(v 11))+(2*(v 3)*(v 5)*(v 7)))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 7)*(v 10))+((v 7)*(v 10)*(v 11))+((v 5)*(v 7)*(v 10)))*rgap ((θ 0)+(θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01256V1 exact Git blob 67369fe9a3531d9a85c6edb55712c1fcb8edb14d. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01256 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,2,5,6]
  let e : Fin 5≃({0,1,2,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 1;
    0, (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 0, 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,2,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 10)*(v 12))+((v 3)*(v 10)*(v 12))+((v 2)*(v 12))+((v 2)*(v 10)*(v 12))+((v 2)*(v 3)*(v 12))) ((θ 5))
    +starWheelGapTerm (((v 10)*(v 12))+((v 6)*(v 10)*(v 12))+((v 1)*(v 10))+((v 1)*(v 10)*(v 12))+((v 1)*(v 6)*(v 10))) ((θ 1))
    +starWheelGapTerm (((v 10)*(v 12))) ((θ 1)+(θ 5))
    +starWheelGapTerm (((v 7)*(v 12))+((v 7)*(v 10))+(2*(v 7)*(v 10)*(v 12))+((v 6)*(v 7))+(2*(v 6)*(v 7)*(v 10))+((v 3)*(v 7))+(2*(v 3)*(v 7)*(v 12))+(2*(v 3)*(v 6)*(v 7))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 12))+((v 7)*(v 10)*(v 12))+((v 3)*(v 7)*(v 12))) ((θ 0)+(θ 5))
    +starWheelGapTerm (((v 7)*(v 10))+((v 7)*(v 10)*(v 12))+((v 6)*(v 7)*(v 10))) ((θ 0)+(θ 1))
    +starWheelGapTerm (-((v 7)*(v 10)*(v 12))) ((θ 0)+(θ 1)+(θ 5))
    +((((v 7:ℂ))^2)+(2*((v 7:ℂ))^2*(v 12:ℂ))+(2*((v 7:ℂ))^2*(v 10:ℂ))+(3*((v 7:ℂ))^2*(v 10:ℂ)*(v 12:ℂ))+(2*(v 6:ℂ)*((v 7:ℂ))^2)+(3*(v 6:ℂ)*((v 7:ℂ))^2*(v 10:ℂ))+(2*(v 3:ℂ)*((v 7:ℂ))^2)+(3*(v 3:ℂ)*((v 7:ℂ))^2*(v 12:ℂ))+(3*(v 3:ℂ)*(v 6:ℂ)*((v 7:ℂ))^2))*(phase (θ 0)*phase (-(θ 0))-1)
    +((((v 10:ℂ))^2)+(4*((v 10:ℂ))^2*(v 12:ℂ))+(((v 10:ℂ))^2*(v 12:ℂ)*phase (-(θ 5)))+(((v 10:ℂ))^2*(v 12:ℂ)*phase (θ 5))+(3*((v 10:ℂ))^2*((v 12:ℂ))^2)-(3*((v 10:ℂ))^2*((v 12:ℂ))^2*phase (θ 5)*phase (-(θ 5)))+(2*(v 6:ℂ)*((v 10:ℂ))^2)+(3*(v 6:ℂ)*((v 10:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 10:ℂ))^2)+(3*(v 1:ℂ)*((v 10:ℂ))^2*(v 12:ℂ))+(3*(v 1:ℂ)*(v 6:ℂ)*((v 10:ℂ))^2))*(phase (θ 1)*phase (-(θ 1))-1)
    +((((v 12:ℂ))^2)+(4*(v 10:ℂ)*((v 12:ℂ))^2)+((v 10:ℂ)*((v 12:ℂ))^2*phase (-(θ 1)))+((v 10:ℂ)*((v 12:ℂ))^2*phase (θ 1))+(2*(v 3:ℂ)*((v 12:ℂ))^2)+(3*(v 3:ℂ)*(v 10:ℂ)*((v 12:ℂ))^2)+(2*(v 2:ℂ)*((v 12:ℂ))^2)+(3*(v 2:ℂ)*(v 10:ℂ)*((v 12:ℂ))^2)+(3*(v 2:ℂ)*(v 3:ℂ)*((v 12:ℂ))^2))*(phase (θ 5)*phase (-(θ 5))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  simp only [R0,R1,R5,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have hd : 0≤ v 7*v 12*v 10 := by positivity
  have P1 : 0≤ (((v 3)*(v 7)*(v 12))) := by positivity
  have P2 : 0≤ (((v 6)*(v 10)*(v 12))+((v 1)*(v 10))+((v 1)*(v 10)*(v 12))+((v 1)*(v 6)*(v 10))) := by positivity
  have P3 := mul_nonneg (mul_nonneg (hv 7) (hv 12)) (show 0≤1-v 10 from by linarith [h10])
  have P4 := mul_nonneg (mul_nonneg (hv 12) (hv 10)) (show 0≤1-2*v 7 from by linarith [h7])
  have hc1 : 2*(v 7*v 12*v 10)≤(((v 7)*(v 12))+((v 7)*(v 10)*(v 12))+((v 3)*(v 7)*(v 12))) := by nlinarith only [P1,P3]
  have hc2 : 2*(v 7*v 12*v 10)≤(((v 10)*(v 12))+((v 6)*(v 10)*(v 12))+((v 1)*(v 10))+((v 1)*(v 10)*(v 12))+((v 1)*(v 6)*(v 10))) := by nlinarith only [P2,P4]
  have pay := starWheelDebt_two_paid (v 7*v 12*v 10) (((v 7)*(v 12))+((v 7)*(v 10)*(v 12))+((v 3)*(v 7)*(v 12))) (((v 10)*(v 12))+((v 6)*(v 10)*(v 12))+((v 1)*(v 10))+((v 1)*(v 10)*(v 12))+((v 1)*(v 6)*(v 10))) ((θ 0)+(θ 5)) ((θ 1)) hd hc1 hc2
  have ha : ((θ 0)+(θ 5))+((θ 1))=((θ 0)+(θ 1)+(θ 5)) := by ring
  rw [ha] at pay
  have p0 : 0≤ 2*(((v 10)*(v 12))+((v 3)*(v 10)*(v 12))+((v 2)*(v 12))+((v 2)*(v 10)*(v 12))+((v 2)*(v 3)*(v 12)))*rgap ((θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 10)*(v 12)))*rgap ((θ 1)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 12))+((v 7)*(v 10))+(2*(v 7)*(v 10)*(v 12))+((v 6)*(v 7))+(2*(v 6)*(v 7)*(v 10))+((v 3)*(v 7))+(2*(v 3)*(v 7)*(v 12))+(2*(v 3)*(v 6)*(v 7)))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p5 : 0≤ 2*(((v 7)*(v 10))+((v 7)*(v 10)*(v 12))+((v 6)*(v 7)*(v 10)))*rgap ((θ 0)+(θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [pay,p0,p2,p3,p5]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01345V1 exact Git blob 2ca32d4fa1fe6db7c10c4b967a21ff0866fbc5a9. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01345 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,3,4,5]
  let e : Fin 5≃({0,1,3,4,5}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, (v 12:ℂ)*phase (-(φ 5));
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), 0, 0, 0;
    0, 0, 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4);
    (v 12:ℂ)*phase (φ 5), 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ)]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,3,4,5}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  let Q0 : ℂ := ((-1)*((v 7:ℂ))^2*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 11:ℂ))^2)+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*((v 11:ℂ))^2)+((-1)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 6:ℂ)*((v 11:ℂ))^2)+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+((-2)*(v 11:ℂ)*(v 12:ℂ))+((-2)*(v 11:ℂ)*(v 6:ℂ))+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 11:ℂ)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (θ 4))+((-1)*(v 12:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (θ 4))+((v 11:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 12:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((v 4:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 6:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q3 : ℂ := (((v 11:ℂ))^2*((v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 2:ℂ)+((v 12:ℂ))^2+((-1)*((v 7:ℂ))^2)+((v 1:ℂ)*(v 10:ℂ))+((v 1:ℂ)*(v 12:ℂ))+((v 1:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 6:ℂ))+((v 10:ℂ)*(v 6:ℂ))+((v 10:ℂ)*((v 12:ℂ))^2)+((v 12:ℂ)*(v 6:ℂ))+((v 2:ℂ)*(v 6:ℂ))+((v 2:ℂ)*((v 12:ℂ))^2)+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))+((-1)*(v 12:ℂ)*((v 7:ℂ))^2)+((-1)*(v 6:ℂ)*((v 7:ℂ))^2)+(2*(v 10:ℂ)*(v 12:ℂ))+(2*(v 12:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 12:ℂ))+((v 1:ℂ)*(v 10:ℂ)*(v 6:ℂ))+((v 1:ℂ)*(v 12:ℂ)*(v 2:ℂ))+((v 1:ℂ)*(v 2:ℂ)*(v 6:ℂ))+((v 10:ℂ)*(v 12:ℂ)*(v 6:ℂ))+((v 12:ℂ)*(v 2:ℂ)*(v 6:ℂ))+((v 12:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 12:ℂ)*(v 7:ℂ)*phase (θ 0))+((v 6:ℂ)*(v 7:ℂ)*phase (-(θ 0)))+((v 6:ℂ)*(v 7:ℂ)*phase (θ 0))+((-1)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((-1)*(v 10:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((-1)*(v 2:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)))
  let Q4 : ℂ := (((v 9:ℂ))^2*(1+(v 11:ℂ)+(v 4:ℂ))*((v 1:ℂ)+(v 10:ℂ)+(v 12:ℂ)+(v 2:ℂ)+((-1)*((v 7:ℂ))^2)+((v 1:ℂ)*(v 10:ℂ))+((v 1:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 12:ℂ))+((v 12:ℂ)*(v 2:ℂ))+((v 7:ℂ)*phase (-(θ 0)))+((v 7:ℂ)*phase (θ 0))))
  let Q5 : ℂ := (((v 12:ℂ))^2*(1+(v 10:ℂ)+(v 2:ℂ))*(1+(v 4:ℂ)+(v 5:ℂ)+(2*(v 11:ℂ))+((v 11:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 5:ℂ))+((v 4:ℂ)*(v 5:ℂ))))
  let Q6 : ℂ := ((-1)*(v 9:ℂ)*(1+(v 11:ℂ)+(v 4:ℂ))*((-2)+phase (-(θ 4))+phase (θ 4)))
  let Q8 : ℂ := ((-1)*(v 7:ℂ)*(1+(v 11:ℂ)+(v 4:ℂ))*((-2)+phase (-(θ 0))+phase (θ 0)))
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 9)*(1+(v 11)+(v 4))*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2))))) ((θ 4))
    +starWheelGapTerm (((v 7)*(v 9)*(1+(v 11)+(v 4)))) ((θ 0)+(-(θ 4)))
    +starWheelGapTerm (((v 7)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 15))+((v 11)*(v 4))+((v 11)*(v 5))+((v 12)*(v 4))+((v 12)*(v 5))+((v 15)*(v 4))+((v 4)*(v 5))+((v 4)*(v 6))+(2*(v 11)*(v 12))+(2*(v 11)*(v 6))+((v 11)*(v 12)*(v 4))+((v 11)*(v 12)*(v 5))+((v 11)*(v 4)*(v 6))+((v 12)*(v 4)*(v 5))))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 9)*(1+(v 11)+(v 4)))) ((θ 0)+(θ 4))
    +Q0*(phase (θ 0)*phase (-(θ 0))-1)
    +Q3*(phase (θ 3)*phase (-(θ 3))-1)
    +Q4*(phase (θ 4)*phase (-(θ 4))-1)
    +Q5*(phase (θ 5)*phase (-(θ 5))-1)
    +Q6*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)
    +Q8*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,Q0,Q3,Q4,Q5,Q6,Q8,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simp only [R0,R3,R4,R5,R6,R8,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 9)*(1+(v 11)+(v 4))*((v 1)+(v 10)+(v 12)+(v 13)+(v 2)+((v 1)*(v 10))+((v 10)*(v 12))+((v 12)*(v 2)))))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 7)*(v 9)*(1+(v 11)+(v 4))))*rgap ((θ 0)+(-(θ 4))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 7)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 15))+((v 11)*(v 4))+((v 11)*(v 5))+((v 12)*(v 4))+((v 12)*(v 5))+((v 15)*(v 4))+((v 4)*(v 5))+((v 4)*(v 6))+(2*(v 11)*(v 12))+(2*(v 11)*(v 6))+((v 11)*(v 12)*(v 4))+((v 11)*(v 12)*(v 5))+((v 11)*(v 4)*(v 6))+((v 12)*(v 4)*(v 5)))))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 9)*(1+(v 11)+(v 4))))*rgap ((θ 0)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01346V1 exact Git blob 805672a94618ba6da5ced88d199591828dc9976a. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01346 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,3,4,6]
  let e : Fin 5≃({0,1,3,4,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, 0, 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), 0, 0, 1;
    0, 0, 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 1;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,3,4,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 11)*(v 13))+((v 11)*(v 12))+((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 2)*(v 11))+((v 2)*(v 11)*(v 12))+((v 1)*(v 11))+((v 1)*(v 10)*(v 11))) ((θ 3))
    +starWheelGapTerm (((v 7)*(v 11))) ((θ 0)+(-(θ 3)))
    +starWheelGapTerm ((2*(v 7)*(v 11))+((v 5)*(v 7))+(2*(v 5)*(v 7)*(v 11))+((v 4)*(v 7))+(2*(v 4)*(v 7)*(v 11))+(2*(v 4)*(v 5)*(v 7))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 11))) ((θ 0)+(θ 3))
    +((((v 7:ℂ))^2)+(4*((v 7:ℂ))^2*(v 11:ℂ))+(((v 7:ℂ))^2*(v 11:ℂ)*phase (-(θ 3)))+(((v 7:ℂ))^2*(v 11:ℂ)*phase (θ 3))+(3*((v 7:ℂ))^2*((v 11:ℂ))^2)-(3*((v 7:ℂ))^2*((v 11:ℂ))^2*phase (θ 3)*phase (-(θ 3)))+(2*(v 5:ℂ)*((v 7:ℂ))^2)+(3*(v 5:ℂ)*((v 7:ℂ))^2*(v 11:ℂ))+(2*(v 4:ℂ)*((v 7:ℂ))^2)+(3*(v 4:ℂ)*((v 7:ℂ))^2*(v 11:ℂ))+(3*(v 4:ℂ)*(v 5:ℂ)*((v 7:ℂ))^2))*(phase (θ 0)*phase (-(θ 0))-1)
    +((2*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 10:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 7:ℂ)*((v 11:ℂ))^2*phase (-(θ 0)))+(2*(v 7:ℂ)*((v 11:ℂ))^2*phase (θ 0))-(3*((v 7:ℂ))^2*((v 11:ℂ))^2)+(2*(v 2:ℂ)*((v 11:ℂ))^2)+(3*(v 2:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 11:ℂ))^2)+(3*(v 1:ℂ)*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 1:ℂ)*(v 2:ℂ)*((v 11:ℂ))^2))*(phase (θ 3)*phase (-(θ 3))-1)
    +((2*(v 11:ℂ))-((v 11:ℂ)*phase (-(θ 3)))-((v 11:ℂ)*phase (θ 3)))*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  simp only [R0,R3,R6,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 11)*(v 13))+((v 11)*(v 12))+((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 2)*(v 11))+((v 2)*(v 11)*(v 12))+((v 1)*(v 11))+((v 1)*(v 10)*(v 11)))*rgap ((θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 7)*(v 11)))*rgap ((θ 0)+(-(θ 3))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*((2*(v 7)*(v 11))+((v 5)*(v 7))+(2*(v 5)*(v 7)*(v 11))+((v 4)*(v 7))+(2*(v 4)*(v 7)*(v 11))+(2*(v 4)*(v 5)*(v 7)))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 11)))*rgap ((θ 0)+(θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01356V1 exact Git blob 44d8a1f55590295af620a2b5779d7cd9cc6eb045. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01356 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,3,5,6]
  let e : Fin 5≃({0,1,3,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), 0, 0, 1;
    0, 0, 1+(v 4:ℂ)+(v 11:ℂ), 0, 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,3,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 10)*(v 12))+((v 10)*(v 11)*(v 12))+((v 4)*(v 10)*(v 12))+((v 2)*(v 12))+((v 2)*(v 11)*(v 12))+((v 2)*(v 4)*(v 12))) ((θ 5))
    +starWheelGapTerm (((v 7)*(v 12))+((v 7)*(v 11))+(2*(v 7)*(v 11)*(v 12))+((v 6)*(v 7))+(2*(v 6)*(v 7)*(v 11))+((v 4)*(v 7))+(2*(v 4)*(v 7)*(v 12))+(2*(v 4)*(v 6)*(v 7))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 12))+((v 7)*(v 11)*(v 12))+((v 4)*(v 7)*(v 12))) ((θ 0)+(θ 5))
    +((((v 7:ℂ))^2)+(2*((v 7:ℂ))^2*(v 12:ℂ))+(2*((v 7:ℂ))^2*(v 11:ℂ))+(3*((v 7:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*(v 6:ℂ)*((v 7:ℂ))^2)+(3*(v 6:ℂ)*((v 7:ℂ))^2*(v 11:ℂ))+(2*(v 4:ℂ)*((v 7:ℂ))^2)+(3*(v 4:ℂ)*((v 7:ℂ))^2*(v 12:ℂ))+(3*(v 4:ℂ)*(v 6:ℂ)*((v 7:ℂ))^2))*(phase (θ 0)*phase (-(θ 0))-1)
    +((((v 12:ℂ))^2)+(2*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 10:ℂ)*((v 12:ℂ))^2)+(3*(v 10:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 4:ℂ)*((v 12:ℂ))^2)+(3*(v 4:ℂ)*(v 10:ℂ)*((v 12:ℂ))^2)+(2*(v 2:ℂ)*((v 12:ℂ))^2)+(3*(v 2:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(3*(v 2:ℂ)*(v 4:ℂ)*((v 12:ℂ))^2))*(phase (θ 5)*phase (-(θ 5))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  simp only [R0,R5,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 10)*(v 12))+((v 10)*(v 11)*(v 12))+((v 4)*(v 10)*(v 12))+((v 2)*(v 12))+((v 2)*(v 11)*(v 12))+((v 2)*(v 4)*(v 12)))*rgap ((θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 7)*(v 12))+((v 7)*(v 11))+(2*(v 7)*(v 11)*(v 12))+((v 6)*(v 7))+(2*(v 6)*(v 7)*(v 11))+((v 4)*(v 7))+(2*(v 4)*(v 7)*(v 12))+(2*(v 4)*(v 6)*(v 7)))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 7)*(v 12))+((v 7)*(v 11)*(v 12))+((v 4)*(v 7)*(v 12)))*rgap ((θ 0)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal01456V1 exact Git blob bf8a10a009f66b62d7618708e531a4badeb734f0. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_01456 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,1,4,5,6]
  let e : Fin 5≃({0,1,4,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 1-(v 7:ℂ)*phase (φ 0), 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    1-(v 7:ℂ)*phase (-(φ 0)), 1+(v 2:ℂ)+(v 10:ℂ), 0, 0, 1;
    0, 0, 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,1,4,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 10)*(v 11)*(v 12))+((v 5)*(v 10)*(v 12))+((v 2)*(v 11)*(v 12))+((v 2)*(v 5)*(v 12))) ((θ 5))
    +starWheelGapTerm ((2*(v 9)*(v 13))+((v 9)*(v 12))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 12))+((v 2)*(v 9))+(2*(v 2)*(v 9)*(v 12))+((v 1)*(v 9))+(2*(v 1)*(v 9)*(v 10))) ((θ 4))
    +starWheelGapTerm (((v 9)*(v 10)*(v 12))+((v 2)*(v 9)*(v 12))) ((θ 4)+(θ 5))
    +starWheelGapTerm (((v 7)*(v 9))) ((θ 0)+(-(θ 4)))
    +starWheelGapTerm ((2*(v 7)*(v 15))+((v 7)*(v 12))+((v 7)*(v 11))+(2*(v 7)*(v 11)*(v 12))+((v 6)*(v 7))+(2*(v 6)*(v 7)*(v 11))+((v 5)*(v 7))+(2*(v 5)*(v 7)*(v 12))) ((θ 0))
    +starWheelGapTerm (((v 7)*(v 11)*(v 12))+((v 5)*(v 7)*(v 12))) ((θ 0)+(θ 5))
    +starWheelGapTerm (((v 7)*(v 9))) ((θ 0)+(θ 4))
    +starWheelGapTerm (((v 7)*(v 9)*(v 12))) ((θ 0)+(θ 4)+(θ 5))
    +((2*((v 7:ℂ))^2*(v 12:ℂ))+(2*((v 7:ℂ))^2*(v 11:ℂ))+(3*((v 7:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*((v 7:ℂ))^2*(v 9:ℂ)*phase (-(θ 4)))+(2*((v 7:ℂ))^2*(v 9:ℂ)*phase (θ 4))-(3*((v 7:ℂ))^2*((v 9:ℂ))^2*phase (θ 4)*phase (-(θ 4)))+(2*(v 6:ℂ)*((v 7:ℂ))^2)+(3*(v 6:ℂ)*((v 7:ℂ))^2*(v 11:ℂ))+(2*(v 5:ℂ)*((v 7:ℂ))^2)+(3*(v 5:ℂ)*((v 7:ℂ))^2*(v 12:ℂ))+(3*(v 5:ℂ)*(v 6:ℂ)*((v 7:ℂ))^2))*(phase (θ 0)*phase (-(θ 0))-1)
    +((2*((v 9:ℂ))^2*(v 12:ℂ))+(2*((v 9:ℂ))^2*(v 10:ℂ))+(3*((v 9:ℂ))^2*(v 10:ℂ)*(v 12:ℂ))+(2*(v 7:ℂ)*((v 9:ℂ))^2*phase (-(θ 0)))+(2*(v 7:ℂ)*((v 9:ℂ))^2*phase (θ 0))-(3*((v 7:ℂ))^2*((v 9:ℂ))^2)+(2*(v 2:ℂ)*((v 9:ℂ))^2)+(3*(v 2:ℂ)*((v 9:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 9:ℂ))^2)+(3*(v 1:ℂ)*((v 9:ℂ))^2*(v 10:ℂ))+(3*(v 1:ℂ)*(v 2:ℂ)*((v 9:ℂ))^2))*(phase (θ 4)*phase (-(θ 4))-1)
    +((((v 12:ℂ))^2)+(2*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 10:ℂ)*((v 12:ℂ))^2)+(3*(v 10:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 5:ℂ)*((v 12:ℂ))^2)+(3*(v 5:ℂ)*(v 10:ℂ)*((v 12:ℂ))^2)+(2*(v 2:ℂ)*((v 12:ℂ))^2)+(3*(v 2:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(3*(v 2:ℂ)*(v 5:ℂ)*((v 12:ℂ))^2))*(phase (θ 5)*phase (-(θ 5))-1)
    +((4*(v 9:ℂ))-(2*(v 9:ℂ)*phase (-(θ 4)))-(2*(v 9:ℂ)*phase (θ 4)))*((v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2)
    +((4*(v 7:ℂ))-(2*(v 7:ℂ)*phase (-(θ 0)))-(2*(v 7:ℂ)*phase (θ 0)))*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R0 : phase (θ 0)*phase (-(θ 0))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  have Hc6 : (v 1:ℂ)*(v 2:ℂ)=(v 13:ℂ)+(v 7:ℂ)^2 := by exact_mod_cast h0
  have R6 : (v 1:ℂ)*(v 2:ℂ)-(v 13:ℂ)-(v 7:ℂ)^2=0 := by linear_combination Hc6
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simp only [R0,R4,R5,R6,R8,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 10)*(v 11)*(v 12))+((v 5)*(v 10)*(v 12))+((v 2)*(v 11)*(v 12))+((v 2)*(v 5)*(v 12)))*rgap ((θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*((2*(v 9)*(v 13))+((v 9)*(v 12))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 12))+((v 2)*(v 9))+(2*(v 2)*(v 9)*(v 12))+((v 1)*(v 9))+(2*(v 1)*(v 9)*(v 10)))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 9)*(v 10)*(v 12))+((v 2)*(v 9)*(v 12)))*rgap ((θ 4)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 7)*(v 9)))*rgap ((θ 0)+(-(θ 4))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p4 : 0≤ 2*((2*(v 7)*(v 15))+((v 7)*(v 12))+((v 7)*(v 11))+(2*(v 7)*(v 11)*(v 12))+((v 6)*(v 7))+(2*(v 6)*(v 7)*(v 11))+((v 5)*(v 7))+(2*(v 5)*(v 7)*(v 12)))*rgap ((θ 0)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p5 : 0≤ 2*(((v 7)*(v 11)*(v 12))+((v 5)*(v 7)*(v 12)))*rgap ((θ 0)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p6 : 0≤ 2*(((v 7)*(v 9)))*rgap ((θ 0)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p7 : 0≤ 2*(((v 7)*(v 9)*(v 12)))*rgap ((θ 0)+(θ 4)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal02345V1 exact Git blob 97eb76ecc7887998083c322dca7a89147caadfb9. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_02345 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,2,3,4,5]
  let e : Fin 5≃({0,2,3,4,5}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 0, 0, 0, (v 12:ℂ)*phase (-(φ 5));
    0, 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4);
    (v 12:ℂ)*phase (φ 5), 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ)]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,3,4,5}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 12:ℂ))^2)+((-1)*(v 1:ℂ)*(v 11:ℂ))+((-1)*(v 1:ℂ)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 5:ℂ))+((-1)*(v 1:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*((v 12:ℂ))^2)+((-1)*(v 12:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*((v 12:ℂ))^2)+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+((-2)*(v 11:ℂ)*(v 12:ℂ))+((-2)*(v 12:ℂ)*(v 5:ℂ))+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+(phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((-1)*(v 1:ℂ)*(v 11:ℂ)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 1:ℂ)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 1:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 1:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 1:ℂ)*(v 9:ℂ)*phase (θ 4))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 12:ℂ)*(v 9:ℂ)*phase (θ 4))+((v 1:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 11:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)+((v 12:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 5:ℂ)*phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)))
  let Q3 : ℂ := ((-1)*((v 11:ℂ))^2*(1+(v 10:ℂ)+(v 3:ℂ))*((-1)+((-1)*(v 1:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 12:ℂ))^2)+((-2)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 12:ℂ))+((-1)*(v 1:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 6:ℂ))+(phase (-(θ 5))*phase (θ 5)*((v 12:ℂ))^2)))
  let Q4 : ℂ := (((v 9:ℂ))^2*(1+(v 1:ℂ)+(v 12:ℂ))*((v 10:ℂ)+(v 11:ℂ)+(v 3:ℂ)+(v 4:ℂ)+((-1)*((v 8:ℂ))^2)+((v 10:ℂ)*(v 11:ℂ))+((v 10:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 3:ℂ))+((v 3:ℂ)*(v 4:ℂ))+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))))
  let Q5 : ℂ := (((v 12:ℂ))^2*((v 10:ℂ)+(v 11:ℂ)+(v 3:ℂ)+(v 4:ℂ)+((-1)*((v 8:ℂ))^2)+((v 10:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 5:ℂ))+((v 11:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 5:ℂ))+((v 3:ℂ)*(v 4:ℂ))+((v 3:ℂ)*(v 5:ℂ))+((v 4:ℂ)*(v 5:ℂ))+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))+((-1)*(v 11:ℂ)*((v 8:ℂ))^2)+((-1)*(v 5:ℂ)*((v 8:ℂ))^2)+(2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 11:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 5:ℂ))+((v 10:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((v 11:ℂ)*(v 3:ℂ)*(v 4:ℂ))+((v 11:ℂ)*(v 3:ℂ)*(v 5:ℂ))+((v 11:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 11:ℂ)*(v 8:ℂ)*phase (θ 2))+((v 3:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((v 5:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 5:ℂ)*(v 8:ℂ)*phase (θ 2))))
  let Q7 : ℂ := ((-1)*(v 9:ℂ)*(1+(v 1:ℂ)+(v 12:ℂ))*((-2)+phase (-(θ 4))+phase (θ 4)))
  let Q8 : ℂ := ((-1)*(v 8:ℂ)*(1+(v 1:ℂ)+(v 12:ℂ))*((-2)+phase (-(θ 2))+phase (θ 2)))
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 9)*(1+(v 1)+(v 12))*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3))))) ((θ 4))
    +starWheelGapTerm (((v 8)*(v 9)*(1+(v 1)+(v 12)))) ((θ 2)+(-(θ 4)))
    +starWheelGapTerm (((v 8)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 1)*(v 11))+((v 1)*(v 12))+((v 1)*(v 15))+((v 1)*(v 5))+((v 1)*(v 6))+((v 11)*(v 6))+((v 12)*(v 15))+((v 12)*(v 6))+(2*(v 11)*(v 12))+(2*(v 12)*(v 5))+((v 1)*(v 11)*(v 12))+((v 1)*(v 11)*(v 6))+((v 1)*(v 12)*(v 5))+((v 11)*(v 12)*(v 6))))) ((θ 2))
    +starWheelGapTerm (((v 8)*(v 9)*(1+(v 1)+(v 12)))) ((θ 2)+(θ 4))
    +Q2*(phase (θ 2)*phase (-(θ 2))-1)
    +Q3*(phase (θ 3)*phase (-(θ 3))-1)
    +Q4*(phase (θ 4)*phase (-(θ 4))-1)
    +Q5*(phase (θ 5)*phase (-(θ 5))-1)
    +Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2)
    +Q8*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,Q2,Q3,Q4,Q5,Q7,Q8,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simp only [R2,R3,R4,R5,R7,R8,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 9)*(1+(v 1)+(v 12))*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 11))+((v 10)*(v 4))+((v 11)*(v 3)))))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 8)*(v 9)*(1+(v 1)+(v 12))))*rgap ((θ 2)+(-(θ 4))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 8)*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 1)*(v 11))+((v 1)*(v 12))+((v 1)*(v 15))+((v 1)*(v 5))+((v 1)*(v 6))+((v 11)*(v 6))+((v 12)*(v 15))+((v 12)*(v 6))+(2*(v 11)*(v 12))+(2*(v 12)*(v 5))+((v 1)*(v 11)*(v 12))+((v 1)*(v 11)*(v 6))+((v 1)*(v 12)*(v 5))+((v 11)*(v 12)*(v 6)))))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 8)*(v 9)*(1+(v 1)+(v 12))))*rgap ((θ 2)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal02346V1 exact Git blob a3a8f3e90bb58bec6a6691520fbde35da50abad6. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_02346 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,2,3,4,6]
  let e : Fin 5≃({0,2,3,4,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 0, 0, 0, 1;
    0, 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 1;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 1;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,3,4,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 3)*(v 11))+((v 3)*(v 11)*(v 12))+((v 1)*(v 10)*(v 11))+((v 1)*(v 3)*(v 11))) ((θ 3))
    +starWheelGapTerm (((v 8)*(v 12))+((v 8)*(v 11))+(2*(v 8)*(v 11)*(v 12))+((v 5)*(v 8))+(2*(v 5)*(v 8)*(v 12))+((v 1)*(v 8))+(2*(v 1)*(v 8)*(v 11))+(2*(v 1)*(v 5)*(v 8))) ((θ 2))
    +starWheelGapTerm (((v 8)*(v 11))+((v 8)*(v 11)*(v 12))+((v 1)*(v 8)*(v 11))) ((θ 2)+(θ 3))
    +((((v 8:ℂ))^2)+(2*((v 8:ℂ))^2*(v 12:ℂ))+(2*((v 8:ℂ))^2*(v 11:ℂ))+(3*((v 8:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*(v 5:ℂ)*((v 8:ℂ))^2)+(3*(v 5:ℂ)*((v 8:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 8:ℂ))^2)+(3*(v 1:ℂ)*((v 8:ℂ))^2*(v 11:ℂ))+(3*(v 1:ℂ)*(v 5:ℂ)*((v 8:ℂ))^2))*(phase (θ 2)*phase (-(θ 2))-1)
    +((((v 11:ℂ))^2)+(2*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 10:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 3:ℂ)*((v 11:ℂ))^2)+(3*(v 3:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 11:ℂ))^2)+(3*(v 1:ℂ)*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 1:ℂ)*(v 3:ℂ)*((v 11:ℂ))^2))*(phase (θ 3)*phase (-(θ 3))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  simp only [R2,R3,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 3)*(v 11))+((v 3)*(v 11)*(v 12))+((v 1)*(v 10)*(v 11))+((v 1)*(v 3)*(v 11)))*rgap ((θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 8)*(v 12))+((v 8)*(v 11))+(2*(v 8)*(v 11)*(v 12))+((v 5)*(v 8))+(2*(v 5)*(v 8)*(v 12))+((v 1)*(v 8))+(2*(v 1)*(v 8)*(v 11))+(2*(v 1)*(v 5)*(v 8)))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 8)*(v 11))+((v 8)*(v 11)*(v 12))+((v 1)*(v 8)*(v 11)))*rgap ((θ 2)+(θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal02356V1 exact Git blob 794fbd1094849fdf4770a64189c47f0023d9bab6. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_02356 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,2,3,5,6]
  let e : Fin 5≃({0,2,3,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    0, 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 1;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), 0, 1;
    (v 12:ℂ)*phase (φ 5), 0, 0, 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,3,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 12)*(v 14))+((v 11)*(v 12))+((v 10)*(v 12))+((v 10)*(v 11)*(v 12))+((v 4)*(v 12))+((v 4)*(v 10)*(v 12))+((v 3)*(v 12))+((v 3)*(v 11)*(v 12))) ((θ 5))
    +starWheelGapTerm (((v 8)*(v 12))) ((θ 2)+(-(θ 5)))
    +starWheelGapTerm ((2*(v 8)*(v 12))+((v 6)*(v 8))+(2*(v 6)*(v 8)*(v 12))+((v 1)*(v 8))+(2*(v 1)*(v 8)*(v 12))+(2*(v 1)*(v 6)*(v 8))) ((θ 2))
    +starWheelGapTerm (((v 8)*(v 12))) ((θ 2)+(θ 5))
    +((((v 8:ℂ))^2)+(4*((v 8:ℂ))^2*(v 12:ℂ))+(((v 8:ℂ))^2*(v 12:ℂ)*phase (-(θ 5)))+(((v 8:ℂ))^2*(v 12:ℂ)*phase (θ 5))+(3*((v 8:ℂ))^2*((v 12:ℂ))^2)-(3*((v 8:ℂ))^2*((v 12:ℂ))^2*phase (θ 5)*phase (-(θ 5)))+(2*(v 6:ℂ)*((v 8:ℂ))^2)+(3*(v 6:ℂ)*((v 8:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 8:ℂ))^2)+(3*(v 1:ℂ)*((v 8:ℂ))^2*(v 12:ℂ))+(3*(v 1:ℂ)*(v 6:ℂ)*((v 8:ℂ))^2))*(phase (θ 2)*phase (-(θ 2))-1)
    +((2*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 10:ℂ)*((v 12:ℂ))^2)+(3*(v 10:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 8:ℂ)*((v 12:ℂ))^2*phase (-(θ 2)))+(2*(v 8:ℂ)*((v 12:ℂ))^2*phase (θ 2))-(3*((v 8:ℂ))^2*((v 12:ℂ))^2)+(2*(v 4:ℂ)*((v 12:ℂ))^2)+(3*(v 4:ℂ)*(v 10:ℂ)*((v 12:ℂ))^2)+(2*(v 3:ℂ)*((v 12:ℂ))^2)+(3*(v 3:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(3*(v 3:ℂ)*(v 4:ℂ)*((v 12:ℂ))^2))*(phase (θ 5)*phase (-(θ 5))-1)
    +((2*(v 12:ℂ))-((v 12:ℂ)*phase (-(θ 5)))-((v 12:ℂ)*phase (θ 5)))*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  simp only [R2,R5,R7,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 12)*(v 14))+((v 11)*(v 12))+((v 10)*(v 12))+((v 10)*(v 11)*(v 12))+((v 4)*(v 12))+((v 4)*(v 10)*(v 12))+((v 3)*(v 12))+((v 3)*(v 11)*(v 12)))*rgap ((θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 8)*(v 12)))*rgap ((θ 2)+(-(θ 5))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*((2*(v 8)*(v 12))+((v 6)*(v 8))+(2*(v 6)*(v 8)*(v 12))+((v 1)*(v 8))+(2*(v 1)*(v 8)*(v 12))+(2*(v 1)*(v 6)*(v 8)))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 8)*(v 12)))*rgap ((θ 2)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal02456V1 exact Git blob 70a9533c3db41b8a7f3845243d496bb35aa4c451. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_02456 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,2,4,5,6]
  let e : Fin 5≃({0,2,4,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    0, 1+(v 3:ℂ)+(v 10:ℂ), 0, 0, 1;
    0, 0, 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,2,4,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 11)*(v 12))+((v 10)*(v 11)*(v 12))+((v 5)*(v 12))+((v 5)*(v 10)*(v 12))+((v 3)*(v 11)*(v 12))+((v 3)*(v 5)*(v 12))) ((θ 5))
    +starWheelGapTerm (((v 9)*(v 12))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 12))+((v 3)*(v 9))+(2*(v 3)*(v 9)*(v 12))+((v 1)*(v 9))+(2*(v 1)*(v 9)*(v 10))+(2*(v 1)*(v 3)*(v 9))) ((θ 4))
    +starWheelGapTerm (((v 9)*(v 12))+((v 9)*(v 10)*(v 12))+((v 3)*(v 9)*(v 12))) ((θ 4)+(θ 5))
    +((((v 9:ℂ))^2)+(2*((v 9:ℂ))^2*(v 12:ℂ))+(2*((v 9:ℂ))^2*(v 10:ℂ))+(3*((v 9:ℂ))^2*(v 10:ℂ)*(v 12:ℂ))+(2*(v 3:ℂ)*((v 9:ℂ))^2)+(3*(v 3:ℂ)*((v 9:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 9:ℂ))^2)+(3*(v 1:ℂ)*((v 9:ℂ))^2*(v 10:ℂ))+(3*(v 1:ℂ)*(v 3:ℂ)*((v 9:ℂ))^2))*(phase (θ 4)*phase (-(θ 4))-1)
    +((((v 12:ℂ))^2)+(2*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 10:ℂ)*((v 12:ℂ))^2)+(3*(v 10:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 5:ℂ)*((v 12:ℂ))^2)+(3*(v 5:ℂ)*(v 10:ℂ)*((v 12:ℂ))^2)+(2*(v 3:ℂ)*((v 12:ℂ))^2)+(3*(v 3:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(3*(v 3:ℂ)*(v 5:ℂ)*((v 12:ℂ))^2))*(phase (θ 5)*phase (-(θ 5))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  simp only [R4,R5,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 11)*(v 12))+((v 10)*(v 11)*(v 12))+((v 5)*(v 12))+((v 5)*(v 10)*(v 12))+((v 3)*(v 11)*(v 12))+((v 3)*(v 5)*(v 12)))*rgap ((θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 9)*(v 12))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 12))+((v 3)*(v 9))+(2*(v 3)*(v 9)*(v 12))+((v 1)*(v 9))+(2*(v 1)*(v 9)*(v 10))+(2*(v 1)*(v 3)*(v 9)))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 9)*(v 12))+((v 9)*(v 10)*(v 12))+((v 3)*(v 9)*(v 12)))*rgap ((θ 4)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal03456V1 exact Git blob 2e2133d691fa1550bb5072ba0dd7979dd0585f99. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_03456 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![0,3,4,5,6]
  let e : Fin 5≃({0,3,4,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 1:ℂ)+(v 12:ℂ), 0, 0, (v 12:ℂ)*phase (-(φ 5)), 1;
    0, 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    (v 12:ℂ)*phase (φ 5), 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({0,3,4,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 11)*(v 12))+((v 5)*(v 12))+((v 5)*(v 11)*(v 12))+((v 4)*(v 11)*(v 12))+((v 4)*(v 5)*(v 12))) ((θ 5))
    +starWheelGapTerm (((v 9)*(v 12))+((v 9)*(v 11))+(2*(v 9)*(v 11)*(v 12))+((v 4)*(v 9))+(2*(v 4)*(v 9)*(v 12))+((v 1)*(v 9))+(2*(v 1)*(v 9)*(v 11))+(2*(v 1)*(v 4)*(v 9))) ((θ 4))
    +starWheelGapTerm (((v 9)*(v 12))+((v 9)*(v 11)*(v 12))+((v 4)*(v 9)*(v 12))) ((θ 4)+(θ 5))
    +starWheelGapTerm (((v 11)*(v 12))+((v 6)*(v 11))+((v 6)*(v 11)*(v 12))+((v 1)*(v 11)*(v 12))+((v 1)*(v 6)*(v 11))) ((θ 3))
    +starWheelGapTerm (((v 11)*(v 12))) ((θ 3)+(θ 5))
    +starWheelGapTerm (((v 9)*(v 11))+((v 9)*(v 11)*(v 12))+((v 1)*(v 9)*(v 11))) ((θ 3)+(θ 4))
    +starWheelGapTerm (-((v 9)*(v 11)*(v 12))) ((θ 3)+(θ 4)+(θ 5))
    +((((v 11:ℂ))^2)+(4*((v 11:ℂ))^2*(v 12:ℂ))+(((v 11:ℂ))^2*(v 12:ℂ)*phase (-(θ 5)))+(((v 11:ℂ))^2*(v 12:ℂ)*phase (θ 5))+(3*((v 11:ℂ))^2*((v 12:ℂ))^2)-(3*((v 11:ℂ))^2*((v 12:ℂ))^2*phase (θ 5)*phase (-(θ 5)))+(2*(v 6:ℂ)*((v 11:ℂ))^2)+(3*(v 6:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 11:ℂ))^2)+(3*(v 1:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(3*(v 1:ℂ)*(v 6:ℂ)*((v 11:ℂ))^2))*(phase (θ 3)*phase (-(θ 3))-1)
    +((((v 9:ℂ))^2)+(2*((v 9:ℂ))^2*(v 12:ℂ))+(2*((v 9:ℂ))^2*(v 11:ℂ))+(3*((v 9:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*(v 4:ℂ)*((v 9:ℂ))^2)+(3*(v 4:ℂ)*((v 9:ℂ))^2*(v 12:ℂ))+(2*(v 1:ℂ)*((v 9:ℂ))^2)+(3*(v 1:ℂ)*((v 9:ℂ))^2*(v 11:ℂ))+(3*(v 1:ℂ)*(v 4:ℂ)*((v 9:ℂ))^2))*(phase (θ 4)*phase (-(θ 4))-1)
    +((((v 12:ℂ))^2)+(4*(v 11:ℂ)*((v 12:ℂ))^2)+((v 11:ℂ)*((v 12:ℂ))^2*phase (-(θ 3)))+((v 11:ℂ)*((v 12:ℂ))^2*phase (θ 3))+(2*(v 5:ℂ)*((v 12:ℂ))^2)+(3*(v 5:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(2*(v 4:ℂ)*((v 12:ℂ))^2)+(3*(v 4:ℂ)*(v 11:ℂ)*((v 12:ℂ))^2)+(3*(v 4:ℂ)*(v 5:ℂ)*((v 12:ℂ))^2))*(phase (θ 5)*phase (-(θ 5))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have R5 : phase (θ 5)*phase (-(θ 5))-1=0 := by rw [phase_unit,sub_self]
  simp only [R3,R4,R5,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have hd : 0≤ v 9*v 11*v 12 := by positivity
  have P1 : 0≤ (((v 1)*(v 9)*(v 11))) := by positivity
  have P2 : 0≤ (((v 5)*(v 12))+((v 5)*(v 11)*(v 12))+((v 4)*(v 11)*(v 12))+((v 4)*(v 5)*(v 12))) := by positivity
  have P3 := mul_nonneg (mul_nonneg (hv 9) (hv 11)) (show 0≤1-v 12 from by linarith [h12])
  have P4 := mul_nonneg (mul_nonneg (hv 11) (hv 12)) (show 0≤1-2*v 9 from by linarith [h9])
  have hc1 : 2*(v 9*v 11*v 12)≤(((v 9)*(v 11))+((v 9)*(v 11)*(v 12))+((v 1)*(v 9)*(v 11))) := by nlinarith only [P1,P3]
  have hc2 : 2*(v 9*v 11*v 12)≤(((v 11)*(v 12))+((v 5)*(v 12))+((v 5)*(v 11)*(v 12))+((v 4)*(v 11)*(v 12))+((v 4)*(v 5)*(v 12))) := by nlinarith only [P2,P4]
  have pay := starWheelDebt_two_paid (v 9*v 11*v 12) (((v 9)*(v 11))+((v 9)*(v 11)*(v 12))+((v 1)*(v 9)*(v 11))) (((v 11)*(v 12))+((v 5)*(v 12))+((v 5)*(v 11)*(v 12))+((v 4)*(v 11)*(v 12))+((v 4)*(v 5)*(v 12))) ((θ 3)+(θ 4)) ((θ 5)) hd hc1 hc2
  have ha : ((θ 3)+(θ 4))+((θ 5))=((θ 3)+(θ 4)+(θ 5)) := by ring
  rw [ha] at pay
  have p1 : 0≤ 2*(((v 9)*(v 12))+((v 9)*(v 11))+(2*(v 9)*(v 11)*(v 12))+((v 4)*(v 9))+(2*(v 4)*(v 9)*(v 12))+((v 1)*(v 9))+(2*(v 1)*(v 9)*(v 11))+(2*(v 1)*(v 4)*(v 9)))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 9)*(v 12))+((v 9)*(v 11)*(v 12))+((v 4)*(v 9)*(v 12)))*rgap ((θ 4)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 11)*(v 12))+((v 6)*(v 11))+((v 6)*(v 11)*(v 12))+((v 1)*(v 11)*(v 12))+((v 1)*(v 6)*(v 11)))*rgap ((θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p4 : 0≤ 2*(((v 11)*(v 12)))*rgap ((θ 3)+(θ 5)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [pay,p1,p2,p3,p4]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal12345V1 exact Git blob dc57007c9c77b29ab712522778ebf35ff9722c44. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_12345 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![1,2,3,4,5]
  let e : Fin 5≃({1,2,3,4,5}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 0;
    (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4);
    0, 0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ)]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,3,4,5}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  let Q1 : ℂ := ((-1)*((v 10:ℂ))^2*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*((v 11:ℂ))^2)+((-1)*(v 11:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 12:ℂ)*((v 11:ℂ))^2)+((-1)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 6:ℂ)*((v 11:ℂ))^2)+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+((-2)*(v 11:ℂ)*(v 12:ℂ))+((-2)*(v 11:ℂ)*(v 6:ℂ))+(phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 4:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 11:ℂ)*(v 4:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 11:ℂ)*(v 9:ℂ)*phase (θ 4))+((-1)*(v 12:ℂ)*(v 4:ℂ)*(v 5:ℂ))+((-1)*(v 4:ℂ)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 4:ℂ)*(v 9:ℂ)*phase (θ 4))+((v 11:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 12:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)+((v 4:ℂ)*phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)+((v 6:ℂ)*phase (-(θ 3))*phase (θ 3)*((v 11:ℂ))^2)))
  let Q2 : ℂ := ((-1)*((v 8:ℂ))^2*(1+(v 10:ℂ)+(v 2:ℂ))*(((-1)*(v 11:ℂ))+((-1)*(v 12:ℂ))+((-1)*(v 5:ℂ))+((-1)*(v 6:ℂ))+((-1)*(v 11:ℂ)*(v 12:ℂ))+((-1)*(v 11:ℂ)*(v 6:ℂ))+((-1)*(v 12:ℂ)*(v 5:ℂ))+((-1)*(v 5:ℂ)*(v 6:ℂ))+((-1)*(v 9:ℂ)*phase (-(θ 4)))+((-1)*(v 9:ℂ)*phase (θ 4))+(phase (-(θ 4))*phase (θ 4)*((v 9:ℂ))^2)))
  let Q3 : ℂ := (((v 11:ℂ))^2*(1+(v 12:ℂ)+(v 6:ℂ))*(1+(v 2:ℂ)+(v 3:ℂ)+(2*(v 10:ℂ))+((v 10:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ))))
  let Q4 : ℂ := (((v 9:ℂ))^2*((v 10:ℂ)+(v 11:ℂ)+(v 3:ℂ)+(v 4:ℂ)+((-1)*((v 8:ℂ))^2)+((v 10:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 3:ℂ))+((v 11:ℂ)*(v 2:ℂ))+((v 11:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 4:ℂ))+((v 3:ℂ)*(v 4:ℂ))+((v 8:ℂ)*phase (-(θ 2)))+((v 8:ℂ)*phase (θ 2))+((-1)*(v 10:ℂ)*((v 8:ℂ))^2)+((-1)*(v 2:ℂ)*((v 8:ℂ))^2)+(2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 10:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 2:ℂ))+((v 10:ℂ)*(v 11:ℂ)*(v 3:ℂ))+((v 10:ℂ)*(v 2:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 3:ℂ)*(v 4:ℂ))+((v 10:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 10:ℂ)*(v 8:ℂ)*phase (θ 2))+((v 11:ℂ)*(v 2:ℂ)*(v 3:ℂ))+((v 2:ℂ)*(v 3:ℂ)*(v 4:ℂ))+((v 2:ℂ)*(v 8:ℂ)*phase (-(θ 2)))+((v 2:ℂ)*(v 8:ℂ)*phase (θ 2))))
  let Q7 : ℂ := ((-1)*(v 9:ℂ)*(1+(v 10:ℂ)+(v 2:ℂ))*((-2)+phase (-(θ 4))+phase (θ 4)))
  let Q8 : ℂ := ((-1)*(v 8:ℂ)*(1+(v 10:ℂ)+(v 2:ℂ))*((-2)+phase (-(θ 2))+phase (θ 2)))
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 9)*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 14))+((v 10)*(v 2))+((v 10)*(v 3))+((v 11)*(v 2))+((v 11)*(v 3))+((v 14)*(v 2))+((v 2)*(v 3))+((v 2)*(v 4))+(2*(v 10)*(v 11))+(2*(v 10)*(v 4))+((v 10)*(v 11)*(v 2))+((v 10)*(v 11)*(v 3))+((v 10)*(v 2)*(v 4))+((v 11)*(v 2)*(v 3))))) ((θ 4))
    +starWheelGapTerm (((v 8)*(v 9)*(1+(v 10)+(v 2)))) ((θ 2)+(-(θ 4)))
    +starWheelGapTerm (((v 8)*(1+(v 10)+(v 2))*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5))))) ((θ 2))
    +starWheelGapTerm (((v 8)*(v 9)*(1+(v 10)+(v 2)))) ((θ 2)+(θ 4))
    +Q1*(phase (θ 1)*phase (-(θ 1))-1)
    +Q2*(phase (θ 2)*phase (-(θ 2))-1)
    +Q3*(phase (θ 3)*phase (-(θ 3))-1)
    +Q4*(phase (θ 4)*phase (-(θ 4))-1)
    +Q7*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2)
    +Q8*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,Q1,Q2,Q3,Q4,Q7,Q8,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simp only [R1,R2,R3,R4,R7,R8,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 9)*((v 10)+(v 11)+(v 14)+(v 3)+(v 4)+((v 10)*(v 14))+((v 10)*(v 2))+((v 10)*(v 3))+((v 11)*(v 2))+((v 11)*(v 3))+((v 14)*(v 2))+((v 2)*(v 3))+((v 2)*(v 4))+(2*(v 10)*(v 11))+(2*(v 10)*(v 4))+((v 10)*(v 11)*(v 2))+((v 10)*(v 11)*(v 3))+((v 10)*(v 2)*(v 4))+((v 11)*(v 2)*(v 3)))))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 8)*(v 9)*(1+(v 10)+(v 2))))*rgap ((θ 2)+(-(θ 4))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 8)*(1+(v 10)+(v 2))*((v 11)+(v 12)+(v 15)+(v 5)+(v 6)+((v 11)*(v 12))+((v 11)*(v 6))+((v 12)*(v 5)))))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 8)*(v 9)*(1+(v 10)+(v 2))))*rgap ((θ 2)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal12346V1 exact Git blob 6ed410d2e0df2f79fc8cff438013836455a6cd38. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_12346 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![1,2,3,4,6]
  let e : Fin 5≃({1,2,3,4,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 1;
    (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 1;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 1;
    0, 0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,3,4,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 10)*(v 11))+((v 3)*(v 11))+((v 3)*(v 10)*(v 11))+((v 2)*(v 10)*(v 11))+((v 2)*(v 3)*(v 11))) ((θ 3))
    +starWheelGapTerm (((v 8)*(v 11))+((v 8)*(v 10))+(2*(v 8)*(v 10)*(v 11))+((v 5)*(v 8))+(2*(v 5)*(v 8)*(v 10))+((v 2)*(v 8))+(2*(v 2)*(v 8)*(v 11))+(2*(v 2)*(v 5)*(v 8))) ((θ 2))
    +starWheelGapTerm (((v 8)*(v 11))+((v 8)*(v 10)*(v 11))+((v 2)*(v 8)*(v 11))) ((θ 2)+(θ 3))
    +starWheelGapTerm (((v 10)*(v 11))+((v 5)*(v 10)*(v 11))+((v 4)*(v 10))+((v 4)*(v 10)*(v 11))+((v 4)*(v 5)*(v 10))) ((θ 1))
    +starWheelGapTerm (((v 10)*(v 11))) ((θ 1)+(θ 3))
    +starWheelGapTerm (((v 8)*(v 10))+((v 8)*(v 10)*(v 11))+((v 5)*(v 8)*(v 10))) ((θ 1)+(θ 2))
    +starWheelGapTerm (-((v 8)*(v 10)*(v 11))) ((θ 1)+(θ 2)+(θ 3))
    +((((v 10:ℂ))^2)+(4*((v 10:ℂ))^2*(v 11:ℂ))+(((v 10:ℂ))^2*(v 11:ℂ)*phase (-(θ 3)))+(((v 10:ℂ))^2*(v 11:ℂ)*phase (θ 3))+(3*((v 10:ℂ))^2*((v 11:ℂ))^2)-(3*((v 10:ℂ))^2*((v 11:ℂ))^2*phase (θ 3)*phase (-(θ 3)))+(2*(v 5:ℂ)*((v 10:ℂ))^2)+(3*(v 5:ℂ)*((v 10:ℂ))^2*(v 11:ℂ))+(2*(v 4:ℂ)*((v 10:ℂ))^2)+(3*(v 4:ℂ)*((v 10:ℂ))^2*(v 11:ℂ))+(3*(v 4:ℂ)*(v 5:ℂ)*((v 10:ℂ))^2))*(phase (θ 1)*phase (-(θ 1))-1)
    +((((v 8:ℂ))^2)+(2*((v 8:ℂ))^2*(v 11:ℂ))+(2*((v 8:ℂ))^2*(v 10:ℂ))+(3*((v 8:ℂ))^2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 5:ℂ)*((v 8:ℂ))^2)+(3*(v 5:ℂ)*((v 8:ℂ))^2*(v 10:ℂ))+(2*(v 2:ℂ)*((v 8:ℂ))^2)+(3*(v 2:ℂ)*((v 8:ℂ))^2*(v 11:ℂ))+(3*(v 2:ℂ)*(v 5:ℂ)*((v 8:ℂ))^2))*(phase (θ 2)*phase (-(θ 2))-1)
    +((((v 11:ℂ))^2)+(4*(v 10:ℂ)*((v 11:ℂ))^2)+((v 10:ℂ)*((v 11:ℂ))^2*phase (-(θ 1)))+((v 10:ℂ)*((v 11:ℂ))^2*phase (θ 1))+(2*(v 3:ℂ)*((v 11:ℂ))^2)+(3*(v 3:ℂ)*(v 10:ℂ)*((v 11:ℂ))^2)+(2*(v 2:ℂ)*((v 11:ℂ))^2)+(3*(v 2:ℂ)*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 2:ℂ)*(v 3:ℂ)*((v 11:ℂ))^2))*(phase (θ 3)*phase (-(θ 3))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  simp only [R1,R2,R3,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have hd : 0≤ v 8*v 10*v 11 := by positivity
  have P1 : 0≤ (((v 5)*(v 8)*(v 10))) := by positivity
  have P2 : 0≤ (((v 3)*(v 11))+((v 3)*(v 10)*(v 11))+((v 2)*(v 10)*(v 11))+((v 2)*(v 3)*(v 11))) := by positivity
  have P3 := mul_nonneg (mul_nonneg (hv 8) (hv 10)) (show 0≤1-v 11 from by linarith [h11])
  have P4 := mul_nonneg (mul_nonneg (hv 10) (hv 11)) (show 0≤1-2*v 8 from by linarith [h8])
  have hc1 : 2*(v 8*v 10*v 11)≤(((v 8)*(v 10))+((v 8)*(v 10)*(v 11))+((v 5)*(v 8)*(v 10))) := by nlinarith only [P1,P3]
  have hc2 : 2*(v 8*v 10*v 11)≤(((v 10)*(v 11))+((v 3)*(v 11))+((v 3)*(v 10)*(v 11))+((v 2)*(v 10)*(v 11))+((v 2)*(v 3)*(v 11))) := by nlinarith only [P2,P4]
  have pay := starWheelDebt_two_paid (v 8*v 10*v 11) (((v 8)*(v 10))+((v 8)*(v 10)*(v 11))+((v 5)*(v 8)*(v 10))) (((v 10)*(v 11))+((v 3)*(v 11))+((v 3)*(v 10)*(v 11))+((v 2)*(v 10)*(v 11))+((v 2)*(v 3)*(v 11))) ((θ 1)+(θ 2)) ((θ 3)) hd hc1 hc2
  have ha : ((θ 1)+(θ 2))+((θ 3))=((θ 1)+(θ 2)+(θ 3)) := by ring
  rw [ha] at pay
  have p1 : 0≤ 2*(((v 8)*(v 11))+((v 8)*(v 10))+(2*(v 8)*(v 10)*(v 11))+((v 5)*(v 8))+(2*(v 5)*(v 8)*(v 10))+((v 2)*(v 8))+(2*(v 2)*(v 8)*(v 11))+(2*(v 2)*(v 5)*(v 8)))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 8)*(v 11))+((v 8)*(v 10)*(v 11))+((v 2)*(v 8)*(v 11)))*rgap ((θ 2)+(θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 10)*(v 11))+((v 5)*(v 10)*(v 11))+((v 4)*(v 10))+((v 4)*(v 10)*(v 11))+((v 4)*(v 5)*(v 10)))*rgap ((θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p4 : 0≤ 2*(((v 10)*(v 11)))*rgap ((θ 1)+(θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [pay,p1,p2,p3,p4]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal12356V1 exact Git blob e648cfc05360197284665b5ac2c846e86f6b4ab7. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_12356 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![1,2,3,5,6]
  let e : Fin 5≃({1,2,3,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 1;
    (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 1;
    0, 1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), 0, 1;
    0, 0, 0, 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,3,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 8)*(v 12))+((v 8)*(v 10))+(2*(v 8)*(v 10)*(v 12))+((v 6)*(v 8))+(2*(v 6)*(v 8)*(v 10))+((v 2)*(v 8))+(2*(v 2)*(v 8)*(v 12))+(2*(v 2)*(v 6)*(v 8))) ((θ 2))
    +starWheelGapTerm (((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 6)*(v 10)*(v 11))+((v 4)*(v 10))+((v 4)*(v 10)*(v 12))+((v 4)*(v 6)*(v 10))) ((θ 1))
    +starWheelGapTerm (((v 8)*(v 10))+((v 8)*(v 10)*(v 12))+((v 6)*(v 8)*(v 10))) ((θ 1)+(θ 2))
    +((((v 10:ℂ))^2)+(2*((v 10:ℂ))^2*(v 12:ℂ))+(2*((v 10:ℂ))^2*(v 11:ℂ))+(3*((v 10:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*(v 6:ℂ)*((v 10:ℂ))^2)+(3*(v 6:ℂ)*((v 10:ℂ))^2*(v 11:ℂ))+(2*(v 4:ℂ)*((v 10:ℂ))^2)+(3*(v 4:ℂ)*((v 10:ℂ))^2*(v 12:ℂ))+(3*(v 4:ℂ)*(v 6:ℂ)*((v 10:ℂ))^2))*(phase (θ 1)*phase (-(θ 1))-1)
    +((((v 8:ℂ))^2)+(2*((v 8:ℂ))^2*(v 12:ℂ))+(2*((v 8:ℂ))^2*(v 10:ℂ))+(3*((v 8:ℂ))^2*(v 10:ℂ)*(v 12:ℂ))+(2*(v 6:ℂ)*((v 8:ℂ))^2)+(3*(v 6:ℂ)*((v 8:ℂ))^2*(v 10:ℂ))+(2*(v 2:ℂ)*((v 8:ℂ))^2)+(3*(v 2:ℂ)*((v 8:ℂ))^2*(v 12:ℂ))+(3*(v 2:ℂ)*(v 6:ℂ)*((v 8:ℂ))^2))*(phase (θ 2)*phase (-(θ 2))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  simp only [R1,R2,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 8)*(v 12))+((v 8)*(v 10))+(2*(v 8)*(v 10)*(v 12))+((v 6)*(v 8))+(2*(v 6)*(v 8)*(v 10))+((v 2)*(v 8))+(2*(v 2)*(v 8)*(v 12))+(2*(v 2)*(v 6)*(v 8)))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 6)*(v 10)*(v 11))+((v 4)*(v 10))+((v 4)*(v 10)*(v 12))+((v 4)*(v 6)*(v 10)))*rgap ((θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 8)*(v 10))+((v 8)*(v 10)*(v 12))+((v 6)*(v 8)*(v 10)))*rgap ((θ 1)+(θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal12456V1 exact Git blob e3b165224baede7c847a5d720890bebca34d77cd. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_12456 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![1,2,4,5,6]
  let e : Fin 5≃({1,2,4,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 2:ℂ)+(v 10:ℂ), (v 10:ℂ)*phase (φ 1), 0, 0, 1;
    (v 10:ℂ)*phase (-(φ 1)), 1+(v 3:ℂ)+(v 10:ℂ), 0, 0, 1;
    0, 0, 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,2,4,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm ((2*(v 9)*(v 10))+((v 3)*(v 9))+(2*(v 3)*(v 9)*(v 10))+((v 2)*(v 9))+(2*(v 2)*(v 9)*(v 10))+(2*(v 2)*(v 3)*(v 9))) ((θ 4))
    +starWheelGapTerm (((v 9)*(v 10))) ((θ 1)+(-(θ 4)))
    +starWheelGapTerm (((v 10)*(v 15))+((v 10)*(v 12))+((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 6)*(v 10))+((v 6)*(v 10)*(v 11))+((v 5)*(v 10))+((v 5)*(v 10)*(v 12))) ((θ 1))
    +starWheelGapTerm (((v 9)*(v 10))) ((θ 1)+(θ 4))
    +((2*((v 10:ℂ))^2*(v 12:ℂ))+(2*((v 10:ℂ))^2*(v 11:ℂ))+(3*((v 10:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*(v 9:ℂ)*((v 10:ℂ))^2*phase (-(θ 4)))+(2*(v 9:ℂ)*((v 10:ℂ))^2*phase (θ 4))-(3*((v 9:ℂ))^2*((v 10:ℂ))^2*phase (θ 4)*phase (-(θ 4)))+(2*(v 6:ℂ)*((v 10:ℂ))^2)+(3*(v 6:ℂ)*((v 10:ℂ))^2*(v 11:ℂ))+(2*(v 5:ℂ)*((v 10:ℂ))^2)+(3*(v 5:ℂ)*((v 10:ℂ))^2*(v 12:ℂ))+(3*(v 5:ℂ)*(v 6:ℂ)*((v 10:ℂ))^2))*(phase (θ 1)*phase (-(θ 1))-1)
    +((((v 9:ℂ))^2)+(4*((v 9:ℂ))^2*(v 10:ℂ))+(((v 9:ℂ))^2*(v 10:ℂ)*phase (-(θ 1)))+(((v 9:ℂ))^2*(v 10:ℂ)*phase (θ 1))+(2*(v 3:ℂ)*((v 9:ℂ))^2)+(3*(v 3:ℂ)*((v 9:ℂ))^2*(v 10:ℂ))+(2*(v 2:ℂ)*((v 9:ℂ))^2)+(3*(v 2:ℂ)*((v 9:ℂ))^2*(v 10:ℂ))+(3*(v 2:ℂ)*(v 3:ℂ)*((v 9:ℂ))^2))*(phase (θ 4)*phase (-(θ 4))-1)
    +((2*(v 10:ℂ))-((v 10:ℂ)*phase (-(θ 1)))-((v 10:ℂ)*phase (θ 1)))*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R1 : phase (θ 1)*phase (-(θ 1))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simp only [R1,R4,R8,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*((2*(v 9)*(v 10))+((v 3)*(v 9))+(2*(v 3)*(v 9)*(v 10))+((v 2)*(v 9))+(2*(v 2)*(v 9)*(v 10))+(2*(v 2)*(v 3)*(v 9)))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 9)*(v 10)))*rgap ((θ 1)+(-(θ 4))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 10)*(v 15))+((v 10)*(v 12))+((v 10)*(v 11))+((v 10)*(v 11)*(v 12))+((v 6)*(v 10))+((v 6)*(v 10)*(v 11))+((v 5)*(v 10))+((v 5)*(v 10)*(v 12)))*rgap ((θ 1)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 9)*(v 10)))*rgap ((θ 1)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal13456V1 exact Git blob b4afdf15e8fbec947caa253b999e6b90fe40230f. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_13456 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![1,3,4,5,6]
  let e : Fin 5≃({1,3,4,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 2:ℂ)+(v 10:ℂ), 0, 0, 0, 1;
    0, 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({1,3,4,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm (((v 9)*(v 11))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 11))+((v 4)*(v 9))+(2*(v 4)*(v 9)*(v 10))+((v 2)*(v 9))+(2*(v 2)*(v 9)*(v 11))+(2*(v 2)*(v 4)*(v 9))) ((θ 4))
    +starWheelGapTerm (((v 11)*(v 12))+((v 10)*(v 11)*(v 12))+((v 6)*(v 11))+((v 6)*(v 10)*(v 11))+((v 2)*(v 11)*(v 12))+((v 2)*(v 6)*(v 11))) ((θ 3))
    +starWheelGapTerm (((v 9)*(v 11))+((v 9)*(v 10)*(v 11))+((v 2)*(v 9)*(v 11))) ((θ 3)+(θ 4))
    +((((v 11:ℂ))^2)+(2*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 10:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 6:ℂ)*((v 11:ℂ))^2)+(3*(v 6:ℂ)*(v 10:ℂ)*((v 11:ℂ))^2)+(2*(v 2:ℂ)*((v 11:ℂ))^2)+(3*(v 2:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(3*(v 2:ℂ)*(v 6:ℂ)*((v 11:ℂ))^2))*(phase (θ 3)*phase (-(θ 3))-1)
    +((((v 9:ℂ))^2)+(2*((v 9:ℂ))^2*(v 11:ℂ))+(2*((v 9:ℂ))^2*(v 10:ℂ))+(3*((v 9:ℂ))^2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 4:ℂ)*((v 9:ℂ))^2)+(3*(v 4:ℂ)*((v 9:ℂ))^2*(v 10:ℂ))+(2*(v 2:ℂ)*((v 9:ℂ))^2)+(3*(v 2:ℂ)*((v 9:ℂ))^2*(v 11:ℂ))+(3*(v 2:ℂ)*(v 4:ℂ)*((v 9:ℂ))^2))*(phase (θ 4)*phase (-(θ 4))-1) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  simp only [R3,R4,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*(((v 9)*(v 11))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 11))+((v 4)*(v 9))+(2*(v 4)*(v 9)*(v 10))+((v 2)*(v 9))+(2*(v 2)*(v 9)*(v 11))+(2*(v 2)*(v 4)*(v 9)))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 11)*(v 12))+((v 10)*(v 11)*(v 12))+((v 6)*(v 11))+((v 6)*(v 10)*(v 11))+((v 2)*(v 11)*(v 12))+((v 2)*(v 6)*(v 11)))*rgap ((θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 9)*(v 11))+((v 9)*(v 10)*(v 11))+((v 2)*(v 9)*(v 11)))*rgap ((θ 3)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveLocal23456V1 exact Git blob 3caf6f01598c4f31d6b598f2a8841a6d6d3300f7. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidOneInterior Astra2.BenzenoidTwoAdjacent Matrix
open scoped Matrix BigOperators
theorem starWheelFiveLocal_23456 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    (((starWheelSeven v θ).submatrix (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7)
      (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7)).det).re := by
  let f : Fin 5→Fin 7 := ![2,3,4,5,6]
  let e : Fin 5≃({2,3,4,5,6}:Finset (Fin 7)) :=
    Equiv.ofBijective (fun i=>⟨f i, by fin_cases i <;> decide⟩) (by decide)
  let A (φ : Fin 6→ℝ) : Matrix (Fin 5) (Fin 5) ℂ :=
    !![1+(v 3:ℂ)+(v 10:ℂ), 1-(v 8:ℂ)*phase (φ 2), 0, 0, 1;
    1-(v 8:ℂ)*phase (-(φ 2)), 1+(v 4:ℂ)+(v 11:ℂ), (v 11:ℂ)*phase (φ 3), 0, 1;
    0, (v 11:ℂ)*phase (-(φ 3)), 1+(v 5:ℂ)+(v 11:ℂ), 1-(v 9:ℂ)*phase (φ 4), 1;
    0, 0, 1-(v 9:ℂ)*phase (-(φ 4)), 1+(v 6:ℂ)+(v 12:ℂ), 1;
    1, 1, 1, 1, 3]
  have E (φ : Fin 6→ℝ) : (starWheelSeven v φ).submatrix f f=A φ := by
    rw [starWheelSeven_eq_explicit]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e ((starWheelSeven v θ).submatrix
      (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7)),
      ←Matrix.det_submatrix_equiv_self e ((starWheelSeven v 0).submatrix
      (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7) (Subtype.val : ({2,3,4,5,6}:Finset (Fin 7))→Fin 7))]
  change ((starWheelSeven v θ).submatrix f f).det.re≤((starWheelSeven v 0).submatrix f f).det.re
  rw [E θ,E 0]
  have G : (A 0).det-(A θ).det=
    starWheelGapTerm ((2*(v 9)*(v 14))+((v 9)*(v 11))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 11))+((v 4)*(v 9))+(2*(v 4)*(v 9)*(v 10))+((v 3)*(v 9))+(2*(v 3)*(v 9)*(v 11))) ((θ 4))
    +starWheelGapTerm (((v 10)*(v 11)*(v 12))+((v 6)*(v 10)*(v 11))+((v 3)*(v 11)*(v 12))+((v 3)*(v 6)*(v 11))) ((θ 3))
    +starWheelGapTerm (((v 9)*(v 10)*(v 11))+((v 3)*(v 9)*(v 11))) ((θ 3)+(θ 4))
    +starWheelGapTerm (((v 8)*(v 9))) ((θ 2)+(-(θ 4)))
    +starWheelGapTerm ((2*(v 8)*(v 15))+((v 8)*(v 12))+((v 8)*(v 11))+(2*(v 8)*(v 11)*(v 12))+((v 6)*(v 8))+(2*(v 6)*(v 8)*(v 11))+((v 5)*(v 8))+(2*(v 5)*(v 8)*(v 12))) ((θ 2))
    +starWheelGapTerm (((v 8)*(v 9))) ((θ 2)+(θ 4))
    +starWheelGapTerm (((v 8)*(v 11)*(v 12))+((v 6)*(v 8)*(v 11))) ((θ 2)+(θ 3))
    +starWheelGapTerm (((v 8)*(v 9)*(v 11))) ((θ 2)+(θ 3)+(θ 4))
    +((2*((v 8:ℂ))^2*(v 12:ℂ))+(2*((v 8:ℂ))^2*(v 11:ℂ))+(3*((v 8:ℂ))^2*(v 11:ℂ)*(v 12:ℂ))+(2*((v 8:ℂ))^2*(v 9:ℂ)*phase (-(θ 4)))+(2*((v 8:ℂ))^2*(v 9:ℂ)*phase (θ 4))-(3*((v 8:ℂ))^2*((v 9:ℂ))^2*phase (θ 4)*phase (-(θ 4)))+(2*(v 6:ℂ)*((v 8:ℂ))^2)+(3*(v 6:ℂ)*((v 8:ℂ))^2*(v 11:ℂ))+(2*(v 5:ℂ)*((v 8:ℂ))^2)+(3*(v 5:ℂ)*((v 8:ℂ))^2*(v 12:ℂ))+(3*(v 5:ℂ)*(v 6:ℂ)*((v 8:ℂ))^2))*(phase (θ 2)*phase (-(θ 2))-1)
    +((((v 11:ℂ))^2)+(2*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 10:ℂ)*((v 11:ℂ))^2)+(3*(v 10:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(2*(v 6:ℂ)*((v 11:ℂ))^2)+(3*(v 6:ℂ)*(v 10:ℂ)*((v 11:ℂ))^2)+(2*(v 3:ℂ)*((v 11:ℂ))^2)+(3*(v 3:ℂ)*((v 11:ℂ))^2*(v 12:ℂ))+(3*(v 3:ℂ)*(v 6:ℂ)*((v 11:ℂ))^2))*(phase (θ 3)*phase (-(θ 3))-1)
    +((2*((v 9:ℂ))^2*(v 11:ℂ))+(2*((v 9:ℂ))^2*(v 10:ℂ))+(3*((v 9:ℂ))^2*(v 10:ℂ)*(v 11:ℂ))+(2*(v 8:ℂ)*((v 9:ℂ))^2*phase (-(θ 2)))+(2*(v 8:ℂ)*((v 9:ℂ))^2*phase (θ 2))-(3*((v 8:ℂ))^2*((v 9:ℂ))^2)+(2*(v 4:ℂ)*((v 9:ℂ))^2)+(3*(v 4:ℂ)*((v 9:ℂ))^2*(v 10:ℂ))+(2*(v 3:ℂ)*((v 9:ℂ))^2)+(3*(v 3:ℂ)*((v 9:ℂ))^2*(v 11:ℂ))+(3*(v 3:ℂ)*(v 4:ℂ)*((v 9:ℂ))^2))*(phase (θ 4)*phase (-(θ 4))-1)
    +((4*(v 9:ℂ))-(2*(v 9:ℂ)*phase (-(θ 4)))-(2*(v 9:ℂ)*phase (θ 4)))*((v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2)
    +((4*(v 8:ℂ))-(2*(v 8:ℂ)*phase (-(θ 2)))-(2*(v 8:ℂ)*phase (θ 2)))*((v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2) := by
    simp only [starWheel_det_fin_five_explicit]
    simp [A,starWheelGapTerm,phase_add,phase_zero,neg_add,neg_neg,Complex.ofReal_add,Complex.ofReal_mul,
      Complex.ofReal_pow] <;> push_cast <;> ring
  have R2 : phase (θ 2)*phase (-(θ 2))-1=0 := by rw [phase_unit,sub_self]
  have R3 : phase (θ 3)*phase (-(θ 3))-1=0 := by rw [phase_unit,sub_self]
  have R4 : phase (θ 4)*phase (-(θ 4))-1=0 := by rw [phase_unit,sub_self]
  have Hc7 : (v 3:ℂ)*(v 4:ℂ)=(v 14:ℂ)+(v 8:ℂ)^2 := by exact_mod_cast h1
  have R7 : (v 3:ℂ)*(v 4:ℂ)-(v 14:ℂ)-(v 8:ℂ)^2=0 := by linear_combination Hc7
  have Hc8 : (v 5:ℂ)*(v 6:ℂ)=(v 15:ℂ)+(v 9:ℂ)^2 := by exact_mod_cast h2
  have R8 : (v 5:ℂ)*(v 6:ℂ)-(v 15:ℂ)-(v 9:ℂ)^2=0 := by linear_combination Hc8
  simp only [R2,R3,R4,R7,R8,mul_zero,add_zero,zero_add] at G
  have H := congrArg Complex.re G
  simp only [Complex.sub_re,Complex.add_re,starWheelGapTerm_re,Complex.zero_re] at H
  apply sub_nonneg.mp
  rw [H]
  have hv1:=hv 1
  have hv2:=hv 2
  have hv3:=hv 3
  have hv4:=hv 4
  have hv5:=hv 5
  have hv6:=hv 6
  have hv7:=hv 7
  have hv8:=hv 8
  have hv9:=hv 9
  have hv10:=hv 10
  have hv11:=hv 11
  have hv12:=hv 12
  have hv13:=hv 13
  have hv14:=hv 14
  have hv15:=hv 15
  have p0 : 0≤ 2*((2*(v 9)*(v 14))+((v 9)*(v 11))+((v 9)*(v 10))+(2*(v 9)*(v 10)*(v 11))+((v 4)*(v 9))+(2*(v 4)*(v 9)*(v 10))+((v 3)*(v 9))+(2*(v 3)*(v 9)*(v 11)))*rgap ((θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p1 : 0≤ 2*(((v 10)*(v 11)*(v 12))+((v 6)*(v 10)*(v 11))+((v 3)*(v 11)*(v 12))+((v 3)*(v 6)*(v 11)))*rgap ((θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p2 : 0≤ 2*(((v 9)*(v 10)*(v 11))+((v 3)*(v 9)*(v 11)))*rgap ((θ 3)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p3 : 0≤ 2*(((v 8)*(v 9)))*rgap ((θ 2)+(-(θ 4))) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p4 : 0≤ 2*((2*(v 8)*(v 15))+((v 8)*(v 12))+((v 8)*(v 11))+(2*(v 8)*(v 11)*(v 12))+((v 6)*(v 8))+(2*(v 6)*(v 8)*(v 11))+((v 5)*(v 8))+(2*(v 5)*(v 8)*(v 12)))*rgap ((θ 2)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p5 : 0≤ 2*(((v 8)*(v 9)))*rgap ((θ 2)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p6 : 0≤ 2*(((v 8)*(v 11)*(v 12))+((v 6)*(v 8)*(v 11)))*rgap ((θ 2)+(θ 3)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  have p7 : 0≤ 2*(((v 8)*(v 9)*(v 11)))*rgap ((θ 2)+(θ 3)+(θ 4)) := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (rgap_nonneg _)
  linarith only [p0,p1,p2,p3,p4,p5,p6,p7]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthPairV1 exact Git blob a3b30ab65a895d3dad053be447aeb2721f28e95c. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starFourth_real_phase_pair (c a u : ℝ) :
    ((c:ℂ)+(a:ℂ)*phase u)*((c:ℂ)+(a:ℂ)*phase (-u))=
      ((c^2+2*c*a*Real.cos u+a^2:ℝ):ℂ) := by
  have E : phase u+phase (-u)=((2*Real.cos u:ℝ):ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re,phase_re,Real.cos_neg,Complex.ofReal_re] <;> ring
    · simp only [Complex.add_im,phase_im,Real.sin_neg,Complex.ofReal_im,add_neg_cancel]
  calc
    _=(c:ℂ)^2+(c:ℂ)*(a:ℂ)*(phase u+phase (-u))+(a:ℂ)^2*(phase u*phase (-u)) := by ring
    _=_ := by rw [E,phase_unit,mul_one]; push_cast; ring

lemma starFourth_pair_product_real (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i=
      (((starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re:ℝ):ℂ) := by
  have H (i : Fin 6) :
      ∃ (r : ℝ), starFirstOrderOff v θ i*starFirstOrderOff v (-θ) i=(r:ℂ) := by
    fin_cases i
    · refine ⟨(1:ℝ)^2+2*1*(-v 7)*Real.cos (θ 0)+(-v 7)^2,?_⟩
      change (1-(v 7:ℂ)*phase (θ 0))*(1-(v 7:ℂ)*phase (-(θ 0)))=_
      simpa only [Complex.ofReal_one,Complex.ofReal_neg,neg_mul,sub_eq_add_neg] using starFourth_real_phase_pair 1 (-v 7) (θ 0)
    · refine ⟨(0:ℝ)^2+2*0*(v 10)*Real.cos (θ 1)+(v 10)^2,?_⟩
      change ((v 10:ℂ)*phase (θ 1))*((v 10:ℂ)*phase (-(θ 1)))=_
      simpa only [Complex.ofReal_zero,zero_add] using starFourth_real_phase_pair 0 (v 10) (θ 1)
    · refine ⟨(1:ℝ)^2+2*1*(-v 8)*Real.cos (θ 2)+(-v 8)^2,?_⟩
      change (1-(v 8:ℂ)*phase (θ 2))*(1-(v 8:ℂ)*phase (-(θ 2)))=_
      simpa only [Complex.ofReal_one,Complex.ofReal_neg,neg_mul,sub_eq_add_neg] using starFourth_real_phase_pair 1 (-v 8) (θ 2)
    · refine ⟨(0:ℝ)^2+2*0*(v 11)*Real.cos (θ 3)+(v 11)^2,?_⟩
      change ((v 11:ℂ)*phase (θ 3))*((v 11:ℂ)*phase (-(θ 3)))=_
      simpa only [Complex.ofReal_zero,zero_add] using starFourth_real_phase_pair 0 (v 11) (θ 3)
    · refine ⟨(1:ℝ)^2+2*1*(-v 9)*Real.cos (θ 4)+(-v 9)^2,?_⟩
      change (1-(v 9:ℂ)*phase (θ 4))*(1-(v 9:ℂ)*phase (-(θ 4)))=_
      simpa only [Complex.ofReal_one,Complex.ofReal_neg,neg_mul,sub_eq_add_neg] using starFourth_real_phase_pair 1 (-v 9) (θ 4)
    · refine ⟨(0:ℝ)^2+2*0*(v 12)*Real.cos (θ 5)+(v 12)^2,?_⟩
      change ((v 12:ℂ)*phase (θ 5))*((v 12:ℂ)*phase (-(θ 5)))=_
      simpa only [Complex.ofReal_zero,zero_add] using starFourth_real_phase_pair 0 (v 12) (θ 5)
  have hc : ∀ i j : Fin 6,j=i+1→i≠j+1 := by decide
  by_cases hji : j=i+1
  · have hn := hc i j hji
    simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hji,if_neg hn]
    obtain ⟨r,hr⟩:=H i
    rw [hr,Complex.ofReal_re]
  · by_cases hi : i=j+1
    · simp only [starFirstOrderMatrix,if_neg hij,if_neg (Ne.symm hij),if_pos hi,if_neg hji]
      obtain ⟨r,hr⟩:=H j
      rw [mul_comm (starFirstOrderOff v (-θ) j),hr,Complex.ofReal_re]
    · simp [starFirstOrderMatrix,hij,Ne.symm hij,hji,hi]

lemma starFourth_even_pair_nonneg (x y b s t u : ℝ)
    (hx : 0≤ x) (hy : 0≤ y) (hb : 0≤ b) (hs : 0≤ s) (ht : 0≤ t) (hxy : b^2≤ x*y) :
    0≤(1+x+s)*(1+y+t)-((1-(b:ℂ)*phase u)*(1-(b:ℂ)*phase (-u))).re := by
  have hsum : 2*b≤ x+y := by
    by_contra! h
    have H := (sq_lt_sq₀ (show 0≤ x+y from by positivity) (show 0≤2*b from by positivity)).mpr h
    nlinarith [sq_nonneg (x-y)]
  have H1 : (1+x)*(1+y)≤(1+x+s)*(1+y+t) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have H2 : (1+b)^2≤(1+x)*(1+y) := by nlinarith
  have H3 := mul_nonneg hb (show 0≤1+Real.cos u from by linarith [Real.neg_one_le_cos u])
  rw [starComplementPhasePair_real]
  nlinarith

lemma starFourth_odd_pair_nonneg (x y t u : ℝ) (hx : 0≤ x) (hy : 0≤ y) (ht : 0≤ t) :
    0≤(1+x+t)*(1+y+t)-(((t:ℂ)*phase u)*((t:ℂ)*phase (-u))).re := by
  rw [starPlainPhasePair]
  have H : t*t≤(1+x+t)*(1+y+t) :=
    mul_le_mul (by linarith) (by linarith) ht (by positivity)
  nlinarith

noncomputable def starFourthPairMinor (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) : ℝ :=
  starRealDiagThird v i*starRealDiagThird v j-
    (starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i).re

lemma starFourthPairMinor_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    starFourthPairMinor v θ i j≤ starFourthPairMinor v 0 i j :=
  sub_le_sub_left (starThird_pair_gap v hv θ i j hij) _

lemma starFourthPairMinor_symm (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) :
    starFourthPairMinor v θ i j=starFourthPairMinor v θ j i := by
  simp only [starFourthPairMinor,mul_comm]

lemma starFourthPairMinor_nonneg (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    0≤ starFourthPairMinor v θ i j := by
  have H (i : Fin 6) : 0≤ starFourthPairMinor v θ i (i+1) := by
    fin_cases i
    · exact starFourth_even_pair_nonneg (v 1) (v 2) (v 7) (v 12) (v 10) (θ 0)
        (hv 1) (hv 2) (hv 7) (hv 12) (hv 10) (by linarith [hv 13])
    · have h := starFourth_odd_pair_nonneg (v 2) (v 3) (v 10) (θ 1) (hv 2) (hv 3) (hv 10)
      exact h
    · exact starFourth_even_pair_nonneg (v 3) (v 4) (v 8) (v 10) (v 11) (θ 2)
        (hv 3) (hv 4) (hv 8) (hv 10) (hv 11) (by linarith [hv 14])
    · exact starFourth_odd_pair_nonneg (v 4) (v 5) (v 11) (θ 3) (hv 4) (hv 5) (hv 11)
    · exact starFourth_even_pair_nonneg (v 5) (v 6) (v 9) (v 11) (v 12) (θ 4)
        (hv 5) (hv 6) (hv 9) (hv 11) (hv 12) (by linarith [hv 15])
    · exact starFourth_odd_pair_nonneg (v 6) (v 1) (v 12) (θ 5) (hv 6) (hv 1) (hv 12)
  by_cases h : j=i+1
  · rw [h];exact H i
  · by_cases h' : i=j+1
    · rw [starFourthPairMinor_symm,h'];exact H j
    · have hx : ¬(j=i+1∨i=j+1) := not_or.mpr ⟨h,h'⟩
      have hy : ¬(i=j+1∨j=i+1) := not_or.mpr ⟨h',h⟩
      simp only [starFourthPairMinor,starThird_off_far v θ i j hij hx,
        starThird_off_far v θ j i hij.symm hy,zero_mul,Complex.zero_re,sub_zero]
      exact mul_nonneg (starRealDiagThird_nonneg v hv i) (starRealDiagThird_nonneg v hv j)

lemma starFourthPairMinor_complex (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (i j : Fin 6) (hij : i≠j) :
    starFirstOrderMatrix v θ i i*starFirstOrderMatrix v θ j j-
      starFirstOrderMatrix v θ i j*starFirstOrderMatrix v θ j i =
    (starFourthPairMinor v θ i j:ℂ) := by
  rw [starThird_diag,starThird_diag,starFourth_pair_product_real v θ i j hij]
  simp [starFourthPairMinor,Complex.ofReal_sub,Complex.ofReal_mul]
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthPrincipalV1 exact Git blob 92e5aaa19da24fa52c04c76098b0a1e54f44a24a. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix Polynomial
open scoped Matrix BigOperators
lemma starFourth_cycle_zero (v : Fin 16→ℝ) (φ : Fin 6→ℝ) (i j k l : Fin 6)
    (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
    starFirstOrderMatrix v φ i j*starFirstOrderMatrix v φ j k*
      starFirstOrderMatrix v φ k l*starFirstOrderMatrix v φ l i=0 := by
  have H : ∀ i j k l : Fin 6, i≠j→i≠k→i≠l→j≠k→j≠l→k≠l→
      ¬((j=i+1∨i=j+1)∧(k=j+1∨j=k+1)∧(l=k+1∨k=l+1)∧(i=l+1∨l=i+1)) := by decide
  by_cases a : j=i+1∨i=j+1
  · by_cases b : k=j+1∨j=k+1
    · by_cases c : l=k+1∨k=l+1
      · have d : ¬(i=l+1∨l=i+1) := fun d=>H i j k l hij hik hil hjk hjl hkl ⟨a,b,c,d⟩
        simp [starThird_off_far v φ l i hil.symm d]
      · simp [starThird_off_far v φ k l hkl c]
    · simp [starThird_off_far v φ j k hjk b]
  · simp [starThird_off_far v φ i j hij a]

lemma starFourth_minor_value (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (f : Fin 4→Fin 6) (hf : Function.Injective f) :
    (((starFirstOrderMatrix v θ).submatrix f f).det).re =
    starFourthPairMinor v θ (f 0) (f 1)*starFourthPairMinor v θ (f 2) (f 3)+
    starFourthPairMinor v θ (f 0) (f 2)*starFourthPairMinor v θ (f 1) (f 3)+
    starFourthPairMinor v θ (f 0) (f 3)*starFourthPairMinor v θ (f 1) (f 2)-
    2*(starRealDiagThird v (f 0)*starRealDiagThird v (f 1)*starRealDiagThird v (f 2)*starRealDiagThird v (f 3)) := by
  have inj (i j : Fin 4) (h : i≠j) : f i≠f j := fun z=>h (hf z)
  have H3 (i j k : Fin 4) (hij : i≠j) (hjk : j≠k) (hki : k≠i) :
      ((starFirstOrderMatrix v θ).submatrix f f) i j*((starFirstOrderMatrix v θ).submatrix f f) j k*
        ((starFirstOrderMatrix v θ).submatrix f f) k i=0 := by
    exact starThird_cycle_zero v θ (f i) (f j) (f k) (inj i j hij) (inj j k hjk) (inj k i hki)
  have H4 (i j k l : Fin 4) (hij : i≠j) (hik : i≠k) (hil : i≠l) (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
      ((starFirstOrderMatrix v θ).submatrix f f) i j*((starFirstOrderMatrix v θ).submatrix f f) j k*
        ((starFirstOrderMatrix v θ).submatrix f f) k l*((starFirstOrderMatrix v θ).submatrix f f) l i=0 := by
    exact starFourth_cycle_zero v θ (f i) (f j) (f k) (f l) (inj i j hij) (inj i k hik)
      (inj i l hil) (inj j k hjk) (inj j l hjl) (inj k l hkl)
  rw [starFourth_matching_formula _ H3 H4]
  simp only [Matrix.submatrix_apply]
  rw [starFourthPairMinor_complex v θ (f 0) (f 1) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 2) (f 3) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 0) (f 2) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 1) (f 3) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 0) (f 3) (inj _ _ (by decide)),
    starFourthPairMinor_complex v θ (f 1) (f 2) (inj _ _ (by decide))]
  simp only [starThird_diag,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,
    sub_zero,add_zero,zero_add]

lemma starFourth_principal_minor_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) (s : Finset (Fin 6)) (hs : s.card=4) :
    (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re≤
    (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
      (Subtype.val : s→Fin 6)).det).re := by
  let e : Fin 4≃s := (Fintype.equivFinOfCardEq (show Fintype.card s=4 by simpa using hs)).symm
  let f : Fin 4→Fin 6 := fun i=>(e i).val
  have hf : Function.Injective f := fun _ _ h=>e.injective (Subtype.ext h)
  rw [←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  change (((starFirstOrderMatrix v θ).submatrix f f).det).re≤
    (((starFirstOrderMatrix v 0).submatrix f f).det).re
  rw [starFourth_minor_value v θ f hf,starFourth_minor_value v 0 f hf]
  have h (i j : Fin 4) (hij : i≠j) : starFourthPairMinor v θ (f i) (f j)≤ starFourthPairMinor v 0 (f i) (f j) :=
    starFourthPairMinor_compare v hv θ _ _ (fun H=>hij (hf H))
  have q (ψ : Fin 6→ℝ) (i j : Fin 4) (hij : i≠j) : 0≤ starFourthPairMinor v ψ (f i) (f j) :=
    starFourthPairMinor_nonneg v hv h0 h1 h2 ψ _ _ (fun H=>hij (hf H))
  have H1 := mul_le_mul (h 0 1 (by decide)) (h 2 3 (by decide)) (q θ 2 3 (by decide)) (q 0 0 1 (by decide))
  have H2 := mul_le_mul (h 0 2 (by decide)) (h 1 3 (by decide)) (q θ 1 3 (by decide)) (q 0 0 2 (by decide))
  have H3 := mul_le_mul (h 0 3 (by decide)) (h 1 2 (by decide)) (q θ 1 2 (by decide)) (q 0 0 3 (by decide))
  linarith

theorem starFourth_det_coeff_compare (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    ((starDegreeBase v θ).det.coeff 4).re≤((starDegreeBase v 0).det.coeff 4).re := by
  rw [starDegreeBase_firstOrder v θ,starDegreeBase_firstOrder v 0,
    Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
    Complex.re_sum,Complex.re_sum]
  exact Finset.sum_le_sum fun s hs=>starFourth_principal_minor_compare v hv h0 h1 h2 θ s
    (Finset.mem_powersetCard.mp hs).2
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftPathV1 exact Git blob 8afdfa177ce669d1c0515407fbcae006c0600b69. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starDirectTriplePath (a d c : ℝ) (z zp w wp : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(a:ℂ),z,0;zp,(d:ℂ),w;0,wp,(c:ℂ)]
noncomputable def starDirectTripleOnes (M : Matrix (Fin 3) (Fin 3) ℂ) :=
  M+(Matrix.of (fun _ _ => (1:ℂ)) : Matrix (Fin 3) (Fin 3) ℂ)

lemma starDirectTriple_det (a d c : ℝ) (z zp w wp : ℂ) :
    (starDirectTriplePath a d c z zp w wp).det=
      ((a*d*c:ℝ):ℂ)-(a:ℂ)*(w*wp)-(c:ℂ)*(z*zp) := by
  simp [starDirectTriplePath,Matrix.det_fin_three,Complex.ofReal_mul] <;> ring

lemma starDirectTriple_shift_det (a d c : ℝ) (z zp w wp : ℂ) :
    (starDirectTripleOnes (starDirectTriplePath a d c z zp w wp)).det=
      (starDirectTriplePath a d c z zp w wp).det+
      (((a*d+a*c+d*c:ℝ):ℂ)-z*zp-w*wp-(c:ℂ)*(z+zp)-(a:ℂ)*(w+wp)+(z*w+zp*wp)) := by
  have E : starDirectTripleOnes (starDirectTriplePath a d c z zp w wp) =
      !![(a:ℂ)+1,z+1,1;zp+1,(d:ℂ)+1,w+1;1,wp+1,(c:ℂ)+1] := by
    ext i j
    change starDirectTriplePath a d c z zp w wp i j + 1=_
    fin_cases i <;> fin_cases j <;> simp [starDirectTriplePath]
  rw [E,starDirectTriple_det]
  simp [Matrix.det_fin_three,Complex.ofReal_add,Complex.ofReal_mul] <;> ring

lemma starDirectPath_even_sum (b u : ℝ) :
    ((1-(b:ℂ)*phase u)+(1-(b:ℂ)*phase (-u))).re=2-2*b*Real.cos u := by
  simp only [Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.one_re,Complex.ofReal_re,
    Complex.ofReal_im,phase_re,Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starDirectPath_odd_sum (t u : ℝ) :
    ((t:ℂ)*phase u+(t:ℂ)*phase (-u)).re=2*t*Real.cos u := by
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,phase_re,
    Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starDirectPath_mixed_sum (b t u v : ℝ) :
    ((1-(b:ℂ)*phase u)*((t:ℂ)*phase v)+
      (1-(b:ℂ)*phase (-u))*((t:ℂ)*phase (-v))).re =
      2*t*Real.cos v-2*b*t*Real.cos (u+v) := by
  have E : (1-(b:ℂ)*phase u)*((t:ℂ)*phase v)+
      (1-(b:ℂ)*phase (-u))*((t:ℂ)*phase (-v)) =
      (t:ℂ)*(phase v+phase (-v))-
      (b:ℂ)*(t:ℂ)*(phase (u+v)+phase (-(u+v))) := by
    rw [phase_add u v,neg_add,phase_add (-u) (-v)]
    ring
  rw [E,←Complex.ofReal_mul]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.add_re,
    phase_re,Real.cos_neg,zero_mul,sub_zero]
  ring

lemma starDirectPath_scale_re (a : ℝ) (z : ℂ) : ((a:ℂ)*z).re=a*z.re := by
  simp [Complex.mul_re]

lemma starDirectTriple_shift_re_generic (a d c : ℝ) (z zp w wp : ℂ) :
    (starDirectTripleOnes (starDirectTriplePath a d c z zp w wp)).det.re =
      (starDirectTriplePath a d c z zp w wp).det.re+
      (a*d+a*c+d*c-(z*zp).re-(w*wp).re-c*(z+zp).re-a*(w+wp).re+(z*w+zp*wp).re) := by
  rw [starDirectTriple_shift_det]
  simp only [Complex.add_re,Complex.sub_re,Complex.ofReal_re,starDirectPath_scale_re]

noncomputable def starDirectTriplePhasePath (a d c b t u v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  starDirectTriplePath a d c (1-(b:ℂ)*phase u) (1-(b:ℂ)*phase (-u))
    ((t:ℂ)*phase v) ((t:ℂ)*phase (-v))

lemma starDirectTriplePhase_det_real (a d c b t u v : ℝ) :
    (starDirectTriplePhasePath a d c b t u v).det.re =
      a*d*c-a*t^2-c*(1-2*b*Real.cos u+b^2) := by
  unfold starDirectTriplePhasePath
  rw [starDirectTriple_det]
  simp only [Complex.sub_re,Complex.ofReal_re,starDirectPath_scale_re,
    starPlainPhasePair,starComplementPhasePair_real]

lemma starDirectTriplePhase_shift_real (a d c b t u v : ℝ) :
    (starDirectTripleOnes (starDirectTriplePhasePath a d c b t u v)).det.re =
      (starDirectTriplePhasePath a d c b t u v).det.re+
      (a*d+a*c+d*c-(1-2*b*Real.cos u+b^2)-t^2-c*(2-2*b*Real.cos u)-
        a*(2*t*Real.cos v)+(2*t*Real.cos v-2*b*t*Real.cos (u+v))) := by
  unfold starDirectTriplePhasePath
  rw [starDirectTriple_shift_re_generic,starPlainPhasePair,starComplementPhasePair_real,
    starDirectPath_even_sum,starDirectPath_odd_sum,starDirectPath_mixed_sum]

/-  Every actual even/odd path principal triple can pay its own rank-one
adjugate loss. The two endpoint diagonals only need be at least one. -/
theorem starDirectTriplePhase_shift_bound (a d c b t u v : ℝ)
    (ha : 1≤ a) (hc : 1≤ c) (hb : 0≤ b) (ht : 0≤ t) :
    (starDirectTripleOnes (starDirectTriplePhasePath a d c b t 0 0)).det.re-
    (starDirectTripleOnes (starDirectTriplePhasePath a d c b t u v)).det.re ≤
    3*((starDirectTriplePhasePath a d c b t 0 0).det.re-
      (starDirectTriplePhasePath a d c b t u v).det.re) := by
  simp only [starDirectTriplePhase_shift_real,starDirectTriplePhase_det_real]
  have H1 := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr (Real.cos_le_one u))) (sub_nonneg.mpr hc)
  have H2 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr (Real.cos_le_one v))) (sub_nonneg.mpr ha)
  have H3 := mul_nonneg (mul_nonneg hb ht) (sub_nonneg.mpr (Real.cos_le_one (u+v)))
  simp only [add_zero,Real.cos_zero,mul_one]
  nlinarith
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftOddV1 exact Git blob 3e9f650ed9086650f96b27acf5d4531fe7264e93. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
noncomputable def starDirectTripleOddPath (a d c t v : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  starDirectTriplePath a d c 0 0 ((t:ℂ)*phase v) ((t:ℂ)*phase (-v))

lemma starDirectTripleOdd_det_real (a d c t v : ℝ) :
    (starDirectTripleOddPath a d c t v).det.re=a*d*c-a*t^2 := by
  unfold starDirectTripleOddPath
  rw [starDirectTriple_det]
  simp only [Complex.sub_re,Complex.ofReal_re,starDirectPath_scale_re,starPlainPhasePair,zero_mul,Complex.zero_re,mul_zero,sub_zero]

lemma starDirectTripleOdd_shift_real (a d c t v : ℝ) :
    (starDirectTripleOnes (starDirectTripleOddPath a d c t v)).det.re =
      (starDirectTripleOddPath a d c t v).det.re+(a*d+a*c+d*c-t^2-a*(2*t*Real.cos v)) := by
  unfold starDirectTripleOddPath
  rw [starDirectTriple_shift_re_generic,starPlainPhasePair,starDirectPath_odd_sum]
  simp only [zero_mul,Complex.zero_re,add_zero,sub_zero,mul_zero]

theorem starDirectTripleOdd_shift_bound (a d c t v : ℝ) (ha : 0≤ a) (ht : 0≤ t) :
    (starDirectTripleOnes (starDirectTripleOddPath a d c t 0)).det.re-
    (starDirectTripleOnes (starDirectTripleOddPath a d c t v)).det.re ≤
    3*((starDirectTripleOddPath a d c t 0).det.re-
      (starDirectTripleOddPath a d c t v).det.re) := by
  simp only [starDirectTripleOdd_shift_real,starDirectTripleOdd_det_real]
  have H := mul_nonneg (mul_nonneg ha ht) (sub_nonneg.mpr (Real.cos_le_one v))
  simp only [Real.cos_zero,mul_one]
  nlinarith
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftActualBaseV2 exact Git blob b7698dad902ea7e3a181e9c1e22f76400b967b64. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectThird_diag_one (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (i : Fin 6) :
    1≤ starRealDiagThird v i := by
  have h1:=hv 1; have h2:=hv 2; have h3:=hv 3; have h4:=hv 4
  have h5:=hv 5; have h6:=hv 6; have h10:=hv 10; have h11:=hv 11; have h12:=hv 12
  fin_cases i <;> simp [starRealDiagThird] <;> linarith

lemma starDirectTriple_shift_submatrix (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (f : Fin 3 → Fin 6) :
    (starThirdShifted (starFirstOrderMatrix v θ)).submatrix f f =
    starDirectTripleOnes ((starFirstOrderMatrix v θ).submatrix f f) := by
  ext i j
  rfl

noncomputable def starDirectTripleShiftGap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (s : Finset (Fin 6)) : ℝ :=
  (((starThirdShifted (starFirstOrderMatrix v 0)).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re-
  (((starThirdShifted (starFirstOrderMatrix v θ)).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re

noncomputable def starDirectTripleBaseGap (v : Fin 16→ℝ) (θ : Fin 6→ℝ) (s : Finset (Fin 6)) : ℝ :=
  (((starFirstOrderMatrix v 0).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re-
  (((starFirstOrderMatrix v θ).submatrix (Subtype.val : s→Fin 6)
    (Subtype.val : s→Fin 6)).det).re

lemma starDirectTriple_shift_transfer (v : Fin 16→ℝ) (θ : Fin 6→ℝ)
    (s : Finset (Fin 6)) (e : Fin 3≃s) (f : Fin 3→Fin 6)
    (hf : ∀ i, (e i).val=f i) (A B : Matrix (Fin 3) (Fin 3) ℂ)
    (hA : (starFirstOrderMatrix v 0).submatrix f f=A)
    (hB : (starFirstOrderMatrix v θ).submatrix f f=B)
    (H : (starDirectTripleOnes A).det.re-(starDirectTripleOnes B).det.re≤
      3*(A.det.re-B.det.re)) :
    starDirectTripleShiftGap v θ s≤3*starDirectTripleBaseGap v θ s := by
  unfold starDirectTripleShiftGap starDirectTripleBaseGap
  rw [←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v 0)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starThirdShifted (starFirstOrderMatrix v θ)).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v 0).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6)),
      ←Matrix.det_submatrix_equiv_self e ((starFirstOrderMatrix v θ).submatrix
      (Subtype.val : s→Fin 6) (Subtype.val : s→Fin 6))]
  simp only [Matrix.submatrix_submatrix,Function.comp_def,hf,starDirectTriple_shift_submatrix,hA,hB]
  exact H

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftActualPage00V2 exact Git blob a045620a71b13a7f6c53de2ea00eb6adf76c6d53. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_012 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,2}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,2}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,1,2]
  let e : Fin 3≃({0,1,2}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 7) (v 10) (φ 0) (φ 1) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 7) (v 10) (θ 0) (θ 1) (starDirectThird_diag_one v hv 0) (starDirectThird_diag_one v hv 2) (hv 7) (hv 10)

lemma starDirectTriple_actual_013 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,3}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,3}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,1,3]
  let e : Fin 3≃({0,1,3}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 3) (v 7) (0) (φ 0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 3) (v 7) (0) (θ 0) (0) (starDirectThird_diag_one v hv 0) (starDirectThird_diag_one v hv 3) (hv 7) (by norm_num)

lemma starDirectTriple_actual_014 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,1,4]
  let e : Fin 3≃({0,1,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 4) (v 7) (0) (φ 0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 1) (starRealDiagThird v 4) (v 7) (0) (θ 0) (0) (starDirectThird_diag_one v hv 0) (starDirectThird_diag_one v hv 4) (hv 7) (by norm_num)

lemma starDirectTriple_actual_015 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,1,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,1,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![1,0,5]
  let e : Fin 3≃({0,1,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 1) (starRealDiagThird v 0) (starRealDiagThird v 5) (v 7) (v 12) (-(φ 0)) (-(φ 5)) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 1) (starRealDiagThird v 0) (starRealDiagThird v 5) (v 7) (v 12) (-(θ 0)) (-(θ 5)) (starDirectThird_diag_one v hv 1) (starDirectThird_diag_one v hv 5) (hv 7) (hv 12)

lemma starDirectTriple_actual_023 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,2,3}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,2,3}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,3,0]
  let e : Fin 3≃({0,2,3}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 0) (v 8) (0) (φ 2) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 0) (v 8) (0) (θ 2) (0) (starDirectThird_diag_one v hv 2) (starDirectThird_diag_one v hv 0) (hv 8) (by norm_num)

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftActualPage01V2 exact Git blob c91865ffeb5a42a37099abb89d8da2b4cb69325a. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_024 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,2,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,2,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,2,4]
  let e : Fin 3≃({0,2,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 0) (starRealDiagThird v 2) (starRealDiagThird v 4) (0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 2) (starRealDiagThird v 4) (0) (0) (starRealDiagThird_nonneg v hv 0) (by norm_num)

lemma starDirectTriple_actual_025 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,2,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,2,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,5,0]
  let e : Fin 3≃({0,2,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 2) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (φ 5) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (θ 5) (starRealDiagThird_nonneg v hv 2) (hv 12)

lemma starDirectTriple_actual_034 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,3,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,3,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![0,3,4]
  let e : Fin 3≃({0,3,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 0) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (φ 3) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 0) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (θ 3) (starRealDiagThird_nonneg v hv 0) (hv 11)

lemma starDirectTriple_actual_035 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,3,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,3,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![3,5,0]
  let e : Fin 3≃({0,3,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 3) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (φ 5) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 3) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 12) (θ 5) (starRealDiagThird_nonneg v hv 3) (hv 12)

lemma starDirectTriple_actual_045 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({0,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({0,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,5,0]
  let e : Fin 3≃({0,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 9) (v 12) (φ 4) (φ 5) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 0) (v 9) (v 12) (θ 4) (θ 5) (starDirectThird_diag_one v hv 4) (starDirectThird_diag_one v hv 0) (hv 9) (hv 12)

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftActualPage02V2 exact Git blob b0d55ca68a2bc164d553ce9086f680278e4013fc. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_123 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,2,3}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,2,3}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![3,2,1]
  let e : Fin 3≃({1,2,3}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 3) (starRealDiagThird v 2) (starRealDiagThird v 1) (v 8) (v 10) (-(φ 2)) (-(φ 1)) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 3) (starRealDiagThird v 2) (starRealDiagThird v 1) (v 8) (v 10) (-(θ 2)) (-(θ 1)) (starDirectThird_diag_one v hv 3) (starDirectThird_diag_one v hv 1) (hv 8) (hv 10)

lemma starDirectTriple_actual_124 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,2,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,2,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,1,2]
  let e : Fin 3≃({1,2,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 4) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (φ 1) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (θ 1) (starRealDiagThird_nonneg v hv 4) (hv 10)

lemma starDirectTriple_actual_125 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,2,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,2,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![5,1,2]
  let e : Fin 3≃({1,2,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 5) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (φ 1) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 5) (starRealDiagThird v 1) (starRealDiagThird v 2) (v 10) (θ 1) (starRealDiagThird_nonneg v hv 5) (hv 10)

lemma starDirectTriple_actual_134 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,3,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,3,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![1,3,4]
  let e : Fin 3≃({1,3,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (φ 3) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 11) (θ 3) (starRealDiagThird_nonneg v hv 1) (hv 11)

lemma starDirectTriple_actual_135 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,3,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,3,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![1,3,5]
  let e : Fin 3≃({1,3,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTripleOddPath (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 5) (0) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTripleOddPath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTripleOdd_shift_bound (starRealDiagThird v 1) (starRealDiagThird v 3) (starRealDiagThird v 5) (0) (0) (starRealDiagThird_nonneg v hv 1) (by norm_num)

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftActualPage03V2 exact Git blob acc6a46ae5163292fd22e313fa148fb816bdfa29. -/

namespace Astra2.BenzenoidFourAdjacent
open Astra2.BenzenoidTwoAdjacent Matrix Polynomial
open scoped Matrix BigOperators
lemma starDirectTriple_actual_145 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({1,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({1,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,5,1]
  let e : Fin 3≃({1,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 1) (v 9) (0) (φ 4) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 1) (v 9) (0) (θ 4) (0) (starDirectThird_diag_one v hv 4) (starDirectThird_diag_one v hv 1) (hv 9) (by norm_num)

lemma starDirectTriple_actual_234 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({2,3,4}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({2,3,4}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,3,4]
  let e : Fin 3≃({2,3,4}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 8) (v 11) (φ 2) (φ 3) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 4) (v 8) (v 11) (θ 2) (θ 3) (starDirectThird_diag_one v hv 2) (starDirectThird_diag_one v hv 4) (hv 8) (hv 11)

lemma starDirectTriple_actual_235 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({2,3,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({2,3,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![2,3,5]
  let e : Fin 3≃({2,3,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 5) (v 8) (0) (φ 2) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 2) (starRealDiagThird v 3) (starRealDiagThird v 5) (v 8) (0) (θ 2) (0) (starDirectThird_diag_one v hv 2) (starDirectThird_diag_one v hv 5) (hv 8) (by norm_num)

lemma starDirectTriple_actual_245 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({2,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({2,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![4,5,2]
  let e : Fin 3≃({2,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 2) (v 9) (0) (φ 4) (0) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 4) (starRealDiagThird v 5) (starRealDiagThird v 2) (v 9) (0) (θ 4) (0) (starDirectThird_diag_one v hv 4) (starDirectThird_diag_one v hv 2) (hv 9) (by norm_num)

lemma starDirectTriple_actual_345 (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    starDirectTripleShiftGap v θ ({3,4,5}:Finset (Fin 6))≤3*starDirectTripleBaseGap v θ ({3,4,5}:Finset (Fin 6)) := by
  let f : Fin 3→Fin 6 := ![5,4,3]
  let e : Fin 3≃({3,4,5}:Finset (Fin 6)) :=
    Equiv.ofBijective (fun i=>⟨f i,by fin_cases i <;> decide⟩) (by decide)
  have E (φ : Fin 6→ℝ) : (starFirstOrderMatrix v φ).submatrix f f =
      starDirectTriplePhasePath (starRealDiagThird v 5) (starRealDiagThird v 4) (starRealDiagThird v 3) (v 9) (v 11) (-(φ 4)) (-(φ 3)) := by
    ext i j
    change starFirstOrderMatrix v φ (f i) (f j) = _
    fin_cases i <;> fin_cases j <;> 
      first | rfl | simp [f,starDirectTriplePhasePath,starDirectTriplePath,starFirstOrderMatrix,starFirstOrderOff,starRealDiagThird,
        Matrix.submatrix_apply,Complex.ofReal_add] <;> norm_num <;> ring
  apply starDirectTriple_shift_transfer v θ _ e f (fun _=>rfl) _ _
  · simpa only [Pi.zero_apply,neg_zero] using E 0
  · exact E θ
  · exact starDirectTriplePhase_shift_bound (starRealDiagThird v 5) (starRealDiagThird v 4) (starRealDiagThird v 3) (v 9) (v 11) (-(θ 4)) (-(θ 3)) (starDirectThird_diag_one v hv 5) (starDirectThird_diag_one v hv 3) (hv 9) (hv 11)

end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthShiftActualCompleteV2 exact Git blob 83d60e78e4a595cf1cf277556859711ae639522e. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
theorem starDirectTriple_shift_all (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ)
    (s : Finset (Fin 6)) (hs : s ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3) :
    starDirectTripleShiftGap v θ s≤3*starDirectTripleBaseGap v θ s := by
  have E : (Finset.univ : Finset (Fin 6)).powersetCard 3 = {{0,1,2},{0,1,3},{0,1,4},{0,1,5},{0,2,3},{0,2,4},{0,2,5},{0,3,4},{0,3,5},{0,4,5},{1,2,3},{1,2,4},{1,2,5},{1,3,4},{1,3,5},{1,4,5},{2,3,4},{2,3,5},{2,4,5},{3,4,5}} := by decide
  rw [E] at hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact starDirectTriple_actual_012 v hv θ
  · exact starDirectTriple_actual_013 v hv θ
  · exact starDirectTriple_actual_014 v hv θ
  · exact starDirectTriple_actual_015 v hv θ
  · exact starDirectTriple_actual_023 v hv θ
  · exact starDirectTriple_actual_024 v hv θ
  · exact starDirectTriple_actual_025 v hv θ
  · exact starDirectTriple_actual_034 v hv θ
  · exact starDirectTriple_actual_035 v hv θ
  · exact starDirectTriple_actual_045 v hv θ
  · exact starDirectTriple_actual_123 v hv θ
  · exact starDirectTriple_actual_124 v hv θ
  · exact starDirectTriple_actual_125 v hv θ
  · exact starDirectTriple_actual_134 v hv θ
  · exact starDirectTriple_actual_135 v hv θ
  · exact starDirectTriple_actual_145 v hv θ
  · exact starDirectTriple_actual_234 v hv θ
  · exact starDirectTriple_actual_235 v hv θ
  · exact starDirectTriple_actual_245 v hv θ
  · exact starDirectTriple_actual_345 v hv θ
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectThirdCoefficientV1 exact Git blob 03e9280d39914dd23be959a4c98604a618967241. -/

namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
/-  The third original radial coefficient follows directly from physical minors.
The 6-cycle has no triangles, and a rank-one all-ones shift can at most double
the even-edge second-coefficient gap. No Fourier debt certificate is needed. -/
theorem starDegreeGap_third_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (θ : Fin 6→ℝ) : 0≤((starDegreeGap v θ).coeff 3).re := by
  let Q := (starDegreeBase v 0).det-(starDegreeBase v θ).det
  let R := (∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det) -
    ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det
  have q2 : 0≤(Q.coeff 2).re := by
    rw [show Q.coeff 2=((starDegreeBase v 0).det.coeff 2)-((starDegreeBase v θ).det.coeff 2)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starDegreeBase_coeff_two_compare v hv θ)
  have q3 : 0≤(Q.coeff 3).re := by
    rw [show Q.coeff 3=((starDegreeBase v 0).det.coeff 3)-((starDegreeBase v θ).det.coeff 3)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starThird_det_coeff_compare v hv θ)
  have HR : (R.coeff 1).re≤(Q.coeff 2).re := by
    have H := starThird_shift_coeff_bound v hv θ
    rw [starThird_shift_det,starThird_shift_det,Polynomial.coeff_add,Polynomial.coeff_add,
      Polynomial.coeff_X_mul,Polynomial.coeff_X_mul] at H
    simp only [Q,R,Polynomial.coeff_sub,Complex.sub_re,Complex.add_re] at *
    linarith
  have E : starDegreeGap v θ = Q + Polynomial.C 3*(Polynomial.X*Q)-Polynomial.X^2*R := by
    unfold starDegreeGap
    dsimp only
    change (1+3*Polynomial.X)*Q-Polynomial.X^2*R=_
    rw [Polynomial.C_ofNat]
    ring
  rw [E,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_mul]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  norm_num <;> linarith
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectFourthCoefficientV1 exact Git blob 38b752cf1bacc316ad625f1648266030b70a1718. -/

namespace Astra2.BenzenoidFourAdjacent
open Polynomial Matrix
open scoped Matrix BigOperators
lemma starFourth_shift_coeff_bound (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i) (θ : Fin 6→ℝ) :
    ((starThirdShiftedPoly v 0).det.coeff 3).re-((starThirdShiftedPoly v θ).det.coeff 3).re ≤
      3*(((starDegreeBase v 0).det.coeff 3).re-((starDegreeBase v θ).det.coeff 3).re) := by
  unfold starThirdShiftedPoly
  rw [starDegreeBase_firstOrder v 0,starDegreeBase_firstOrder v θ,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Matrix.coeff_det_one_add_X_smul_eq_sum_minors,Matrix.coeff_det_one_add_X_smul_eq_sum_minors,
      Complex.re_sum,Complex.re_sum,Complex.re_sum,Complex.re_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun s hs=>starDirectTriple_shift_all v hv θ s hs

/-  Fourth original radial determinant coefficient, without global Fourier
allocation. Each four-principal minor is a sum of products of physical
nonnegative 2-minors, apart from a common diagonal constant. Every
three-principal-minor rank-one correction is bounded by the local
complement/plain angular payment. -/
theorem starDegreeGap_fourth_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    0≤((starDegreeGap v θ).coeff 4).re := by
  let Q := (starDegreeBase v 0).det-(starDegreeBase v θ).det
  let R := (∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det) -
    ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det
  have q3 : 0≤(Q.coeff 3).re := by
    rw [show Q.coeff 3=((starDegreeBase v 0).det.coeff 3)-((starDegreeBase v θ).det.coeff 3)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starThird_det_coeff_compare v hv θ)
  have q4 : 0≤(Q.coeff 4).re := by
    rw [show Q.coeff 4=((starDegreeBase v 0).det.coeff 4)-((starDegreeBase v θ).det.coeff 4)
      from Polynomial.coeff_sub _ _ _,Complex.sub_re]
    exact sub_nonneg.mpr (starFourth_det_coeff_compare v hv h0 h1 h2 θ)
  have HR : (R.coeff 2).re≤2*(Q.coeff 3).re := by
    have H := starFourth_shift_coeff_bound v hv θ
    rw [starThird_shift_det,starThird_shift_det,Polynomial.coeff_add,Polynomial.coeff_add,
      Polynomial.coeff_X_mul,Polynomial.coeff_X_mul] at H
    simp only [Q,R,Polynomial.coeff_sub,Complex.sub_re,Complex.add_re] at *
    linarith
  have E : starDegreeGap v θ = Q + Polynomial.C 3*(Polynomial.X*Q)-Polynomial.X^2*R := by
    unfold starDegreeGap
    dsimp only
    change (1+3*Polynomial.X)*Q-Polynomial.X^2*R=_
    rw [Polynomial.C_ofNat]
    ring
  rw [E,Polynomial.coeff_sub,Polynomial.coeff_add,Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul',Polynomial.coeff_X_mul]
  simp only [Complex.sub_re,Complex.add_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero]
  norm_num <;> linarith

theorem starDegreeGap_zero_to_four_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) (n : ℕ) (hn : n≤4) :
    0≤((starDegreeGap v θ).coeff n).re := by
  by_cases h : n≤2
  · exact starDegreeGap_low_two_direct v hv θ n h
  · by_cases h' : n=3
    · rw [h'];exact starDegreeGap_third_direct v hv θ
    · have h'' : n=4 := by omega
      rw [h''];exact starDegreeGap_fourth_direct v hv h0 h1 h2 θ
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarDirectWheelFiveCompleteV1 exact Git blob 7592ab00f7604b4a1beec9cfa9902e7448c99db1. -/

namespace Astra2.BenzenoidFourAdjacent
open Matrix
open scoped Matrix BigOperators
theorem starWheelFive_all (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ)
    (s : Finset (Fin 7)) (hs : s ∈ (Finset.univ : Finset (Fin 7)).powersetCard 5) :
    (((starWheelSeven v θ).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det).re≤
    (((starWheelSeven v 0).submatrix (Subtype.val : s→Fin 7) (Subtype.val : s→Fin 7)).det).re := by
  have E : (Finset.univ : Finset (Fin 7)).powersetCard 5 = {{0,1,2,3,4},{0,1,2,3,5},{0,1,2,3,6},{0,1,2,4,5},{0,1,2,4,6},{0,1,2,5,6},{0,1,3,4,5},{0,1,3,4,6},{0,1,3,5,6},{0,1,4,5,6},{0,2,3,4,5},{0,2,3,4,6},{0,2,3,5,6},{0,2,4,5,6},{0,3,4,5,6},{1,2,3,4,5},{1,2,3,4,6},{1,2,3,5,6},{1,2,4,5,6},{1,3,4,5,6},{2,3,4,5,6}} := by decide
  rw [E] at hs
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact starWheelFiveLocal_01234 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01235 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01236 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01245 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01246 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01256 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01345 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01346 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01356 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_01456 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_02345 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_02346 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_02356 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_02456 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_03456 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_12345 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_12346 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_12356 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_12456 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_13456 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
  · exact starWheelFiveLocal_23456 v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ

theorem starDegreeGap_fifth_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) :
    0≤((starDegreeGap v θ).coeff 5).re :=
  starWheel_original_coeff_of_principal_compare v θ 5
    (starWheelFive_all v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ)

theorem starDegreeGap_zero_to_five_direct (v : Fin 16→ℝ) (hv : ∀ i,0≤ v i)
    (h7 : v 7≤1/2) (h8 : v 8≤1/2) (h9 : v 9≤1/2)
    (h10 : v 10≤1) (h11 : v 11≤1) (h12 : v 12≤1)
    (h0 : v 1*v 2=v 13+(v 7)^2) (h1 : v 3*v 4=v 14+(v 8)^2)
    (h2 : v 5*v 6=v 15+(v 9)^2) (θ : Fin 6→ℝ) (n : ℕ) (hn : n≤5) :
    0≤((starDegreeGap v θ).coeff n).re := by
  by_cases h : n≤4
  · exact starDegreeGap_zero_to_four_direct v hv h0 h1 h2 θ n h
  · have H : n=5 := by omega
    rw [H]
    exact starDegreeGap_fifth_direct v hv h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
end Astra2.BenzenoidFourAdjacent

end

section

/- Original source BenzenoidFourAdjacentStarRadialDegreeNewDirectBand2LiteralV1 exact Git blob ade297712f6d0a4cdfe9cbaca2ce4712e06657f0. -/

namespace Astra2.StarRadialDegreeReductionV5
open Astra2.BenzenoidFourAdjacent
private theorem actual_radial_gap_literal (v : Fin 16 → ℝ) (θ : Fin 6 → ℝ) :
    (1+3*Polynomial.X)*((starDegreeBase v 0).det-(starDegreeBase v θ).det) -
      Polynomial.X^2*(∑ i, ((starDegreeBase v 0).updateRow i (fun _=>1)).det -
        ∑ i, ((starDegreeBase v θ).updateRow i (fun _=>1)).det) =
    starDegreeGap v θ := by
  unfold starDegreeGap
  dsimp only

theorem actual_degree_band_2 : H2 := by
  intro v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A hA D hD
  let d : StarScalarData := ⟨v,hn,h7,h8,h9,h10,h11,h12⟩
  have HA : A = starDegreeBase v := by
    funext φ
    apply Matrix.ext
    intro i j
    exact hA φ i j
  let F (B : (Fin 6 → ℝ) → Matrix (Fin 6) (Fin 6) (Polynomial ℂ)) :=
    (1+3*Polynomial.X)*((B 0).det-(B θ).det) -
      Polynomial.X^2*(∑ i, ((B 0).updateRow i (fun _=>1)).det -
        ∑ i, ((B θ).updateRow i (fun _=>1)).det)
  have hDF : D=F A := hD
  have E : F (starDegreeBase v)=starDegreeGap v θ := by
    exact actual_radial_gap_literal v θ
  have HD : D=starDegreeGap v θ := hDF.trans ((congrArg F HA).trans E)
  rw [HD]
  exact starDegreeGap_fifth_direct v hn h7 h8 h9 h10 h11 h12 h0 h1 h2 θ
end Astra2.StarRadialDegreeReductionV5

end

theorem OMA.solution : OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  Astra2.StarRadialDegreeReductionV5.actual_degree_band_2

