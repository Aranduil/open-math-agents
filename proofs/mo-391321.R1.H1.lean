import OMAReductions.R_mo_391321_R1
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace OMA.P_mo_391321_R1_H1

-- Section 1: Algebraic structure of the Lie algebra bAlg

abbrev I := Fin 3 × Fin 7

def M : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, 1, -1]
def T : Matrix I I ℝ := Matrix.blockDiagonal (fun _ : Fin 7 => M)
def J : Matrix I I ℝ := Matrix.blockDiagonal (fun i : Fin 7 => if i < 4 then 1 else M)

lemma M_isHermitian : M.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.conjTranspose_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]

lemma M_cubic : M ^ 3 + M ^ 2 - (2 : ℝ) • M - 1 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, pow_three, pow_two, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] <;> norm_num

def Q : Matrix (Fin 3) (Fin 3) ℝ := (M_isHermitian.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
def lam : Fin 3 → ℝ := M_isHermitian.eigenvalues

lemma Q_transpose_mul_Q : Q.transpose * Q = 1 := by
  have h := Unitary.coe_star_mul_self M_isHermitian.eigenvectorUnitary
  simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma Q_mul_Q_transpose : Q * Q.transpose = 1 := by
  have h := Unitary.coe_mul_star_self M_isHermitian.eigenvectorUnitary
  simpa [Q, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h

lemma Q_diag : Q.transpose * M * Q = Matrix.diagonal lam := by
  have h := M_isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Q, lam, Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using h

lemma lam_cubic (r : Fin 3) : lam r ^ 3 + lam r ^ 2 - 2 * lam r - 1 = 0 := by
  have h0 : Q.transpose * (M ^ 3 + M ^ 2 - (2 : ℝ) • M - 1) * Q = 0 := by
    rw [M_cubic, Matrix.mul_zero, Matrix.zero_mul]
  have h2 : Q.transpose * M ^ 2 * Q = Matrix.diagonal lam ^ 2 := by
    calc Q.transpose * M ^ 2 * Q
        = Q.transpose * M * (Q * Q.transpose) * M * Q := by
          rw [Q_mul_Q_transpose]; simp [pow_two, Matrix.mul_assoc]
      _ = (Q.transpose * M * Q) * (Q.transpose * M * Q) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam ^ 2 := by rw [Q_diag, pow_two]
  have h3 : Q.transpose * M ^ 3 * Q = Matrix.diagonal lam ^ 3 := by
    have hM3 : M ^ 3 = M ^ 2 * M := pow_succ M 2
    have hD3 : Matrix.diagonal lam ^ 3 = Matrix.diagonal lam ^ 2 * Matrix.diagonal lam :=
      pow_succ (Matrix.diagonal lam) 2
    rw [hM3, hD3]
    calc Q.transpose * (M ^ 2 * M) * Q
        = Q.transpose * M ^ 2 * (Q * Q.transpose) * M * Q := by
          rw [Q_mul_Q_transpose]; simp [Matrix.mul_assoc]
      _ = (Q.transpose * M ^ 2 * Q) * (Q.transpose * M * Q) := by simp [Matrix.mul_assoc]
      _ = Matrix.diagonal lam ^ 2 * Matrix.diagonal lam := by rw [h2, Q_diag]
  have hdiag : Matrix.diagonal lam ^ 3 + Matrix.diagonal lam ^ 2 - (2 : ℝ) • Matrix.diagonal lam - 1 = 0 := by
    rw [← h3, ← h2, ← Q_diag, ← Q_transpose_mul_Q]
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul] using h0
  have hr := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A r r) hdiag
  simpa [Matrix.diagonal_pow] using hr

lemma lam_ne_zero (r : Fin 3) : lam r ≠ 0 := by
  intro h
  have hc := lam_cubic r
  rw [h] at hc
  norm_num at hc

lemma lam_injective : Function.Injective lam := by
  intro r s hrs
  by_contra hne
  have hMQ : M * Q = Q * Matrix.diagonal lam := by
    calc M * Q = (Q * Q.transpose) * M * Q := by rw [Q_mul_Q_transpose, Matrix.one_mul]
      _ = Q * (Q.transpose * M * Q) := by simp [Matrix.mul_assoc]
      _ = Q * Matrix.diagonal lam := by rw [Q_diag]
  have heig (k : Fin 3) : M.mulVec (fun i => Q i k) = lam k • (fun i => Q i k) := by
    ext i
    have hi := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A i k) hMQ
    rw [Matrix.mul_diagonal] at hi
    change ∑ j, M i j * Q j k = lam k * Q i k
    rw [← Matrix.mul_apply, hi, mul_comm]
  let vr : Fin 3 → ℝ := fun i => Q i r
  let vs : Fin 3 → ℝ := fun i => Q i s
  let v : Fin 3 → ℝ := vs 0 • vr - vr 0 • vs
  have hv0 : v 0 = 0 := by simp [v, mul_comm]
  have hv_eig : M.mulVec v = lam r • v := by
    change M.mulVec (vs 0 • vr - vr 0 • vs) = lam r • (vs 0 • vr - vr 0 • vs)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, heig r, heig s, hrs,
      smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm (vs 0), mul_comm (vr 0)]
  have hv1 : v 1 = 0 := by
    have h0 := congrFun hv_eig 0
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hv0] at h0
    exact h0
  have hv2 : v 2 = 0 := by
    have h1 := congrFun hv_eig 1
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, hv0, hv1] at h1
    exact h1
  have hv_zero : v = 0 := by
    ext i; fin_cases i
    · exact hv0
    · exact hv1
    · exact hv2
  have hdot (k l : Fin 3) : dotProduct (fun i => Q i k) (fun i => Q i l) = if k = l then 1 else 0 := by
    have hkl := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ => A k l) Q_transpose_mul_Q
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using hkl
  have hvr0 : vr 0 = 0 := by
    have h := congrArg (fun w => dotProduct vs w) hv_zero
    simp only [v, dotProduct_sub, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h
    rw [hdot s r, hdot s s, if_neg (Ne.symm hne), if_pos rfl] at h
    linarith
  have hvr_zero : vr = 0 := by
    have hvr1 : vr 1 = 0 := by
      have h0 := congrFun (heig r) 0
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vr, hvr0] at h0
      exact h0
    have hvr2 : vr 2 = 0 := by
      have h1 := congrFun (heig r) 1
      simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, vr, hvr0, hvr1] at h1
      exact h1
    ext i; fin_cases i
    · exact hvr0
    · exact hvr1
    · exact hvr2
  have h1 := hdot r r
  rw [if_pos rfl] at h1
  change dotProduct vr vr = 1 at h1
  rw [hvr_zero, dotProduct_zero] at h1
  norm_num at h1

section LieAlgebraPart

local instance instLieRingMatrix {n : Type*} [Fintype n] [DecidableEq n] :
    LieRing (Matrix n n ℝ) := LieRing.ofAssociativeRing

local instance instLieAlgebraMatrix {n : Type*} [Fintype n] [DecidableEq n] :
    LieAlgebra ℝ (Matrix n n ℝ) := LieAlgebra.ofAssociativeAlgebra

local instance instLieRingPi {ι : Type*} (L : ι → Type*) [∀ i, LieRing (L i)] :
    LieRing (∀ i, L i) where
  bracket x y i := ⁅x i, y i⁆
  add_lie x y z := by ext i; exact add_lie (x i) (y i) (z i)
  lie_add x y z := by ext i; exact lie_add (x i) (y i) (z i)
  lie_self x := by ext i; exact lie_self (x i)
  leibniz_lie x y z := by ext i; exact leibniz_lie (x i) (y i) (z i)

local instance instLieAlgebraPi {ι : Type*} (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℝ (L i)] :
    LieAlgebra ℝ (∀ i, L i) where
  lie_smul c x y := by ext i; exact lie_smul c (x i) (y i)

def soD (d : Fin 7 → ℝ) : LieSubalgebra ℝ (Matrix (Fin 7) (Fin 7) ℝ) where
  carrier := {X | X.transpose * Matrix.diagonal d + Matrix.diagonal d * X = 0}
  add_mem' {X Y} hX hY := by
    change X.transpose * Matrix.diagonal d + Matrix.diagonal d * X = 0 at hX
    change Y.transpose * Matrix.diagonal d + Matrix.diagonal d * Y = 0 at hY
    change (X + Y).transpose * Matrix.diagonal d + Matrix.diagonal d * (X + Y) = 0
    simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
    calc X.transpose * Matrix.diagonal d + Y.transpose * Matrix.diagonal d +
          (Matrix.diagonal d * X + Matrix.diagonal d * Y)
        = (X.transpose * Matrix.diagonal d + Matrix.diagonal d * X) +
          (Y.transpose * Matrix.diagonal d + Matrix.diagonal d * Y) := by abel
      _ = 0 := by rw [hX, hY, add_zero]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    change X.transpose * Matrix.diagonal d + Matrix.diagonal d * X = 0 at hX
    change (c • X).transpose * Matrix.diagonal d + Matrix.diagonal d * (c • X) = 0
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hX, smul_zero]
  lie_mem' {X Y} hX hY := by
    change X.transpose * Matrix.diagonal d + Matrix.diagonal d * X = 0 at hX
    change Y.transpose * Matrix.diagonal d + Matrix.diagonal d * Y = 0 at hY
    have hX' : X.transpose * Matrix.diagonal d = -(Matrix.diagonal d * X) := eq_neg_of_add_eq_zero_left hX
    have hY' : Y.transpose * Matrix.diagonal d = -(Matrix.diagonal d * Y) := eq_neg_of_add_eq_zero_left hY
    change (X * Y - Y * X).transpose * Matrix.diagonal d + Matrix.diagonal d * (X * Y - Y * X) = 0
    have h1 : (X * Y).transpose * Matrix.diagonal d = Matrix.diagonal d * (Y * X) := by
      calc (X * Y).transpose * Matrix.diagonal d
          = Y.transpose * (X.transpose * Matrix.diagonal d) := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = -(Y.transpose * Matrix.diagonal d) * X := by
            rw [hX', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal d * (Y * X) := by
            rw [hY', neg_neg, Matrix.mul_assoc]
    have h2 : (Y * X).transpose * Matrix.diagonal d = Matrix.diagonal d * (X * Y) := by
      calc (Y * X).transpose * Matrix.diagonal d
          = X.transpose * (Y.transpose * Matrix.diagonal d) := by
            rw [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = -(X.transpose * Matrix.diagonal d) * Y := by
            rw [hY', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal d * (X * Y) := by
            rw [hX', neg_neg, Matrix.mul_assoc]
    rw [Matrix.transpose_sub, Matrix.sub_mul, h1, h2, Matrix.mul_sub]
    abel

lemma mem_soD_iff (d : Fin 7 → ℝ) (X : Matrix (Fin 7) (Fin 7) ℝ) :
    X ∈ soD d ↔ ∀ i j, X j i * d j + d i * X i j = 0 := by
  change X.transpose * Matrix.diagonal d + Matrix.diagonal d * X = 0 ↔ _
  rw [← Matrix.ext_iff]
  simp [Matrix.mul_diagonal, Matrix.diagonal_mul]

def basisMat (d : Fin 7 → ℝ) (a b : Fin 7) : Matrix (Fin 7) (Fin 7) ℝ :=
  Matrix.of fun i j => (if i = a ∧ j = b then d b else 0) - (if i = b ∧ j = a then d a else 0)

lemma basisMat_mem_soD (d : Fin 7 → ℝ) (a b : Fin 7) : basisMat d a b ∈ soD d := by
  rw [mem_soD_iff]
  intro i j
  simp only [basisMat, Matrix.of_apply]
  by_cases h1 : i = a ∧ j = b
  · rcases h1 with ⟨rfl, rfl⟩
    by_cases hab : i = j
    · subst hab; simp
    · simp [hab, Ne.symm hab]
  · by_cases h2 : i = b ∧ j = a
    · rcases h2 with ⟨rfl, rfl⟩
      have hij : i ≠ j := fun h => h1 ⟨h, h.symm⟩
      simp [hij, hij.symm]
    · have h3 : ¬(j = a ∧ i = b) := fun h => h2 ⟨h.2, h.1⟩
      have h4 : ¬(j = b ∧ i = a) := fun h => h1 ⟨h.2, h.1⟩
      simp [h1, h2, h3, h4]

def basisEl (d : Fin 7 → ℝ) (a b : Fin 7) : soD d :=
  ⟨basisMat d a b, basisMat_mem_soD d a b⟩

lemma basisEl_swap (d : Fin 7 → ℝ) (a b : Fin 7) : basisEl d b a = -basisEl d a b := by
  apply Subtype.ext; ext i j
  simp [basisEl, basisMat]

lemma basisEl_self (d : Fin 7 → ℝ) (a : Fin 7) : basisEl d a a = 0 := by
  apply Subtype.ext; ext i j
  simp [basisEl, basisMat]

lemma bracket_basisEl_apply (d : Fin 7 → ℝ) (p q : Fin 7) (X : soD d) (i j : Fin 7) :
    (⁅basisEl d p q, X⁆ : soD d).val i j =
      (if i = p then d q * X.val q j else 0) - (if i = q then d p * X.val p j else 0) -
      (if j = q then X.val i p * d q else 0) + (if j = p then X.val i q * d p else 0) := by
  change (basisMat d p q * X.val - X.val * basisMat d p q) i j = _
  simp only [Matrix.sub_apply, Matrix.mul_apply, basisMat, Matrix.of_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin 7, (if i = p ∧ k = q then d q else 0) * X.val k j =
      if i = p then d q * X.val q j else 0 := by
    by_cases hi : i = p
    · subst hi; simp
    · simp [hi]
  have h2 : ∑ k : Fin 7, (if i = q ∧ k = p then d p else 0) * X.val k j =
      if i = q then d p * X.val p j else 0 := by
    by_cases hi : i = q
    · subst hi; simp
    · simp [hi]
  have h3 : ∑ k : Fin 7, X.val i k * (if k = p ∧ j = q then d q else 0) =
      if j = q then X.val i p * d q else 0 := by
    by_cases hj : j = q
    · subst hj; simp
    · simp [hj]
  have h4 : ∑ k : Fin 7, X.val i k * (if k = q ∧ j = p then d p else 0) =
      if j = p then X.val i q * d p else 0 := by
    by_cases hj : j = p
    · subst hj; simp
    · simp [hj]
  rw [h1, h2, h3, h4]
  ring

lemma four_brackets (d : Fin 7 → ℝ) {a b c e f g : Fin 7}
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g)
    (hbc : b ≠ c) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g)
    (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g)
    (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (X : soD d) :
    ⁅basisEl d e g, ⁅basisEl d c f, ⁅basisEl d a e, ⁅basisEl d b c, X⁆⁆⁆⁆ =
      (-(d a * d c * d e * X.val a b)) • basisEl d f g := by
  let X1 := ⁅basisEl d b c, X⁆
  let X2 := ⁅basisEl d a e, X1⁆
  let X3 := ⁅basisEl d c f, X2⁆
  let X4 := ⁅basisEl d e g, X3⁆
  have hX1_supp : ∀ i j, i ≠ b → i ≠ c → j ≠ b → j ≠ c → X1.val i j = 0 := by
    intro i j h1 h2 h3 h4
    simp [X1, bracket_basisEl_apply, h1, h2, h3, h4]
  have hX1_ac : X1.val a c = -(X.val a b * d c) := by
    simp [X1, bracket_basisEl_apply, hab, hac, hbc.symm]
  have hX2_supp1 : ∀ i j, i ≠ a → i ≠ e → j ≠ a → j ≠ e → X2.val i j = 0 := by
    intro i j h1 h2 h3 h4
    simp [X2, bracket_basisEl_apply, h1, h2, h3, h4]
  have hX2_supp2 : ∀ i j, i ≠ b → i ≠ c → j ≠ b → j ≠ c → X2.val i j = 0 := by
    intro i j h1 h2 h3 h4
    simp only [X2, bracket_basisEl_apply]
    rw [hX1_supp e j hbe.symm hce.symm h3 h4, hX1_supp a j hab hac h3 h4,
      hX1_supp i a h1 h2 hab hac, hX1_supp i e h1 h2 hbe.symm hce.symm]
    simp
  have hX2_fL (j : Fin 7) : X2.val f j = 0 := by
    by_cases hj : j = a ∨ j = e
    · rcases hj with rfl | rfl
      · exact hX2_supp2 f j hbf.symm hcf.symm hab hac
      · exact hX2_supp2 f j hbf.symm hcf.symm hbe.symm hce.symm
    · push Not at hj
      exact hX2_supp1 f j haf.symm hef.symm hj.1 hj.2
  have hX2_fR (i : Fin 7) : X2.val i f = 0 := by
    by_cases hi : i = a ∨ i = e
    · rcases hi with rfl | rfl
      · exact hX2_supp2 i f hab hac hbf.symm hcf.symm
      · exact hX2_supp2 i f hbe.symm hce.symm hbf.symm hcf.symm
    · push Not at hi
      exact hX2_supp1 i f hi.1 hi.2 haf.symm hef.symm
  have hX2_ec : X2.val e c = d a * d c * X.val a b := by
    simp only [X2, bracket_basisEl_apply, hae.symm, hce, hac.symm, ↓reduceIte]
    rw [hX1_ac]; ring
  have hX2_ce_mul : X2.val c e * d c = -(d e * X2.val e c) :=
    eq_neg_of_add_eq_zero_left ((mem_soD_iff d X2.val).mp X2.property e c)
  have hX3_eq (i j : Fin 7) :
      X3.val i j = -(if i = f then d c * X2.val c j else 0) -
        (if j = f then X2.val i c * d f else 0) := by
    simp only [X3, bracket_basisEl_apply, hX2_fL, hX2_fR, mul_zero, zero_mul, ite_self, zero_sub,
      add_zero]
  have hX3_gL (j : Fin 7) : X3.val g j = 0 := by
    rw [hX3_eq, if_neg hfg.symm]
    have hgc : X2.val g c = 0 := hX2_supp1 g c hag.symm heg.symm hac.symm hce
    simp [hgc]
  have hX3_gR (i : Fin 7) : X3.val i g = 0 := by
    rw [hX3_eq, if_neg hfg.symm]
    have hcg' : X2.val c g = 0 := hX2_supp1 c g hac.symm hce hag.symm heg.symm
    simp [hcg']
  have hX4_eq (i j : Fin 7) :
      X4.val i j = -(if i = g then d e * X3.val e j else 0) -
        (if j = g then X3.val i e * d g else 0) := by
    simp only [X4, bracket_basisEl_apply, hX3_gL, hX3_gR, mul_zero, zero_mul, ite_self, zero_sub,
      add_zero]
  apply Subtype.ext
  ext i j
  change X4.val i j = (-(d a * d c * d e * X.val a b)) * basisMat d f g i j
  rw [hX4_eq, hX3_eq e j, hX3_eq i e]
  simp only [basisMat, Matrix.of_apply, hef, ↓reduceIte, neg_zero, zero_sub, sub_zero]
  by_cases hi : i = f
  · subst hi
    by_cases hj : j = g
    · subst hj
      simp only [hfg, hfg.symm, ↓reduceIte, neg_zero, zero_sub, sub_zero, neg_neg, true_and, and_false]
      have hmul : d c * X2.val c e * d j = -(d a * d c * d e * X.val a b) * d j := by
        calc d c * X2.val c e * d j = (X2.val c e * d c) * d j := by ring
          _ = -(d e * X2.val e c) * d j := by rw [hX2_ce_mul]
          _ = -(d a * d c * d e * X.val a b) * d j := by rw [hX2_ec]; ring
      linarith
    · simp [hj, hfg, hfg.symm]
  · by_cases hi' : i = g
    · subst hi'
      by_cases hj : j = f
      · subst hj
        simp only [hfg, hfg.symm, ↓reduceIte, neg_zero, zero_sub, sub_zero, neg_neg, true_and,
          and_false]
        rw [hX2_ec]; ring
      · simp [hj, hfg, hfg.symm]
    · simp [hi, hi']

lemma bracket_basisEl_basisEl (d : Fin 7 → ℝ) {p q r : Fin 7} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    ⁅basisEl d p q, basisEl d q r⁆ = d q • basisEl d p r := by
  apply Subtype.ext; ext i j
  rw [bracket_basisEl_apply]
  simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, basisEl, basisMat, Matrix.of_apply]
  by_cases hi : i = p
  · subst hi
    by_cases hj : j = r
    · subst hj; simp_all [hpr.symm]
    · by_cases hjq : j = q
      · subst hjq; simp_all [hpq.symm, hqr.symm]
      · simp_all [hpq.symm, hqr.symm, hpr.symm]
  · by_cases hi' : i = r
    · subst hi'
      by_cases hj : j = p
      · subst hj; simp_all [hpr.symm]
      · by_cases hjq : j = q
        · subst hjq; simp_all [hpq.symm, hqr.symm]
        · simp_all [hpq.symm, hqr.symm, hpr.symm]
    · by_cases hiq : i = q
      · subst hiq
        by_cases hjp : j = p
        · subst hjp; simp_all [hpq.symm, hqr.symm]
        · by_cases hjr : j = r
          · subst hjr; simp_all [hpq.symm, hqr.symm]
          · simp_all
      · simp_all

lemma exists_six_distinct (a b : Fin 7) (hab : a ≠ b) :
    ∃ c e f g : Fin 7,
      a ≠ c ∧ a ≠ e ∧ a ≠ f ∧ a ≠ g ∧
      b ≠ c ∧ b ≠ e ∧ b ≠ f ∧ b ≠ g ∧
      c ≠ e ∧ c ≠ f ∧ c ≠ g ∧
      e ≠ f ∧ e ≠ g ∧ f ≠ g := by
  have h1 : (Finset.univ.erase a |>.erase b).card = 5 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.erase a |>.erase b).card)
  have h2 : ((Finset.univ.erase a |>.erase b).erase c).card = 4 := by
    rw [Finset.card_erase_of_mem hc, h1]
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < ((Finset.univ.erase a |>.erase b).erase c).card)
  have h3 : (((Finset.univ.erase a |>.erase b).erase c).erase e).card = 3 := by
    rw [Finset.card_erase_of_mem he, h2]
  obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (((Finset.univ.erase a |>.erase b).erase c).erase e).card)
  have h4 : ((((Finset.univ.erase a |>.erase b).erase c).erase e).erase f).card = 2 := by
    rw [Finset.card_erase_of_mem hf, h3]
  obtain ⟨g, hg⟩ := Finset.card_pos.mp (by omega : 0 < ((((Finset.univ.erase a |>.erase b).erase c).erase e).erase f).card)
  simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc he hf hg
  exact ⟨c, e, f, g, hc.2.symm, he.2.2.symm, hf.2.2.2.symm, hg.2.2.2.2.symm,
    hc.1.symm, he.2.1.symm, hf.2.2.1.symm, hg.2.2.2.1.symm,
    he.1.symm, hf.2.1.symm, hg.2.2.1.symm,
    hf.1.symm, hg.2.1.symm, hg.1.symm⟩

lemma soD_eq_sum_basisEl (d : Fin 7 → ℝ) (hd : ∀ i, d i ≠ 0) (X : soD d) :
    X = ∑ i : Fin 7, ∑ j : Fin 7, if i < j then (X.val i j / d j) • basisEl d i j else 0 := by
  apply Subtype.ext
  ext r s
  have hcoe (t : Finset (Fin 7)) (f : Fin 7 → soD d) :
      (∑ k ∈ t, f k : soD d).val = ∑ k ∈ t, (f k).val :=
    map_sum (soD d).incl.toLinearMap f t
  rw [hcoe]
  simp_rw [hcoe]
  simp only [Matrix.sum_apply]
  have hterm (i j : Fin 7) :
      (if i < j then (X.val i j / d j) • basisEl d i j else 0 : soD d).val r s =
      (if i = r ∧ j = s ∧ r < s then X.val r s else 0) -
      (if i = s ∧ j = r ∧ s < r then (X.val s r / d r) * d s else 0) := by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul,
        basisEl, basisMat, Matrix.of_apply, mul_sub]
      by_cases h1 : r = i ∧ s = j
      · rcases h1 with ⟨rfl, rfl⟩
        have hne : r ≠ s := ne_of_lt hij
        have hnot : ¬ s < r := not_lt.mpr hij.le
        simp [hne, hne.symm, hij, hnot, div_mul_cancel₀ _ (hd s)]
      · by_cases h2 : r = j ∧ s = i
        · rcases h2 with ⟨rfl, rfl⟩
          have hne : s ≠ r := ne_of_lt hij
          have hnot : ¬ r < s := not_lt.mpr hij.le
          simp [hne, hne.symm, hij, hnot]
        · have h1' : ¬(i = r ∧ j = s ∧ r < s) := fun h => h1 ⟨h.1.symm, h.2.1.symm⟩
          have h2' : ¬(i = s ∧ j = r ∧ s < r) := fun h => h2 ⟨h.2.1.symm, h.1.symm⟩
          simp [h1, h2, h1', h2']
    · have h1' : ¬(i = r ∧ j = s ∧ r < s) := fun h => hij (h.1 ▸ h.2.1 ▸ h.2.2)
      have h2' : ¬(i = s ∧ j = r ∧ s < r) := fun h => hij (h.1 ▸ h.2.1 ▸ h.2.2)
      simp [hij, h1', h2']
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin 7, ∑ j : Fin 7, if i = r ∧ j = s ∧ r < s then X.val r s else 0) =
      if r < s then X.val r s else 0 := by
    by_cases h : r < s <;> simp [h, ite_and]
  have hs2 : (∑ i : Fin 7, ∑ j : Fin 7, if i = s ∧ j = r ∧ s < r then (X.val s r / d r) * d s else 0) =
      if s < r then (X.val s r / d r) * d s else 0 := by
    by_cases h : s < r <;> simp [h, ite_and]
  rw [hs1, hs2]
  rcases lt_trichotomy r s with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp only [lt_irrefl, ↓reduceIte, sub_self]
    have hdiag := (mem_soD_iff d X.val).mp X.property r r
    have h2 : (2 * d r) * X.val r r = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero (hd r))
  · simp only [h, not_lt.mpr h.le, ↓reduceIte, zero_sub]
    have hskew := (mem_soD_iff d X.val).mp X.property r s
    field_simp [hd r]
    linarith

lemma soD_isSimple (d : Fin 7 → ℝ) (hd : ∀ i, d i ≠ 0) : LieAlgebra.IsSimple ℝ (soD d) where
  non_abelian := by
    intro hab
    have h := hab.trivial (basisEl d 0 1) (basisEl d 1 2)
    rw [bracket_basisEl_basisEl d (by decide) (by decide) (by decide)] at h
    have h02 := congrArg (fun X : soD d => X.val 0 2) h
    simp [basisEl, basisMat] at h02
    rcases h02 with h1 | h2
    · exact hd 1 h1
    · exact hd 2 h2
  eq_bot_or_eq_top K := by
    by_cases hK : K = ⊥
    · exact Or.inl hK
    · right
      have hne : ∃ X : soD d, X ∈ K ∧ X ≠ 0 := by
        by_contra h
        push Not at h
        apply hK
        rw [eq_bot_iff]
        intro X hX
        exact h X hX
      obtain ⟨X, hXK, hX0⟩ := hne
      have hex : ∃ a b : Fin 7, X.val a b ≠ 0 := by
        by_contra h; push Not at h
        exact hX0 (Subtype.ext (Matrix.ext h))
      obtain ⟨a, b, hab_val⟩ := hex
      have hab : a ≠ b := by
        rintro rfl
        have hdiag := (mem_soD_iff d X.val).mp X.property a a
        have h2 : (2 * d a) * X.val a a = 0 := by linarith
        exact hab_val ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero (hd a)))
      obtain ⟨c, e, f, g, hac, hae, haf, hag, hbc, hbe, hbf, hbg, hce, hcf, hcg, hef, heg, hfg⟩ :=
        exists_six_distinct a b hab
      have h4mem : ⁅basisEl d e g, ⁅basisEl d c f, ⁅basisEl d a e, ⁅basisEl d b c, X⁆⁆⁆⁆ ∈ K :=
        K.lie_mem (K.lie_mem (K.lie_mem (K.lie_mem hXK)))
      rw [four_brackets d hab hac hae haf hag hbc hbe hbf hbg hce hcf hcg hef heg hfg X] at h4mem
      have hcoeff : -(d a * d c * d e * X.val a b) ≠ 0 := by
        simp [hd a, hd c, hd e, hab_val]
      have hfg_mem : basisEl d f g ∈ K := by
        have := K.smul_mem' (-(d a * d c * d e * X.val a b))⁻¹ h4mem
        rwa [smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at this
      have hfk_mem (k : Fin 7) : basisEl d f k ∈ K := by
        by_cases hkf : k = f
        · subst hkf; rw [basisEl_self]; exact K.zero_mem
        · by_cases hkg : k = g
          · subst hkg; exact hfg_mem
          · have hmem : ⁅basisEl d f g, basisEl d g k⁆ ∈ K := by
              rw [← lie_skew]
              exact neg_mem (K.lie_mem hfg_mem)
            rw [bracket_basisEl_basisEl d hfg (Ne.symm hkf) (Ne.symm hkg)] at hmem
            have := K.smul_mem' (d g)⁻¹ hmem
            rwa [smul_smul, inv_mul_cancel₀ (hd g), one_smul] at this
      have hall_mem (i j : Fin 7) : basisEl d i j ∈ K := by
        by_cases hij : i = j
        · subst hij; rw [basisEl_self]; exact K.zero_mem
        · by_cases hif : i = f
          · subst hif; exact hfk_mem j
          · by_cases hjf : j = f
            · subst hjf; rw [basisEl_swap]; exact neg_mem (hfk_mem i)
            · have hmem : ⁅basisEl d i f, basisEl d f j⁆ ∈ K := by
                rw [← lie_skew]
                exact neg_mem (K.lie_mem (by rw [basisEl_swap]; exact neg_mem (hfk_mem i)))
              rw [bracket_basisEl_basisEl d hif hij (Ne.symm hjf)] at hmem
              have := K.smul_mem' (d f)⁻¹ hmem
              rwa [smul_smul, inv_mul_cancel₀ (hd f), one_smul] at this
      rw [eq_top_iff]
      intro Y _
      rw [soD_eq_sum_basisEl d hd Y]
      refine K.toSubmodule.sum_mem fun i _ => K.toSubmodule.sum_mem fun j _ => ?_
      split_ifs
      · exact K.smul_mem' _ (hall_mem i j)
      · exact K.zero_mem

def coordIdeal {ι : Type*} [DecidableEq ι] (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℝ (L i)] (r : ι) : LieIdeal ℝ (∀ i, L i) where
  carrier := {x | ∀ s ≠ r, x s = 0}
  add_mem' {x y} hx hy s hs := by
    change x s + y s = 0
    rw [hx s hs, hy s hs, add_zero]
  zero_mem' s _ := rfl
  smul_mem' c {x} hx s hs := by
    change c • x s = 0
    rw [hx s hs, smul_zero]
  lie_mem {x y} hy s hs := by
    change ⁅x s, y s⁆ = 0
    rw [hy s hs, lie_zero]

lemma pi_isSemisimple {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Type*)
    [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℝ (L i)] [∀ i, LieAlgebra.IsSimple ℝ (L i)] :
    LieAlgebra.IsSemisimple ℝ (∀ i, L i) := by
  have hsingle_mem (K : LieIdeal ℝ (∀ i, L i)) (r : ι) (hne : ∃ x ∈ K, x r ≠ 0) :
      coordIdeal L r ≤ K := by
    let P : LieIdeal ℝ (L r) := {
      carrier := {z | ∃ x ∈ K, x r = z}
      add_mem' := by rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩; exact ⟨x + y, K.add_mem' hx hy, rfl⟩
      zero_mem' := ⟨0, K.zero_mem, rfl⟩
      smul_mem' := by rintro c _ ⟨x, hx, rfl⟩; exact ⟨c • x, K.smul_mem' c hx, rfl⟩
      lie_mem := by
        rintro y _ ⟨x, hx, rfl⟩
        exact ⟨⁅Pi.single r y, x⁆, K.lie_mem hx, by change ⁅Pi.single r y r, x r⁆ = ⁅y, x r⁆; simp⟩ }
    have hPne : P ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hxK, hxr⟩ := hne
      have : x r ∈ P := ⟨x, hxK, rfl⟩
      rw [hbot] at this
      exact hxr this
    have hPtop : P = ⊤ := (LieAlgebra.IsSimple.eq_bot_or_eq_top P).resolve_left hPne
    let Q' : LieIdeal ℝ (L r) := {
      carrier := {w | Pi.single r w ∈ K}
      add_mem' := by intro u v hu hv; simpa [Pi.single_add] using K.add_mem' hu hv
      zero_mem' := by simp [K.zero_mem]
      smul_mem' := by intro c u hu; simpa [Pi.single_smul] using K.smul_mem' c hu
      lie_mem := by
        intro u v hv
        have h : ⁅Pi.single r u, Pi.single r v⁆ ∈ K := K.lie_mem hv
        have heq : (⁅Pi.single r u, Pi.single r v⁆ : ∀ i, L i) = Pi.single r ⁅u, v⁆ := by
          ext s; by_cases hs : s = r
          · subst hs; change ⁅Pi.single s u s, Pi.single s v s⁆ = _; simp
          · change ⁅Pi.single r u s, Pi.single r v s⁆ = _; simp [Pi.single_eq_of_ne hs]
        rwa [heq] at h }
    have hQne : Q' ≠ ⊥ := by
      intro hbot
      have hna := (LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L r))
      apply hna
      constructor
      intro y z
      have hzP : z ∈ P := by rw [hPtop]; trivial
      obtain ⟨x, hxK, hxr⟩ := hzP
      have hmem : ⁅Pi.single r y, x⁆ ∈ K := K.lie_mem hxK
      have heq : (⁅Pi.single r y, x⁆ : ∀ i, L i) = Pi.single r ⁅y, z⁆ := by
        ext s; by_cases hs : s = r
        · subst hs; change ⁅Pi.single s y s, x s⁆ = _; simp [hxr]
        · change ⁅Pi.single r y s, x s⁆ = _; simp [Pi.single_eq_of_ne hs]
      have hQmem : ⁅y, z⁆ ∈ Q' := by change Pi.single r ⁅y, z⁆ ∈ K; rwa [← heq]
      rw [hbot] at hQmem
      exact hQmem
    have hQtop : Q' = ⊤ := (LieAlgebra.IsSimple.eq_bot_or_eq_top Q').resolve_left hQne
    intro x hx
    have hx_eq : x = Pi.single r (x r) := by
      ext s; by_cases hs : s = r
      · subst hs; simp
      · simp [Pi.single_eq_of_ne hs, hx s hs]
    rw [hx_eq]
    have : x r ∈ Q' := by rw [hQtop]; trivial
    exact this
  have hcoord_ne_bot (r : ι) : coordIdeal L r ≠ ⊥ := by
    intro hbot
    have hna := LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L r)
    apply hna; constructor; intro y z
    have hy : Pi.single r y ∈ coordIdeal L r := fun s hs => Pi.single_eq_of_ne hs y
    rw [hbot] at hy
    have h0 : y = 0 := by simpa using congrFun hy r
    simp [h0]
  have hcoord_atom (r : ι) : IsAtom (coordIdeal L r) := by
    refine ⟨hcoord_ne_bot r, fun K hK => ?_⟩
    by_contra hne
    have hex : ∃ x ∈ K, x ≠ 0 := by
      by_contra h; push Not at h; exact hne (eq_bot_iff.mpr h)
    obtain ⟨x, hxK, hx0⟩ := hex
    have hxr : x r ≠ 0 := by
      intro h0
      apply hx0; ext s
      by_cases hs : s = r
      · subst hs; exact h0
      · exact hK.le hxK s hs
    exact ne_of_lt hK (le_antisymm hK.le (hsingle_mem K r ⟨x, hxK, hxr⟩))
  have hatom_eq (K : LieIdeal ℝ (∀ i, L i)) (hK : IsAtom K) : ∃ r, K = coordIdeal L r := by
    have hex : ∃ x ∈ K, x ≠ 0 := by
      by_contra h; push Not at h; exact hK.1 (eq_bot_iff.mpr h)
    obtain ⟨x, hxK, hx0⟩ := hex
    have hexr : ∃ r, x r ≠ 0 := by
      by_contra h; push Not at h; exact hx0 (funext h)
    obtain ⟨r, hxr⟩ := hexr
    have hle : coordIdeal L r ≤ K := hsingle_mem K r ⟨x, hxK, hxr⟩
    exact ⟨r, (eq_or_lt_of_le hle).resolve_right (fun hlt => hcoord_ne_bot r (hK.2 _ hlt)) |>.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hx : x = ∑ r : ι, Pi.single r (x r) := by
      ext s; simp [Finset.sum_apply]
    rw [hx]
    refine (sSup {K : LieIdeal ℝ (∀ i, L i) | IsAtom K}).toSubmodule.sum_mem fun r _ => ?_
    have hle : coordIdeal L r ≤ sSup {K : LieIdeal ℝ (∀ i, L i) | IsAtom K} :=
      le_sSup (hcoord_atom r)
    exact hle (fun s hs => Pi.single_eq_of_ne hs (x r))
  · intro K hK
    obtain ⟨r, rfl⟩ := hatom_eq K hK
    rw [disjoint_iff, eq_bot_iff]
    intro x ⟨hx1, hx2⟩
    let Z : LieIdeal ℝ (∀ i, L i) := {
      carrier := {y | y r = 0}
      add_mem' := fun {a b} ha hb => by change a r + b r = 0; rw [ha, hb, add_zero]
      zero_mem' := rfl
      smul_mem' := fun c {a} ha => by change c • a r = 0; rw [ha, smul_zero]
      lie_mem := fun {a b} hb => by change ⁅a r, b r⁆ = 0; rw [hb, lie_zero] }
    have hsup_le : sSup ({A : LieIdeal ℝ (∀ i, L i) | IsAtom A} \ {coordIdeal L r}) ≤ Z := by
      apply sSup_le
      rintro A ⟨hA, hAne⟩
      obtain ⟨s, rfl⟩ := hatom_eq A hA
      have hsr : r ≠ s := by rintro rfl; exact hAne rfl
      intro y hy; exact hy r hsr
    ext s
    by_cases hs : s = r
    · subst hs; exact hsup_le hx2
    · exact hx1 s hs
  · intro K hK
    obtain ⟨r, rfl⟩ := hatom_eq K hK
    intro hab
    apply LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L r)
    constructor; intro y z
    have h := hab.trivial ⟨Pi.single r y, fun s hs => Pi.single_eq_of_ne hs y⟩
      ⟨Pi.single r z, fun s hs => Pi.single_eq_of_ne hs z⟩
    have hval := congrArg (fun u : coordIdeal L r => u.val r) h
    change ⁅Pi.single r y r, Pi.single r z r⁆ = 0 at hval
    simpa using hval

lemma isSemisimple_of_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] (e : L₁ ≃ₗ⁅ℝ⁆ L₂) [h : LieAlgebra.IsSemisimple ℝ L₁] :
    LieAlgebra.IsSemisimple ℝ L₂ := by
  let φ : LieIdeal ℝ L₁ ≃o LieIdeal ℝ L₂ := {
    toFun := fun I => {
      carrier := e '' (I : Set L₁)
      add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem' ha hb, map_add e a b⟩
      zero_mem' := ⟨0, I.zero_mem, map_zero e⟩
      smul_mem' := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨c • a, I.smul_mem' c ha, map_smul e c a⟩
      lie_mem := by
        rintro y _ ⟨a, ha, rfl⟩
        exact ⟨⁅e.symm y, a⁆, I.lie_mem ha, by rw [e.map_lie, e.apply_symm_apply]⟩ }
    invFun := fun J => {
      carrier := e.symm '' (J : Set L₂)
      add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, J.add_mem' ha hb, map_add e.symm a b⟩
      zero_mem' := ⟨0, J.zero_mem, map_zero e.symm⟩
      smul_mem' := by rintro c _ ⟨a, ha, rfl⟩; exact ⟨c • a, J.smul_mem' c ha, map_smul e.symm c a⟩
      lie_mem := by
        rintro y _ ⟨a, ha, rfl⟩
        exact ⟨⁅e y, a⁆, J.lie_mem ha, by rw [e.symm.map_lie, e.symm_apply_apply]⟩ }
    left_inv := fun I => by
      ext x; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; simpa [← h] using ha
      · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
    right_inv := fun J => by
      ext y; constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, h⟩; simpa [← h] using ha
      · intro hy; exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
    map_rel_iff' := by
      intro I₁ I₂; constructor
      · intro hle x hx
        have : e x ∈ (e '' (I₂ : Set L₁)) := hle ⟨x, hx, rfl⟩
        rcases this with ⟨y, hy, hye⟩
        rwa [← e.injective hye]
      · rintro hle _ ⟨x, hx, rfl⟩; exact ⟨x, hle hx, rfl⟩ }
  have hle_symm (A : LieIdeal ℝ L₁) (B : LieIdeal ℝ L₂) : A ≤ φ.symm B ↔ φ A ≤ B := by
    simpa using (φ.map_rel_iff (a := A) (b := φ.symm B)).symm
  have hφ_bot : φ ⊥ = ⊥ := eq_bot_iff.mpr ((hle_symm ⊥ ⊥).mp bot_le)
  have hφ_top : φ ⊤ = ⊤ := eq_top_iff.mpr (by
    have := φ.monotone (le_top (a := φ.symm ⊤))
    rwa [φ.apply_symm_apply] at this)
  have hφ_inf (A B : LieIdeal ℝ L₁) : φ (A ⊓ B) = φ A ⊓ φ B := by
    refine le_antisymm (le_inf (φ.monotone inf_le_left) (φ.monotone inf_le_right)) ?_
    have h1 : φ.symm (φ A ⊓ φ B) ≤ A := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact inf_le_left
    have h2 : φ.symm (φ A ⊓ φ B) ≤ B := by
      rw [← φ.map_rel_iff, φ.apply_symm_apply]; exact inf_le_right
    have h3 := φ.monotone (le_inf h1 h2)
    rwa [φ.apply_symm_apply] at h3
  have hφ_sSup (s : Set (LieIdeal ℝ L₁)) : φ (sSup s) = sSup (φ '' s) := by
    refine le_antisymm ?_ (sSup_le (by rintro _ ⟨I, hI, rfl⟩; exact φ.monotone (le_sSup hI)))
    exact (hle_symm _ _).mp (sSup_le fun I hI => (hle_symm I _).mpr (le_sSup ⟨I, hI, rfl⟩))
  have hφ_atom (I : LieIdeal ℝ L₁) : IsAtom (φ I) ↔ IsAtom I := by
    constructor
    · rintro ⟨hne, hlt⟩
      refine ⟨fun h0 => hne (by rw [h0, hφ_bot]), fun K hK => ?_⟩
      have h1 : φ K = ⊥ := hlt (φ K) (φ.strictMono hK)
      exact φ.injective (h1.trans hφ_bot.symm)
    · rintro ⟨hne, hlt⟩
      refine ⟨fun h0 => hne (φ.injective (h0.trans hφ_bot.symm)), fun K hK => ?_⟩
      have h1 : φ.symm K < I := by rwa [← φ.lt_iff_lt, φ.apply_symm_apply]
      have h2 : φ.symm K = ⊥ := hlt (φ.symm K) h1
      calc K = φ (φ.symm K) := (φ.apply_symm_apply K).symm
        _ = φ ⊥ := by rw [h2]
        _ = ⊥ := hφ_bot
  have hatoms : {J : LieIdeal ℝ L₂ | IsAtom J} = φ '' {I : LieIdeal ℝ L₁ | IsAtom I} := by
    ext J; constructor
    · intro hJ; exact ⟨φ.symm J, (hφ_atom (φ.symm J)).mp (by rwa [φ.apply_symm_apply]), φ.apply_symm_apply J⟩
    · rintro ⟨I, hI, rfl⟩; exact (hφ_atom I).mpr hI
  refine ⟨?_, ?_, ?_⟩
  · rw [hatoms, ← hφ_sSup, h.sSup_atoms_eq_top, hφ_top]
  · intro J hJ
    obtain ⟨I, hI, rfl⟩ := hatoms ▸ hJ
    have hset : {J' : LieIdeal ℝ L₂ | IsAtom J'} \ {φ I} =
        φ '' ({I' : LieIdeal ℝ L₁ | IsAtom I'} \ {I}) := by
      rw [hatoms, Set.image_sdiff φ.injective, Set.image_singleton]
    rw [hset, ← hφ_sSup, disjoint_iff, ← hφ_inf, ← hφ_bot]
    exact congrArg φ (disjoint_iff.mp (h.sSupIndep_isAtom hI))
  · intro J hJ hab
    have hI : IsAtom (φ.symm J) := (hφ_atom (φ.symm J)).mp (by rwa [φ.apply_symm_apply])
    apply h.non_abelian_of_isAtom (φ.symm J) hI
    constructor; intro x y
    have hxy := hab.trivial ⟨e x.val, by
      have : x.val ∈ e.symm '' (J : Set L₂) := x.property
      rcases this with ⟨a, ha, hae⟩; rwa [← hae, e.apply_symm_apply]⟩
      ⟨e y.val, by
        have : y.val ∈ e.symm '' (J : Set L₂) := y.property
        rcases this with ⟨a, ha, hae⟩; rwa [← hae, e.apply_symm_apply]⟩
    have hval : ⁅e x.val, e y.val⁆ = 0 := congrArg Subtype.val hxy
    rw [← e.map_lie] at hval
    have h0 : ⁅x.val, y.val⁆ = 0 := e.injective (by change e ⁅x.val, y.val⁆ = e 0; rw [hval, map_zero])
    exact Subtype.ext h0

def bAlg : LieSubalgebra ℝ (Matrix I I ℝ) where
  carrier := {X | T * X = X * T ∧ X.transpose * J + J * X = 0}
  add_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_add, Matrix.add_mul, hX.1, hY.1]
    · simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]
      calc X.transpose * J + Y.transpose * J + (J * X + J * Y)
          = (X.transpose * J + J * X) + (Y.transpose * J + J * Y) := by abel
        _ = 0 := by rw [hX.2, hY.2, add_zero]
  zero_mem' := by simp
  smul_mem' c {X} hX := by
    refine ⟨?_, ?_⟩
    · simp [hX.1]
    · simp [Matrix.transpose_smul, ← smul_add, hX.2]
  lie_mem' {X Y} hX hY := by
    change T * (X * Y - Y * X) = (X * Y - Y * X) * T ∧
      (X * Y - Y * X).transpose * J + J * (X * Y - Y * X) = 0
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hX.1, hY.1]
      simp only [Matrix.mul_assoc, hX.1, hY.1]
    · have hX' : X.transpose * J = -(J * X) := eq_neg_of_add_eq_zero_left hX.2
      have hY' : Y.transpose * J = -(J * Y) := eq_neg_of_add_eq_zero_left hY.2
      have h1 : (X * Y).transpose * J = J * (Y * X) := by
        calc (X * Y).transpose * J
            = Y.transpose * (X.transpose * J) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = -(Y.transpose * J) * X := by rw [hX', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = J * (Y * X) := by rw [hY', neg_neg, Matrix.mul_assoc]
      have h2 : (Y * X).transpose * J = J * (X * Y) := by
        calc (Y * X).transpose * J
            = X.transpose * (Y.transpose * J) := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = -(X.transpose * J) * Y := by rw [hY', Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = J * (X * Y) := by rw [hX', neg_neg, Matrix.mul_assoc]
      rw [Matrix.transpose_sub, Matrix.sub_mul, h1, h2, Matrix.mul_sub]
      abel

def dVec (r : Fin 3) (i : Fin 7) : ℝ := if i < 4 then 1 else lam r

lemma dVec_ne_zero (r : Fin 3) (i : Fin 7) : dVec r i ≠ 0 := by
  unfold dVec
  split_ifs
  · exact one_ne_zero
  · exact lam_ne_zero r

def P : Matrix I I ℝ := Matrix.blockDiagonal (fun _ : Fin 7 => Q)

lemma P_transpose_mul_P : P.transpose * P = 1 := by
  unfold P
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp [Q_transpose_mul_Q, Matrix.one_apply]
  · simp [hij]

lemma P_mul_P_transpose : P * P.transpose = 1 := by
  unfold P
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp [Q_mul_Q_transpose, Matrix.one_apply]
  · simp [hij]

lemma P_conj_T : P.transpose * T * P = Matrix.diagonal (fun p : I => lam p.1) := by
  unfold P T
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.blockDiagonal_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  by_cases hij : i = j
  · subst hij; simp [Q_diag, Matrix.diagonal_apply]
  · simp [hij]

lemma P_conj_J : P.transpose * J * P = Matrix.diagonal (fun p : I => dVec p.1 p.2) := by
  unfold P J
  rw [Matrix.blockDiagonal_transpose, ← Matrix.blockDiagonal_mul, ← Matrix.blockDiagonal_mul]
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.blockDiagonal_apply, Matrix.diagonal_apply, Prod.mk.injEq, dVec]
  by_cases hij : i = j
  · subst hij
    by_cases h4 : i < 4
    · simp [h4, Q_transpose_mul_Q, Matrix.one_apply]
    · simp [h4, Q_diag, Matrix.diagonal_apply]
  · simp [hij]

def bAlgEquivPi : bAlg ≃ₗ⁅ℝ⁆ (∀ r : Fin 3, soD (dVec r)) where
  toFun X r := ⟨Matrix.of fun i j => (P.transpose * X.val * P) (r, i) (r, j), by
    rw [mem_soD_iff]
    intro i j
    have hJ : (P.transpose * X.val * P).transpose * (P.transpose * J * P) +
        (P.transpose * J * P) * (P.transpose * X.val * P) = 0 := by
      have h1 : (P.transpose * X.val * P).transpose * (P.transpose * J * P) =
          P.transpose * (X.val.transpose * J) * P := by
        calc (P.transpose * X.val * P).transpose * (P.transpose * J * P)
            = P.transpose * X.val.transpose * (P * P.transpose) * J * P := by
              simp [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = P.transpose * (X.val.transpose * J) * P := by
              rw [P_mul_P_transpose]; simp [Matrix.mul_assoc]
      have h2 : (P.transpose * J * P) * (P.transpose * X.val * P) =
          P.transpose * (J * X.val) * P := by
        calc P.transpose * J * P * (P.transpose * X.val * P)
            = P.transpose * J * (P * P.transpose) * X.val * P := by simp [Matrix.mul_assoc]
          _ = P.transpose * (J * X.val) * P := by rw [P_mul_P_transpose]; simp [Matrix.mul_assoc]
      rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, X.property.2, Matrix.mul_zero, Matrix.zero_mul]
    rw [P_conj_J] at hJ
    have hij := congrArg (fun A : Matrix I I ℝ => A (r, i) (r, j)) hJ
    simpa only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Matrix.transpose_apply, Matrix.zero_apply, Matrix.of_apply] using hij⟩
  invFun Y := ⟨P * (Matrix.of fun p q : I => if p.1 = q.1 then (Y p.1).val p.2 q.2 else 0) * P.transpose, by
    let Z : Matrix I I ℝ := Matrix.of fun p q => if p.1 = q.1 then (Y p.1).val p.2 q.2 else 0
    have hZT : Matrix.diagonal (fun p : I => lam p.1) * Z = Z * Matrix.diagonal (fun p : I => lam p.1) := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [Z, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; simp [mul_comm]
      · simp [hab]
    have hZJ : Z.transpose * Matrix.diagonal (fun p : I => dVec p.1 p.2) +
        Matrix.diagonal (fun p : I => dVec p.1 p.2) * Z = 0 := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.zero_apply]
      simp only [Z, Matrix.of_apply]
      by_cases hab : a = b
      · subst hab; simp [(mem_soD_iff _ _).mp (Y a).property i j]
      · simp [hab, Ne.symm hab]
    have hT_eq : T = P * Matrix.diagonal (fun p : I => lam p.1) * P.transpose := by
      rw [← P_conj_T]
      calc T = (P * P.transpose) * T * (P * P.transpose) := by
              rw [P_mul_P_transpose, Matrix.one_mul, Matrix.mul_one]
        _ = P * (P.transpose * T * P) * P.transpose := by simp [Matrix.mul_assoc]
    have hJ_eq : J = P * Matrix.diagonal (fun p : I => dVec p.1 p.2) * P.transpose := by
      rw [← P_conj_J]
      calc J = (P * P.transpose) * J * (P * P.transpose) := by
              rw [P_mul_P_transpose, Matrix.one_mul, Matrix.mul_one]
        _ = P * (P.transpose * J * P) * P.transpose := by simp [Matrix.mul_assoc]
    refine ⟨?_, ?_⟩
    · rw [hT_eq]
      calc P * Matrix.diagonal (fun p : I => lam p.1) * P.transpose * (P * Z * P.transpose)
          = P * (Matrix.diagonal (fun p : I => lam p.1) * (P.transpose * P) * Z) * P.transpose := by
            simp [Matrix.mul_assoc]
        _ = P * (Z * (P.transpose * P) * Matrix.diagonal (fun p : I => lam p.1)) * P.transpose := by
            rw [P_transpose_mul_P, Matrix.mul_one, hZT, Matrix.mul_one]
        _ = P * Z * P.transpose * (P * Matrix.diagonal (fun p : I => lam p.1) * P.transpose) := by
            simp [Matrix.mul_assoc]
    · rw [hJ_eq]
      have h1 : (P * Z * P.transpose).transpose * (P * Matrix.diagonal (fun p : I => dVec p.1 p.2) * P.transpose) =
          P * (Z.transpose * Matrix.diagonal (fun p : I => dVec p.1 p.2)) * P.transpose := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
        calc P * (Z.transpose * P.transpose) * (P * Matrix.diagonal (fun p : I => dVec p.1 p.2) * P.transpose)
            = P * Z.transpose * (P.transpose * P) * Matrix.diagonal (fun p : I => dVec p.1 p.2) * P.transpose := by
              simp [Matrix.mul_assoc]
          _ = P * (Z.transpose * Matrix.diagonal (fun p : I => dVec p.1 p.2)) * P.transpose := by
              rw [P_transpose_mul_P]; simp [Matrix.mul_assoc]
      have h2 : (P * Matrix.diagonal (fun p : I => dVec p.1 p.2) * P.transpose) * (P * Z * P.transpose) =
          P * (Matrix.diagonal (fun p : I => dVec p.1 p.2) * Z) * P.transpose := by
        calc P * Matrix.diagonal (fun p : I => dVec p.1 p.2) * P.transpose * (P * Z * P.transpose)
            = P * Matrix.diagonal (fun p : I => dVec p.1 p.2) * (P.transpose * P) * Z * P.transpose := by
              simp [Matrix.mul_assoc]
          _ = P * (Matrix.diagonal (fun p : I => dVec p.1 p.2) * Z) * P.transpose := by
              rw [P_transpose_mul_P]; simp [Matrix.mul_assoc]
      rw [h1, h2, ← Matrix.add_mul, ← Matrix.mul_add, hZJ, Matrix.mul_zero, Matrix.zero_mul]⟩
  map_add' X Y := by
    funext r; apply Subtype.ext; ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    funext r; apply Subtype.ext; ext i j; simp
  map_lie' {X Y} := by
    have hblock (W : bAlg) (a b : Fin 3) (i j : Fin 7) (hab : a ≠ b) :
        (P.transpose * W.val * P) (a, i) (b, j) = 0 := by
      have hcomm : (P.transpose * T * P) * (P.transpose * W.val * P) =
          (P.transpose * W.val * P) * (P.transpose * T * P) := by
        calc P.transpose * T * P * (P.transpose * W.val * P)
            = P.transpose * (T * W.val) * P := by
              calc _ = P.transpose * T * (P * P.transpose) * W.val * P := by simp [Matrix.mul_assoc]
                _ = P.transpose * (T * W.val) * P := by rw [P_mul_P_transpose]; simp [Matrix.mul_assoc]
          _ = P.transpose * (W.val * T) * P := by rw [W.property.1]
          _ = P.transpose * W.val * (P * P.transpose) * T * P := by rw [P_mul_P_transpose]; simp [Matrix.mul_assoc]
          _ = (P.transpose * W.val * P) * (P.transpose * T * P) := by simp [Matrix.mul_assoc]
      rw [P_conj_T] at hcomm
      have he := congrArg (fun A : Matrix I I ℝ => A (a, i) (b, j)) hcomm
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      have hdiff : (lam a - lam b) * (P.transpose * W.val * P) (a, i) (b, j) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (fun h => hab (lam_injective h)))
    funext r; apply Subtype.ext; ext i j
    change (P.transpose * (X.val * Y.val - Y.val * X.val) * P) (r, i) (r, j) =
      ((Matrix.of fun a b => (P.transpose * X.val * P) (r, a) (r, b)) *
        (Matrix.of fun a b => (P.transpose * Y.val * P) (r, a) (r, b)) -
       (Matrix.of fun a b => (P.transpose * Y.val * P) (r, a) (r, b)) *
        (Matrix.of fun a b => (P.transpose * X.val * P) (r, a) (r, b))) i j
    have hmul (A B : bAlg) :
        (P.transpose * (A.val * B.val) * P) (r, i) (r, j) =
        ∑ k : Fin 7, (P.transpose * A.val * P) (r, i) (r, k) *
          (P.transpose * B.val * P) (r, k) (r, j) := by
      have heq : P.transpose * (A.val * B.val) * P =
          (P.transpose * A.val * P) * (P.transpose * B.val * P) := by
        calc P.transpose * (A.val * B.val) * P
            = P.transpose * A.val * (P * P.transpose) * B.val * P := by
              rw [P_mul_P_transpose]; simp [Matrix.mul_assoc]
          _ = (P.transpose * A.val * P) * (P.transpose * B.val * P) := by simp [Matrix.mul_assoc]
      rw [heq, Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single r]
      · intro s _ hsr
        apply Finset.sum_eq_zero; intro k _
        rw [hblock A r s i k (Ne.symm hsr), zero_mul]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hmul X Y, hmul Y X]
    simp [Matrix.mul_apply]
  left_inv X := by
    have hblock (a b : Fin 3) (i j : Fin 7) (hab : a ≠ b) :
        (P.transpose * X.val * P) (a, i) (b, j) = 0 := by
      have hcomm : (P.transpose * T * P) * (P.transpose * X.val * P) =
          (P.transpose * X.val * P) * (P.transpose * T * P) := by
        calc P.transpose * T * P * (P.transpose * X.val * P)
            = P.transpose * T * (P * P.transpose) * X.val * P := by simp [Matrix.mul_assoc]
          _ = P.transpose * (T * X.val) * P := by rw [P_mul_P_transpose]; simp [Matrix.mul_assoc]
          _ = P.transpose * (X.val * T) * P := by rw [X.property.1]
          _ = P.transpose * X.val * (P * P.transpose) * T * P := by rw [P_mul_P_transpose]; simp [Matrix.mul_assoc]
          _ = (P.transpose * X.val * P) * (P.transpose * T * P) := by simp [Matrix.mul_assoc]
      rw [P_conj_T] at hcomm
      have he := congrArg (fun A : Matrix I I ℝ => A (a, i) (b, j)) hcomm
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      have hdiff : (lam a - lam b) * (P.transpose * X.val * P) (a, i) (b, j) = 0 := by linarith
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (fun h => hab (lam_injective h)))
    apply Subtype.ext
    have hZ : (Matrix.of fun p q : I => if p.1 = q.1 then (P.transpose * X.val * P) (p.1, p.2) (p.1, q.2) else 0) =
        P.transpose * X.val * P := by
      ext ⟨a, i⟩ ⟨b, j⟩
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab, hblock a b i j hab]
    change P * (Matrix.of fun p q : I => if p.1 = q.1 then (P.transpose * X.val * P) (p.1, p.2) (p.1, q.2) else 0) *
      P.transpose = X.val
    rw [hZ]
    calc P * (P.transpose * X.val * P) * P.transpose
        = (P * P.transpose) * X.val * (P * P.transpose) := by simp [Matrix.mul_assoc]
      _ = X.val := by rw [P_mul_P_transpose, Matrix.one_mul, Matrix.mul_one]
  right_inv Y := by
    funext r; apply Subtype.ext; ext i j
    let Z : Matrix I I ℝ := Matrix.of fun p q => if p.1 = q.1 then (Y p.1).val p.2 q.2 else 0
    have h : P.transpose * (P * Z * P.transpose) * P = Z := by
      calc P.transpose * (P * Z * P.transpose) * P
          = (P.transpose * P) * Z * (P.transpose * P) := by simp [Matrix.mul_assoc]
        _ = Z := by rw [P_transpose_mul_P, Matrix.one_mul, Matrix.mul_one]
    change (P.transpose * (P * Z * P.transpose) * P) (r, i) (r, j) = (Y r).val i j
    rw [h]; simp [Z]

lemma bAlg_isSemisimple : LieAlgebra.IsSemisimple ℝ bAlg :=
  @isSemisimple_of_lieEquiv (∀ r : Fin 3, soD (dVec r)) bAlg _ _ _ _ bAlgEquivPi.symm
    (@pi_isSemisimple (Fin 3) _ _ (fun r => soD (dVec r)) _ _ fun r =>
      soD_isSimple (dVec r) (dVec_ne_zero r))

def soDEquivUpper (d : Fin 7 → ℝ) (hd : ∀ i, d i ≠ 0) :
    soD d ≃ₗ[ℝ] ({p : Fin 7 × Fin 7 // p.1 < p.2} → ℝ) where
  toFun X p := X.val p.val.1 p.val.2
  invFun f := ⟨Matrix.of fun i j =>
      if h : i < j then f ⟨(i, j), h⟩
      else if h' : j < i then -(d j / d i) * f ⟨(j, i), h'⟩
      else 0, by
    rw [mem_soD_iff]
    intro i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · have h' : ¬ j < i := not_lt.mpr h.le
      simp only [h, h', ↓reduceDIte]
      field_simp [hd j]
      ring
    · simp
    · have h' : ¬ i < j := not_lt.mpr h.le
      simp only [h, h', ↓reduceDIte]
      field_simp [hd i]
      ring⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    apply Subtype.ext; ext i j
    simp only [Matrix.of_apply]
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h]
    · simp only [lt_irrefl, ↓reduceDIte]
      have hdiag := (mem_soD_iff d X.val).mp X.property i i
      have h2 : (2 * d i) * X.val i i = 0 := by linarith
      exact ((mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero (hd i))).symm
    · have h' : ¬ i < j := not_lt.mpr h.le
      simp only [h, h', ↓reduceDIte]
      have hskew := (mem_soD_iff d X.val).mp X.property i j
      field_simp [hd i]
      linarith
  right_inv f := by
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

def idxEquiv : (Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2}) ≃ Fin 63 :=
  Fintype.equivFinOfCardEq (by decide)

open scoped Classical

def bAlgEquivFin63 : bAlg ≃ₗ[ℝ] (Fin 63 → ℝ) :=
  let e1 : bAlg ≃ₗ[ℝ] (∀ r : Fin 3, soD (dVec r)) := bAlgEquivPi.toLinearEquiv
  let e2 : (∀ r : Fin 3, soD (dVec r)) ≃ₗ[ℝ] (Fin 3 → {p : Fin 7 × Fin 7 // p.1 < p.2} → ℝ) :=
    LinearEquiv.piCongrRight fun r => soDEquivUpper (dVec r) (dVec_ne_zero r)
  let e3 : (Fin 3 → {p : Fin 7 × Fin 7 // p.1 < p.2} → ℝ) ≃ₗ[ℝ]
      (Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2} → ℝ) :=
    { toFun := fun f p => f p.1 p.2
      invFun := fun g r p => g (r, p)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e4 : (Fin 3 × {p : Fin 7 × Fin 7 // p.1 < p.2} → ℝ) ≃ₗ[ℝ] (Fin 63 → ℝ) :=
    { toFun := fun f k => f (idxEquiv.symm k)
      invFun := fun g p => g (idxEquiv p)
      left_inv := fun f => by ext p; simp
      right_inv := fun g => by ext k; simp
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ((e1.trans e2).trans e3).trans e4

def coordProjLM : Matrix I I ℝ →ₗ[ℝ] (Fin 63 → ℝ) where
  toFun A k :=
    let p := idxEquiv.symm k
    (P.transpose * A * P) (p.1, p.2.val.1) (p.1, p.2.val.2)
  map_add' A B := by ext k; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by ext k; simp

def coordLiftLM : (Fin 63 → ℝ) →ₗ[ℝ] Matrix I I ℝ where
  toFun v := (bAlgEquivFin63.symm v).val
  map_add' u v := by simp
  map_smul' c v := by simp

lemma coordProjLM_val (X : bAlg) : coordProjLM X.val = bAlgEquivFin63 X := by
  ext k; rfl

lemma coordLiftLM_mem_bAlg (v : Fin 63 → ℝ) : coordLiftLM v ∈ bAlg :=
  (bAlgEquivFin63.symm v).property

lemma coordProjLM_coordLiftLM (v : Fin 63 → ℝ) : coordProjLM (coordLiftLM v) = v := by
  change coordProjLM (bAlgEquivFin63.symm v).val = v
  rw [coordProjLM_val, bAlgEquivFin63.apply_symm_apply]

lemma coordLiftLM_coordProjLM {X : Matrix I I ℝ} (hX : X ∈ bAlg) :
    coordLiftLM (coordProjLM X) = X := by
  change (bAlgEquivFin63.symm (coordProjLM (⟨X, hX⟩ : bAlg).val)).val = X
  rw [coordProjLM_val, bAlgEquivFin63.symm_apply_apply]

lemma coordLiftLM_in_bAlg_comm (v : Fin 63 → ℝ) :
    T * coordLiftLM v = coordLiftLM v * T :=
  (coordLiftLM_mem_bAlg v).1

lemma coordLiftLM_in_bAlg_skew (v : Fin 63 → ℝ) :
    (coordLiftLM v).transpose * J + J * coordLiftLM v = 0 :=
  (coordLiftLM_mem_bAlg v).2

lemma coordProjLM_lie (u v : Fin 63 → ℝ) :
    coordProjLM (coordLiftLM u * coordLiftLM v - coordLiftLM v * coordLiftLM u) =
      bAlgEquivFin63 ⁅bAlgEquivFin63.symm u, bAlgEquivFin63.symm v⁆ := by
  exact coordProjLM_val ⁅bAlgEquivFin63.symm u, bAlgEquivFin63.symm v⁆

end LieAlgebraPart

open scoped Classical

-- Section 2: Cayley transform algebra and smooth calculus

def cay (X : Matrix I I ℝ) : Matrix I I ℝ :=
  (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X)

def cayInv (A : Matrix I I ℝ) : Matrix I I ℝ :=
  (2 : ℝ) • (A - 1) * Ring.inverse (A + 1)

lemma cay_zero : cay 0 = 1 := by
  simp [cay]

lemma cayInv_one : cayInv 1 = 0 := by
  simp [cayInv]

lemma comm_half (X : Matrix I I ℝ) :
    (1 + (2⁻¹ : ℝ) • X) * (1 - (2⁻¹ : ℝ) • X) = (1 - (2⁻¹ : ℝ) • X) * (1 + (2⁻¹ : ℝ) • X) := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
  module

lemma cay_add_one {X : Matrix I I ℝ} (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    cay X + 1 = (2 : ℝ) • Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
  obtain ⟨u, hu⟩ := h
  have hinv : (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  unfold cay
  calc (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) + 1
      = (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) +
        (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by rw [hinv]
    _ = ((1 + (2⁻¹ : ℝ) • X) + (1 - (2⁻¹ : ℝ) • X)) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
        rw [← Matrix.add_mul]
    _ = ((2 : ℝ) • (1 : Matrix I I ℝ)) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
        congr 1; ext p q; simp; ring
    _ = (2 : ℝ) • Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
        rw [Matrix.smul_mul, Matrix.one_mul]

lemma isUnit_cay_add_one {X : Matrix I I ℝ} (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    IsUnit (cay X + 1) := by
  rw [cay_add_one h]
  obtain ⟨u, hu⟩ := h
  rw [← hu, Ring.inverse_unit]
  refine ⟨⟨(2 : ℝ) • u.inv, (2⁻¹ : ℝ) • u.val, ?_, ?_⟩, rfl⟩
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]; exact u.inv_mul
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]; exact u.mul_inv

lemma ringInverse_cay_add_one {X : Matrix I I ℝ} (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    Ring.inverse (cay X + 1) = (2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • X) := by
  obtain ⟨u, hu⟩ := h
  let v : (Matrix I I ℝ)ˣ := ⟨cay X + 1, (2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • X), by
    rw [cay_add_one ⟨u, hu⟩, ← hu, Ring.inverse_unit, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_inv_cancel₀ two_ne_zero, one_smul, u.inv_mul], by
    rw [cay_add_one ⟨u, hu⟩, ← hu, Ring.inverse_unit, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      inv_mul_cancel₀ two_ne_zero, one_smul, u.mul_inv]⟩
  exact Ring.inverse_unit v

lemma cayInv_cay {X : Matrix I I ℝ} (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    cayInv (cay X) = X := by
  obtain ⟨u, hu⟩ := h
  have hinv : (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  have hsub : cay X - 1 = X * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
    unfold cay
    calc (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) - 1
        = (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) -
          (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by rw [hinv]
      _ = ((1 + (2⁻¹ : ℝ) • X) - (1 - (2⁻¹ : ℝ) • X)) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
          rw [← Matrix.sub_mul]
      _ = X * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
          congr 1; ext p q; simp; ring
  unfold cayInv
  rw [hsub, ringInverse_cay_add_one ⟨u, hu⟩]
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul,
    Matrix.mul_assoc]
  have hinv' : Ring.inverse (1 - (2⁻¹ : ℝ) • X) * (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.inv_mul
  rw [hinv', Matrix.mul_one]

lemma cay_cayInv {A : Matrix I I ℝ} (h : IsUnit (A + 1)) :
    cay (cayInv A) = A := by
  obtain ⟨u, hu⟩ := h
  have hinvR : (A + 1) * Ring.inverse (A + 1) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  have hinvL : Ring.inverse (A + 1) * (A + 1) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.inv_mul
  have h1 : 1 - (2⁻¹ : ℝ) • cayInv A = (2 : ℝ) • Ring.inverse (A + 1) := by
    unfold cayInv
    rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    calc 1 - (A - 1) * Ring.inverse (A + 1)
        = (A + 1) * Ring.inverse (A + 1) - (A - 1) * Ring.inverse (A + 1) := by rw [hinvR]
      _ = ((A + 1) - (A - 1)) * Ring.inverse (A + 1) := by rw [← Matrix.sub_mul]
      _ = ((2 : ℝ) • (1 : Matrix I I ℝ)) * Ring.inverse (A + 1) := by
          congr 1; ext p q; simp; ring
      _ = (2 : ℝ) • Ring.inverse (A + 1) := by rw [Matrix.smul_mul, Matrix.one_mul]
  have h2 : 1 + (2⁻¹ : ℝ) • cayInv A = (2 : ℝ) • (A * Ring.inverse (A + 1)) := by
    unfold cayInv
    rw [Matrix.smul_mul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    calc 1 + (A - 1) * Ring.inverse (A + 1)
        = (A + 1) * Ring.inverse (A + 1) + (A - 1) * Ring.inverse (A + 1) := by rw [hinvR]
      _ = ((A + 1) + (A - 1)) * Ring.inverse (A + 1) := by rw [← Matrix.add_mul]
      _ = ((2 : ℝ) • A) * Ring.inverse (A + 1) := by
          congr 1; ext p q; simp; ring
      _ = (2 : ℝ) • (A * Ring.inverse (A + 1)) := by rw [Matrix.smul_mul]
  let v : (Matrix I I ℝ)ˣ := ⟨(2 : ℝ) • Ring.inverse (A + 1), (2⁻¹ : ℝ) • (A + 1), by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul, hinvL], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, hinvR]⟩
  have hinv_v : Ring.inverse ((2 : ℝ) • Ring.inverse (A + 1)) = (2⁻¹ : ℝ) • (A + 1) :=
    Ring.inverse_unit v
  unfold cay
  rw [h1, h2, hinv_v, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ two_ne_zero,
    one_smul, Matrix.mul_assoc, hinvL, Matrix.mul_one]

lemma cay_neg_mul_cay {X : Matrix I I ℝ}
    (h1 : IsUnit (1 - (2⁻¹ : ℝ) • X)) (h2 : IsUnit (1 + (2⁻¹ : ℝ) • X)) :
    cay (-X) * cay X = 1 := by
  obtain ⟨u1, hu1⟩ := h1
  obtain ⟨u2, hu2⟩ := h2
  have hi1 : Ring.inverse (1 - (2⁻¹ : ℝ) • X) * (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu1, Ring.inverse_unit]; exact u1.inv_mul
  have hi2 : (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 + (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu2, Ring.inverse_unit]; exact u2.mul_inv
  have hi2' : Ring.inverse (1 + (2⁻¹ : ℝ) • X) * (1 + (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu2, Ring.inverse_unit]; exact u2.inv_mul
  have hneg1 : 1 + (2⁻¹ : ℝ) • (-X) = 1 - (2⁻¹ : ℝ) • X := by simp [sub_eq_add_neg]
  have hneg2 : 1 - (2⁻¹ : ℝ) • (-X) = 1 + (2⁻¹ : ℝ) • X := by simp [sub_eq_add_neg]
  unfold cay
  rw [hneg1, hneg2]
  calc (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 + (2⁻¹ : ℝ) • X) *
        ((1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X))
      = (1 - (2⁻¹ : ℝ) • X) * (Ring.inverse (1 + (2⁻¹ : ℝ) • X) * (1 + (2⁻¹ : ℝ) • X)) *
        Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by simp [Matrix.mul_assoc]
    _ = (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by rw [hi2', Matrix.mul_one]
    _ = 1 := by rw [← hu1, Ring.inverse_unit]; exact u1.mul_inv

lemma cay_comm_T {X : Matrix I I ℝ} (hT : T * X = X * T) (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    T * cay X = cay X * T := by
  obtain ⟨u, hu⟩ := h
  have h1 : T * (1 - (2⁻¹ : ℝ) • X) = (1 - (2⁻¹ : ℝ) • X) * T := by
    simp [Matrix.mul_sub, Matrix.sub_mul, hT]
  have h2 : T * (1 + (2⁻¹ : ℝ) • X) = (1 + (2⁻¹ : ℝ) • X) * T := by
    simp [Matrix.mul_add, Matrix.add_mul, hT]
  have hinvL : Ring.inverse (1 - (2⁻¹ : ℝ) • X) * (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.inv_mul
  have hinvR : (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  have h3 : T * Ring.inverse (1 - (2⁻¹ : ℝ) • X) = Ring.inverse (1 - (2⁻¹ : ℝ) • X) * T := by
    calc T * Ring.inverse (1 - (2⁻¹ : ℝ) • X)
        = (Ring.inverse (1 - (2⁻¹ : ℝ) • X) * (1 - (2⁻¹ : ℝ) • X)) * (T * Ring.inverse (1 - (2⁻¹ : ℝ) • X)) := by
          rw [hinvL, Matrix.one_mul]
      _ = Ring.inverse (1 - (2⁻¹ : ℝ) • X) * ((1 - (2⁻¹ : ℝ) • X) * T) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
          simp [Matrix.mul_assoc]
      _ = Ring.inverse (1 - (2⁻¹ : ℝ) • X) * (T * (1 - (2⁻¹ : ℝ) • X)) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
          rw [← h1]
      _ = Ring.inverse (1 - (2⁻¹ : ℝ) • X) * T := by
          simp [Matrix.mul_assoc, hinvR]
  unfold cay
  calc T * ((1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X))
      = (T * (1 + (2⁻¹ : ℝ) • X)) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by rw [Matrix.mul_assoc]
    _ = ((1 + (2⁻¹ : ℝ) • X) * T) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by rw [h2]
    _ = (1 + (2⁻¹ : ℝ) • X) * (T * Ring.inverse (1 - (2⁻¹ : ℝ) • X)) := by rw [Matrix.mul_assoc]
    _ = (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) * T := by rw [h3, Matrix.mul_assoc]

lemma cay_preserves_J {X : Matrix I I ℝ} (hJ : X.transpose * J + J * X = 0)
    (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    (cay X).transpose * J * cay X = J := by
  obtain ⟨u, hu⟩ := h
  have hinvL : Ring.inverse (1 - (2⁻¹ : ℝ) • X) * (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← hu, Ring.inverse_unit]; exact u.inv_mul
  have hinvT : (Ring.inverse (1 - (2⁻¹ : ℝ) • X)).transpose * (1 - (2⁻¹ : ℝ) • X).transpose = 1 := by
    have := congrArg Matrix.transpose (show (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) = 1 by
      rw [← hu, Ring.inverse_unit]; exact u.mul_inv)
    simpa [Matrix.transpose_mul] using this
  have hmid : (1 + (2⁻¹ : ℝ) • X).transpose * J * (1 + (2⁻¹ : ℝ) • X) =
      (1 - (2⁻¹ : ℝ) • X).transpose * J * (1 - (2⁻¹ : ℝ) • X) := by
    have hsub0 : (1 + (2⁻¹ : ℝ) • X).transpose * J * (1 + (2⁻¹ : ℝ) • X) -
        (1 - (2⁻¹ : ℝ) • X).transpose * J * (1 - (2⁻¹ : ℝ) • X) =
        (2 : ℝ) • ((2⁻¹ : ℝ) • (X.transpose * J + J * X)) := by
      simp only [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_add]
      module
    rw [hJ, smul_zero, smul_zero] at hsub0
    exact sub_eq_zero.mp hsub0
  unfold cay
  calc ((1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X)).transpose * J *
        ((1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X))
      = (Ring.inverse (1 - (2⁻¹ : ℝ) • X)).transpose *
        ((1 + (2⁻¹ : ℝ) • X).transpose * J * (1 + (2⁻¹ : ℝ) • X)) *
        Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
          simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Ring.inverse (1 - (2⁻¹ : ℝ) • X)).transpose *
        ((1 - (2⁻¹ : ℝ) • X).transpose * J * (1 - (2⁻¹ : ℝ) • X)) *
        Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by rw [hmid]
    _ = ((Ring.inverse (1 - (2⁻¹ : ℝ) • X)).transpose * (1 - (2⁻¹ : ℝ) • X).transpose) * J *
        ((1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X)) := by
          simp [Matrix.mul_assoc]
    _ = J := by
          have hinvR : (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) = 1 := by
            rw [← hu, Ring.inverse_unit]; exact u.mul_inv
          rw [hinvT, hinvR, Matrix.one_mul, Matrix.mul_one]

lemma cayInv_comm_T {A : Matrix I I ℝ} (hT : T * A = A * T) (h : IsUnit (A + 1)) :
    T * cayInv A = cayInv A * T := by
  obtain ⟨u, hu⟩ := h
  have h1 : T * (A + 1) = (A + 1) * T := by simp [Matrix.mul_add, Matrix.add_mul, hT]
  have h2 : T * (A - 1) = (A - 1) * T := by simp [Matrix.mul_sub, Matrix.sub_mul, hT]
  have hinvL : Ring.inverse (A + 1) * (A + 1) = 1 := by rw [← hu, Ring.inverse_unit]; exact u.inv_mul
  have hinvR : (A + 1) * Ring.inverse (A + 1) = 1 := by rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  have h3 : T * Ring.inverse (A + 1) = Ring.inverse (A + 1) * T := by
    calc T * Ring.inverse (A + 1)
        = (Ring.inverse (A + 1) * (A + 1)) * (T * Ring.inverse (A + 1)) := by rw [hinvL, Matrix.one_mul]
      _ = Ring.inverse (A + 1) * ((A + 1) * T) * Ring.inverse (A + 1) := by simp [Matrix.mul_assoc]
      _ = Ring.inverse (A + 1) * (T * (A + 1)) * Ring.inverse (A + 1) := by rw [← h1]
      _ = Ring.inverse (A + 1) * T := by simp [Matrix.mul_assoc, hinvR]
  unfold cayInv
  calc T * ((2 : ℝ) • (A - 1) * Ring.inverse (A + 1))
      = (2 : ℝ) • (T * (A - 1)) * Ring.inverse (A + 1) := by
          simp [Matrix.mul_assoc]
    _ = (2 : ℝ) • ((A - 1) * T) * Ring.inverse (A + 1) := by rw [h2]
    _ = (2 : ℝ) • (A - 1) * (T * Ring.inverse (A + 1)) := by
          simp [Matrix.mul_assoc]
    _ = (2 : ℝ) • (A - 1) * Ring.inverse (A + 1) * T := by rw [h3, Matrix.mul_assoc]

lemma cayInv_skew_J {A : Matrix I I ℝ} (hJ : A.transpose * J * A = J) (h : IsUnit (A + 1)) :
    (cayInv A).transpose * J + J * cayInv A = 0 := by
  obtain ⟨u, hu⟩ := h
  have hinvL : Ring.inverse (A + 1) * (A + 1) = 1 := by rw [← hu, Ring.inverse_unit]; exact u.inv_mul
  have hinvR : (A + 1) * Ring.inverse (A + 1) = 1 := by rw [← hu, Ring.inverse_unit]; exact u.mul_inv
  have hinvT : (Ring.inverse (A + 1)).transpose * (A + 1).transpose = 1 := by
    have := congrArg Matrix.transpose hinvR
    simpa [Matrix.transpose_mul] using this
  have hmid : (A - 1).transpose * J * (A + 1) + (A + 1).transpose * J * (A - 1) = 0 := by
    have h1 : (A - 1).transpose * J * (A + 1) + (A + 1).transpose * J * (A - 1) =
        (A.transpose * J * A - J) + (A.transpose * J * A - J) := by
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      abel
    rw [h1, hJ, sub_self, add_zero]
  unfold cayInv
  calc ((2 : ℝ) • (A - 1) * Ring.inverse (A + 1)).transpose * J +
        J * ((2 : ℝ) • (A - 1) * Ring.inverse (A + 1))
      = (2 : ℝ) • ((Ring.inverse (A + 1)).transpose *
          ((A - 1).transpose * J * (A + 1) + (A + 1).transpose * J * (A - 1)) *
          Ring.inverse (A + 1)) := by
        rw [Matrix.mul_add, Matrix.add_mul, smul_add]
        congr 1
        · calc ((2 : ℝ) • (A - 1) * Ring.inverse (A + 1)).transpose * J
              = (2 : ℝ) • ((Ring.inverse (A + 1)).transpose * (A - 1).transpose * J) := by
                simp only [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_assoc]
            _ = (2 : ℝ) • ((Ring.inverse (A + 1)).transpose * ((A - 1).transpose * J * (A + 1)) * Ring.inverse (A + 1)) := by
                congr 1
                simp only [Matrix.mul_assoc, hinvR, Matrix.mul_one]
        · calc J * ((2 : ℝ) • (A - 1) * Ring.inverse (A + 1))
              = (2 : ℝ) • (J * ((A - 1) * Ring.inverse (A + 1))) := by
                simp only [Matrix.smul_mul, Matrix.mul_smul]
            _ = (2 : ℝ) • ((Ring.inverse (A + 1)).transpose * ((A + 1).transpose * J * (A - 1)) * Ring.inverse (A + 1)) := by
                congr 1
                calc J * ((A - 1) * Ring.inverse (A + 1))
                    = ((Ring.inverse (A + 1)).transpose * (A + 1).transpose) * (J * ((A - 1) * Ring.inverse (A + 1))) := by
                      rw [hinvT, Matrix.one_mul]
                  _ = (Ring.inverse (A + 1)).transpose * ((A + 1).transpose * J * (A - 1)) * Ring.inverse (A + 1) := by
                      simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul, smul_zero]

-- Smooth calculus for Cayley maps (using Matrix.Norms.Operator locally)

section MatrixCalc

open scoped Matrix.Norms.Operator

private def mkCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E →ₗ[ℝ] F) : E →L[ℝ] F :=
  f.toContinuousLinearMap

private abbrev coordProjC := mkCLM coordProjLM

private abbrev coordLiftC := mkCLM coordLiftLM

private lemma nhds_isUnit_add_one {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {A : R} (hA : IsUnit (A + 1)) : {Y : R | IsUnit (Y + 1)} ∈ 𝓝 A :=
  (Units.isOpen.preimage (continuous_id.add continuous_const)).mem_nhds hA

private lemma hasFDerivAt_congr_deriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (h : ∀ v, f' v = g' v) :
    HasFDerivAt f g' x := by
  have heq : f' = g' := ContinuousLinearMap.ext h
  rwa [heq] at hf

private lemma hasFDerivAt_const_add_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (c : F) (r : ℝ) :
    HasFDerivAt (fun u => c + r • f u) (r • f') x := by
  simpa using (hasFDerivAt_const c x).fun_add (hf.fun_const_smul r)

private lemma hasFDerivAt_const_sub_smul {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (c : F) (r : ℝ) :
    HasFDerivAt (fun u => c - r • f u) (-(r • f')) x := by
  simpa using (hasFDerivAt_const c x).fun_sub (hf.fun_const_smul r)

private lemma hasFDerivAt_add_const_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c x : E) : HasFDerivAt (fun u => u + c) (ContinuousLinearMap.id ℝ E) x := by
  simpa using (hasFDerivAt_id x).fun_add (hasFDerivAt_const c x)

private lemma hasFDerivAt_const_sub_smul_neg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f (-f') x) (c : F) (r : ℝ) :
    HasFDerivAt (fun u => c - r • f u) (r • f') x := by
  have h := (hasFDerivAt_const c x).fun_sub (hf.fun_const_smul r)
  simpa [smul_neg, neg_neg] using h

private lemma hasFDerivAt_comp_id_right {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : E → E} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' (g x)) (hg : HasFDerivAt g (ContinuousLinearMap.id ℝ E) x) :
    HasFDerivAt (fun u => f (g u)) f' x := by
  have h : HasFDerivAt (f ∘ g) f' x := by simpa using hf.comp x hg
  exact h

private lemma hasFDerivAt_comp_id_left {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → F} {g : E → F} {g' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f (ContinuousLinearMap.id ℝ F) (g x)) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun u => f (g u)) g' x := by
  have h : HasFDerivAt (f ∘ g) g' x := by simpa using hf.comp x hg
  exact h

private lemma hasFDerivAt_alg_mul {E R : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing R] [NormedAlgebra ℝ R]
    {f g : E → R} {f' g' : E →L[ℝ] R} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y => f y * g y)
      ((ContinuousLinearMap.mul ℝ R (f x)).comp g' +
       ((ContinuousLinearMap.mul ℝ R).flip (g x)).comp f') x := by
  have hb := (ContinuousLinearMap.mul ℝ R).isBoundedBilinearMap.hasFDerivAt (f x, g x)
  have hmul := hb.comp x (hf.prodMk hg)
  exact hasFDerivAt_congr_deriv hmul fun v => by
    simp [ContinuousLinearMap.mul_apply', IsBoundedBilinearMap.deriv_apply]

private lemma contDiffAt_cay_aux {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] {X : R} (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    ContDiffAt ℝ ∞ (fun Y : R => (1 + (2⁻¹ : ℝ) • Y) * Ring.inverse (1 - (2⁻¹ : ℝ) • Y)) X := by
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun Y : R => 1 + (2⁻¹ : ℝ) • Y) X :=
    contDiffAt_const.add (contDiffAt_id.const_smul (2⁻¹ : ℝ))
  have h2 : ContDiffAt ℝ ∞ (fun Y : R => 1 - (2⁻¹ : ℝ) • Y) X :=
    contDiffAt_const.sub (contDiffAt_id.const_smul (2⁻¹ : ℝ))
  have h3 : ContDiffAt ℝ ∞ Ring.inverse (1 - (2⁻¹ : ℝ) • X) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  exact h1.mul (h3.fun_comp X h2)

private lemma contDiffAt_cayInv_aux {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] {A : R} (h : IsUnit (A + 1)) :
    ContDiffAt ℝ ∞ (fun Y : R => (2 : ℝ) • (Y - 1) * Ring.inverse (Y + 1)) A := by
  obtain ⟨u, hu⟩ := h
  have h1 : ContDiffAt ℝ ∞ (fun Y : R => (2 : ℝ) • (Y - 1)) A :=
    (contDiffAt_id.sub contDiffAt_const).const_smul (2 : ℝ)
  have h2 : ContDiffAt ℝ ∞ (fun Y : R => Y + 1) A :=
    contDiffAt_id.add contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ Ring.inverse (A + 1) := by
    rw [← hu]; exact contDiffAt_ringInverse ℝ u
  exact h1.mul (h3.fun_comp A h2)

private lemma contDiffAt_cay {X : Matrix I I ℝ} (h : IsUnit (1 - (2⁻¹ : ℝ) • X)) :
    ContDiffAt ℝ ∞ cay X :=
  contDiffAt_cay_aux h

private lemma contDiffAt_cayInv {A : Matrix I I ℝ} (h : IsUnit (A + 1)) :
    ContDiffAt ℝ ∞ cayInv A :=
  contDiffAt_cayInv_aux h

lemma contDiffAt_cay_trans (A : Matrix I I ℝ) {u : Fin 63 → ℝ}
    (h1 : IsUnit (1 - (2⁻¹ : ℝ) • coordLiftLM u))
    (h2 : IsUnit (A * cay (coordLiftLM u) + 1)) :
    ContDiffAt ℝ ∞ (fun w : Fin 63 → ℝ => coordProjLM (cayInv (A * cay (coordLiftLM w)))) u := by
  change ContDiffAt ℝ ∞ (fun w => coordProjC (cayInv (A * cay (coordLiftC w)))) u
  have hc1 : ContDiffAt ℝ ∞ (fun w => cay (coordLiftC w)) u :=
    (contDiffAt_cay h1).fun_comp u coordLiftC.contDiff.contDiffAt
  have hc2 : ContDiffAt ℝ ∞ (fun w => A * cay (coordLiftC w)) u :=
    contDiffAt_const.mul hc1
  have hc3 : ContDiffAt ℝ ∞ (fun w => cayInv (A * cay (coordLiftC w))) u :=
    (contDiffAt_cayInv h2).fun_comp u hc2
  exact coordProjC.contDiff.contDiffAt.fun_comp u hc3

lemma contDiffAt_cay_mul (A B : Matrix I I ℝ) {u v : Fin 63 → ℝ}
    (hu : IsUnit (1 - (2⁻¹ : ℝ) • coordLiftLM u))
    (hv : IsUnit (1 - (2⁻¹ : ℝ) • coordLiftLM v))
    (hm : IsUnit (A * cay (coordLiftLM u) * B * cay (coordLiftLM v) + 1)) :
    ContDiffAt ℝ ∞
      (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) =>
        coordProjLM (cayInv (A * cay (coordLiftLM p.1) * B * cay (coordLiftLM p.2)))) (u, v) := by
  change ContDiffAt ℝ ∞
    (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) =>
      coordProjC (cayInv (A * cay (coordLiftC p.1) * B * cay (coordLiftC p.2)))) (u, v)
  have hc1' : ContDiffAt ℝ ∞ (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) => coordLiftC p.1) (u, v) :=
    coordLiftC.contDiff.contDiffAt.fun_comp (u, v) contDiffAt_fst
  have hc1 : ContDiffAt ℝ ∞ (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) => cay (coordLiftC p.1)) (u, v) :=
    (contDiffAt_cay hu).fun_comp (u, v) hc1'
  have hc2' : ContDiffAt ℝ ∞ (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) => coordLiftC p.2) (u, v) :=
    coordLiftC.contDiff.contDiffAt.fun_comp (u, v) contDiffAt_snd
  have hc2 : ContDiffAt ℝ ∞ (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) => cay (coordLiftC p.2)) (u, v) :=
    (contDiffAt_cay hv).fun_comp (u, v) hc2'
  have hprod : ContDiffAt ℝ ∞
      (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) =>
        A * cay (coordLiftC p.1) * B * cay (coordLiftC p.2)) (u, v) :=
    ((contDiffAt_const.mul hc1).mul contDiffAt_const).mul hc2
  exact coordProjC.contDiff.contDiffAt.fun_comp (u, v) ((contDiffAt_cayInv hm).fun_comp (u, v) hprod)

lemma contDiffAt_cay_inv (A B : Matrix I I ℝ) {u : Fin 63 → ℝ}
    (hu : IsUnit (1 - (2⁻¹ : ℝ) • coordLiftLM (-u)))
    (hm : IsUnit (A * cay (coordLiftLM (-u)) * B + 1)) :
    ContDiffAt ℝ ∞
      (fun w : Fin 63 → ℝ => coordProjLM (cayInv (A * cay (coordLiftLM (-w)) * B))) u := by
  change ContDiffAt ℝ ∞
    (fun w : Fin 63 → ℝ => coordProjC (cayInv (A * cay (coordLiftC (-w)) * B))) u
  have hc1 : ContDiffAt ℝ ∞ (fun w : Fin 63 → ℝ => cay (coordLiftC (-w))) u :=
    (contDiffAt_cay hu).fun_comp u (coordLiftC.contDiff.contDiffAt.fun_comp u contDiffAt_id.neg)
  have hc2 : ContDiffAt ℝ ∞ (fun w : Fin 63 → ℝ => A * cay (coordLiftC (-w)) * B) u :=
    (contDiffAt_const.mul hc1).mul contDiffAt_const
  exact coordProjC.contDiff.contDiffAt.fun_comp u ((contDiffAt_cayInv hm).fun_comp u hc2)

private lemma hasFDerivAt_cay_zero_aux {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [HasSummableGeomSeries R] :
    HasFDerivAt (fun X : R => (1 + (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X))
      (ContinuousLinearMap.id ℝ R) 0 := by
  have h1 : HasFDerivAt (fun X : R => 1 + (2⁻¹ : ℝ) • X)
      ((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ R) 0 :=
    hasFDerivAt_const_add_smul (hasFDerivAt_id (0 : R)) (1 : R) (2⁻¹ : ℝ)
  have h2 : HasFDerivAt (fun X : R => 1 - (2⁻¹ : ℝ) • X)
      (-((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ R)) 0 :=
    hasFDerivAt_const_sub_smul (hasFDerivAt_id (0 : R)) (1 : R) (2⁻¹ : ℝ)
  have hinv : HasFDerivAt Ring.inverse
      (-ContinuousLinearMap.mulLeftRight ℝ R 1 1) (1 - (2⁻¹ : ℝ) • (0 : R)) := by
    simpa using hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Rˣ)
  have h3 := hinv.comp (0 : R) h2
  refine hasFDerivAt_congr_deriv (hasFDerivAt_alg_mul h1 h3) fun X => ?_
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_apply',
    smul_zero, add_zero, sub_zero, Ring.inverse_one, one_mul, mul_one, neg_neg]
  have h22 : (2⁻¹ : ℝ) + (2⁻¹ : ℝ) = 1 := by norm_num
  rw [← add_smul, h22, one_smul]

private lemma hasFDerivAt_cay_zero :
    HasFDerivAt cay (ContinuousLinearMap.id ℝ (Matrix I I ℝ)) 0 :=
  hasFDerivAt_cay_zero_aux

lemma fderiv_cay_mul_right {u : Fin 63 → ℝ} (hu : IsUnit (1 - (2⁻¹ : ℝ) • coordLiftLM u))
    (v : Fin 63 → ℝ) :
    fderiv ℝ (fun w : Fin 63 → ℝ =>
      coordProjLM (cayInv (cay (coordLiftLM u) * cay (coordLiftLM w)))) 0 v =
      coordProjLM ((1 + (2⁻¹ : ℝ) • coordLiftLM u) * coordLiftLM v * (1 - (2⁻¹ : ℝ) • coordLiftLM u)) := by
  let X := coordLiftLM u
  let A := cay X
  have hA1 : IsUnit (A + 1) := isUnit_cay_add_one hu
  obtain ⟨uA, huA⟩ := hA1
  have hinvA : Ring.inverse (A + 1) = (2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • X) := ringInverse_cay_add_one hu
  have hderiv_cayInv : HasFDerivAt cayInv
      ((4 : ℝ) • ContinuousLinearMap.mulLeftRight ℝ (Matrix I I ℝ)
        (Ring.inverse (A + 1)) (Ring.inverse (A + 1))) A := by
    have hinv : HasFDerivAt (fun Y : Matrix I I ℝ => Ring.inverse (Y + 1))
        (-ContinuousLinearMap.mulLeftRight ℝ (Matrix I I ℝ) (Ring.inverse (A + 1)) (Ring.inverse (A + 1))) A := by
      have h0' : HasFDerivAt Ring.inverse
          (-ContinuousLinearMap.mulLeftRight ℝ (Matrix I I ℝ) (Ring.inverse (A + 1)) (Ring.inverse (A + 1))) (A + 1) := by
        have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) uA
        rwa [← Ring.inverse_unit uA, huA] at h0
      exact hasFDerivAt_comp_id_right h0' (hasFDerivAt_add_const_id (1 : Matrix I I ℝ) A)
    have hsub : HasFDerivAt (fun Y : Matrix I I ℝ => (2 : ℝ) • (1 : Matrix I I ℝ) - (4 : ℝ) • Ring.inverse (Y + 1))
        ((4 : ℝ) • ContinuousLinearMap.mulLeftRight ℝ (Matrix I I ℝ)
          (Ring.inverse (A + 1)) (Ring.inverse (A + 1))) A :=
      hasFDerivAt_const_sub_smul_neg hinv ((2 : ℝ) • (1 : Matrix I I ℝ)) (4 : ℝ)
    refine hsub.congr_of_eventuallyEq ?_
    filter_upwards [nhds_isUnit_add_one ⟨uA, huA⟩] with Y hY
    obtain ⟨vY, hvY⟩ := hY
    have hvR : (Y + 1) * Ring.inverse (Y + 1) = 1 := by rw [← hvY, Ring.inverse_unit]; exact vY.mul_inv
    unfold cayInv
    have hY2 : (2 : ℝ) • (Y - 1) = (2 : ℝ) • (Y + 1) - (4 : ℝ) • (1 : Matrix I I ℝ) := by
      ext r s; simp; ring
    rw [hY2, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, hvR, Matrix.one_mul]
  have h_cay0' : HasFDerivAt cay (ContinuousLinearMap.id ℝ (Matrix I I ℝ)) (coordLiftC 0) := by
    simpa using hasFDerivAt_cay_zero
  have h1 : HasFDerivAt (fun w : Fin 63 → ℝ => cay (coordLiftC w)) coordLiftC 0 :=
    hasFDerivAt_comp_id_left h_cay0' coordLiftC.hasFDerivAt
  have h2 : HasFDerivAt (fun w : Fin 63 → ℝ => A * cay (coordLiftC w))
      ((ContinuousLinearMap.mul ℝ (Matrix I I ℝ) A).comp coordLiftC) 0 :=
    (ContinuousLinearMap.mul ℝ (Matrix I I ℝ) A).hasFDerivAt.comp (0 : Fin 63 → ℝ) h1
  have hderiv_cayInv' : HasFDerivAt cayInv
      ((4 : ℝ) • ContinuousLinearMap.mulLeftRight ℝ (Matrix I I ℝ)
        (Ring.inverse (A + 1)) (Ring.inverse (A + 1))) (A * cay (coordLiftC 0)) := by
    simpa [cay_zero] using hderiv_cayInv
  have h3 := hderiv_cayInv'.comp (0 : Fin 63 → ℝ) h2
  have h4 : HasFDerivAt
      (fun w : Fin 63 → ℝ => coordProjLM (cayInv (cay (coordLiftLM u) * cay (coordLiftLM w))))
      (coordProjC.comp
        (((4 : ℝ) • ContinuousLinearMap.mulLeftRight ℝ (Matrix I I ℝ)
          (Ring.inverse (A + 1)) (Ring.inverse (A + 1))).comp
          ((ContinuousLinearMap.mul ℝ (Matrix I I ℝ) A).comp coordLiftC))) 0 :=
    coordProjC.hasFDerivAt.comp (0 : Fin 63 → ℝ) h3
  rw [h4.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.mulLeftRight_apply, ContinuousLinearMap.mul_apply']
  change coordProjLM ((4 : ℝ) • (Ring.inverse (A + 1) * (A * coordLiftLM v) * Ring.inverse (A + 1))) = _
  congr 1
  rw [hinvA]
  obtain ⟨uX, huX⟩ := hu
  have hinvX : (1 - (2⁻¹ : ℝ) • X) * Ring.inverse (1 - (2⁻¹ : ℝ) • X) = 1 := by
    rw [← huX, Ring.inverse_unit]; exact uX.mul_inv
  have hprod : (1 - (2⁻¹ : ℝ) • X) * A = 1 + (2⁻¹ : ℝ) • X := by
    unfold A cay
    rw [← Matrix.mul_assoc, ← comm_half, Matrix.mul_assoc, hinvX, Matrix.mul_one]
  have h422 : (4 : ℝ) * (2⁻¹ : ℝ) * (2⁻¹ : ℝ) = 1 := by norm_num
  calc (4 : ℝ) • (((2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • X)) * (A * coordLiftLM v) * ((2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • X)))
      = ((4 : ℝ) * (2⁻¹ : ℝ) * (2⁻¹ : ℝ)) • (((1 - (2⁻¹ : ℝ) • X) * A) * coordLiftLM v * (1 - (2⁻¹ : ℝ) • X)) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
        rw [mul_assoc]
    _ = (1 + (2⁻¹ : ℝ) • X) * coordLiftLM v * (1 - (2⁻¹ : ℝ) • X) := by
        rw [h422, one_smul, hprod]

lemma lieBracket_cay_vec (v w : Fin 63 → ℝ) :
    let F : (Fin 63 → ℝ) → (Fin 63 → ℝ) → (Fin 63 → ℝ) :=
      fun a u => coordProjLM ((1 + (2⁻¹ : ℝ) • coordLiftLM u) * coordLiftLM a * (1 - (2⁻¹ : ℝ) • coordLiftLM u))
    VectorField.lieBracket ℝ (F v) (F w) 0 =
      coordProjLM (coordLiftLM v * coordLiftLM w - coordLiftLM w * coordLiftLM v) := by
  intro F
  have hF0 (a : Fin 63 → ℝ) : F a 0 = a := by
    simp [F, coordProjLM_coordLiftLM]
  let D (a : Fin 63 → ℝ) :=
    mkCLM (E := Fin 63 → ℝ) (F := Fin 63 → ℝ)
      { toFun := fun x => coordProjLM ((2⁻¹ : ℝ) • (coordLiftLM x * coordLiftLM a - coordLiftLM a * coordLiftLM x))
        map_add' := fun x y => by
          rw [← map_add]; congr 1
          simp only [map_add, Matrix.add_mul, Matrix.mul_add, smul_sub, smul_add]; abel
        map_smul' := fun r x => by
          simp only [RingHom.id_apply, ← LinearMap.map_smul]; congr 1
          simp only [map_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm (2⁻¹ : ℝ) r] }
  have hderiv (a : Fin 63 → ℝ) : HasFDerivAt (F a) (D a) 0 := by
    have hL : HasFDerivAt (fun u : Fin 63 → ℝ => 1 + (2⁻¹ : ℝ) • coordLiftC u)
        ((2⁻¹ : ℝ) • coordLiftC) 0 :=
      hasFDerivAt_const_add_smul coordLiftC.hasFDerivAt (1 : Matrix I I ℝ) (2⁻¹ : ℝ)
    have hR : HasFDerivAt (fun u : Fin 63 → ℝ => 1 - (2⁻¹ : ℝ) • coordLiftC u)
        (-((2⁻¹ : ℝ) • coordLiftC)) 0 :=
      hasFDerivAt_const_sub_smul coordLiftC.hasFDerivAt (1 : Matrix I I ℝ) (2⁻¹ : ℝ)
    have hmid1 : HasFDerivAt (fun u : Fin 63 → ℝ => (1 + (2⁻¹ : ℝ) • coordLiftC u) * coordLiftC a)
        (((ContinuousLinearMap.mul ℝ (Matrix I I ℝ)).flip (coordLiftC a)).comp ((2⁻¹ : ℝ) • coordLiftC)) 0 :=
      ((ContinuousLinearMap.mul ℝ (Matrix I I ℝ)).flip (coordLiftC a)).hasFDerivAt.comp (0 : Fin 63 → ℝ) hL
    have hmid := hasFDerivAt_alg_mul hmid1 hR
    have htot : HasFDerivAt (F a) _ 0 := coordProjC.hasFDerivAt.comp (0 : Fin 63 → ℝ) hmid
    refine hasFDerivAt_congr_deriv htot fun x => ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply',
      map_zero, smul_zero, add_zero, sub_zero,
      Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg]
    change coordProjLM (-((2⁻¹ : ℝ) • (coordLiftLM a * coordLiftLM x)) + (2⁻¹ : ℝ) • (coordLiftLM x * coordLiftLM a)) =
      coordProjLM ((2⁻¹ : ℝ) • (coordLiftLM x * coordLiftLM a - coordLiftLM a * coordLiftLM x))
    congr 1
    rw [smul_sub]
    abel
  change fderiv ℝ (F w) 0 (F v 0) - fderiv ℝ (F v) 0 (F w 0) = _
  rw [hF0 v, hF0 w, (hderiv w).fderiv, (hderiv v).fderiv]
  change coordProjLM ((2⁻¹ : ℝ) • (coordLiftLM v * coordLiftLM w - coordLiftLM w * coordLiftLM v)) -
    coordProjLM ((2⁻¹ : ℝ) • (coordLiftLM w * coordLiftLM v - coordLiftLM v * coordLiftLM w)) = _
  rw [← map_sub]
  congr 1
  ext p q; simp; ring

end MatrixCalc

-- Section 3: The group B and its Cayley neighborhood

def SSet : Set (Matrix I I ℝ)ˣ :=
  {g : (Matrix I I ℝ)ˣ | T * g.val = g.val * T ∧ g.val.transpose * J * g.val = J}

def SSub : Subgroup (Matrix I I ℝ)ˣ where
  carrier := SSet
  mul_mem' {a b} ha hb := by
    refine ⟨?_, ?_⟩
    · change T * (a.val * b.val) = (a.val * b.val) * T
      rw [← Matrix.mul_assoc, ha.1, Matrix.mul_assoc, hb.1, ← Matrix.mul_assoc]
    · change (a.val * b.val).transpose * J * (a.val * b.val) = J
      calc (a.val * b.val).transpose * J * (a.val * b.val)
          = b.val.transpose * (a.val.transpose * J * a.val) * b.val := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = b.val.transpose * J * b.val := by rw [ha.2]
        _ = J := hb.2
  one_mem' := ⟨by simp, by simp⟩
  inv_mem' {a} ha := by
    have hmulL : a.inv * a.val = 1 := a.inv_mul
    have hmulR : a.val * a.inv = 1 := a.mul_inv
    refine ⟨?_, ?_⟩
    · change T * a.inv = a.inv * T
      calc T * a.inv = (a.inv * a.val) * (T * a.inv) := by rw [hmulL, Matrix.one_mul]
        _ = a.inv * (a.val * T) * a.inv := by simp only [Matrix.mul_assoc]
        _ = a.inv * (T * a.val) * a.inv := by rw [ha.1]
        _ = a.inv * T := by simp only [Matrix.mul_assoc, hmulR, Matrix.mul_one]
    · change a.inv.transpose * J * a.inv = J
      have hT : a.inv.transpose * a.val.transpose = 1 := by
        rw [← Matrix.transpose_mul, hmulR, Matrix.transpose_one]
      calc a.inv.transpose * J * a.inv
          = a.inv.transpose * (a.val.transpose * J * a.val) * a.inv := by rw [ha.2]
        _ = (a.inv.transpose * a.val.transpose) * J * (a.val * a.inv) := by
          simp only [Matrix.mul_assoc]
        _ = J := by rw [hT, hmulR, Matrix.one_mul, Matrix.mul_one]

def B : Subgroup (Matrix I I ℝ)ˣ :=
  Subgroup.closure (connectedComponentIn SSet 1)

lemma connectedComponentIn_SSet_eq :
    connectedComponentIn SSet 1 = ((Subgroup.connectedComponentOfOne SSub).map SSub.subtype : Set (Matrix I I ℝ)ˣ) := by
  ext g
  simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe]
  constructor
  · intro hg
    have hgS : g ∈ SSet := connectedComponentIn_subset SSet 1 hg
    refine ⟨⟨g, hgS⟩, ?_, rfl⟩
    let s : Set SSub := Subtype.val ⁻¹' connectedComponentIn SSet 1
    have hs_pre : IsPreconnected s := by
      have himg : (Subtype.val : SSub → (Matrix I I ℝ)ˣ) '' s = connectedComponentIn SSet 1 :=
        Set.image_preimage_eq_iff.mpr (by
          rw [Subtype.range_coe]; exact connectedComponentIn_subset SSet 1)
      exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp
        (himg ▸ (isConnected_connectedComponentIn_iff.mpr SSub.one_mem).isPreconnected)
    exact hs_pre.subset_connectedComponent (mem_connectedComponentIn SSub.one_mem) hg
  · rintro ⟨⟨x, hxS⟩, hxconn, rfl⟩
    have himg : IsConnected ((Subtype.val : SSub → (Matrix I I ℝ)ˣ) '' connectedComponent (1 : SSub)) :=
      isConnected_connectedComponent.image Subtype.val continuous_subtype_val.continuousOn
    have hsub : (Subtype.val : SSub → (Matrix I I ℝ)ˣ) '' connectedComponent (1 : SSub) ⊆ SSet := by
      rintro _ ⟨y, _, rfl⟩; exact y.property
    have h1 : (1 : (Matrix I I ℝ)ˣ) ∈ (Subtype.val : SSub → (Matrix I I ℝ)ˣ) '' connectedComponent (1 : SSub) :=
      ⟨1, mem_connectedComponent, rfl⟩
    exact himg.isPreconnected.subset_connectedComponentIn h1 hsub ⟨⟨x, hxS⟩, hxconn, rfl⟩

lemma B_eq_map : B = (Subgroup.connectedComponentOfOne SSub).map SSub.subtype := by
  unfold B
  rw [connectedComponentIn_SSet_eq]
  exact Subgroup.closure_eq _

lemma mem_B_iff (g : (Matrix I I ℝ)ˣ) : g ∈ B ↔ g ∈ connectedComponentIn SSet 1 := by
  rw [← SetLike.mem_coe, B_eq_map, ← connectedComponentIn_SSet_eq]

lemma B_subset_SSet (g : B) : g.val ∈ SSet :=
  connectedComponentIn_subset SSet 1 ((mem_B_iff g.val).mp g.property)

instance instConnectedSpaceB : ConnectedSpace B := by
  have heq : (B : Set (Matrix I I ℝ)ˣ) = connectedComponentIn SSet 1 := by
    ext g; exact mem_B_iff g
  have hc : IsConnected (B : Set (Matrix I I ℝ)ˣ) := by
    rw [heq]; exact isConnected_connectedComponentIn_iff.mpr SSub.one_mem
  exact isConnected_iff_connectedSpace.mp hc

lemma isUnit_one_sub_of_small {X : Matrix I I ℝ} (hX : ∀ p q : I, |X p q| < 1 / 21) :
    IsUnit (1 - (2⁻¹ : ℝ) • X) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hne : (Finset.univ : Finset I).Nonempty := Finset.univ_nonempty
  obtain ⟨p, _, hpmax⟩ := Finset.exists_max_image Finset.univ (fun q : I => |v q|) hne
  have hvp_pos : 0 < |v p| := by
    by_contra h
    push Not at h
    apply hv0
    ext q
    have hle : |v q| ≤ 0 := le_trans (hpmax q (Finset.mem_univ q)) h
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hp := congrFun hker p
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    smul_eq_mul, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply] at hp
  have h1 : (∑ q : I, (if p = q then (1 : ℝ) else 0) * v q) = v p := by simp
  rw [h1] at hp
  have heq : v p = ∑ q : I, (2⁻¹ : ℝ) * X p q * v q := by linarith
  have hbound : |v p| ≤ ∑ q : I, (2⁻¹ : ℝ) * |X p q| * |v q| := by
    rw [heq]
    calc |∑ q : I, (2⁻¹ : ℝ) * X p q * v q|
        ≤ ∑ q : I, |(2⁻¹ : ℝ) * X p q * v q| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : I, (2⁻¹ : ℝ) * |X p q| * |v q| := by
        congr 1; ext q; rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
  have hstrict : ∑ q : I, (2⁻¹ : ℝ) * |X p q| * |v q| < |v p| := by
    calc ∑ q : I, (2⁻¹ : ℝ) * |X p q| * |v q|
        ≤ ∑ q : I, (2⁻¹ : ℝ) * |X p q| * |v p| := by
          refine Finset.sum_le_sum fun q _ => ?_
          have h1 : 0 ≤ (2⁻¹ : ℝ) * |X p q| := mul_nonneg (by norm_num) (abs_nonneg _)
          exact mul_le_mul_of_nonneg_left (hpmax q (Finset.mem_univ q)) h1
      _ < ∑ _q : I, (2⁻¹ : ℝ) * (1 / 21 : ℝ) * |v p| := by
          refine Finset.sum_lt_sum_of_nonempty hne fun q _ => ?_
          have h1 : (2⁻¹ : ℝ) * |X p q| < (2⁻¹ : ℝ) * (1 / 21 : ℝ) :=
            mul_lt_mul_of_pos_left (hX p q) (by norm_num)
          exact mul_lt_mul_of_pos_right h1 hvp_pos
      _ = (21 : ℝ) * ((2⁻¹ : ℝ) * (1 / 21 : ℝ) * |v p|) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have : (Fintype.card I : ℝ) = 21 := by norm_num [I]
          rw [this]
      _ = (2⁻¹ : ℝ) * |v p| := by ring
      _ < |v p| := by linarith
  linarith

lemma exists_ball_radius :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : Fin 63 → ℝ, u ∈ Metric.ball (0 : Fin 63 → ℝ) δ →
      ∀ p q : I, |(coordLiftLM u) p q| < 1 / 21 := by
  have hcont : Continuous (fun u : Fin 63 → ℝ => coordLiftLM u) :=
    (coordLiftLM.toContinuousLinearMap).continuous
  have hopen : IsOpen {X : Matrix I I ℝ | ∀ p q : I, |X p q| < 1 / 21} := by
    have : {X : Matrix I I ℝ | ∀ p q : I, |X p q| < 1 / 21} =
        ⋂ p : I, ⋂ q : I, {X : Matrix I I ℝ | |X p q| < 1 / 21} := by ext X; simp
    rw [this]
    refine isOpen_iInter_of_finite fun p => isOpen_iInter_of_finite fun q => ?_
    exact isOpen_lt (continuous_abs.comp (continuous_apply q |>.comp (continuous_apply p))) continuous_const
  have h0 : coordLiftLM 0 ∈ {X : Matrix I I ℝ | ∀ p q : I, |X p q| < 1 / 21} := by
    simp
  have hpre : IsOpen ((fun u : Fin 63 → ℝ => coordLiftLM u) ⁻¹' {X | ∀ p q : I, |X p q| < 1 / 21}) :=
    hopen.preimage hcont
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hpre 0 h0
  exact ⟨δ, hδ, fun u hu => hsub hu⟩

def rad : ℝ := Classical.choose exists_ball_radius

lemma rad_pos : 0 < rad := (Classical.choose_spec exists_ball_radius).1

lemma rad_small {u : Fin 63 → ℝ} (hu : u ∈ Metric.ball (0 : Fin 63 → ℝ) rad) (p q : I) :
    |(coordLiftLM u) p q| < 1 / 21 :=
  (Classical.choose_spec exists_ball_radius).2 u hu p q

def Vball : Set (Fin 63 → ℝ) := Metric.ball (0 : Fin 63 → ℝ) rad

lemma Vball_open : IsOpen Vball := Metric.isOpen_ball

lemma zero_mem_Vball : (0 : Fin 63 → ℝ) ∈ Vball := Metric.mem_ball_self rad_pos

lemma neg_mem_Vball {u : Fin 63 → ℝ} (hu : u ∈ Vball) : -u ∈ Vball := by
  simpa [Vball, Metric.mem_ball, dist_zero_right] using hu

lemma smul_mem_Vball {u : Fin 63 → ℝ} (hu : u ∈ Vball) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t • u ∈ Vball := by
  simp only [Vball, Metric.mem_ball, dist_zero_right] at hu ⊢
  rw [norm_smul, Real.norm_of_nonneg ht0]
  calc t * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg u)
    _ = ‖u‖ := one_mul _
    _ < rad := hu

lemma isUnit_one_sub_of_Vball {u : Fin 63 → ℝ} (hu : u ∈ Vball) :
    IsUnit (1 - (2⁻¹ : ℝ) • coordLiftLM u) :=
  isUnit_one_sub_of_small (rad_small hu)

lemma isUnit_one_add_of_Vball {u : Fin 63 → ℝ} (hu : u ∈ Vball) :
    IsUnit (1 + (2⁻¹ : ℝ) • coordLiftLM u) := by
  have h := isUnit_one_sub_of_Vball (neg_mem_Vball hu)
  simpa [map_neg, sub_eq_add_neg] using h

def cayUnit (u : Fin 63 → ℝ) (hu : u ∈ Vball) : (Matrix I I ℝ)ˣ :=
  ⟨cay (coordLiftLM u), cay (coordLiftLM (-u)), by
    have h1 := cay_neg_mul_cay (isUnit_one_sub_of_Vball (neg_mem_Vball hu))
      (isUnit_one_add_of_Vball (neg_mem_Vball hu))
    simpa [map_neg] using h1,
    by
    have h2 := cay_neg_mul_cay (isUnit_one_sub_of_Vball hu) (isUnit_one_add_of_Vball hu)
    simpa [map_neg] using h2⟩

lemma cayUnit_mem_SSet {u : Fin 63 → ℝ} (hu : u ∈ Vball) : cayUnit u hu ∈ SSet :=
  ⟨cay_comm_T (coordLiftLM_in_bAlg_comm u) (isUnit_one_sub_of_Vball hu),
   cay_preserves_J (coordLiftLM_in_bAlg_skew u) (isUnit_one_sub_of_Vball hu)⟩

lemma continuous_det_mat : Continuous (fun A : Matrix I I ℝ => Matrix.det A) := by
  simp_rw [Matrix.det_apply]
  refine continuous_finsetSum _ fun σ _ => ?_
  refine Continuous.const_smul ?_ (Equiv.Perm.sign σ)
  exact continuous_finsetProd _ fun p _ => continuous_id.matrix_elem (σ p) p

lemma continuousOn_ringInverse_mat :
    ContinuousOn (Ring.inverse : Matrix I I ℝ → Matrix I I ℝ) {A : Matrix I I ℝ | IsUnit A} := by
  have hadj_cont : Continuous (fun A : Matrix I I ℝ => Matrix.adjugate A) := by
    refine continuous_matrix fun p q => ?_
    simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
    refine continuous_finsetSum _ fun σ _ => ?_
    refine Continuous.const_smul ?_ (Equiv.Perm.sign σ)
    refine continuous_finsetProd _ fun r _ => ?_
    simp_rw [Matrix.updateRow_apply]
    by_cases hr : σ r = q
    · simp only [hr, ↓reduceIte]; exact continuous_const
    · simp only [hr, ↓reduceIte]; exact continuous_id.matrix_elem (σ r) r
  have hEq : Set.EqOn (Ring.inverse : Matrix I I ℝ → Matrix I I ℝ)
      (fun A => (Matrix.det A)⁻¹ • Matrix.adjugate A) {A : Matrix I I ℝ | IsUnit A} := by
    intro A hA
    obtain ⟨u, hu⟩ := hA
    have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp ⟨u, hu⟩
    have hmul : A * ((Matrix.det A)⁻¹ • Matrix.adjugate A) = 1 := by
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, inv_mul_cancel₀ hdet.ne_zero, one_smul]
    have hmul' : ((Matrix.det A)⁻¹ • Matrix.adjugate A) * A = 1 := by
      rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet.ne_zero, one_smul]
    let v : (Matrix I I ℝ)ˣ := ⟨A, (Matrix.det A)⁻¹ • Matrix.adjugate A, hmul, hmul'⟩
    exact Ring.inverse_unit v
  have hinv : ContinuousOn (fun A : Matrix I I ℝ => (Matrix.det A)⁻¹) {A : Matrix I I ℝ | IsUnit A} :=
    ContinuousOn.inv₀ continuous_det_mat.continuousOn fun A hA =>
      ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  exact ContinuousOn.congr (ContinuousOn.smul hinv hadj_cont.continuousOn) hEq

lemma continuousOn_cay :
    ContinuousOn (fun u : Fin 63 → ℝ => cay (coordLiftLM u)) Vball := by
  have hl : Continuous (fun u : Fin 63 → ℝ => coordLiftLM u) :=
    (coordLiftLM.toContinuousLinearMap).continuous
  refine ContinuousOn.mul ?_ ?_
  · exact (continuous_const.add (hl.const_smul (2⁻¹ : ℝ))).continuousOn
  · refine continuousOn_ringInverse_mat.comp
      (continuous_const.sub (hl.const_smul (2⁻¹ : ℝ))).continuousOn ?_
    intro u hu; exact isUnit_one_sub_of_Vball hu

lemma cayUnit_mem_B {u : Fin 63 → ℝ} (hu : u ∈ Vball) : cayUnit u hu ∈ B := by
  rw [mem_B_iff]
  let γ : Set.Icc (0 : ℝ) 1 → (Matrix I I ℝ)ˣ :=
    fun t => cayUnit (t.val • u) (smul_mem_Vball hu t.property.1 t.property.2)
  have hγ_cont : Continuous γ := by
    rw [Units.continuous_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousOn (fun t : ℝ => cay (coordLiftLM (t • u))) (Set.Icc 0 1) :=
        continuousOn_cay.comp (continuous_id.smul continuous_const).continuousOn
          fun t ht => smul_mem_Vball hu ht.1 ht.2
      exact hc.domRestrict
    · have hc : ContinuousOn (fun t : ℝ => cay (coordLiftLM (-(t • u)))) (Set.Icc 0 1) :=
        continuousOn_cay.comp ((continuous_id.smul continuous_const).neg).continuousOn
          fun t ht => neg_mem_Vball (smul_mem_Vball hu ht.1 ht.2)
      exact hc.domRestrict
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1))
  have hconn : IsConnected (Set.range γ) := isConnected_range hγ_cont
  have hsub : Set.range γ ⊆ SSet := by
    rintro _ ⟨t, rfl⟩; exact cayUnit_mem_SSet _
  have h0 : (1 : (Matrix I I ℝ)ˣ) ∈ Set.range γ :=
    ⟨⟨0, by norm_num, by norm_num⟩, Units.ext (by simp [γ, cayUnit, cay_zero])⟩
  have h1 : cayUnit u hu ∈ Set.range γ :=
    ⟨⟨1, by norm_num, by norm_num⟩, Units.ext (by simp [γ, cayUnit])⟩
  exact hconn.isPreconnected.subset_connectedComponentIn h0 hsub h1

def cayB (u : Fin 63 → ℝ) (hu : u ∈ Vball) : B :=
  ⟨cayUnit u hu, cayUnit_mem_B hu⟩

def Uopen : Set B :=
  {g : B | IsUnit (g.val.val + 1) ∧ coordProjLM (cayInv g.val.val) ∈ Vball}

lemma one_mem_Uopen : (1 : B) ∈ Uopen := by
  refine ⟨?_, ?_⟩
  · change IsUnit ((1 : Matrix I I ℝ) + 1)
    refine ⟨⟨(1 : Matrix I I ℝ) + 1, (2⁻¹ : ℝ) • 1, ?_, ?_⟩, rfl⟩
    · ext p q; simp [Matrix.one_apply]; split_ifs <;> ring
    · ext p q; simp [Matrix.one_apply]; split_ifs <;> ring
  · change coordProjLM (cayInv 1) ∈ Vball
    rw [cayInv_one, map_zero]
    exact zero_mem_Vball

lemma isOpen_isUnit_mat : IsOpen {A : Matrix I I ℝ | IsUnit A} := by
  have heq : {A : Matrix I I ℝ | IsUnit A} = (fun A : Matrix I I ℝ => Matrix.det A) ⁻¹' {x | x ≠ 0} := by
    ext A; simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  exact isOpen_ne.preimage continuous_det_mat

lemma Uopen_isOpen : IsOpen Uopen := by
  let e : B → Matrix I I ℝ := fun g => g.val.val
  have he : Continuous e := Units.continuous_val.comp continuous_subtype_val
  let S1 : Set B := {g : B | IsUnit (e g + 1)}
  have hS1 : IsOpen S1 := isOpen_isUnit_mat.preimage (he.add continuous_const)
  have hcont : ContinuousOn (fun g : B => coordProjLM (cayInv (e g))) S1 := by
    have hp : Continuous (fun X : Matrix I I ℝ => coordProjLM X) :=
      (coordProjLM.toContinuousLinearMap).continuous
    have h1 : Continuous (fun g : B => (2 : ℝ) • (e g - 1)) :=
      (he.sub continuous_const).const_smul (2 : ℝ)
    refine hp.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.mul h1.continuousOn ?_
    exact continuousOn_ringInverse_mat.comp (he.add continuous_const).continuousOn
      fun g hg => hg
  have hpre := hcont.isOpen_inter_preimage hS1 Vball_open
  exact hpre

def cayHomeo : OpenPartialHomeomorph B (Fin 63 → ℝ) where
  toFun g := coordProjLM (cayInv g.val.val)
  invFun u := if hu : u ∈ Vball then cayB u hu else 1
  source := Uopen
  target := Vball
  map_source' g hg := hg.2
  map_target' u hu := by
    simp only [hu, ↓reduceDIte]
    refine ⟨isUnit_cay_add_one (isUnit_one_sub_of_Vball hu), ?_⟩
    change coordProjLM (cayInv (cay (coordLiftLM u))) ∈ Vball
    rw [cayInv_cay (isUnit_one_sub_of_Vball hu), coordProjLM_coordLiftLM]
    exact hu
  left_inv' g hg := by
    simp only [hg.2, ↓reduceDIte]
    apply Subtype.ext; apply Units.ext
    change cay (coordLiftLM (coordProjLM (cayInv g.val.val))) = g.val.val
    have hmem : cayInv g.val.val ∈ bAlg :=
      ⟨cayInv_comm_T (B_subset_SSet g).1 hg.1, cayInv_skew_J (B_subset_SSet g).2 hg.1⟩
    rw [coordLiftLM_coordProjLM hmem, cay_cayInv hg.1]
  right_inv' u hu := by
    simp only [hu, ↓reduceDIte]
    change coordProjLM (cayInv (cay (coordLiftLM u))) = u
    rw [cayInv_cay (isUnit_one_sub_of_Vball hu), coordProjLM_coordLiftLM]
  open_source := Uopen_isOpen
  open_target := Vball_open
  continuousOn_toFun := by
    let e : B → Matrix I I ℝ := fun g => g.val.val
    have he : Continuous e := Units.continuous_val.comp continuous_subtype_val
    have hp : Continuous (fun X : Matrix I I ℝ => coordProjLM X) :=
      (coordProjLM.toContinuousLinearMap).continuous
    have h1 : Continuous (fun g : B => (2 : ℝ) • (e g - 1)) :=
      (he.sub continuous_const).const_smul (2 : ℝ)
    refine hp.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
    refine ContinuousOn.mul h1.continuousOn ?_
    exact continuousOn_ringInverse_mat.comp (he.add continuous_const).continuousOn
      fun g hg => hg.1
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hcayB : Continuous (fun u : Vball => cayB u.val u.property) := by
      refine Continuous.subtype_mk ?_ _
      rw [Units.continuous_iff]
      refine ⟨continuousOn_cay.domRestrict, ?_⟩
      exact (continuousOn_cay.comp continuous_neg.continuousOn fun u hu => neg_mem_Vball hu).domRestrict
    convert hcayB using 1
    funext ⟨u, hu⟩
    simp [Set.domRestrict, hu]

def chartB (g : B) : OpenPartialHomeomorph B (Fin 63 → ℝ) :=
  (Homeomorph.mulLeft g⁻¹).toOpenPartialHomeomorph.trans cayHomeo

lemma chartB_source (g : B) : (chartB g).source = (fun h => g⁻¹ * h) ⁻¹' Uopen := by
  simp [chartB, cayHomeo]

lemma chartB_target (g : B) : (chartB g).target = Vball := by
  simp [chartB, cayHomeo]

lemma mem_chartB_source_self (g : B) : g ∈ (chartB g).source := by
  simp [chartB_source, one_mem_Uopen]

lemma chartB_apply (g h : B) : (chartB g) h = coordProjLM (cayInv (g⁻¹ * h).val.val) := rfl

lemma chartB_self (g : B) : (chartB g) g = 0 := by
  simp [chartB_apply, cayInv_one]

lemma chartB_symm_apply (g : B) {u : Fin 63 → ℝ} (hu : u ∈ Vball) :
    (chartB g).symm u = g * cayB u hu := by
  simp [chartB, cayHomeo, hu, Homeomorph.mulLeft_symm]

lemma chartB_source_isSimplyConnected (g : B) : IsSimplyConnected (chartB g).source := by
  have hV : SimplyConnectedSpace Vball := by
    have : ContractibleSpace Vball := (convex_ball (0 : Fin 63 → ℝ) rad).contractibleSpace
      ⟨0, zero_mem_Vball⟩
    exact inferInstanceAs (SimplyConnectedSpace Vball)
  let f := (chartB g).toHomeomorphSourceTarget
  have : SimplyConnectedSpace (chartB g).target := by
    rw [chartB_target]; exact hV
  exact f.toHomotopyEquiv.simplyConnectedSpace

instance instPathConnectedSpaceB : PathConnectedSpace B := by
  have hpc_open : ∀ g : B, IsOpen (pathComponent g) := by
    intro g
    rw [isOpen_iff_mem_nhds]
    intro h hh
    have hsc : IsSimplyConnected (chartB h).source := chartB_source_isSimplyConnected h
    refine mem_of_superset ((chartB h).open_source.mem_nhds (mem_chartB_source_self h)) ?_
    intro x hx
    obtain ⟨γ, _⟩ := hsc.isPathConnected.joinedIn _ (mem_chartB_source_self h) _ hx
    exact hh.trans ⟨γ⟩
  have hpc_clopen : IsClopen (pathComponent (1 : B)) := by
    refine ⟨?_, hpc_open 1⟩
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    refine mem_of_superset ((hpc_open g).mem_nhds (mem_pathComponent_self g)) ?_
    intro x hx h1x
    exact hg (h1x.trans hx.symm)
  have huniv : pathComponent (1 : B) = Set.univ :=
    (isClopen_iff.mp hpc_clopen).resolve_left (Set.Nonempty.ne_empty ⟨1, mem_pathComponent_self 1⟩)
  refine ⟨⟨1⟩, fun x y => ?_⟩
  have hx : Joined (1 : B) x := by
    have : x ∈ pathComponent (1 : B) := by rw [huniv]; trivial
    exact this
  have hy : Joined (1 : B) y := by
    have : y ∈ pathComponent (1 : B) := by rw [huniv]; trivial
    exact this
  exact hx.symm.trans hy

-- Section 4: Universal covering Lie group G = Lift (1 : B)

open Path.Homotopic.Quotient

structure G where
  pt : B
  way : Path.Homotopic.Quotient (1 : B) pt

def pathMul {x y : B} (p : Path (1 : B) x) (q : Path (1 : B) y) : Path (1 : B) (x * y) where
  toFun t := p t * q t
  continuous_toFun := p.continuous.mul q.continuous
  source' := by simp [p.source, q.source]
  target' := by simp [p.target, q.target]

def pathInv {x : B} (p : Path (1 : B) x) : Path (1 : B) x⁻¹ where
  toFun t := (p t)⁻¹
  continuous_toFun := p.continuous.inv
  source' := by simp [p.source]
  target' := by simp [p.target]

lemma pathMul_homotopic {x y : B} {p₁ p₂ : Path (1 : B) x} {q₁ q₂ : Path (1 : B) y}
    (hp : p₁.Homotopic p₂) (hq : q₁.Homotopic q₂) :
    (pathMul p₁ q₁).Homotopic (pathMul p₂ q₂) := by
  obtain ⟨Hp⟩ := hp
  obtain ⟨Hq⟩ := hq
  exact ⟨{
    toFun := fun st => Hp st * Hq st
    continuous_toFun := Hp.continuous.mul Hq.continuous
    map_zero_left := fun t => by simp [pathMul]
    map_one_left := fun t => by simp [pathMul]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · simp [pathMul]
      · simp [pathMul] }⟩

lemma pathInv_homotopic {x : B} {p₁ p₂ : Path (1 : B) x} (hp : p₁.Homotopic p₂) :
    (pathInv p₁).Homotopic (pathInv p₂) := by
  obtain ⟨Hp⟩ := hp
  exact ⟨{
    toFun := fun st => (Hp st)⁻¹
    continuous_toFun := Hp.continuous.inv
    map_zero_left := fun t => by simp [pathInv]
    map_one_left := fun t => by simp [pathInv]
    prop' := fun s t ht => by
      rcases ht with rfl | rfl
      · simp [pathInv]
      · simp [pathInv] }⟩

def qMul {x y : B} (a : Path.Homotopic.Quotient (1 : B) x)
    (b : Path.Homotopic.Quotient (1 : B) y) : Path.Homotopic.Quotient (1 : B) (x * y) :=
  Quotient.liftOn₂ a b (fun p q => mk (pathMul p q))
    (fun _ _ _ _ hp hq => Quotient.sound (pathMul_homotopic hp hq))

def qInv {x : B} (a : Path.Homotopic.Quotient (1 : B) x) :
    Path.Homotopic.Quotient (1 : B) x⁻¹ :=
  Quotient.liftOn a (fun p => mk (pathInv p))
    (fun _ _ hp => Quotient.sound (pathInv_homotopic hp))

lemma G_mk_eq {x y : B} {p : Path (1 : B) x} {q : Path (1 : B) y} (hxy : x = y)
    (hpq : ∀ t, p t = q t) : G.mk x (mk p) = G.mk y (mk q) := by
  subst hxy
  congr 1
  apply congrArg mk
  exact Path.ext (funext hpq)

instance instGroupG : Group G where
  one := ⟨1, Path.Homotopic.Quotient.refl 1⟩
  mul a b := ⟨a.pt * b.pt, qMul a.way b.way⟩
  inv a := ⟨a.pt⁻¹, qInv a.way⟩
  mul_assoc a b c := by
    rcases a with ⟨x, pa⟩; rcases b with ⟨y, pb⟩; rcases c with ⟨z, pc⟩
    induction pa using Path.Homotopic.Quotient.ind with | mk p =>
    induction pb using Path.Homotopic.Quotient.ind with | mk q =>
    induction pc using Path.Homotopic.Quotient.ind with | mk r =>
    exact G_mk_eq (mul_assoc x y z) fun t => mul_assoc (p t) (q t) (r t)
  one_mul a := by
    rcases a with ⟨x, pa⟩
    induction pa using Path.Homotopic.Quotient.ind with | mk p =>
    exact G_mk_eq (one_mul x) fun t => one_mul (p t)
  mul_one a := by
    rcases a with ⟨x, pa⟩
    induction pa using Path.Homotopic.Quotient.ind with | mk p =>
    exact G_mk_eq (mul_one x) fun t => mul_one (p t)
  inv_mul_cancel a := by
    rcases a with ⟨x, pa⟩
    induction pa using Path.Homotopic.Quotient.ind with | mk p =>
    exact G_mk_eq (inv_mul_cancel x) fun t => inv_mul_cancel (p t)

def projHom : G →* B where
  toFun := G.pt
  map_one' := rfl
  map_mul' _ _ := rfl

lemma projHom_surjective : Function.Surjective projHom := fun x =>
  ⟨⟨x, mk (PathConnectedSpace.somePath 1 x)⟩, rfl⟩

def sheet (y : G) (s : Set B) : Set G :=
  {z | ∃ p : Path y.pt z.pt, Set.range p ⊆ s ∧ y.way.trans (mk p) = z.way}

lemma center_mem_sheet (y : G) {s : Set B} (h : y.pt ∈ s) : y ∈ sheet y s :=
  ⟨Path.refl _, by simpa using h, by simp⟩

lemma dest_mem {y z : G} {s : Set B} (h : z ∈ sheet y s) : z.pt ∈ s := by
  obtain ⟨p, hp, _⟩ := h
  exact hp ⟨1, p.target⟩

lemma chain_sheet {y z w : G} {s t : Set B} (h : z ∈ sheet y s)
    (k : w ∈ sheet z t) (l : t ⊆ s) : w ∈ sheet y s := by
  obtain ⟨p, hp, ep⟩ := h
  obtain ⟨q, hq, eq⟩ := k
  exact ⟨p.trans q, by rw [Path.trans_range]; exact union_subset hp (hq.trans l),
    by rw [mk_trans, ← trans_assoc, ep, eq]⟩

lemma back_sheet {y z : G} {s : Set B} (h : z ∈ sheet y s) : y ∈ sheet z s := by
  obtain ⟨p, hp, ep⟩ := h
  exact ⟨p.symm, by rwa [Path.symm_range], by rw [← ep, mk_symm, trans_assoc, trans_symm, trans_refl]⟩

instance instTopologicalSpaceG : TopologicalSpace G where
  IsOpen U := ∀ y ∈ U, ∃ s : Set B, IsOpen s ∧ y.pt ∈ s ∧ sheet y s ⊆ U
  isOpen_univ := fun y _ => ⟨univ, isOpen_univ, trivial, subset_univ _⟩
  isOpen_inter := by
    intro U W hu hw y hy
    obtain ⟨s, hs, hy₁, h₁⟩ := hu y hy.1
    obtain ⟨t, ht, hy₂, h₂⟩ := hw y hy.2
    exact ⟨s ∩ t, hs.inter ht, ⟨hy₁, hy₂⟩, fun z hz =>
      ⟨h₁ (chain_sheet (center_mem_sheet y hy₁) hz inter_subset_left),
       h₂ (chain_sheet (center_mem_sheet y hy₂) hz inter_subset_right)⟩⟩
  isOpen_sUnion := by
    intro W hw y hy
    obtain ⟨U, hU, hy⟩ := mem_sUnion.mp hy
    obtain ⟨s, hs, hys, hsu⟩ := hw U hU y hy
    exact ⟨s, hs, hys, hsu.trans (subset_sUnion_of_mem hU)⟩

lemma isOpen_sheet (y : G) {s : Set B} (h : IsOpen s) : IsOpen (sheet y s) :=
  fun _ hz => ⟨s, h, dest_mem hz, fun _ hw => chain_sheet hz hw Subset.rfl⟩

lemma continuous_proj : Continuous G.pt :=
  continuous_def.mpr fun s hs _ hy => ⟨s, hs, hy, fun _ hz => dest_mem hz⟩

lemma sheet_inj (y : G) {s : Set B} (h : IsSimplyConnected s) :
    InjOn G.pt (sheet y s) := by
  rintro ⟨x, a⟩ ⟨p, hp, ep⟩ ⟨z, b⟩ ⟨q, hq, eq⟩ rfl'
  change x = z at rfl'
  subst z
  have hx : x ∈ s := hp ⟨1, p.target⟩
  have hy : y.pt ∈ s := hp ⟨0, p.source⟩
  let sub (r : Path y.pt x) (hr : Set.range r ⊆ s) : Path (⟨y.pt, hy⟩ : s) ⟨x, hx⟩ :=
    ⟨⟨fun t => ⟨r t, hr (mem_range_self t)⟩, r.continuous.subtype_mk _⟩,
      Subtype.ext r.source, Subtype.ext r.target⟩
  have := (simply_connected_iff_paths_homotopic.mp h).2 (⟨y.pt, hy⟩ : s) ⟨x, hx⟩
  have he : mk p = mk q := Path.Homotopic.Quotient.eq.mpr
    ((Path.Homotopic.Quotient.eq.mp (Subsingleton.elim (mk (sub p hp)) (mk (sub q hq)))).map
      ⟨Subtype.val, continuous_subtype_val⟩)
  change y.way.trans (mk p) = a at ep
  change y.way.trans (mk q) = b at eq
  rw [← ep, ← eq, he]

lemma small_nbhd (x : B) {U : Set B} (hu : IsOpen U) (hx : x ∈ U) :
    ∃ s : Set B, IsOpen s ∧ x ∈ s ∧ s ⊆ U ∧ IsSimplyConnected s := by
  let e := (chartB x).restrOpen U hu
  have he : x ∈ e.source := ⟨mem_chartB_source_self x, hx⟩
  let f := e.toHomeomorphSourceTarget
  obtain ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source he)
  let t := Metric.ball (e x) r
  let w := (Subtype.val : e.target → (Fin 63 → ℝ)) ⁻¹' t
  have hw : IsSimplyConnected w := by
    rw [← Topology.IsEmbedding.subtypeVal.isSimplyConnected_image]
    have eq : Subtype.val '' w = t := image_preimage_eq_of_subset
      (by rw [Subtype.range_coe]; exact hs)
    rw [eq]
    have : ContractibleSpace t := (convex_ball (e x) r).contractibleSpace
      ⟨_, Metric.mem_ball_self hr⟩
    exact inferInstanceAs (SimplyConnectedSpace t)
  refine ⟨Subtype.val '' (f ⁻¹' w), e.open_source.isOpenMap_subtype_val _
    ((Metric.isOpen_ball.preimage continuous_subtype_val).preimage f.continuous),
    ⟨⟨x, he⟩, Metric.mem_ball_self hr, rfl⟩, ?_, Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mpr
      (f.isSimplyConnected_preimage.mpr hw)⟩
  rintro _ ⟨z, _, rfl⟩
  exact z.property.2

lemma isOpenMap_proj : IsOpenMap G.pt := by
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs, hys, hsub⟩ := hu y hy
  obtain ⟨t, ht, hyt, hts, hc⟩ := small_nbhd _ hs hys
  apply mem_of_superset (ht.mem_nhds hyt)
  intro x hx
  obtain ⟨p, hp⟩ := hc.isPathConnected.joinedIn _ hyt _ hx
  exact ⟨⟨x, y.way.trans (mk p)⟩, hsub ⟨p, range_subset_iff.mpr fun i => hts (hp i), rfl⟩, rfl⟩

abbrev Deck := (FundamentalGroup B 1)ᵐᵒᵖ

instance instMulActionDeck : MulAction Deck G where
  smul g y := ⟨y.pt, g.unop.trans y.way⟩
  one_smul y := by
    change G.mk y.pt ((Path.Homotopic.Quotient.refl 1).trans y.way) = y
    rw [refl_trans]
  mul_smul g h y := by
    change G.mk y.pt ((g.unop.trans h.unop).trans y.way) =
      G.mk y.pt (g.unop.trans (h.unop.trans y.way))
    rw [trans_assoc]

lemma isQuotientCoveringMap_proj : IsQuotientCoveringMap G.pt Deck where
  toIsQuotientMap := isOpenMap_proj.isQuotientMap continuous_proj projHom_surjective
  continuous_const_smul g := by
    apply continuous_def.mpr
    intro U hu y hy
    obtain ⟨s, hs, hy', hsub⟩ := hu (g • y) hy
    refine ⟨s, hs, hy', ?_⟩
    rintro z ⟨p, hp, ep⟩
    exact hsub ⟨p, hp, show (g.unop.trans y.way).trans (mk p) = g.unop.trans z.way by
      rw [trans_assoc, ep]⟩
  apply_eq_iff_mem_orbit {y z} := by
    constructor
    · rcases y with ⟨x, a⟩
      rcases z with ⟨w, b⟩
      intro h
      change x = w at h
      subst w
      refine ⟨MulOpposite.op (a.trans b.symm), ?_⟩
      change G.mk x ((a.trans b.symm).trans b) = _
      rw [trans_assoc, symm_trans, trans_refl]
    · rintro ⟨g, rfl⟩; rfl
  disjoint y := by
    let s := (chartB y.pt).source
    refine ⟨sheet y s, (isOpen_sheet y (chartB y.pt).open_source).mem_nhds
      (center_mem_sheet y (mem_chartB_source_self y.pt)), ?_⟩
    rintro g ⟨_, ⟨⟨x, a⟩, hz, rfl⟩, hw⟩
    have hh := sheet_inj y (chartB_source_isSimplyConnected y.pt) hw hz rfl
    have he : g.unop.trans a = a := by
      change G.mk x (g.unop.trans a) = G.mk x a at hh
      exact eq_of_heq (G.mk.inj hh).2
    apply MulOpposite.unop_injective
    change g.unop = Path.Homotopic.Quotient.refl 1
    rw [← trans_refl g.unop, ← trans_symm a, ← trans_assoc, he, trans_symm]

lemma isCoveringMap_proj : IsCoveringMap projHom :=
  isQuotientCoveringMap_proj.isCoveringMap

lemma follow_path {x z : B} (a : Path.Homotopic.Quotient (1 : B) x) (p : Path x z) :
    ∃ f : C(unitInterval, G), G.pt ∘ f = p ∧ f 0 = ⟨x, a⟩ ∧ f 1 = ⟨z, a.trans (mk p)⟩ := by
  let b := a.cast rfl p.source
  let f : unitInterval → G := fun t => ⟨p t, b.trans (mk (p.subpath 0 t))⟩
  have hc : Continuous f := by
    apply continuous_def.mpr
    intro U hu
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨s, hs, hys, hsub⟩ := hu (f t) ht
    refine mem_of_superset (ordConnectedComponent_mem_nhds.mpr
      (p.continuous.continuousAt (hs.mem_nhds (show p t ∈ s from hys)))) ?_
    intro u hu
    apply hsub
    refine ⟨p.subpath t u, ?_, ?_⟩
    · rw [Path.range_subpath]
      exact image_subset_iff.mpr (mem_ordConnectedComponent.mp hu)
    change (b.trans (mk (p.subpath 0 t))).trans (mk (p.subpath t u)) = b.trans (mk (p.subpath 0 u))
    rw [trans_assoc, ← mk_trans]
    exact congrArg (b.trans ·) (Path.Homotopic.Quotient.eq.mpr
      ⟨Path.Homotopy.subpathTransSubpath _ _ _ _⟩)
  refine ⟨⟨f, hc⟩, rfl, ?_, ?_⟩
  · change G.mk (p 0) (b.trans (mk (p.subpath 0 0))) = _
    rw [Path.subpath_self, mk_refl, trans_refl]
    exact (show ∀ (w : B) (h : w = x), G.mk w (a.cast rfl h) = G.mk x a by
      rintro _ rfl; simp only [cast_rfl_rfl]) _ p.source
  · change G.mk (p 1) (b.trans (mk (p.subpath 0 1))) = _
    rw [Path.subpath_zero_one, mk_cast]
    exact (show ∀ (u v : B) (h : u = x) (k : v = z),
      G.mk v ((a.cast rfl h).trans ((mk p).cast h k)) = G.mk z (a.trans (mk p)) by
      rintro _ _ rfl rfl; simp only [cast_rfl_rfl]) _ _ p.source p.target

instance instSimplyConnectedSpaceG : SimplyConnectedSpace G := by
  have hc : IsCoveringMap G.pt := isCoveringMap_proj
  let root : G := ⟨1, .refl 1⟩
  have h (y : G) : Joined root y := by
    rcases y with ⟨x, a⟩
    induction a using Path.Homotopic.Quotient.ind with
    | mk p =>
      obtain ⟨f, _, h₀, h₁⟩ := follow_path (Path.Homotopic.Quotient.refl 1) p
      rw [refl_trans] at h₁
      exact ⟨⟨f, h₀, h₁⟩⟩
  refine simply_connected_iff_paths_homotopic.mpr ⟨⟨⟨root⟩, fun x y => (h x).symm.trans (h y)⟩, ?_⟩
  rintro ⟨x, a⟩ ⟨z, b⟩
  let P : C(G, B) := ⟨G.pt, hc.continuous⟩
  have aux (q : Path.Homotopic.Quotient (G.mk x a) (G.mk z b)) : a.trans (q.map P) = b := by
    induction q using Path.Homotopic.Quotient.ind with
    | mk p =>
      obtain ⟨f, hf, h₀, h₁⟩ := follow_path a (p.map P.continuous)
      have eq := hc.eq_of_comp_eq f.continuous p.continuous hf 0 (h₀.trans p.source.symm)
      rw [← mk_map]
      exact eq_of_heq (G.mk.inj (h₁.symm.trans ((congrFun eq 1).trans p.target))).2
  constructor
  intro u v
  apply hc.injective_path_homotopic_map
  have he := congrArg (a.symm.trans ·) ((aux u).trans (aux v).symm)
  rw [← trans_assoc, ← trans_assoc, symm_trans, refl_trans, refl_trans] at he
  exact he

instance instT2SpaceG : T2Space G := by
  have hp : IsCoveringMap G.pt := isCoveringMap_proj
  constructor
  intro y z h
  by_cases e : y.pt = z.pt
  · exact hp.isSeparatedMap y z e h
  obtain ⟨U, W, hU, hW, hy, hz, hdis⟩ := t2_separation e
  exact ⟨_, _, hU.preimage hp.continuous, hW.preimage hp.continuous, hy, hz, hdis.preimage G.pt⟩

lemma continuous_mul_G : Continuous (fun p : G × G => p.1 * p.2) := by
  apply continuous_def.mpr
  intro U hu
  rw [isOpen_prod_iff]
  rintro y₁ y₂ hy
  obtain ⟨s, hs, hys, hsub⟩ := hu (y₁ * y₂) hy
  have hmul_cont : ContinuousAt (fun p : B × B => p.1 * p.2) (y₁.pt, y₂.pt) :=
    continuous_mul.continuousAt
  obtain ⟨s₁, hs₁, s₂, hs₂, hprod⟩ := mem_nhds_prod_iff.mp (hmul_cont (hs.mem_nhds hys))
  obtain ⟨t₁, ht₁_sub, ht₁_open, hy₁⟩ := mem_nhds_iff.mp hs₁
  obtain ⟨t₂, ht₂_sub, ht₂_open, hy₂⟩ := mem_nhds_iff.mp hs₂
  refine ⟨sheet y₁ t₁, sheet y₂ t₂, isOpen_sheet y₁ ht₁_open, isOpen_sheet y₂ ht₂_open,
    center_mem_sheet y₁ hy₁, center_mem_sheet y₂ hy₂, ?_⟩
  rintro ⟨z₁, z₂⟩ ⟨⟨p₁, hp₁, ep₁⟩, ⟨p₂, hp₂, ep₂⟩⟩
  apply hsub
  refine ⟨⟨⟨fun t => p₁ t * p₂ t, p₁.continuous.mul p₂.continuous⟩,
    by simp [p₁.source, p₂.source]; rfl, by simp [p₁.target, p₂.target]; rfl⟩, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hprod (Set.mk_mem_prod (ht₁_sub (hp₁ (Set.mem_range_self t)))
      (ht₂_sub (hp₂ (Set.mem_range_self t))))
  · rcases y₁ with ⟨x₁, a₁⟩; rcases y₂ with ⟨x₂, a₂⟩
    rcases z₁ with ⟨w₁, b₁⟩; rcases z₂ with ⟨w₂, b₂⟩
    change a₁.trans (mk p₁) = b₁ at ep₁
    change a₂.trans (mk p₂) = b₂ at ep₂
    rw [← ep₁, ← ep₂]
    induction a₁ using Path.Homotopic.Quotient.ind with | mk q₁ =>
    induction a₂ using Path.Homotopic.Quotient.ind with | mk q₂ =>
    change (mk (pathMul q₁ q₂)).trans (mk ⟨⟨fun t => p₁ t * p₂ t, p₁.continuous.mul p₂.continuous⟩,
      by simp [p₁.source, p₂.source], by simp [p₁.target, p₂.target]⟩) =
      qMul ((mk q₁).trans (mk p₁)) ((mk q₂).trans (mk p₂))
    rw [← mk_trans, ← mk_trans, ← mk_trans]
    apply congrArg mk
    refine Path.ext (funext fun t => ?_)
    simp only [Path.trans_apply, pathMul, Path.coe_mk_mk]
    split_ifs <;> rfl

instance instIsTopologicalGroupG : IsTopologicalGroup G where
  continuous_mul := continuous_mul_G
  continuous_inv := by
    apply continuous_def.mpr
    intro U hu y hy
    obtain ⟨s, hs, hy', hsub⟩ := hu y⁻¹ hy
    refine ⟨(fun x : B => x⁻¹) ⁻¹' s, hs.preimage continuous_inv, hy', ?_⟩
    rintro z ⟨p, hp, ep⟩
    apply hsub
    refine ⟨⟨⟨fun t => (p t)⁻¹, p.continuous.inv⟩, by simp [p.source]; rfl, by simp [p.target]; rfl⟩, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩; exact hp (Set.mem_range_self t)
    · rcases y with ⟨x, a⟩; rcases z with ⟨w, b⟩
      change a.trans (mk p) = b at ep
      rw [← ep]
      induction a using Path.Homotopic.Quotient.ind with | mk q =>
      change (mk (pathInv q)).trans (mk ⟨⟨fun t => (p t)⁻¹, p.continuous.inv⟩,
        by simp [p.source], by simp [p.target]⟩) =
        qInv ((mk q).trans (mk p))
      rw [← mk_trans, ← mk_trans]
      apply congrArg mk
      refine Path.ext (funext fun t => ?_)
      change (pathInv q).trans ⟨⟨fun t => (p t)⁻¹, p.continuous.inv⟩,
        by simp [p.source], by simp [p.target]⟩ t =
        (q.trans p t)⁻¹
      simp only [Path.trans_apply, pathInv, Path.coe_mk_mk]
      split_ifs <;> rfl

-- SecondCountableTopology G

lemma sheet_disjoint {y₁ y₂ : G} {s : Set B} (hs : IsSimplyConnected s)
    (hpt : y₁.pt = y₂.pt) (hne : y₁ ≠ y₂) : Disjoint (sheet y₁ s) (sheet y₂ s) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  have hy₁ : y₁ ∈ sheet z s := back_sheet hz₁
  have hy₂ : y₂ ∈ sheet z s := back_sheet hz₂
  exact hne (sheet_inj z hs hy₁ hy₂ hpt)

def sheetHomeo (y : G) : sheet y (chartB y.pt).source ≃ₜ (chartB y.pt).source where
  toFun z := ⟨z.val.pt, dest_mem z.property⟩
  invFun x :=
    let p := Classical.choose ((chartB_source_isSimplyConnected y.pt).isPathConnected.joinedIn
      _ (mem_chartB_source_self y.pt) _ x.property)
    ⟨⟨x.val, y.way.trans (mk p)⟩, ⟨p,
      range_subset_iff.mpr (Classical.choose_spec
        ((chartB_source_isSimplyConnected y.pt).isPathConnected.joinedIn
          _ (mem_chartB_source_self y.pt) _ x.property)), rfl⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply sheet_inj y (chartB_source_isSimplyConnected y.pt)
    · exact (⟨_, range_subset_iff.mpr (Classical.choose_spec
        ((chartB_source_isSimplyConnected y.pt).isPathConnected.joinedIn
          _ (mem_chartB_source_self y.pt) _ (dest_mem z.property))), rfl⟩)
    · exact z.property
    · rfl
  right_inv x := Subtype.ext rfl
  continuous_toFun := continuous_proj.comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun := by
    have hopen : IsOpenMap (fun z : sheet y (chartB y.pt).source =>
        (⟨z.val.pt, dest_mem z.property⟩ : (chartB y.pt).source)) := by
      intro U hU
      rw [Topology.IsOpenEmbedding.isOpen_iff_image_isOpen
        (chartB y.pt).open_source.isOpenEmbedding_subtypeVal]
      have hU' : IsOpen ((Subtype.val : sheet y (chartB y.pt).source → G) '' U) :=
        (isOpen_sheet y (chartB y.pt).open_source).isOpenMap_subtype_val U hU
      have himg : Subtype.val '' ((fun z : sheet y (chartB y.pt).source =>
          (⟨z.val.pt, dest_mem z.property⟩ : (chartB y.pt).source)) '' U) =
          G.pt '' (Subtype.val '' U) := by
        ext x
        simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
        constructor
        · rintro ⟨_, z, hz, hzU, hzx⟩; exact ⟨z, ⟨hz, hzU⟩, congrArg Subtype.val hzx⟩
        · rintro ⟨z, ⟨hz, hzU⟩, rfl⟩; exact ⟨dest_mem hz, z, hz, hzU, rfl⟩
      rw [himg]
      exact isOpenMap_proj _ hU'
    have hbij : Function.Bijective (fun z : sheet y (chartB y.pt).source =>
        (⟨z.val.pt, dest_mem z.property⟩ : (chartB y.pt).source)) := by
      refine ⟨fun z₁ z₂ h => Subtype.ext (sheet_inj y (chartB_source_isSimplyConnected y.pt)
        z₁.property z₂.property (congrArg Subtype.val h)), fun x => ?_⟩
      obtain ⟨p, hp⟩ := (chartB_source_isSimplyConnected y.pt).isPathConnected.joinedIn
        _ (mem_chartB_source_self y.pt) _ x.property
      exact ⟨⟨⟨x.val, y.way.trans (mk p)⟩, ⟨p, range_subset_iff.mpr hp, rfl⟩⟩, Subtype.ext rfl⟩
    let e := Equiv.ofBijective _ hbij
    have hinv_eq : (fun x : (chartB y.pt).source =>
        (⟨⟨x.val, y.way.trans (mk (Classical.choose ((chartB_source_isSimplyConnected y.pt).isPathConnected.joinedIn
          _ (mem_chartB_source_self y.pt) _ x.property)))⟩,
          ⟨_, range_subset_iff.mpr (Classical.choose_spec
            ((chartB_source_isSimplyConnected y.pt).isPathConnected.joinedIn
              _ (mem_chartB_source_self y.pt) _ x.property)), rfl⟩⟩ : sheet y (chartB y.pt).source)) =
        e.symm := by
      funext x
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    rw [hinv_eq]
    rw [continuous_def]
    intro U hU
    have : e.symm ⁻¹' U = e '' U := by
      ext x; constructor
      · intro hx; exact ⟨e.symm x, hx, e.apply_symm_apply x⟩
      · rintro ⟨a, ha, rfl⟩; simpa [e.symm_apply_apply] using ha
    rw [this]
    exact hopen U hU

instance instSecondCountableTopologyB : SecondCountableTopology B := by
  have : SecondCountableTopology (Matrix I I ℝ) :=
    inferInstanceAs (SecondCountableTopology (I → I → ℝ))
  have : SecondCountableTopology (Matrix I I ℝ)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (Matrix I I ℝ)ˣ :=
    TopologicalSpace.secondCountableTopology_induced (Matrix I I ℝ)ˣ
      (Matrix I I ℝ × (Matrix I I ℝ)ᵐᵒᵖ) (Units.embedProduct (Matrix I I ℝ))
  exact TopologicalSpace.secondCountableTopology_induced B (Matrix I I ℝ)ˣ Subtype.val

instance instSecondCountableTopologyG : SecondCountableTopology G := by
  -- B is second countable, so {chartB x | x : B} has a countable subcover
  obtain ⟨C, hC_count, hC_cov⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : B => (chartB x).source) (fun x => (chartB x).open_source)
  have hC_univ : ⋃ x ∈ C, (chartB x).source = Set.univ := by
    rw [hC_cov]
    ext b; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨b, mem_chartB_source_self b⟩
  let 𝒞 : Set G := {y : G | y.pt ∈ C}
  -- For any y : G and x ∈ C, only countably many z with z.pt = x have sheet z (chartB x).source meeting sheet y (chartB y.pt).source
  have hstep (y : G) : ({z ∈ 𝒞 | (sheet y (chartB y.pt).source ∩ sheet z (chartB z.pt).source).Nonempty}).Countable := by
    have hEq : {z ∈ 𝒞 | (sheet y (chartB y.pt).source ∩ sheet z (chartB z.pt).source).Nonempty} =
        ⋃ x ∈ C, {z : G | z.pt = x ∧ (sheet y (chartB y.pt).source ∩ sheet z (chartB x).source).Nonempty} := by
      ext z; simp only [𝒞, Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hzC, hne⟩; exact ⟨z.pt, hzC, rfl, hne⟩
      · rintro ⟨x, hxC, rfl, hne⟩; exact ⟨hxC, hne⟩
    rw [hEq]
    refine hC_count.biUnion fun x _ => ?_
    -- sheet y (chartB y.pt).source is separable since homeomorphic to (chartB y.pt).source ⊆ B
    have : SecondCountableTopology (sheet y (chartB y.pt).source) :=
      (sheetHomeo y).secondCountableTopology
    obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (sheet y (chartB y.pt).source)
    let Sx := {z : G | z.pt = x ∧ (sheet y (chartB y.pt).source ∩ sheet z (chartB x).source).Nonempty}
    have hpick : ∀ z ∈ Sx, ∃ d ∈ D, d.val ∈ sheet z (chartB x).source := by
      intro z hz
      have hopen : IsOpen ((Subtype.val : sheet y (chartB y.pt).source → G) ⁻¹' sheet z (chartB x).source) :=
        (isOpen_sheet z (chartB x).open_source).preimage continuous_subtype_val
      obtain ⟨w, hwy, hwz⟩ := hz.2
      have hne : ((Subtype.val : sheet y (chartB y.pt).source → G) ⁻¹' sheet z (chartB x).source).Nonempty :=
        ⟨⟨w, hwy⟩, hwz⟩
      obtain ⟨d, hd_pre, hd_D⟩ := hD_dense.inter_open_nonempty _ hopen hne
      exact ⟨d, hd_D, hd_pre⟩
    -- Inject Sx into D
    let f : Sx → D := fun z => ⟨Classical.choose (hpick z.val z.property),
      (Classical.choose_spec (hpick z.val z.property)).1⟩
    have hf_inj : Function.Injective f := by
      intro z₁ z₂ hf
      apply Subtype.ext
      by_contra hne
      have hd1 : (f z₁).val.val ∈ sheet z₁.val (chartB x).source :=
        (Classical.choose_spec (hpick z₁.val z₁.property)).2
      have hd2 : (f z₂).val.val ∈ sheet z₂.val (chartB x).source :=
        (Classical.choose_spec (hpick z₂.val z₂.property)).2
      rw [hf] at hd1
      exact Set.disjoint_left.mp
        (sheet_disjoint (chartB_source_isSimplyConnected x) (z₁.property.1.trans z₂.property.1.symm) hne)
        hd1 hd2
    have : Countable D := hD_count.to_subtype
    have : Countable Sx := Function.Injective.countable hf_inj
    exact Set.to_countable Sx
  -- Pick a starting point y₀ ∈ 𝒞
  have h1mem : (1 : B) ∈ ⋃ x ∈ C, (chartB x).source := by rw [hC_univ]; trivial
  obtain ⟨x₀, hx₀C, h1x₀⟩ := Set.mem_iUnion₂.mp h1mem
  obtain ⟨p₀, hp₀⟩ := (chartB_source_isSimplyConnected x₀).isPathConnected.joinedIn _ h1x₀ _ (mem_chartB_source_self x₀)
  let y₀ : G := ⟨x₀, mk p₀⟩
  let Y : ℕ → Set G := Nat.rec {y₀} fun _ S =>
    ⋃ y ∈ S, {z ∈ 𝒞 | (sheet y (chartB y.pt).source ∩ sheet z (chartB z.pt).source).Nonempty}
  have hY_count : ∀ n, (Y n).Countable := by
    intro n; induction n with
    | zero => exact Set.countable_singleton y₀
    | succ n ih => exact ih.biUnion fun y _ => hstep y
  let Yall : Set G := ⋃ n : ℕ, Y n
  have hYall_count : Yall.Countable := Set.countable_iUnion hY_count
  let Ureach : Set G := ⋃ y ∈ Yall, sheet y (chartB y.pt).source
  have hUreach_open : IsOpen Ureach :=
    isOpen_biUnion fun y _ => isOpen_sheet y (chartB y.pt).open_source
  have hUreach_closed : IsClosed Ureach := by
    rw [← isOpen_compl_iff]
    have hEq : Ureachᶜ = ⋃ z ∈ 𝒞 \ Yall, sheet z (chartB z.pt).source := by
      ext w
      simp only [Set.mem_compl_iff, Ureach, Set.mem_iUnion, Set.mem_sdiff, not_exists]
      constructor
      · intro hw
        have hwB : w.pt ∈ ⋃ x ∈ C, (chartB x).source := by rw [hC_univ]; trivial
        obtain ⟨x, hxC, hwx⟩ := Set.mem_iUnion₂.mp hwB
        obtain ⟨p, hp⟩ := (chartB_source_isSimplyConnected x).isPathConnected.joinedIn
          _ hwx _ (mem_chartB_source_self x)
        let z : G := ⟨x, w.way.trans (mk p)⟩
        have hwz : w ∈ sheet z (chartB x).source :=
          back_sheet ⟨p, range_subset_iff.mpr hp, rfl⟩
        refine ⟨z, ⟨hxC, fun hzY => hw z hzY hwz⟩, hwz⟩
      · rintro ⟨z, ⟨hzC, hznotY⟩, hwz⟩ y hyY hwy
        obtain ⟨n, hyn⟩ := Set.mem_iUnion.mp hyY
        have hz_next : z ∈ Y (n + 1) :=
          Set.mem_iUnion₂.mpr ⟨y, hyn, ⟨hzC, ⟨w, hwy, hwz⟩⟩⟩
        exact hznotY (Set.mem_iUnion.mpr ⟨n + 1, hz_next⟩)
    rw [hEq]
    exact isOpen_biUnion fun z _ => isOpen_sheet z (chartB z.pt).open_source
  have hUreach_univ : Ureach = Set.univ :=
    (isClopen_iff.mp ⟨hUreach_closed, hUreach_open⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨y₀, Set.mem_iUnion₂.mpr ⟨y₀, Set.mem_iUnion.mpr ⟨0, Set.mem_singleton y₀⟩,
        center_mem_sheet y₀ (mem_chartB_source_self y₀.pt)⟩⟩)
  -- Build a countable basis of G from countable bases of each sheet y (chartB y.pt).source for y ∈ Yall
  have hbasis_y : ∀ y : G, ∃ ℬ : Set (Set G), ℬ.Countable ∧ (∀ W ∈ ℬ, IsOpen W ∧ W ⊆ sheet y (chartB y.pt).source) ∧
      ∀ U : Set G, IsOpen U → ∀ w ∈ U ∩ sheet y (chartB y.pt).source, ∃ W ∈ ℬ, w ∈ W ∧ W ⊆ U := by
    intro y
    have : SecondCountableTopology (sheet y (chartB y.pt).source) :=
      (sheetHomeo y).secondCountableTopology
    obtain ⟨ℬ₀, hℬ₀_count, _, hℬ₀_basis⟩ := TopologicalSpace.exists_countable_basis (sheet y (chartB y.pt).source)
    let emb := (isOpen_sheet y (chartB y.pt).open_source).isOpenEmbedding_subtypeVal
    refine ⟨(fun s => Subtype.val '' s) '' ℬ₀, hℬ₀_count.image _, ?_, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨emb.isOpenMap s (hℬ₀_basis.isOpen hs), Subtype.coe_image_subset _ s⟩
    · intro U hU w ⟨hwU, hws⟩
      have hpre_open : IsOpen ((Subtype.val : sheet y (chartB y.pt).source → G) ⁻¹' U) :=
        hU.preimage continuous_subtype_val
      obtain ⟨s, hsℬ, hws', hs_sub⟩ := hℬ₀_basis.mem_nhds_iff.mp (hpre_open.mem_nhds (show (⟨w, hws⟩ : sheet y (chartB y.pt).source) ∈ Subtype.val ⁻¹' U from hwU))
      exact ⟨Subtype.val '' s, ⟨s, hsℬ, rfl⟩, ⟨⟨w, hws⟩, hws', rfl⟩, by rintro _ ⟨a, ha, rfl⟩; exact hs_sub ha⟩
  let ℬall : Set (Set G) := ⋃ y ∈ Yall, Classical.choose (hbasis_y y)
  have hℬall_count : ℬall.Countable := hYall_count.biUnion fun y _ => (Classical.choose_spec (hbasis_y y)).1
  have hℬall_basis : TopologicalSpace.IsTopologicalBasis ℬall := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · intro W hW
      obtain ⟨y, _, hWy⟩ := Set.mem_iUnion₂.mp hW
      exact ((Classical.choose_spec (hbasis_y y)).2.1 W hWy).1
    · intro w U hwU hU
      have hw_reach : w ∈ Ureach := by rw [hUreach_univ]; trivial
      obtain ⟨y, hyY, hws⟩ := Set.mem_iUnion₂.mp hw_reach
      obtain ⟨W, hWy, hwW, hWU⟩ := (Classical.choose_spec (hbasis_y y)).2.2 U hU w ⟨hwU, hws⟩
      exact ⟨W, Set.mem_iUnion₂.mpr ⟨y, hyY, hWy⟩, hwW, hWU⟩
  exact ⟨⟨ℬall, hℬall_count, hℬall_basis.eq_generateFrom⟩⟩

-- Section 5: Smooth Lie group structure on G and Lie algebra isomorphism

def chartG (y : G) : OpenPartialHomeomorph G (Fin 63 → ℝ) where
  toFun z := (chartB y.pt) z.pt
  invFun u :=
    if hu : u ∈ Vball then
      ((sheetHomeo y).symm ⟨(chartB y.pt).symm u, (chartB y.pt).map_target (by rw [chartB_target]; exact hu)⟩).val
    else y
  source := sheet y (chartB y.pt).source
  target := Vball
  map_source' z hz := by
    have h := (chartB y.pt).map_source (dest_mem hz)
    rwa [chartB_target] at h
  map_target' u hu := by
    simp only [hu, ↓reduceDIte]
    exact ((sheetHomeo y).symm _).property
  left_inv' z hz := by
    have hu : (chartB y.pt) z.pt ∈ Vball := by
      have h := (chartB y.pt).map_source (dest_mem hz)
      rwa [chartB_target] at h
    simp only [hu, ↓reduceDIte]
    have hpt : (chartB y.pt).symm ((chartB y.pt) z.pt) = z.pt := (chartB y.pt).left_inv (dest_mem hz)
    have h1 : (⟨(chartB y.pt).symm ((chartB y.pt) z.pt),
        (chartB y.pt).map_target (by rw [chartB_target]; exact hu)⟩ : (chartB y.pt).source) =
        sheetHomeo y ⟨z, hz⟩ := Subtype.ext hpt
    rw [h1, (sheetHomeo y).symm_apply_apply]
  right_inv' u hu := by
    simp only [hu, ↓reduceDIte]
    have hpt : (((sheetHomeo y).symm ⟨(chartB y.pt).symm u,
        (chartB y.pt).map_target (by rw [chartB_target]; exact hu)⟩).val).pt = (chartB y.pt).symm u :=
      congrArg Subtype.val ((sheetHomeo y).apply_symm_apply
        ⟨(chartB y.pt).symm u, (chartB y.pt).map_target (by rw [chartB_target]; exact hu)⟩)
    rw [hpt]
    exact (chartB y.pt).right_inv (by rw [chartB_target]; exact hu)
  open_source := isOpen_sheet y (chartB y.pt).open_source
  open_target := Vball_open
  continuousOn_toFun := (chartB y.pt).continuousOn.comp continuous_proj.continuousOn (fun _ hz => dest_mem hz)
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_domRestrict]
    let f : Vball → (chartB y.pt).source := fun u =>
      ⟨(chartB y.pt).symm u.val, (chartB y.pt).map_target (by rw [chartB_target]; exact u.property)⟩
    have hf : Continuous f := by
      refine Continuous.subtype_mk ?_ _
      have hc : ContinuousOn (fun u : Vball => (chartB y.pt).symm u.val) Set.univ :=
        (chartB y.pt).continuousOn_symm.comp continuous_subtype_val.continuousOn
          fun u _ => by rw [chartB_target]; exact u.property
      exact continuousOn_univ.mp hc
    have hcomp : Continuous (fun u : Vball => ((sheetHomeo y).symm (f u)).val) :=
      continuous_subtype_val.comp ((sheetHomeo y).symm.continuous.comp hf)
    convert hcomp using 1
    funext ⟨u, hu⟩
    simp [Set.domRestrict, hu, f]

lemma chartG_apply (y z : G) : chartG y z = coordProjLM (cayInv (y.pt⁻¹ * z.pt).val.val) := rfl

lemma chartG_self (y : G) : chartG y y = 0 := chartB_self y.pt

lemma chartG_symm_pt (y : G) {u : Fin 63 → ℝ} (hu : u ∈ Vball) :
    ((chartG y).symm u).pt = y.pt * cayB u hu := by
  have h1 : ((chartG y).symm u).pt = (chartB y.pt).symm u := by
    change (if hu' : u ∈ Vball then
      ((sheetHomeo y).symm ⟨(chartB y.pt).symm u, (chartB y.pt).map_target (by rw [chartB_target]; exact hu')⟩).val
      else y).pt = _
    simp only [hu, ↓reduceDIte]
    exact congrArg Subtype.val ((sheetHomeo y).apply_symm_apply
      ⟨(chartB y.pt).symm u, (chartB y.pt).map_target (by rw [chartB_target]; exact hu)⟩)
  rw [h1, chartB_symm_apply y.pt hu]

instance instChartedSpaceG : ChartedSpace (Fin 63 → ℝ) G where
  atlas := Set.range chartG
  chartAt y := chartG y
  mem_chart_source y := center_mem_sheet y (mem_chartB_source_self y.pt)
  chart_mem_atlas y := ⟨y, rfl⟩

lemma chartG_trans_contDiffOn (y₁ y₂ : G) :
    ContDiffOn ℝ ∞ ((chartG y₁).symm.trans (chartG y₂)) ((chartG y₁).symm.trans (chartG y₂)).source := by
  intro u hu
  have hopen : IsOpen ((chartG y₁).symm.trans (chartG y₂)).source :=
    ((chartG y₁).symm.trans (chartG y₂)).open_source
  have hu1 : u ∈ Vball := hu.1
  have hmem2 : (chartG y₁).symm u ∈ (chartG y₂).source := hu.2
  have hA_unit : IsUnit ((y₂.pt⁻¹ * y₁.pt).val.val * cay (coordLiftLM u) + 1) := by
    have hdest : ((chartG y₁).symm u).pt ∈ (chartB y₂.pt).source := dest_mem hmem2
    rw [chartB_source] at hdest
    have hu_in := hdest.1
    have hpt : (y₂.pt⁻¹ * ((chartG y₁).symm u).pt).val.val =
        (y₂.pt⁻¹ * y₁.pt).val.val * cay (coordLiftLM u) := by
      rw [chartG_symm_pt y₁ hu1, ← mul_assoc]; rfl
    rwa [← hpt]
  have hcd : ContDiffAt ℝ ∞
      (fun w : Fin 63 → ℝ => coordProjLM (cayInv ((y₂.pt⁻¹ * y₁.pt).val.val * cay (coordLiftLM w)))) u :=
    contDiffAt_cay_trans _ (isUnit_one_sub_of_Vball hu1) hA_unit
  have hev : ((chartG y₁).symm.trans (chartG y₂) : (Fin 63 → ℝ) → (Fin 63 → ℝ)) =ᶠ[𝓝 u]
      (fun w => coordProjLM (cayInv ((y₂.pt⁻¹ * y₁.pt).val.val * cay (coordLiftLM w)))) := by
    filter_upwards [Vball_open.mem_nhds hu1] with w hw
    change chartG y₂ ((chartG y₁).symm w) = _
    rw [chartG_apply, chartG_symm_pt y₁ hw]
    congr 2
    rw [← mul_assoc]; rfl
  exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

instance instIsManifoldG : IsManifold 𝓘(ℝ, Fin 63 → ℝ) ∞ G := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin 63 → ℝ) ∞ G fun e e' he he' => ?_
  obtain ⟨y₁, rfl⟩ := he
  obtain ⟨y₂, rfl⟩ := he'
  simpa using chartG_trans_contDiffOn y₁ y₂

instance instLieGroupG : LieGroup 𝓘(ℝ, Fin 63 → ℝ) ∞ G where
  contMDiff_mul := by
    intro ⟨y₁, y₂⟩
    rw [contMDiffAt_iff]
    refine ⟨continuous_mul_G.continuousAt, ?_⟩
    have h01 : chartG y₁ y₁ = 0 := chartG_self y₁
    have h02 : chartG y₂ y₂ = 0 := chartG_self y₂
    have hcd : ContDiffAt ℝ ∞
        (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) =>
          coordProjLM (cayInv (y₂.pt⁻¹.val.val * cay (coordLiftLM p.1) * y₂.pt.val.val * cay (coordLiftLM p.2))))
        (0, 0) := by
      refine contDiffAt_cay_mul y₂.pt⁻¹.val.val y₂.pt.val.val
        (isUnit_one_sub_of_Vball zero_mem_Vball) (isUnit_one_sub_of_Vball zero_mem_Vball) ?_
      simp only [map_zero, cay_zero, Matrix.mul_one]
      have hmul : y₂.pt⁻¹.val.val * y₂.pt.val.val = 1 := y₂.pt.val.inv_mul
      rw [hmul]
      exact one_mem_Uopen.1
    have hev : (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (y₁ * y₂) ∘ (fun p : G × G => p.1 * p.2) ∘
        (extChartAt (𝓘(ℝ, Fin 63 → ℝ).prod 𝓘(ℝ, Fin 63 → ℝ)) (y₁, y₂)).symm) =ᶠ[𝓝 (0, 0)]
        (fun p : (Fin 63 → ℝ) × (Fin 63 → ℝ) =>
          coordProjLM (cayInv (y₂.pt⁻¹.val.val * cay (coordLiftLM p.1) * y₂.pt.val.val * cay (coordLiftLM p.2)))) := by
      filter_upwards [(Vball_open.prod Vball_open).mem_nhds ⟨zero_mem_Vball, zero_mem_Vball⟩] with p hp
      change chartG (y₁ * y₂) ((chartG y₁).symm p.1 * (chartG y₂).symm p.2) = _
      rw [chartG_apply]
      congr 2
      have hpt1 : ((chartG y₁).symm p.1).pt = y₁.pt * cayB p.1 hp.1 := chartG_symm_pt y₁ hp.1
      have hpt2 : ((chartG y₂).symm p.2).pt = y₂.pt * cayB p.2 hp.2 := chartG_symm_pt y₂ hp.2
      have hmul_pt : ((chartG y₁).symm p.1 * (chartG y₂).symm p.2).pt =
          (y₁.pt * cayB p.1 hp.1) * (y₂.pt * cayB p.2 hp.2) := by
        change ((chartG y₁).symm p.1).pt * ((chartG y₂).symm p.2).pt = _
        rw [hpt1, hpt2]
      rw [hmul_pt]
      have hcancel : (y₁ * y₂).pt⁻¹ * ((y₁.pt * cayB p.1 hp.1) * (y₂.pt * cayB p.2 hp.2)) =
          y₂.pt⁻¹ * cayB p.1 hp.1 * y₂.pt * cayB p.2 hp.2 := by
        change (y₁.pt * y₂.pt)⁻¹ * _ = _; group
      rw [hcancel]
      rfl
    have hbase : extChartAt (𝓘(ℝ, Fin 63 → ℝ).prod 𝓘(ℝ, Fin 63 → ℝ)) (y₁, y₂) (y₁, y₂) = (0, 0) :=
      Prod.ext h01 h02
    rw [hbase]
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt
  contMDiff_inv := by
    intro y
    rw [contMDiffAt_iff]
    refine ⟨continuous_inv.continuousAt, ?_⟩
    have hcd : ContDiffAt ℝ ∞
        (fun w : Fin 63 → ℝ =>
          coordProjLM (cayInv (y.pt.val.val * cay (coordLiftLM (-w)) * y.pt⁻¹.val.val))) 0 := by
      refine contDiffAt_cay_inv y.pt.val.val y.pt⁻¹.val.val
        (isUnit_one_sub_of_Vball (neg_mem_Vball zero_mem_Vball)) ?_
      simp only [neg_zero, map_zero, cay_zero, Matrix.mul_one]
      have hmul : y.pt.val.val * y.pt⁻¹.val.val = 1 := y.pt.val.mul_inv
      rw [hmul]
      exact one_mem_Uopen.1
    have hev : (extChartAt 𝓘(ℝ, Fin 63 → ℝ) y⁻¹ ∘ (fun a : G => a⁻¹) ∘
        (extChartAt 𝓘(ℝ, Fin 63 → ℝ) y).symm) =ᶠ[𝓝 (0 : Fin 63 → ℝ)]
        (fun w => coordProjLM (cayInv (y.pt.val.val * cay (coordLiftLM (-w)) * y.pt⁻¹.val.val))) := by
      filter_upwards [Vball_open.mem_nhds zero_mem_Vball] with w hw
      change chartG y⁻¹ (((chartG y).symm w)⁻¹) = _
      rw [chartG_apply]
      congr 2
      have hpt : (((chartG y).symm w)⁻¹).pt = (cayB w hw)⁻¹ * y.pt⁻¹ := by
        change ((chartG y).symm w).pt⁻¹ = _
        rw [chartG_symm_pt y hw, mul_inv_rev]
      rw [hpt]
      have hcancel : (y⁻¹).pt⁻¹ * ((cayB w hw)⁻¹ * y.pt⁻¹) = y.pt * (cayB w hw)⁻¹ * y.pt⁻¹ := by
        change (y.pt⁻¹)⁻¹ * _ = _; group
      rw [hcancel]
      have hinv_cay : ((cayB w hw)⁻¹).val.val = cay (coordLiftLM (-w)) := rfl
      change y.pt.val.val * ((cayB w hw)⁻¹).val.val * y.pt⁻¹.val.val = _
      rw [hinv_cay]
    have hbase : extChartAt 𝓘(ℝ, Fin 63 → ℝ) y y = 0 := chartG_self y
    rw [hbase]
    exact (hcd.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma mpullback_mulInvariant_eq_fderiv {H : Type*} [Group H] [TopologicalSpace H]
    [ChartedSpace (Fin 63 → ℝ) H] [LieGroup 𝓘(ℝ, Fin 63 → ℝ) ∞ H]
    (a : GroupLieAlgebra 𝓘(ℝ, Fin 63 → ℝ) H) {u : Fin 63 → ℝ}
    (hu : u ∈ (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)).target) :
    (VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ)
      (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)).symm
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) a)
      (range 𝓘(ℝ, Fin 63 → ℝ)) u : Fin 63 → ℝ) =
    fderiv ℝ (fun w : Fin 63 → ℝ =>
      extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)
        ((extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)).symm u *
         (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)).symm w))
      (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H) 1) a := by
  let ψ := extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)
  have hL := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, Fin 63 → ℝ)) hu
  have hR := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, Fin 63 → ℝ)) hu
  let L2 : (Fin 63 → ℝ) →L[ℝ] TangentSpace 𝓘(ℝ, Fin 63 → ℝ) (ψ.symm u) :=
    mfderivWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ.symm (range 𝓘(ℝ, Fin 63 → ℝ)) u
  let L1 : TangentSpace 𝓘(ℝ, Fin 63 → ℝ) (ψ.symm u) →L[ℝ] (Fin 63 → ℝ) :=
    mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ (ψ.symm u)
  have hinv_eq : L2.inverse = L1 := by
    apply ContinuousLinearMap.inverse_eq
    · apply ContinuousLinearMap.ext; intro z; exact congrArg (fun f => f z) hR
    · apply ContinuousLinearMap.ext; intro x; exact congrArg (fun f => f x) hL
  have hmp : (VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ.symm
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) a) (range 𝓘(ℝ, Fin 63 → ℝ)) u : Fin 63 → ℝ) =
      L1 (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) a (ψ.symm u)) := by
    change L2.inverse (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) a (ψ.symm u)) = _
    rw [hinv_eq]
  rw [hmp]
  have hmd1 : MDifferentiableAt 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (fun y : H => ψ.symm u * y) 1 :=
    (contMDiff_mul_left (I := 𝓘(ℝ, Fin 63 → ℝ)) (n := ∞)).contMDiffAt.mdifferentiableAt (by simp)
  have hmd2 : MDifferentiableAt 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ (ψ.symm u * 1) := by
    rw [mul_one]
    exact mdifferentiableAt_extChartAt (by
      rw [← extChartAt_source (I := 𝓘(ℝ, Fin 63 → ℝ))]
      exact ψ.map_target hu)
  have hmf_congr : ∀ {x y : H} (_ : x = y) (z : Fin 63 → ℝ),
      (mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ x z : Fin 63 → ℝ) =
      (mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ y z : Fin 63 → ℝ) := by
    rintro x _ rfl z; rfl
  have hstep1 : L1 (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) a (ψ.symm u)) =
      mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ (ψ.symm u * 1)
        ((mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (fun y : H => ψ.symm u * y) (1 : H)) a) :=
    hmf_congr (mul_one (ψ.symm u)).symm (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) a (ψ.symm u))
  rw [hstep1]
  have hcomp := mfderiv_comp (I := 𝓘(ℝ, Fin 63 → ℝ)) (I' := 𝓘(ℝ, Fin 63 → ℝ))
    (I'' := 𝓘(ℝ, Fin 63 → ℝ)) (1 : H) hmd2 hmd1
  have happ : (mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (ψ ∘ fun y : H => ψ.symm u * y) (1 : H)) a =
      mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ (ψ.symm u * 1)
        (mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (fun y : H => ψ.symm u * y) (1 : H) a) :=
    congrArg (fun L => L a) hcomp
  rw [← happ]
  have hmd : MDifferentiableAt 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (ψ ∘ fun y : H => ψ.symm u * y) (1 : H) :=
    hmd2.comp 1 hmd1
  simp only [mfderiv, hmd, ↓reduceIte]
  have hr : range 𝓘(ℝ, Fin 63 → ℝ) = Set.univ := by simp
  have hwr : writtenInExtChartAt 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (1 : H) (ψ ∘ fun y : H => ψ.symm u * y) =
      fun w : Fin 63 → ℝ => ψ (ψ.symm u * ψ.symm w) := rfl
  rw [hr, hwr, fderivWithin_univ]
  rfl

private lemma groupLieAlgebra_bracket_eq_lieBracket {H : Type*} [Group H] [TopologicalSpace H]
    [ChartedSpace (Fin 63 → ℝ) H] [LieGroup 𝓘(ℝ, Fin 63 → ℝ) ∞ H]
    (v w : GroupLieAlgebra 𝓘(ℝ, Fin 63 → ℝ) H) :
    letI : LieGroup 𝓘(ℝ, Fin 63 → ℝ) (minSmoothness ℝ 3) H := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    ⁅v, w⁆ =
    VectorField.lieBracket ℝ
      (fun u => (VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ)
        (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)).symm
        (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) v)
        (range 𝓘(ℝ, Fin 63 → ℝ)) u : Fin 63 → ℝ))
      (fun u => (VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ)
        (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)).symm
        (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) w)
        (range 𝓘(ℝ, Fin 63 → ℝ)) u : Fin 63 → ℝ))
      (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H) 1) := by
  have : LieGroup 𝓘(ℝ, Fin 63 → ℝ) (minSmoothness ℝ 3) H := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  let ψ := extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)
  rw [GroupLieAlgebra.bracket_def, VectorField.mlieBracket, VectorField.mlieBracketWithin_apply]
  have hself : mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)) (1 : H) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin 63 → ℝ) (1 : H)) :=
    mfderiv_extChartAt_self (I := 𝓘(ℝ, Fin 63 → ℝ)) (x := (1 : H))
  have h1_inv : (mfderiv 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : H)) (1 : H)).inverse =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, Fin 63 → ℝ) (1 : H)) := by
    rw [hself]
    exact ContinuousLinearMap.inverse_eq (ContinuousLinearMap.id_comp _) (ContinuousLinearMap.id_comp _)
  rw [h1_inv]
  let Vv : (Fin 63 → ℝ) → (Fin 63 → ℝ) := fun u =>
    VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ.symm
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) v) (range 𝓘(ℝ, Fin 63 → ℝ)) u
  let Vw : (Fin 63 → ℝ) → (Fin 63 → ℝ) := fun u =>
    VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ) ψ.symm
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := H) w) (range 𝓘(ℝ, Fin 63 → ℝ)) u
  change VectorField.lieBracketWithin ℝ Vv Vw (ψ.symm ⁻¹' Set.univ ∩ range 𝓘(ℝ, Fin 63 → ℝ)) (ψ 1) = _
  have hset : ψ.symm ⁻¹' Set.univ ∩ range 𝓘(ℝ, Fin 63 → ℝ) = Set.univ := by simp
  rw [hset, VectorField.lieBracketWithin_univ]

private def cayVecField (a u : Fin 63 → ℝ) : Fin 63 → ℝ :=
  coordProjLM ((1 + (2⁻¹ : ℝ) • coordLiftLM u) * coordLiftLM a * (1 - (2⁻¹ : ℝ) • coordLiftLM u))

private lemma pullback_mulInvariant_eq (a : GroupLieAlgebra 𝓘(ℝ, Fin 63 → ℝ) G) :
    (fun u : Fin 63 → ℝ => (VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ)
      (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)).symm
      (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := G) a)
      (range 𝓘(ℝ, Fin 63 → ℝ)) u : Fin 63 → ℝ)) =ᶠ[𝓝 0]
    cayVecField (a : Fin 63 → ℝ) := by
  have hψ1 : extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G) 1 = 0 := chartG_self 1
  have hψ_target : (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)).target = Vball := by
    rw [extChartAt_target]; simp; rfl
  filter_upwards [Vball_open.mem_nhds zero_mem_Vball] with u hu
  have hu_tgt : u ∈ (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)).target := by rw [hψ_target]; exact hu
  rw [mpullback_mulInvariant_eq_fderiv a hu_tgt, hψ1]
  have hmul_ev : (fun w : Fin 63 → ℝ =>
      extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)
        ((extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)).symm u *
         (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)).symm w)) =ᶠ[𝓝 0]
      (fun w => coordProjLM (cayInv (cay (coordLiftLM u) * cay (coordLiftLM w)))) := by
    filter_upwards [Vball_open.mem_nhds zero_mem_Vball] with w hw
    change chartG 1 ((chartG 1).symm u * (chartG 1).symm w) = _
    rw [chartG_apply]
    congr 2
    have h1 : ((chartG 1).symm u).pt = cayB u hu := by
      rw [chartG_symm_pt 1 hu]; exact one_mul _
    have h2 : ((chartG 1).symm w).pt = cayB w hw := by
      rw [chartG_symm_pt 1 hw]; exact one_mul _
    change ((1 : B)⁻¹ * (((chartG 1).symm u).pt * ((chartG 1).symm w).pt)).val.val = _
    rw [inv_one, one_mul, h1, h2]
    rfl
  rw [hmul_ev.fderiv_eq]
  exact fderiv_cay_mul_right (isUnit_one_sub_of_Vball hu) a

lemma groupLieAlgebra_bracket (v w : GroupLieAlgebra 𝓘(ℝ, Fin 63 → ℝ) G) :
    letI : LieGroup 𝓘(ℝ, Fin 63 → ℝ) (minSmoothness ℝ 3) G := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    ⁅v, w⁆ = coordProjLM (coordLiftLM v * coordLiftLM w - coordLiftLM w * coordLiftLM v) := by
  have : LieGroup 𝓘(ℝ, Fin 63 → ℝ) (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  rw [groupLieAlgebra_bracket_eq_lieBracket v w]
  have hψ1 : extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G) 1 = 0 := chartG_self 1
  rw [hψ1]
  have hv := pullback_mulInvariant_eq v
  have hw := pullback_mulInvariant_eq w
  have hbr_eq : VectorField.lieBracket ℝ
      (fun u => (VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ)
        (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)).symm
        (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := G) v)
        (range 𝓘(ℝ, Fin 63 → ℝ)) u : Fin 63 → ℝ))
      (fun u => (VectorField.mpullbackWithin 𝓘(ℝ, Fin 63 → ℝ) 𝓘(ℝ, Fin 63 → ℝ)
        (extChartAt 𝓘(ℝ, Fin 63 → ℝ) (1 : G)).symm
        (mulInvariantVectorField (I := 𝓘(ℝ, Fin 63 → ℝ)) (G := G) w)
        (range 𝓘(ℝ, Fin 63 → ℝ)) u : Fin 63 → ℝ)) 0 =
      VectorField.lieBracket ℝ (cayVecField (v : Fin 63 → ℝ)) (cayVecField (w : Fin 63 → ℝ)) 0 := by
    simp only [VectorField.lieBracket, hv.eq_of_nhds, hw.eq_of_nhds, hv.fderiv_eq, hw.fderiv_eq]
  rw [hbr_eq]
  exact lieBracket_cay_vec (v : Fin 63 → ℝ) (w : Fin 63 → ℝ)

lemma isSemisimple_groupLieAlgebra_G :
    letI : LieGroup 𝓘(ℝ, Fin 63 → ℝ) (minSmoothness ℝ 3) G := by
      rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
    LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, Fin 63 → ℝ) G) := by
  have : LieGroup 𝓘(ℝ, Fin 63 → ℝ) (minSmoothness ℝ 3) G := by
    rw [minSmoothness_of_isRCLikeNormedField]; infer_instance
  have : LieAlgebra.IsSemisimple ℝ bAlg := bAlg_isSemisimple
  let eLie : bAlg ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, Fin 63 → ℝ) G := {
    toFun := fun X => bAlgEquivFin63 X
    invFun := fun v => bAlgEquivFin63.symm v
    left_inv := bAlgEquivFin63.left_inv
    right_inv := bAlgEquivFin63.right_inv
    map_add' := fun X Y => by
      change bAlgEquivFin63 (X + Y) = bAlgEquivFin63 X + bAlgEquivFin63 Y
      exact bAlgEquivFin63.map_add X Y
    map_smul' := fun c X => by
      change bAlgEquivFin63 (c • X) = c • bAlgEquivFin63 X
      exact bAlgEquivFin63.map_smul c X
    map_lie' := fun {X Y} => by
      have hbr := groupLieAlgebra_bracket (bAlgEquivFin63 X) (bAlgEquivFin63 Y)
      have hX : coordLiftLM (bAlgEquivFin63 X) = X.val := by
        rw [← coordProjLM_val X, coordLiftLM_coordProjLM X.property]
      have hY : coordLiftLM (bAlgEquivFin63 Y) = Y.val := by
        rw [← coordProjLM_val Y, coordLiftLM_coordProjLM Y.property]
      rw [hX, hY] at hbr
      exact (coordProjLM_val ⁅X, Y⁆).symm.trans hbr.symm }
  exact isSemisimple_of_lieEquiv eLie

end OMA.P_mo_391321_R1_H1

theorem OMA.solution : OMA.R_mo_391321_R1.H1 := by
  exact ⟨OMA.P_mo_391321_R1_H1.G,
    OMA.P_mo_391321_R1_H1.instGroupG,
    OMA.P_mo_391321_R1_H1.instTopologicalSpaceG,
    OMA.P_mo_391321_R1_H1.instChartedSpaceG,
    OMA.P_mo_391321_R1_H1.instLieGroupG,
    OMA.P_mo_391321_R1_H1.instT2SpaceG,
    OMA.P_mo_391321_R1_H1.instSecondCountableTopologyG,
    OMA.P_mo_391321_R1_H1.instSimplyConnectedSpaceG,
    OMA.P_mo_391321_R1_H1.isSemisimple_groupLieAlgebra_G,
    OMA.P_mo_391321_R1_H1.projHom,
    OMA.P_mo_391321_R1_H1.projHom_surjective,
    OMA.P_mo_391321_R1_H1.isCoveringMap_proj⟩
