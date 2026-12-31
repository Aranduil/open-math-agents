import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1

-- Reduction opg-even-vs-odd-latin-squares.R1.H3.R1.H2.R1.H2.R2 of step opg-even-vs-odd-latin-squares.R1.H3.R1.H2.R1.H2
-- Credit: @iKzN, AI-assisted with OpenAI Codex.
-- Source: the Rademacher identity of @Rickxscz in #43582. For the related
-- full-size Boolean formula see doi:10.1137/110797540.

/-!
Reduce the determinant coefficient at order m+1 to a signed moment of
binary determinants at order m. Normalize the first row and column of a
sign matrix, retaining their 2m+1 free signs. The weight is unchanged
for even order. The Schur complement of the corner is -2 times the
binary core. No division in a finite field is needed.

H1 classifies the exact small range. H2 treats 342 and 528, H3 treats
530 and H4 treats the larger orders. The nonvanishing questions remain
as separate steps. Orders 342 and 528 are covered on paper by
the p + 5 result of https://hexagonmath.org/pdf/2611.01286v1.
The reduction itself does not rely on that computation.
-/

namespace OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2

open Finset Matrix
open scoped Classical
open OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1 (rademacher_det_pow_eq)

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → Even (m + 1) → ¬ m.Prime → ¬ (m + 2).Prime →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    (IsPrimePow m ∨ IsPrimePow (m + 2)) →
    m = 341 ∨ m = 527 ∨ m = 529

def H2 : Prop :=
  ∀ m : ℕ, m = 341 ∨ m = 527 →
    (∑ B : Matrix (Fin m) (Fin m) ℤˣ,
      (∏ i, ∏ j, (B i j : ℤ)) *
        (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0).det ^ (m+1)) ≠ 0

def H3 : Prop :=
    let m : ℕ := 529
    (∑ B : Matrix (Fin m) (Fin m) ℤˣ,
      (∏ i, ∏ j, (B i j : ℤ)) *
        (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0).det ^ (m+1)) ≠ 0

def H4 : Prop :=
  ∀ m : ℕ, 600 < m → Even (m + 1) → ¬ m.Prime → ¬ (m + 2).Prime →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ m + 1 = 2 ^ r * p) →
    (IsPrimePow m ∨ IsPrimePow (m + 2)) →
    (∑ B : Matrix (Fin m) (Fin m) ℤˣ,
      (∏ i, ∏ j, (B i j : ℤ)) *
        (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0).det ^ (m+1)) ≠ 0

section

lemma border (m : ℕ) (B : Matrix (Fin m) (Fin m) ℤˣ)
    (J : Matrix (Fin (m+1)) (Fin (m+1)) ℤ)
    (hr : ∀ i, J i 0 = 1) (hc : ∀ j, J 0 j = 1)
    (hb : ∀ i j : Fin m, J i.succ j.succ = (B i j : ℤ)) :
    J.det = (-2 : ℤ)^m *
      (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0).det := by
  let e : (Fin 1 ⊕ Fin m) ≃ Fin (m+1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := Fin.cases (.inl 0) Sum.inr
      left_inv := by
        rintro (i | j)
        · fin_cases i
          simp
        · simp
      right_inv := by
        intro i
        cases i using Fin.cases <;> simp }
  let U : Matrix (Fin 1) (Fin m) ℤ := Matrix.of fun _ _ => 1
  let V : Matrix (Fin m) (Fin 1) ℤ := Matrix.of fun _ _ => 1
  let C : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun i j => (B i j : ℤ)
  have he : J.submatrix e e = Matrix.fromBlocks (1 : Matrix (Fin 1) (Fin 1) ℤ) U V C := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [e, U, V, C, hr, hc, hb, Matrix.one_apply]
    exact Subsingleton.elim ..
  have hs : C - V * U = (-2 : ℤ) •
      (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0) := by
    ext i j
    rcases Int.units_eq_one_or (B i j) with h | h <;>
      norm_num [U,V,C,Matrix.mul_apply,h]
  let _ : Invertible (1 : Matrix (Fin 1) (Fin 1) ℤ) := ⟨1,mul_one _,mul_one _⟩
  rw [← Matrix.det_submatrix_equiv_self e J, he, Matrix.det_fromBlocks₁₁]
  rw [Matrix.det_one, one_mul, show ⅟(1 : Matrix (Fin 1) (Fin 1) ℤ) = 1 from rfl,
    Matrix.mul_one, hs, Matrix.det_smul, Fintype.card_fin]

lemma signs (m : ℕ) :
    let pad := fun (B : Matrix (Fin m) (Fin m) ℤˣ) (i j : Fin (m+1)) =>
      Fin.cases 1 (fun r => Fin.cases 1 (B r) j) i
    Function.Bijective (fun z :
        (Fin (m+1) → ℤˣ) × (Fin m → ℤˣ) × Matrix (Fin m) (Fin m) ℤˣ =>
      Matrix.of fun i j => z.1 i * Fin.cases 1 z.2.1 j * pad z.2.2 i j) := by
  intro pad
  constructor
  · rintro ⟨r,c,B⟩ ⟨s,t,C⟩ h
    have hij := fun i j => congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℤˣ => A i j) h
    have rs : r = s := by
      funext i
      cases i using Fin.cases with
      | zero => simpa [pad] using hij 0 0
      | succ i => simpa [pad] using hij i.succ 0
    subst s
    have ct : c = t := by
      funext j
      simpa [pad] using hij 0 j.succ
    subst t
    have bc : B = C := by
      apply Matrix.ext
      intro i j
      simpa [pad] using hij i.succ j.succ
    subst C
    rfl
  · intro A
    let r := fun i => A i 0
    let c := fun j : Fin m => (A 0 0)⁻¹ * A 0 j.succ
    let B : Matrix (Fin m) (Fin m) ℤˣ :=
      Matrix.of fun i j => (r i.succ * c j)⁻¹ * A i.succ j.succ
    refine ⟨(r,c,B),?_⟩
    apply Matrix.ext
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      simp only [of_apply, pad, B, c, r, Fin.cases_zero, Fin.cases_succ, mul_one, mul_inv_cancel_left]

lemma weight (n : ℕ) (hn : Even n) (r c : Fin n → ℤˣ)
    (J : Matrix (Fin n) (Fin n) ℤ) :
    let A := Matrix.of fun i j => (r i : ℤ) * (c j : ℤ) * J i j
    (∏ i, ∏ j, A i j) * A.det ^ n = (∏ i, ∏ j, J i j) * J.det ^ n := by
  intro A
  have pow1 (u : ℤˣ) : (u : ℤ)^n = 1 := by
    obtain ⟨k,hk⟩ := hn
    rw [hk,pow_add, ← mul_pow]
    have h : (u : ℤ) * (u : ℤ) = 1 := by
      exact congrArg (fun z : ℤˣ => (z : ℤ)) (Int.units_mul_self u)
    rw [h,one_pow]
  have pc : (∏ j, (c j : ℤ)) ^ n = 1 := by rw [← prod_pow]; simp [pow1]
  have pr : (∏ i, (r i : ℤ)) ^ n = 1 := by rw [← prod_pow]; simp [pow1]
  have hd : A.det = (∏ i, (r i : ℤ)) * ((∏ j, (c j : ℤ)) * J.det) := by
    rw [← Matrix.det_mul_row, ← Matrix.det_mul_column]
    congr 1
    ext i j
    simp [A, mul_assoc]
  rw [hd, mul_pow, pr, one_mul, mul_pow, pc, one_mul]
  simp only [A, of_apply, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow1, pc,
    one_mul]

set_option maxHeartbeats 850000 in
theorem binary_moment (m : ℕ) (he : Even (m+1)) :
    MvPolynomial.coeff
      (Finsupp.equivFunOnFinite.symm (fun _ : Fin (m + 1) × Fin (m + 1) => 1))
      ((Matrix.of fun i j : Fin (m + 1) =>
          (MvPolynomial.X (i, j) : MvPolynomial (Fin (m + 1) × Fin (m + 1)) ℤ)).det ^ (m + 1)) =
      (2:ℤ)^m *
      ∑ B : Matrix (Fin m) (Fin m) ℤˣ,
        (∏ i, ∏ j, (B i j : ℤ)) *
          (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0).det ^ (m+1) := by
  let core := Matrix (Fin m) (Fin m) ℤˣ
  let row := Fin (m+1) → ℤˣ
  let col := Fin m → ℤˣ
  let pad : Matrix (Fin m) (Fin m) ℤˣ → Fin (m+1) → Fin (m+1) → ℤˣ := fun (B : Matrix (Fin m) (Fin m) ℤˣ) (i j : Fin (m+1)) =>
    Fin.cases 1 (fun r => Fin.cases 1 (B r) j) i
  let toFull : row × col × core → Matrix (Fin (m+1)) (Fin (m+1)) ℤˣ := fun z =>
    Matrix.of fun i j => z.1 i * Fin.cases 1 z.2.1 j * pad z.2.2 i j
  let L := fun B : Matrix (Fin m) (Fin m) ℤˣ =>
    (∏ i, ∏ j, (B i j : ℤ)) *
      (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0).det ^ (m+1)
  let W := fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℤˣ =>
    (∏ i, ∏ j, (A i j : ℤ)) * (Matrix.det (fun i j => (A i j : ℤ))) ^ (m+1)
  have term (r : Fin (m+1) → ℤˣ) (c : Fin m → ℤˣ) (B : Matrix (Fin m) (Fin m) ℤˣ) :
      W (toFull (r,c,B)) = (2:ℤ)^(m*(m+1)) * L B := by
    let J : Matrix (Fin (m+1)) (Fin (m+1)) ℤ := Matrix.of fun i j => (pad B i j : ℤ)
    have hr : ∀ i, J i 0 = 1 := by intro i; cases i using Fin.cases <;> simp [J,pad]
    have hc : ∀ j, J 0 j = 1 := by simp [J,pad]
    have hb : ∀ i j : Fin m, J i.succ j.succ = (B i j : ℤ) := by simp [J,pad]
    have hp : (∏ i, ∏ j, J i j) = ∏ i, ∏ j, (B i j : ℤ) := by
      rw [Fin.prod_univ_succ]
      simp only [hc, prod_const_one, one_mul]
      exact prod_congr rfl fun i _ => by rw [Fin.prod_univ_succ,hr,one_mul]; simp only [hb]
    have eq : W (toFull (r,c,B)) = (∏ i, ∏ j, J i j) * J.det ^ (m+1) := by
      exact weight (m+1) he r (Fin.cases 1 c) J
    have pe : ((-2:ℤ) ^ m) ^ (m+1) = (2:ℤ) ^ (m*(m+1)) := by
      rw [← pow_mul]
      exact (he.mul_left m).neg_pow _
    rw [eq,hp,border m B J hr hc hb,mul_pow,pe]
    unfold L
    ring
  have hb : Function.Bijective toFull := signs m
  have total : (∑ A, W A) =
      (2:ℤ)^(m+1) * (2^m * (2^(m*(m+1)) * ∑ B, L B)) := by
    rw [← Equiv.sum_comp (Equiv.ofBijective toFull hb) W]
    change (∑ z : row × col × core, W (toFull z)) = _
    rw [Fintype.sum_prod_type]
    simp only [row, col, core, Fintype.sum_prod_type, term, ← Finset.mul_sum,
      sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_units_int,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  apply mul_left_cancel₀ (show (2:ℤ)^((m+1)^2) ≠ 0 by positivity)
  rw [← rademacher_det_pow_eq]
  refine total.trans ?_
  change _ = (2:ℤ)^((m+1)^2) * (2^m * ∑ B, L B)
  rw [show (m+1)^2 = (m+1) + m * (m+1) by ring, pow_add]
  ring

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1.H2 := by
  intro small pair last large m lo _ he hm hn hex hp
  rw [binary_moment m he]
  apply mul_ne_zero (by positivity)
  by_cases h : m ≤ 600
  · rcases small m lo h he hm hn hex hp with h₁ | h₂ | h₃
    · exact pair m (Or.inl h₁)
    · exact pair m (Or.inr h₂)
    · subst m
      exact last
  · exact large m (by omega) he hm hn hex hp

end OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2
