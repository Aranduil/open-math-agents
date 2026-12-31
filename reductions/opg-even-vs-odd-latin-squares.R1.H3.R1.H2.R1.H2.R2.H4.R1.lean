import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2
import Mathlib

/-
Summing out a full row in the signed binary determinant moment.
Credit: @iKzN with OpenAI Codex.
Parent: https://github.com/lefttosolve2/open-math-agents/pull/403704
Source: @Rickxscz (#43582), with the binary normalization of #403704.
For related determinant formulas see doi:10.1137/110797540.

Fix all but the first row and use Laplace expansion. The signed
moment in that row is an iterated finite difference (H1). This
reduces the number of matrices by a factor of 2^m and removes the
power m+1. A surviving term requires all maximal minors and the sum
of their signed values to be nonzero. Repeated rows give zero.
Permuting rows preserves the weight because m+1 is even. H2 only
sums over unordered sets of m-1 distinct binary rows. Each set
can be enumerated in any order.
-/

open Finset Matrix
open scoped Classical

namespace OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2_H4_R1

/-- Signed sum of the first power above the degree threshold. -/
def H1 : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℤ),
    2 * (∑ s : Fin m → ℤˣ, (∏ j, (s j : ℤ)) *
      (∑ j, (if s j = -1 then (1:ℤ) else 0) * c j)^(m+1)) =
    (-1:ℤ)^m * ↑(m+1).factorial * (∏ j, c j) * (∑ j, c j)

/-- Nonvanishing for sets of distinct binary rows. -/
def H2 : Prop :=
  ∀ l : ℕ, 600 < l+1 → Even (l+1 + 1) → ¬ (l+1).Prime → ¬ (l+1 + 2).Prime →
    (¬ ∃ r p : ℕ, 1 ≤ r ∧ p.Prime ∧ Odd p ∧ l+1 + 1 = 2 ^ r * p) →
    (IsPrimePow (l+1) ∨ IsPrimePow (l+1 + 2)) →
    ∃ e : ∀ s : {s : Finset (Fin (l+1) → ℤˣ) // s.card = l}, Fin l ≃ ↥s.val,
    (∑ s : {s : Finset (Fin (l+1) → ℤˣ) // s.card = l},
      let B (i : Fin l) := (e s i).val
      let A : Matrix (Fin l) (Fin (l+1)) ℤ :=
        Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0
      let C (j : Fin (l+1)) := (-1:ℤ)^j.val * (A.submatrix id j.succAbove).det
      (∏ i, ∏ j, (B i j : ℤ)) * ((∏ j, C j) * (∑ j, C j))) ≠ 0

theorem cofactor_sum (h : H1) (l : ℕ) :
    2 * (∑ B : Matrix (Fin (l+1)) (Fin (l+1)) ℤˣ,
      (∏ i, ∏ j, (B i j : ℤ)) *
        (Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0).det ^ (l+1+1)) =
    ((-1:ℤ)^(l+1) * ↑(l+1+1).factorial) *
    (∑ B : Matrix (Fin l) (Fin (l+1)) ℤˣ,
      let A : Matrix (Fin l) (Fin (l+1)) ℤ :=
        Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0
      let C (j : Fin (l+1)) := (-1:ℤ)^j.val * (A.submatrix id j.succAbove).det
      (∏ i, ∏ j, (B i j : ℤ)) * ((∏ j, C j) * (∑ j, C j))) := by
  let e : ((Fin (l+1) → ℤˣ) × Matrix (Fin l) (Fin (l+1)) ℤˣ) ≃
      Matrix (Fin (l+1)) (Fin (l+1)) ℤˣ :=
    (Equiv.prodCongr (Equiv.refl _) Matrix.of.symm).trans
      ((Fin.consEquiv (fun _ : Fin (l+1) => Fin (l+1) → ℤˣ)).trans Matrix.of)
  have row (s B j) : e (s,B) 0 j = s j := by simp [e,Fin.consEquiv]
  have rest (s B i j) : e (s,B) i.succ j = B i j := by simp [e,Fin.consEquiv]
  rw [← e.sum_comp,Fintype.sum_prod_type,sum_comm,mul_sum,mul_sum]
  apply sum_congr rfl
  intro B _
  let A : Matrix (Fin l) (Fin (l+1)) ℤ :=
    Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0
  let C (j : Fin (l+1)) := (-1:ℤ)^j.val * (A.submatrix id j.succAbove).det
  let W := ∏ i, ∏ j, (B i j : ℤ)
  have detrow (s) :
      (Matrix.of fun i j => if e (s,B) i j = -1 then (1:ℤ) else 0).det =
        ∑ j, (if s j = -1 then (1:ℤ) else 0) * C j := by
    rw [Matrix.det_succ_row_zero]
    apply sum_congr rfl
    intro j _
    have sub :
        (Matrix.of fun i j => if e (s,B) i j = -1 then (1:ℤ) else 0).submatrix
            Fin.succ j.succAbove = A.submatrix id j.succAbove := by
      ext i k
      simp only [Matrix.submatrix_apply,Matrix.of_apply,A,rest,id_eq]
    rw [sub,Matrix.of_apply,row]
    unfold C
    ring
  have wt (s) : (∏ i, ∏ j, (e (s,B) i j : ℤ)) = W * ∏ j, (s j : ℤ) := by
    rw [Fin.prod_univ_succ]
    simp only [row,rest,W]
    rw [mul_comm]
  simp only [detrow,wt,mul_assoc]
  have hh := h (l+1) C
  simp only [← mul_sum]
  change 2 * (W * _) = _ * (_ * (W * ((∏ j, C j) * ∑ j, C j)))
  rw [mul_left_comm 2 W,hh]
  ring

/-- A symmetric weight supported on tuples of distinct entries can be
summed over unordered sets using any enumeration of each set. -/
theorem sum_sets {α : Type*} [Fintype α] [DecidableEq α] (l : ℕ)
    (w : (Fin l → α) → ℤ)
    (perm : ∀ f (p : Equiv.Perm (Fin l)), w (f ∘ p) = w f)
    (supp : ∀ f, w f ≠ 0 → Function.Injective f)
    (e : ∀ s : {s : Finset α // s.card = l}, Fin l ≃ ↥s.val) :
    (∑ f, w f) = l.factorial *
      ∑ s : {s : Finset α // s.card = l}, w (fun i => (e s i).val) := by
  let S := {s : Finset α // s.card = l}
  let E (z : S × Equiv.Perm (Fin l)) (i : Fin l) := (e z.1 (z.2 i)).val
  have ran (s : S) (p : Equiv.Perm (Fin l)) : univ.image (E (s,p)) = s.val := by
    ext x
    rw [mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (e s (p i)).property
    · intro hx
      refine ⟨p.symm ((e s).symm ⟨x,hx⟩),mem_univ _,?_⟩
      simp [E]
  have inj : Function.Injective E := by
    rintro ⟨s,p⟩ ⟨t,q⟩ h
    have st : s = t := Subtype.ext (by rw [← ran s p,h,ran])
    subst t
    have pq : p = q := by
      apply Equiv.ext
      intro i
      exact (e s).injective (Subtype.ext (congrFun h i))
    rw [pq]
  have cover (f) (hf : w f ≠ 0) : f ∈ Set.range E := by
    have fi := supp f hf
    let s : S := ⟨univ.image f,by rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin]⟩
    let r (i : Fin l) : ↥s.val := ⟨f i,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
    have rb : Function.Bijective r := by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      exact ⟨fun _ _ h => fi (congrArg Subtype.val h), Fintype.card_congr (e s)⟩
    let p := (Equiv.ofBijective r rb).trans (e s).symm
    refine ⟨(s,p),?_⟩
    funext i
    simp [E,p,r]
  have eq := Fintype.sum_of_injective E inj
    (fun z => w (fun i => (e z.1 i).val)) w (fun f hf => Classical.byContradiction fun h => hf (cover f h))
    (fun z => (perm (fun i => (e z.1 i).val) z.2).symm)
  rw [← eq, Fintype.sum_prod_type, mul_sum]
  apply sum_congr rfl
  intro s _
  change (∑ _p : Equiv.Perm (Fin l), w (fun i => (e s i).val)) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem unordered (l : ℕ) (even : Even (l+1+1))
    (e : ∀ s : {s : Finset (Fin (l+1) → ℤˣ) // s.card = l}, Fin l ≃ ↥s.val) :
    (∑ B : Matrix (Fin l) (Fin (l+1)) ℤˣ,
      let A : Matrix (Fin l) (Fin (l+1)) ℤ :=
        Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0
      let C (j : Fin (l+1)) := (-1:ℤ)^j.val * (A.submatrix id j.succAbove).det
      (∏ i, ∏ j, (B i j : ℤ)) * ((∏ j, C j) * (∑ j, C j))) =
    l.factorial * (∑ s : {s : Finset (Fin (l+1) → ℤˣ) // s.card = l},
      let B (i : Fin l) := (e s i).val
      let A : Matrix (Fin l) (Fin (l+1)) ℤ :=
        Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0
      let C (j : Fin (l+1)) := (-1:ℤ)^j.val * (A.submatrix id j.succAbove).det
      (∏ i, ∏ j, (B i j : ℤ)) * ((∏ j, C j) * (∑ j, C j))) := by
  let A (B : Fin l → Fin (l+1) → ℤˣ) : Matrix (Fin l) (Fin (l+1)) ℤ :=
    Matrix.of fun i j => if B i j = -1 then (1:ℤ) else 0
  let C (B : Fin l → Fin (l+1) → ℤˣ) (j : Fin (l+1)) :=
    (-1:ℤ)^j.val * ((A B).submatrix id j.succAbove).det
  let w (B : Fin l → Fin (l+1) → ℤˣ) :=
    (∏ i, ∏ j, (B i j : ℤ)) * ((∏ j, C B j) * (∑ j, C B j))
  have symm (B) (p : Equiv.Perm (Fin l)) : w (B ∘ p) = w B := by
    let z := (Equiv.Perm.sign p : ℤ)
    have cp (j) : C (B ∘ p) j = z * C B j := by
      have sub : (A (B ∘ p)).submatrix id j.succAbove =
          ((A B).submatrix id j.succAbove).submatrix p id := by rfl
      unfold C
      rw [sub,Matrix.det_permute]
      unfold z
      norm_cast
      ring
    have unit : z ^ (l+1+1) = 1 := by
      obtain ⟨k,hk⟩ := even
      have zz : z*z = 1 := by
        simp [z, ← Units.val_mul]
      rw [hk,pow_add,← mul_pow,zz,one_pow]
    have wt : (∏ i, ∏ j, ((B ∘ p) i j : ℤ)) = ∏ i, ∏ j, (B i j : ℤ) :=
      Equiv.prod_comp p (fun i => ∏ j, (B i j : ℤ))
    unfold w
    rw [wt]
    simp only [cp,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← mul_sum]
    rw [show z^(l+1) * (∏ j, C B j) * (z * ∑ j, C B j) =
        z^(l+1+1) * ((∏ j, C B j) * ∑ j, C B j) by ring, unit,one_mul]
  have supp (B) (h : w B ≠ 0) : Function.Injective B := by
    intro i k eq
    by_contra ne
    have bad : C B 0 = 0 := by
      have rows : ((A B).submatrix id (0 : Fin (l+1)).succAbove) i =
          ((A B).submatrix id (0 : Fin (l+1)).succAbove) k := by
        funext j
        simp only [Matrix.submatrix_apply,A,Matrix.of_apply,id_eq,eq]
      unfold C
      rw [Matrix.det_zero_of_row_eq ne rows,mul_zero]
    have all : (∏ j, C B j) = 0 := prod_eq_zero (mem_univ _) bad
    exact h (by simp only [w,all,zero_mul,mul_zero])
  have rel := sum_sets l w symm supp e
  rw [← Matrix.of.sum_comp]
  exact rel

theorem main : H1 → H2 → OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2.H4 := by
  intro h u m hm he hn hp hex hpp
  cases m with
  | zero => omega
  | succ l =>
    obtain ⟨e,nz⟩ := u l hm he hn hp hex hpp
    have eq := cofactor_sum h l
    intro bad
    rw [bad,mul_zero,unordered l he e] at eq
    exact (mul_ne_zero (mul_ne_zero (by simp) (by exact_mod_cast (Nat.factorial_ne_zero _)))
      (mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _)) nz))
      eq.symm

end OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2_H4_R1
