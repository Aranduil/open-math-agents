import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
/-! The original lowest reciprocal coefficients follow from the genuinely original degree-six-and-higher and degree-four/five radial determinant coefficients. Exact generic rank-one polynomial reflection transfers the bands with no auxiliary hypothesis aliases. Credit: @mrjohnson27 for the public merged reciprocal partition; @damred for independent original scalar coefficient proof. -/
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

/-- Universal rank-one determinant identity without any invertibility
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


/-- All-row rank-one update, valid also for the singular sparse base. -/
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
namespace Astra2.StarGenericReflectionV1
open Polynomial
open scoped BigOperators
lemma reciprocalReflect_head (p : Polynomial ℂ)
    (L n : ℕ) (hn : n+L≤7) (hc : ∀ j, L≤j → 0≤(p.coeff j).re) :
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
  apply mul_nonneg (reciprocalScale_coeff_nonneg a.1)
  rw [Polynomial.coeff_reflect,Polynomial.revAt_le (by omega : a.2≤7)]
  exact hc (7-a.2) (by omega)
end Astra2.StarGenericReflectionV1
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
open Matrix Polynomial Astra2.StarGenericReflectionV1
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
    ∀ n : ℕ,6≤ n → 0≤(D.coeff n).re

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
    ∀ n : ℕ,4≤ n ∧ n≤5 → 0≤(D.coeff n).re


theorem main : H1 → H2 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hhigh hmiddle v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2
  dsimp only
  intro k hk
  let A (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
    let X : Polynomial ℂ := Polynomial.X
    let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
    let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
    let e (φ : Fin 6 → ℝ) (i : Fin 6) :=
      X * Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
         else b i*Complex.exp ((φ i:ℂ)*Complex.I))
    fun i j=>if i=j then 1+X*Polynomial.C (1+d i) else if j=i+1 then e φ i
      else if i=j+1 then e (-φ) j else 0
  let N (φ : Fin 6 → ℝ) : Matrix (Fin 6) (Fin 6) (Polynomial ℂ) :=
    let X : Polynomial ℂ := Polynomial.X
    let d : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
    let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
    let e (φ : Fin 6 → ℝ) (i : Fin 6) := Polynomial.C
      (if i.val%2=0 then 1-b i*Complex.exp ((φ i:ℂ)*Complex.I)
        else b i*Complex.exp ((φ i:ℂ)*Complex.I))
    fun i j=>(X+3)*(if i=j then 1+X+Polynomial.C (d i)
      else if j=i+1 then e φ i else if i=j+1 then e (-φ) j else 0)-1
  let D := (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
    Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
      ∑ i, ((A θ).updateRow i (fun _=>1)).det)
  have HA : ∀ φ i j,
      let X : Polynomial ℂ := Polynomial.X
      let g : Fin 6 → ℂ := ![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12]
      let b : Fin 6 → ℂ := ![v 7,v 10,v 8,v 11,v 9,v 12]
      let e (ψ : Fin 6 → ℝ) (i : Fin 6) :=
        X*Polynomial.C (if i.val%2=0 then 1-b i*Complex.exp ((ψ i:ℂ)*Complex.I)
          else b i*Complex.exp ((ψ i:ℂ)*Complex.I))
      A φ i j = if i=j then 1+X*Polynomial.C (1+g i) else if j=i+1 then e φ i
        else if i=j+1 then e (-φ) j else 0 := by
    intro φ i j
    rfl
  have HD : D = (1+3*Polynomial.X)*((A 0).det-(A θ).det) -
      Polynomial.X^2*(∑ i, ((A 0).updateRow i (fun _=>1)).det -
        ∑ i, ((A θ).updateRow i (fun _=>1)).det) := by
    unfold D
    dsimp only
  have Horig : ∀ j, 4≤j → 0≤(D.coeff j).re := by
    intro j hj
    by_cases h : 6≤j
    · exact hhigh v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A HA D HD j h
    · exact hmiddle v θ hn h7 h8 h9 h10 h11 h12 h0 h1 h2 A HA D HD j ⟨hj,by omega⟩
  have Haff : ∀ φ i j, ∃ a b : ℂ, A φ i j = Polynomial.C a+Polynomial.X*Polynomial.C b ∧
        N φ i j=(Polynomial.X+3)*(Polynomial.C b+Polynomial.X*Polynomial.C a)-1 := by
    intro φ i j
    dsimp only [A,N]
    by_cases hij : i=j
    · simp only [if_pos hij]
      refine ⟨1, 1+(![v 1+v 12,v 2+v 10,v 3+v 10,v 4+v 11,v 5+v 11,v 6+v 12] : Fin 6 → ℂ) i, ?_, ?_⟩
      · simp
      · simp [Polynomial.C_add,add_comm,add_left_comm,add_assoc]
    · by_cases hji : j=i+1
      · simp only [if_neg hij,if_pos hji]
        refine ⟨0,if i.val%2=0 then 1-(![v 7,v 10,v 8,v 11,v 9,v 12] : Fin 6 → ℂ) i*Complex.exp (((φ) i:ℂ)*Complex.I) else (![v 7,v 10,v 8,v 11,v 9,v 12] : Fin 6 → ℂ) i*Complex.exp (((φ) i:ℂ)*Complex.I),?_,?_⟩
        · simp
        · simp
      · by_cases h : i=j+1
        · simp only [if_neg hij,if_neg hji,if_pos h]
          refine ⟨0,if j.val%2=0 then 1-(![v 7,v 10,v 8,v 11,v 9,v 12] : Fin 6 → ℂ) j*Complex.exp (((-φ) j:ℂ)*Complex.I) else (![v 7,v 10,v 8,v 11,v 9,v 12] : Fin 6 → ℂ) j*Complex.exp (((-φ) j:ℂ)*Complex.I),?_,?_⟩
          · simp
          · simp
        · simp only [if_neg hij,if_neg hji,if_neg h]
          exact ⟨0,0,by simp,by simp⟩
  have E := reciprocalGap_reflect (A 0) (A θ) (N 0) (N θ) (Haff 0) (Haff θ)
  change (N 0).det-(N θ).det = ((Polynomial.X:Polynomial ℂ)+3)^5 * D.reflect 7 at E
  have hc := reciprocalReflect_head D 4 k (by omega) Horig
  rw [←E,Polynomial.coeff_sub,Complex.sub_re] at hc
  change ((N θ).det.coeff k).re ≤ ((N 0).det.coeff k).re
  exact sub_nonneg.mp hc
end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1
