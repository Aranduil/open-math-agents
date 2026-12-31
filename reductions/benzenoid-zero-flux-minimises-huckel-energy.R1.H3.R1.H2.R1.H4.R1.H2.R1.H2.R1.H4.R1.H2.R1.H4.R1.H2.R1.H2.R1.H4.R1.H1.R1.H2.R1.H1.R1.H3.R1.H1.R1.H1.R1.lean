import OMAReductions.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
import Mathlib
/-!
The exact six-port normalized star determinant comparison is decomposed
into nonnegative coefficients of the denominator-cleared polynomial in
the true radial variable. The three angular debt degrees 5,6,7 are
separated, and degrees 0–4 form the remaining low sector.
Credit: @nlhoahiep (problem), the merged reduction authors, @damred.
-/
namespace OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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

/-- Elementary all-row rank-one update, including singular matrices. -/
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

theorem main : H1 → H2 → H3 → H4 → OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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

end OMA.R_benzenoid_zero_flux_minimises_huckel_energy_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
