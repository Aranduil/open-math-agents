import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
import Mathlib

section
/- Copied from Green68TernaryQuadricRuled.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit: @eetswa7 (AI-assisted).
The diagonal nonsingular affine ternary quadric with split homogeneous
determinant is covered by affine lines over an odd finite field. -/
namespace Green68TernaryQuadricRuled
open Polynomial
variable {K : Type*} [Field K]
lemma ruled_z_ne (a b c d x y z s : K) (hc : c ≠ 0) (hz : z ≠ 0)
    (hq : a*x^2+b*y^2+c*z^2=d) (hs : s^2= -a*b*c*d) :
    ∃ u v w : K, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      a*x*u+b*y*v+c*z*w=0 ∧ a*u^2+b*v^2+c*w^2=0 := by
  let A := a*(c*z^2+a*x^2)
  let B := a*b*x*y
  let C := b*(c*z^2+b*y^2)
  have hdisc : (z*s)^2=B^2-A*C := by
    rw [mul_pow,hs]
    dsimp [A,B,C]
    linear_combination a*b*c*z^2*hq
  have hr : ∃ U V : K, (U≠0 ∨ V≠0) ∧ A*U^2+2*B*U*V+C*V^2=0 := by
    by_cases hA : A=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [hA]⟩
    · refine ⟨z*s-B,A,Or.inr hA,?_⟩
      linear_combination A*hdisc
  obtain ⟨U,V,hUV,hqUV⟩:=hr
  refine ⟨c*z*U,c*z*V,-(a*x*U+b*y*V),?_,by ring,?_⟩
  · rcases hUV with hU|hV
    · exact Or.inl (mul_ne_zero (mul_ne_zero hc hz) hU)
    · exact Or.inr (Or.inl (mul_ne_zero (mul_ne_zero hc hz) hV))
  · dsimp [A,B,C] at hqUV
    linear_combination c*hqUV

theorem isotropic_ternary (p : ℕ) [Fact p.Prime] (hp:2<p)
    (a b c : ZMod p) (ha:a≠0) (hb:b≠0) :
    ∃ U V : ZMod p, a*U^2+b*V^2+c=0 := by
  let f : (ZMod p)[X] := C a * X^2
  let g : (ZMod p)[X] := C b * (X^2-C (-c/b))
  have hf : f.degree=2 := by
    dsimp [f]
    rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr ha),degree_X_pow]
    norm_num
  have hg : g.degree=2 := by
    dsimp [g]
    rw [degree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr hb),degree_X_pow_sub_C (by decide)]
    norm_num
  have hpodd : p%2=1 := by
    rcases (Fact.out:Nat.Prime p).eq_two_or_odd with he|he
    · omega
    · exact he
  obtain ⟨U,V,h⟩ := FiniteField.exists_root_sum_quadratic hf hg (by rw [ZMod.card,hpodd])
  refine ⟨U,V,?_⟩
  simp [f,g] at h
  have he : b*(-c/b)=-c := by field_simp
  linear_combination h + he

theorem ruled_point (p : ℕ) [Fact p.Prime] (hp:2<p)
    (a b c d x y z s : ZMod p) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hq : a*x^2+b*y^2+c*z^2=d) (hs : s^2= -a*b*c*d) :
    ∃ u v w : ZMod p, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      a*x*u+b*y*v+c*z*w=0 ∧ a*u^2+b*v^2+c*w^2=0 := by
  by_cases hz:z=0
  · by_cases hx:x=0
    · by_cases hy:y=0
      · obtain ⟨U,V,h⟩:=isotropic_ternary p hp a b c ha hb
        exact ⟨U,V,1,Or.inr (Or.inr one_ne_zero),by simp [hx,hy,hz],by simpa using h⟩
      · obtain ⟨w,u,v,hn,h1,h2⟩ := ruled_z_ne c a b d z x y s hb hy
          (by linear_combination hq) (by linear_combination hs)
        exact ⟨u,v,w,by tauto,by linear_combination h1,by linear_combination h2⟩
    · obtain ⟨v,w,u,hn,h1,h2⟩ := ruled_z_ne b c a d y z x s ha hx
        (by linear_combination hq) (by linear_combination hs)
      exact ⟨u,v,w,by tauto,by linear_combination h1,by linear_combination h2⟩
  · exact ruled_z_ne a b c d x y z s hc hz hq hs

theorem covered_by_lines (p : ℕ) [Fact p.Prime] (hp:2<p)
    (a b c d x y z : ZMod p) (ha:a≠0) (hb:b≠0) (hc:c≠0)
    (hq : a*x^2+b*y^2+c*z^2=d) (hsq : IsSquare (-a*b*c*d)) :
    ∃ u v w : ZMod p, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) ∧
      ∀ t : ZMod p, a*(x+t*u)^2+b*(y+t*v)^2+c*(z+t*w)^2=d := by
  obtain ⟨s,hs⟩:=hsq
  have hs' : s^2= -a*b*c*d := by rw [pow_two,←hs]
  obtain ⟨u,v,w,hn,h1,h2⟩:=ruled_point p hp a b c d x y z s ha hb hc hq hs'
  exact ⟨u,v,w,hn,fun t=>by linear_combination hq+2*t*h1+t^2*h2⟩

end Green68TernaryQuadricRuled
end

section
/- Copied from Green68NondegenerateTernaryCount.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, quadric_coefficient_extract). -/
open Finset
open scoped Classical
namespace Green68NondegenerateTernaryCount
variable {K : Type*} [Field K] [Fintype K]
private def diag (a b c : K) (x : Fin 3 → K) : K := a*(x 0)^2+b*(x 1)^2+c*(x 2)^2
lemma shift_diag (a b c U V X Y z : K) (h : a*U^2+b*V^2+c=0) : diag a b c ![X+U*z,Y+V*z,z] = a*X^2+b*Y^2+2*(a*U*X+b*V*Y)*z := by
  simp [diag]; linear_combination z^2*h
lemma shift_diag' (a b c U V : K) (h : a*U^2+b*V^2+c=0) (x : Fin 3 → K) : diag a b c x = a*(x 0-U*x 2)^2+b*(x 1-V*x 2)^2+2*(a*U*(x 0-U*x 2)+b*V*(x 1-V*x 2))*x 2 := by
  unfold diag; linear_combination (x 2)^2*h
lemma zero_kernel (a b c U V X Y : K) (ha:a≠0) (hb:b≠0) (hc:c≠0) (hU:U≠0) (his:a*U^2+b*V^2+c=0) (hs:a*U*X+b*V*Y=0) (hq:a*X^2+b*Y^2=0) : X=0 ∧ Y=0 := by
  have hY : a*b*c*Y^2=0 := by linear_combination -(a*U)^2*hq + a*(a*U*X-b*V*Y)*hs + a*b*Y^2*his
  have hY' : Y=0 := by simpa [ha,hb,hc] using hY
  rw [hY'] at hs
  have hX : X=0 := by simpa [ha,hU] using hs
  exact ⟨hX,hY'⟩
theorem diag_count_of_isotropic (a b c U V : K) (ha:a≠0) (hb:b≠0) (hc:c≠0) (h2:(2:K)≠0) (hU:U≠0) (his:a*U^2+b*V^2+c=0) : Fintype.card {x : Fin 3→K // diag a b c x=0} = (Fintype.card K)^2 := by
  classical
  let S := {x : Fin 3→K // diag a b c x=0}
  let X : S→K := fun x=> x.1 0-U*x.1 2
  let Y : S→K := fun x=> x.1 1-V*x.1 2
  let s : S→K := fun x=> a*U*X x+b*V*Y x
  let f : S→K×K := fun x => (s x, if s x=0 then x.1 2 else Y x)
  have hzero (x:S) : a*(X x)^2+b*(Y x)^2+2*s x*x.1 2=0 := by
    have hx:=x.2
    rw [shift_diag' a b c U V his] at hx
    exact hx
  have hker (x:S) (hx:s x=0) : X x=0 ∧ Y x=0 := by
    apply zero_kernel a b c U V _ _ ha hb hc hU his hx
    simpa [hx] using hzero x
  have hinj : Function.Injective f := by
    intro x y he
    have hs : s x=s y := congrArg Prod.fst he
    have ht : (if s x=0 then x.1 2 else Y x)=(if s y=0 then y.1 2 else Y y) := congrArg Prod.snd he
    by_cases hx:s x=0
    · have hy:s y=0:=hs.symm.trans hx
      have hz : x.1 2=y.1 2 := by simpa [hx,hy] using ht
      obtain ⟨hXx,hYx⟩:=hker x hx
      obtain ⟨hXy,hYy⟩:=hker y hy
      apply Subtype.ext
      funext i
      fin_cases i
      · dsimp [X] at hXx hXy
        change x.1 0=y.1 0
        linear_combination hXx-hXy+U*hz
      · dsimp [Y] at hYx hYy
        change x.1 1=y.1 1
        linear_combination hYx-hYy+V*hz
      · exact hz
    · have hy:s y≠0:=fun hh=>hx (hs.trans hh)
      have hY : Y x=Y y := by simpa [hx,hy] using ht
      have hX : X x=X y := by
        have hmul : a*U*(X x-X y)=0 := by
          dsimp [s] at hs
          linear_combination hs-b*V*hY
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha hU))
      have hz : x.1 2=y.1 2 := by
        have hxq:=hzero x
        have hyq:=hzero y
        rw [hX,hY,hs] at hxq
        have hmul : 2*s y*(x.1 2-y.1 2)=0 := by linear_combination hxq-hyq
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero h2 hy))
      apply Subtype.ext
      funext i
      fin_cases i
      · dsimp [X] at hX
        change x.1 0=y.1 0
        linear_combination hX+U*hz
      · dsimp [Y] at hY
        change x.1 1=y.1 1
        linear_combination hY+V*hz
      · exact hz
  have hsurj : Function.Surjective f := by
    rintro ⟨k,t⟩
    by_cases hk:k=0
    · subst k
      let x:S := ⟨![U*t,V*t,t],by simp [diag]; linear_combination t^2*his⟩
      exact ⟨x,by simp [f,s,X,Y,x]⟩
    · let A : K := (k-b*V*t)/(a*U)
      let z : K := -(a*A^2+b*t^2)/(2*k)
      have hA : a*U*A+b*V*t=k := by
        dsimp [A]
        have h := mul_ne_zero ha hU
        rw [mul_comm (a*U),div_mul_cancel₀ _ h]
        ring
      have hz : a*A^2+b*t^2+2*k*z=0 := by
        dsimp [z]
        rw [mul_comm (2*k), div_mul_cancel₀ _ (mul_ne_zero h2 hk)]
        ring
      let x:S := ⟨![A+U*z,t+V*z,z],by rw [shift_diag _ _ _ _ _ _ _ _ his,hA]; exact hz⟩
      have hx : X x=A := by simp [X,x]
      have hy : Y x=t := by simp [Y,x]
      have hs : s x=k := by simp [s,hx,hy,hA]
      exact ⟨x,by simp [f,hs,hk,hy]⟩
  exact (Fintype.card_congr (Equiv.ofBijective f ⟨hinj,hsurj⟩)).trans (by simp [pow_two])

end Green68NondegenerateTernaryCount
end

section
/- Copied from Green68PencilSimple.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge).
A simple rational generalized eigenvalue of a symmetric ternary pencil
forces a nonisotropic eigenvector and simultaneous 1+2 block form. -/
open Matrix Polynomial
namespace Green68PencilSimple
variable {K:Type*} [Field K]
private abbrev Mat (K:Type*) := Matrix (Fin 3) (Fin 3) K
private noncomputable def pencil (B G:Mat K) : K[X] := (B.map Polynomial.C - (Polynomial.X:K[X]) • G.map Polynomial.C).det

lemma double_zero (B G:Mat K) (hr:∀j,B 0 j=0) (hc:∀i,B i 0=0) (hg:G 0 0=0) :
    X^2 ∣ pencil B G := by
  unfold pencil
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,hr,hc,hg,map_zero,mul_zero,sub_zero,zero_sub,zero_mul]
  refine ⟨-Polynomial.C (G 0 1)*Polynomial.C (G 1 0)*(Polynomial.C (B 2 2)-X*Polynomial.C (G 2 2))
  + Polynomial.C (G 0 1)*Polynomial.C (G 2 0)*(Polynomial.C (B 1 2)-X*Polynomial.C (G 1 2))
  + Polynomial.C (G 0 2)*Polynomial.C (G 1 0)*(Polynomial.C (B 2 1)-X*Polynomial.C (G 2 1))
  - Polynomial.C (G 0 2)*Polynomial.C (G 2 0)*(Polynomial.C (B 1 1)-X*Polynomial.C (G 1 1)),?_⟩
  ring

lemma congr_pencil (B G S:Mat K) :
    pencil (Sᵀ*B*S) (Sᵀ*G*S) = Polynomial.C (S.det^2) * pencil B G := by
  unfold pencil
  simp only [Matrix.map_mul,Matrix.transpose_map]
  have he : (S.map Polynomial.C)ᵀ * B.map Polynomial.C * S.map Polynomial.C -
       (X:K[X]) • ((S.map Polynomial.C)ᵀ * G.map Polynomial.C * S.map Polynomial.C) =
       (S.map Polynomial.C)ᵀ*(B.map Polynomial.C - (X:K[X]) • G.map Polynomial.C)*S.map Polynomial.C := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,Matrix.smul_mul]
  rw [he,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,← RingHom.mapMatrix_apply,← RingHom.map_det]
  rw [map_pow]
  ring

lemma simple_nonisotropic_with_basis (B G S:Mat K) (hBs:B.IsSymm) (hS:S.det≠0)
    (hz : B *ᵥ (fun i=>S i 0) = 0) (hsimple:(pencil B G).coeff 1≠0) :
    (Sᵀ*G*S) 0 0 ≠ 0 := by
  intro hzero
  have hcol (i:Fin 3) : (B*S) i 0=0 := congrFun hz i
  have hcol' (i:Fin 3) : (Sᵀ*B*S) i 0=0 := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply,hcol]
  have hsym : (Sᵀ*B*S).IsSymm := by
    change (Sᵀ*B*S)ᵀ = Sᵀ*B*S
    rw [Matrix.transpose_mul, Matrix.transpose_mul,Matrix.transpose_transpose,hBs.eq,Matrix.mul_assoc]
  have hrow (j:Fin 3) : (Sᵀ*B*S) 0 j=0 := by
    rw [Matrix.IsSymm.ext_iff.mp hsym j 0]
    exact hcol' j
  obtain ⟨q,hq⟩:=double_zero (Sᵀ*B*S) (Sᵀ*G*S) hrow hcol' hzero
  rw [congr_pencil] at hq
  have h1:=congrArg (fun P:K[X]=>P.coeff 1) hq
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow_mul'] at h1
  norm_num at h1
  exact hsimple (h1.resolve_left hS)

lemma extending_matrix (v:Fin 3→K) (hv:v≠0) :
    ∃ S:Mat K, S.det≠0 ∧ ∀ i,S i 0 = v i := by
  by_cases h0:v 0≠0
  · refine ⟨!![v 0,0,0;v 1,1,0;v 2,0,1],?_,?_⟩
    · simpa [Matrix.det_fin_three] using h0
    · intro i; fin_cases i <;> rfl
  · by_cases h1:v 1≠0
    · refine ⟨!![v 0,1,0;v 1,0,0;v 2,0,1],?_,?_⟩
      · simpa [Matrix.det_fin_three] using h1
      · intro i; fin_cases i <;> rfl
    · have h2:v 2≠0 := by
        intro he
        apply hv
        funext i
        fin_cases i
        · exact not_not.mp h0
        · exact not_not.mp h1
        · exact he
      refine ⟨!![v 0,1,0;v 1,0,1;v 2,0,0],?_,?_⟩
      · simpa [Matrix.det_fin_three] using h2
      · intro i; fin_cases i <;> rfl

theorem simple_nonisotropic (B G:Mat K) (hBs:B.IsSymm) (v:Fin 3→K) (hv:v≠0)
    (hz:B*ᵥv=0) (hsimple:(pencil B G).coeff 1≠0) : v ⬝ᵥ (G*ᵥv)≠0 := by
  obtain ⟨S,hS,he⟩:=extending_matrix v hv
  have hvs : (fun i=>S i 0)=v := funext he
  have hz' : B*ᵥ(fun i=>S i 0)=0 := by rwa [hvs]
  have hn := simple_nonisotropic_with_basis B G S hBs hS hz' hsimple
  have hquad : (Sᵀ*G*S) 0 0=v ⬝ᵥ (G*ᵥv) := by
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,he]
  rwa [hquad] at hn

theorem simultaneous_block (B G:Mat K) (hBs:B.IsSymm) (hGs:G.IsSymm)
    (v:Fin 3→K) (hv:v≠0) (hz:B*ᵥv=0) (hnon:v⬝ᵥ(G*ᵥv)≠0) :
    ∃ S:Mat K,S.det≠0 ∧ (Sᵀ*G*S) 0 0≠0 ∧
      (∀ i,S i 0=v i) ∧
      (∀ j,(Sᵀ*B*S) 0 j=0 ∧ (Sᵀ*B*S) j 0=0) ∧
      (∀ j,j≠0→(Sᵀ*G*S) 0 j=0 ∧ (Sᵀ*G*S) j 0=0) := by
  obtain ⟨S,hS,he⟩:=extending_matrix v hv
  let H := Sᵀ*G*S
  have hquad : H 0 0=v⬝ᵥ(G*ᵥv) := by
    dsimp [H]
    rw [Matrix.mul_assoc,Matrix.mul_apply]
    simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,he]
  have hH : H 0 0≠0 := hquad.symm ▸ hnon
  let U : Mat K := !![1,-H 0 1/H 0 0,-H 0 2/H 0 0;0,1,0;0,0,1]
  let T := S*U
  have hdU:U.det=1 := by simp [U,Matrix.det_fin_three]
  have hdT:T.det≠0 := by simp [T,Matrix.det_mul,hdU,hS]
  have hTcol (i:Fin 3):T i 0=v i := by
    simp [T,U,Matrix.mul_apply,Fin.sum_univ_three,he]
  have hTG (A:Mat K) : Tᵀ*A*T=Uᵀ*(Sᵀ*A*S)*U := by
    simp [T,Matrix.transpose_mul,Matrix.mul_assoc]
  have h00:(Tᵀ*G*T) 0 0=H 0 0 := by
    rw [hTG]
    simp [U,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply,H]
  have hsym_congr (A R:Mat K) (ha:A.IsSymm) : (Rᵀ*A*R).IsSymm := by
    change (Rᵀ*A*R)ᵀ=Rᵀ*A*R
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,ha.eq,Matrix.mul_assoc]
  have hGsym := hsym_congr G T hGs
  have hBsym := hsym_congr B T hBs
  have hcol (i:Fin 3) : (B*T) i 0=0 := by
    have hh:=congrFun hz i
    simpa [Matrix.mul_apply,hTcol,Matrix.mulVec,dotProduct] using hh
  have hcol' (i:Fin 3) : (Tᵀ*B*T) i 0=0 := by
    rw [Matrix.mul_assoc]
    simp [Matrix.mul_apply,hcol]
  refine ⟨T,hdT,h00.symm ▸ hH,hTcol,?_,?_⟩
  · intro j
    exact ⟨(Matrix.IsSymm.ext_iff.mp hBsym j 0).trans (hcol' j),hcol' j⟩
  · intro j hj
    have hrow:(Tᵀ*G*T) 0 j=0 := by
      rw [hTG]
      change (Uᵀ*H*U) 0 j=0
      fin_cases j
      · exact (hj rfl).elim
      · simp [U,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
        field_simp [hH]
        ring
      · simp [U,Matrix.mul_apply,Fin.sum_univ_three,Matrix.transpose_apply]
        field_simp [hH]
        ring
    exact ⟨hrow,(Matrix.IsSymm.ext_iff.mp hGsym 0 j).trans hrow⟩

lemma pencil_shift (N M:Mat K) (a:K) :
    (pencil N M).taylor a = pencil (N-a•M) M := by
  unfold pencil
  change (Polynomial.taylorAlgHom a).toRingHom _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply,
    Polynomial.taylor_apply,sub_comp,mul_comp]
  ring

theorem simple_root_block (N M:Mat K) (hNs:N.IsSymm) (hMs:M.IsSymm)
    (a:K) (hroot:(pencil N M).eval a=0)
    (hder:(pencil N M).derivative.eval a≠0) :
    ∃ S:Mat K,S.det≠0 ∧ (Sᵀ*M*S) 0 0≠0 ∧
      (∀ j,j≠0→(Sᵀ*N*S) 0 j=0 ∧ (Sᵀ*N*S) j 0=0 ∧
         (Sᵀ*M*S) 0 j=0 ∧ (Sᵀ*M*S) j 0=0) := by
  let B:=N-a•M
  have hBs:B.IsSymm := by
    change (N-a•M)ᵀ=N-a•M
    rw [Matrix.transpose_sub,Matrix.transpose_smul,hNs.eq,hMs.eq]
  have hdet:B.det=0 := by
    have he : (Polynomial.evalRingHom a).mapMatrix (N.map Polynomial.C-(X:K[X])•M.map Polynomial.C)=B := by
      ext i j
      simp [RingHom.mapMatrix_apply,B,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply]
      ring
    unfold pencil at hroot
    change (Polynomial.evalRingHom a) _ = 0 at hroot
    rw [RingHom.map_det,he] at hroot
    exact hroot
  have hnunit:¬ IsUnit B := by rw [Matrix.isUnit_iff_isUnit_det,hdet]; exact not_isUnit_zero
  obtain ⟨x,y,hxy,hne⟩:=Function.not_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.not.mpr hnunit)
  let v:=x-y
  have hv:v≠0 := sub_ne_zero.mpr hne
  have hz:B*ᵥv=0 := by dsimp [v]; rw [Matrix.mulVec_sub,hxy,sub_self]
  have hsimple:(pencil B M).coeff 1≠0 := by
    rw [show pencil B M=(pencil N M).taylor a from (pencil_shift N M a).symm,Polynomial.taylor_coeff_one]
    exact hder
  have hnon:=simple_nonisotropic B M hBs v hv hz hsimple
  obtain ⟨S,hS,hq,_,hB,hM⟩:=simultaneous_block B M hBs hMs v hv hz hnon
  refine ⟨S,hS,hq,?_⟩
  intro j hj
  have hn : Sᵀ*N*S=Sᵀ*B*S+a•(Sᵀ*M*S) := by
    rw [show N=B+a•M by dsimp [B]; abel,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [hn]
  simp [Matrix.add_apply,Matrix.smul_apply,(hB j).1,(hB j).2,(hM j hj).1,(hM j hj).2]
end Green68PencilSimple
end

section
/- Copied from Green68RegularNilpotentPencil.lean (private @eetswa7 AI-assisted research; original attribution below). -/
open Matrix Polynomial
namespace Green68RegularNilpotentPencil
/-! Credit: @eetswa7 (AI-assisted, matrix_diagonal_bridge).
Any rational generalized eigenvalue of a symmetric ternary pencil yields
a rational invertible common congruence with either a zero diagonal pivot
or a 1+2 orthogonal block. No separability assumption required. -/
open Green68PencilSimple
variable {K : Type*} [Field K]

lemma congr_add_smul (B G S:Mat K) (a:K) :
    Sᵀ*(B+a•G)*S=Sᵀ*B*S+a•(Sᵀ*G*S) := by
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]

theorem eigenvector_block_or_linear (N M:Mat K) (hNs:N.IsSymm) (hMs:M.IsSymm)
    (a:K) (v:Fin 3→K) (hv:v≠0) (hz:(N-a•M)*ᵥv=0) :
    ∃ S:Mat K,S.det≠0 ∧ (∀ i,S i 0=v i) ∧
      (((Sᵀ*M*S) 0 0=0 ∧ (Sᵀ*N*S) 0 0=0) ∨
       ((Sᵀ*M*S) 0 0≠0 ∧
        ∀ j,j≠0→(Sᵀ*N*S) 0 j=0 ∧ (Sᵀ*N*S) j 0=0 ∧
          (Sᵀ*M*S) 0 j=0 ∧ (Sᵀ*M*S) j 0=0)) := by
  let B:=N-a•M
  have hBs:B.IsSymm := by
    change (N-a•M)ᵀ=N-a•M
    rw [Matrix.transpose_sub,Matrix.transpose_smul,hNs.eq,hMs.eq]
  change B*ᵥv=0 at hz
  have hN : N=B+a•M := by dsimp [B]; abel
  by_cases hnon:v⬝ᵥ(M*ᵥv)=0
  · obtain ⟨S,hS,he⟩:=extending_matrix v hv
    have hvs : (fun i=>S i 0)=v := funext he
    have hz' : B*ᵥ(fun i=>S i 0)=0 := by rwa [hvs]
    have hM00 : (Sᵀ*M*S) 0 0=0 := by
      have hquad : (Sᵀ*M*S) 0 0=v⬝ᵥ(M*ᵥv) := by
        rw [Matrix.mul_assoc,Matrix.mul_apply]
        simp [Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,he]
      exact hquad.trans hnon
    have hcol (i:Fin 3) : (B*S) i 0=0 := congrFun hz' i
    have hB00 : (Sᵀ*B*S) 0 0=0 := by
      rw [Matrix.mul_assoc]
      simp [Matrix.mul_apply,hcol]
    refine ⟨S,hS,he,Or.inl ⟨hM00,?_⟩⟩
    rw [hN,congr_add_smul,Matrix.add_apply,Matrix.smul_apply,hM00,hB00]
    simp
  · obtain ⟨S,hS,hq,he,hB,hM⟩:=simultaneous_block B M hBs hMs v hv hz hnon
    refine ⟨S,hS,he,Or.inr ⟨hq,?_⟩⟩
    intro j hj
    have hn : Sᵀ*N*S=Sᵀ*B*S+a•(Sᵀ*M*S) := by
      rw [hN,congr_add_smul]
    rw [hn]
    simp [Matrix.add_apply,Matrix.smul_apply,(hB j).1,(hB j).2,(hM j hj).1,(hM j hj).2]

theorem rational_root_block_or_linear (N M:Mat K) (hNs:N.IsSymm) (hMs:M.IsSymm)
    (a:K) (hroot:(pencil N M).eval a=0) :
    ∃ S:Mat K,S.det≠0 ∧
      (((Sᵀ*M*S) 0 0=0 ∧ (Sᵀ*N*S) 0 0=0) ∨
       ((Sᵀ*M*S) 0 0≠0 ∧
        ∀ j,j≠0→(Sᵀ*N*S) 0 j=0 ∧ (Sᵀ*N*S) j 0=0 ∧
          (Sᵀ*M*S) 0 j=0 ∧ (Sᵀ*M*S) j 0=0)) := by
  let B:=N-a•M
  have hdet:B.det=0 := by
    have he : (Polynomial.evalRingHom a).mapMatrix (N.map Polynomial.C-(X:K[X])•M.map Polynomial.C)=B := by
      ext i j
      simp [RingHom.mapMatrix_apply,B,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply]
      ring
    unfold pencil at hroot
    change (Polynomial.evalRingHom a) _ = 0 at hroot
    rw [RingHom.map_det,he] at hroot
    exact hroot
  have hnunit:¬ IsUnit B := by rw [Matrix.isUnit_iff_isUnit_det,hdet]; exact not_isUnit_zero
  obtain ⟨x,y,hxy,hne⟩:=Function.not_injective_iff.mp (Matrix.mulVec_injective_iff_isUnit.not.mpr hnunit)
  let v:=x-y
  have hv:v≠0 := sub_ne_zero.mpr hne
  have hz:B*ᵥv=0 := by dsimp [v]; rw [Matrix.mulVec_sub,hxy,sub_self]
  obtain ⟨S,hS,_,h⟩:=eigenvector_block_or_linear N M hNs hMs a v hv hz
  exact ⟨S,hS,h⟩
end Green68RegularNilpotentPencil
end

section
/- Copied from Green68PencilCounting.lean (private @eetswa7 AI-assisted research; original attribution below). -/

open Finset
namespace Green68PencilCounting
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge).
If the p+1 members of a ternary pencil each have p² affine zeros,
double counting forces a nonzero common zero. This result is abstracted
over the two homogeneous form-functions. -/

theorem common_zero_of_counts (p:ℕ) [Fact p.Prime]
    (f g : (Fin 3→ZMod p)→ZMod p) (hf:f 0=0) (hg:g 0=0)
    (hfinite:∀ r:ZMod p, ((univ : Finset (Fin 3→ZMod p)).filter
       (fun v=>f v-r*g v=0)).card=p^2)
    (hinfty:((univ : Finset (Fin 3→ZMod p)).filter (fun v=>g v=0)).card=p^2) :
    ∃ v:Fin 3→ZMod p,v≠0 ∧ f v=0 ∧ g v=0 := by
  classical
  by_contra! hnone
  let V : Finset (Fin 3→ZMod p) := univ
  let R : Finset (ZMod p) := univ
  have hper (v:Fin 3→ZMod p) :
      (R.filter (fun r=>f v-r*g v=0)).card+(if g v=0 then 1 else 0) =
      (if v=0 then p+1 else 1) := by
    by_cases hv:v=0
    · subst v
      simp [R,hf,hg,ZMod.card]
    · rw [if_neg hv]
      by_cases hgv:g v=0
      · have hfv:f v≠0 := fun he=>hnone v hv he hgv
        simp [R,hgv,hfv]
      · rw [if_neg hgv,add_zero]
        have he : R.filter (fun r=>f v-r*g v=0) = {f v/g v} := by
          ext r
          simp [R,sub_eq_zero]
          constructor
          · intro hr
            exact (eq_div_iff hgv).mpr hr.symm
          · intro hr
            exact ((eq_div_iff hgv).mp hr).symm
        rw [he,card_singleton]
  have htotal : (∑ r∈R,(V.filter (fun v=>f v-r*g v=0)).card)+
      (V.filter (fun v=>g v=0)).card=p^3+p^2 := by
    simp [R,V,hfinite,hinfty,ZMod.card,pow_succ,mul_comm]
  have hswap : (∑ r∈R,(V.filter (fun v=>f v-r*g v=0)).card)+
      (V.filter (fun v=>g v=0)).card =
      ∑ v∈V,((R.filter (fun r=>f v-r*g v=0)).card+
        (if g v=0 then 1 else 0)) := by
    have hb {α:Type} (s:Finset α) (P:α→Prop) [DecidablePred P] : (s.filter P).card=∑ a∈s,if P a then 1 else 0 := (Finset.sum_boole (R:=ℕ) P s).symm
    have hleft : ∀ r:ZMod p, (V.filter (fun v=>f v-r*g v=0)).card = ∑ v∈V, if f v-r*g v=0 then 1 else 0 := fun r=>hb V _
    have hright : ∀ v:Fin 3→ZMod p, (R.filter (fun r=>f v-r*g v=0)).card = ∑ r∈R, if f v-r*g v=0 then 1 else 0 := fun v=>hb R _
    simp_rw [hleft,hright,hb V (fun v=>g v=0)]
    rw [Finset.sum_comm,Finset.sum_add_distrib]
  rw [hswap] at htotal
  simp only [hper] at htotal
  have hsum : (∑ v∈V, if v=0 then p+1 else 1)=p^3+p := by
    have he : (fun v:Fin 3→ZMod p => if v=0 then p+1 else 1)=
        (fun v:Fin 3→ZMod p=>1+(if v=0 then p else 0)) := by
      funext v
      split_ifs <;> omega
    rw [he,Finset.sum_add_distrib]
    simp [V,ZMod.card]
  rw [hsum] at htotal
  have hp:2≤p := (Fact.out:Nat.Prime p).two_le
  nlinarith
open Matrix Polynomial Green68PencilSimple Green68RegularNilpotentPencil
private def q {K:Type*} [Field K] (M:Mat K) (v:Fin 3→K) : K := v⬝ᵥ(M*ᵥv)

lemma q_sub_smul {K:Type*} [Field K] (N M:Mat K) (r:K) (v:Fin 3→K) :
    q (N-r•M) v=q N v-r*q M v := by
  simp [q,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]

theorem common_isotropic_of_no_root (p:ℕ) [Fact p.Prime]
    (N M:Mat (ZMod p)) (hsN:N.IsSymm) (hsM:M.IsSymm) (hdM:M.det≠0)
    (hnoroot:∀ r:ZMod p,(pencil N M).eval r≠0)
    (hcount:∀ A:Mat (ZMod p), A.IsSymm→A.det≠0→
      ((univ : Finset (Fin 3→ZMod p)).filter (fun v=>q A v=0)).card=p^2) :
    ∃ v:Fin 3→ZMod p,v≠0 ∧ q N v=0 ∧ q M v=0 := by
  classical
  apply common_zero_of_counts p (q N) (q M)
  · simp [q]
  · simp [q]
  · intro r
    have hs:(N-r•M).IsSymm := by
      change (N-r•M)ᵀ=N-r•M
      rw [Matrix.transpose_sub,Matrix.transpose_smul,hsN.eq,hsM.eq]
    have hd:(N-r•M).det≠0 := by
      intro he
      apply hnoroot r
      have hh : (Polynomial.evalRingHom r).mapMatrix
          (N.map Polynomial.C-(X:(ZMod p)[X])•M.map Polynomial.C)=N-r•M := by
        ext i j
        simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply]
        ring
      unfold pencil
      change (Polynomial.evalRingHom r) _ = 0
      rw [RingHom.map_det,hh,he]
    have hh:=hcount (N-r•M) hs hd
    simp_rw [q_sub_smul] at hh
    exact hh
  · exact hcount M hsM hdM

theorem block_or_linear_of_count (p:ℕ) [Fact p.Prime]
    (N M:Mat (ZMod p)) (hsN:N.IsSymm) (hsM:M.IsSymm) (hdM:M.det≠0)
    (hcount:∀ A:Mat (ZMod p), A.IsSymm→A.det≠0→
      ((univ : Finset (Fin 3→ZMod p)).filter (fun v=>q A v=0)).card=p^2) :
    ∃ S:Mat (ZMod p),S.det≠0 ∧
      (((Sᵀ*M*S) 0 0=0 ∧ (Sᵀ*N*S) 0 0=0) ∨
       ((Sᵀ*M*S) 0 0≠0 ∧
        ∀ j,j≠0→(Sᵀ*N*S) 0 j=0 ∧ (Sᵀ*N*S) j 0=0 ∧
          (Sᵀ*M*S) 0 j=0 ∧ (Sᵀ*M*S) j 0=0)) := by
  classical
  by_cases hr:∃ r:ZMod p,(pencil N M).eval r=0
  · obtain ⟨r,h⟩:=hr
    exact rational_root_block_or_linear N M hsN hsM r h
  · push_neg at hr
    obtain ⟨v,hv,hN,hM⟩:=common_isotropic_of_no_root p N M hsN hsM hdM hr hcount
    obtain ⟨S,hS,he⟩:=extending_matrix v hv
    have hquad (A:Mat (ZMod p)) : (Sᵀ*A*S) 0 0=q A v := by
      rw [Matrix.mul_assoc,Matrix.mul_apply]
      simp [q,Matrix.mul_apply,Matrix.transpose_apply,Matrix.mulVec,dotProduct,he]
    exact ⟨S,hS,Or.inl ⟨(hquad M).trans hM,(hquad N).trans hN⟩⟩

end Green68PencilCounting
end

section
/- Copied from Green68TernaryCountTransport.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, quadric_coefficient_extract). Transport exact ternary zero count. -/
open scoped Classical
open Finset
namespace Green68NondegenerateTernaryCount

theorem diag_count (p:ℕ) [Fact p.Prime] (hp:2<p) (a b c : ZMod p) (ha:a≠0) (hb:b≠0) (hc:c≠0) : Nat.card {x : Fin 3→ZMod p // diag a b c x=0} = p^2 := by
  classical
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide:0<2) h
    omega
  have hdiag (a b c U V : ZMod p) (ha : a≠0) (hb:b≠0) (hc:c≠0) (hU:U≠0) (h:a*U^2+b*V^2+c=0) : Nat.card {x : Fin 3→ZMod p // diag a b c x=0}=p^2 := by
    have hcount := diag_count_of_isotropic a b c U V ha hb hc h2 hU h
    let I : Fintype {x : Fin 3→ZMod p // diag a b c x=0} :=
      @Subtype.fintype (Fin 3→ZMod p) (fun x=>diag a b c x=0) (fun _=>Classical.propDecidable _) inferInstance
    have hh : @Fintype.card _ I = p^2 := by simpa only [I,ZMod.card] using hcount
    exact (@Nat.card_eq_fintype_card _ I).trans hh
  obtain ⟨U,V,h⟩ := Green68TernaryQuadricRuled.isotropic_ternary p hp a b c ha hb
  by_cases hU : U=0
  · have hV : V≠0 := by intro hV; simp [hU,hV,hc] at h
    let e : (Fin 3→ZMod p) ≃ (Fin 3→ZMod p) := {
      toFun := fun x=> ![x 1,x 0,x 2]
      invFun := fun x=> ![x 1,x 0,x 2]
      left_inv := fun x => by funext i; fin_cases i <;> rfl
      right_inv := fun x => by funext i; fin_cases i <;> rfl }
    have he (x:Fin 3→ZMod p) : diag a b c x=0 ↔ diag b a c (e x)=0 := by
      have : diag a b c x=diag b a c (e x) := by simp [diag,e]; ring
      rw [this]
    rw [Nat.card_congr (Equiv.subtypeEquiv (p:=fun x=>diag a b c x=0) (q:=fun x=>diag b a c x=0) e he)]
    have hs : b*V^2+a*U^2+c=0 := by linear_combination h
    exact hdiag b a c V U hb ha hc hV hs
  · exact hdiag a b c U V ha hb hc hU h

theorem nondegenerate_ternary_count (p:ℕ) [Fact p.Prime] [Invertible (2:ZMod p)] (hp:2<p) (Q : QuadraticForm (ZMod p) (Fin 3→ZMod p)) (hQ : (QuadraticMap.associated (R := ZMod p) Q).SeparatingLeft) : Nat.card {x : Fin 3→ZMod p // Q x=0}=p^2 := by
  classical
  have h := Q.equivalent_weightedSumSquares_units_of_nondegenerate' hQ
  have hd : Module.finrank (ZMod p) (Fin 3→ZMod p)=3 := by simp
  rw [hd] at h
  obtain ⟨w,⟨E⟩⟩:=h
  have he (x:Fin 3→ZMod p) : Q x=0 ↔ diag (w 0).val (w 1).val (w 2).val (E x)=0 := by
    have hm:=E.map_app x
    simp only [QuadraticMap.weightedSumSquares_apply,Fin.sum_univ_three,Units.smul_def,smul_eq_mul,←pow_two] at hm
    unfold diag
    rw [←hm]
  rw [Nat.card_congr (Equiv.subtypeEquiv (p:=fun x=>Q x=0) (q:=fun x=>diag (w 0).val (w 1).val (w 2).val x=0) E.toLinearEquiv.toEquiv he)]
  exact diag_count p hp _ _ _ (w 0).ne_zero (w 1).ne_zero (w 2).ne_zero

theorem matrix_count (p:ℕ) [Fact p.Prime] (hp:2<p) (A:Matrix (Fin 3) (Fin 3) (ZMod p)) (hs:A.IsSymm) (hd:A.det≠0) : ((univ : Finset (Fin 3→ZMod p)).filter (fun v=>Green68PencilCounting.q A v=0)).card=p^2 := by
  classical
  have h2 : (2:ZMod p)≠0 := by
    change ((2:ℕ):ZMod p)≠0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by decide:0<2) h
    omega
  letI : Invertible (2:ZMod p) := invertibleOfNonzero h2
  let B := A.toBilin'
  let Q := B.toQuadraticMap
  have hsymm : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr hs
  have hsep : B.SeparatingLeft := LinearMap.separatingLeft_toLinearMap₂'_iff_det_ne_zero.mpr hd
  have hAssoc : (QuadraticMap.associated (R:=ZMod p) Q)=B := QuadraticMap.associated_left_inverse _ hsymm.eq
  have hQsep : (QuadraticMap.associated (R:=ZMod p) Q).SeparatingLeft := hAssoc.symm ▸ hsep
  have hcount := nondegenerate_ternary_count p hp Q hQsep
  have hq (v : Fin 3→ZMod p) : Q v=Green68PencilCounting.q A v := by simp [Q,B,Green68PencilCounting.q,Matrix.toBilin'_apply']
  simp_rw [hq] at hcount
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype] at hcount
  exact hcount

open Matrix Polynomial Green68PencilSimple Green68RegularNilpotentPencil
theorem block_or_linear (p:ℕ) [Fact p.Prime] (hp:2<p)
    (N M:Mat (ZMod p)) (hsN:N.IsSymm) (hsM:M.IsSymm) (hdM:M.det≠0) :
    ∃ S:Mat (ZMod p),S.det≠0 ∧
      (((Sᵀ*M*S) 0 0=0 ∧ (Sᵀ*N*S) 0 0=0) ∨
       ((Sᵀ*M*S) 0 0≠0 ∧
        ∀ j,j≠0→(Sᵀ*N*S) 0 j=0 ∧ (Sᵀ*N*S) j 0=0 ∧
          (Sᵀ*M*S) 0 j=0 ∧ (Sᵀ*M*S) j 0=0)) :=
  Green68PencilCounting.block_or_linear_of_count p N M hsN hsM hdM
    (fun A hs hd => matrix_count p hp A hs hd)

end Green68NondegenerateTernaryCount

end

section
/- Copied from Green68AllPencilBlock.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted), matrix_diagonal_bridge, quadric_coefficient_extract and root.
Every symmetric ternary pencil over an odd prime field admits a simultaneous
congruence with either a zero pivot or a common 1+2 block. -/
open Matrix Polynomial Green68PencilSimple Green68RegularNilpotentPencil
namespace Green68AllPencilBlock
theorem all_pencil_block_or_linear (p:ℕ) [Fact p.Prime] (hp:2<p)
    (N M:Mat (ZMod p)) (hsN:N.IsSymm) (hsM:M.IsSymm) :
    ∃ S:Mat (ZMod p),S.det≠0 ∧
      (((Sᵀ*M*S) 0 0=0 ∧ (Sᵀ*N*S) 0 0=0) ∨
       (∀ j,j≠0→(Sᵀ*N*S) 0 j=0 ∧ (Sᵀ*N*S) j 0=0 ∧
          (Sᵀ*M*S) 0 j=0 ∧ (Sᵀ*M*S) j 0=0)) := by
  classical
  by_cases hm:M.det=0
  · have hz:(pencil M N).eval 0=0 := by
      have he : (Polynomial.evalRingHom (0:ZMod p)).mapMatrix
          (M.map Polynomial.C-(X:(ZMod p)[X])•N.map Polynomial.C)=M := by
        ext i j
        simp [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.sub_apply,Matrix.smul_apply]
      unfold pencil
      change (Polynomial.evalRingHom 0) _ = 0
      rw [RingHom.map_det,he,hm]
    obtain ⟨S,hS,h⟩:=rational_root_block_or_linear M N hsM hsN 0 hz
    refine ⟨S,hS,?_⟩
    rcases h with h | ⟨_,h⟩
    · exact Or.inl ⟨h.2,h.1⟩
    · right
      intro j hj
      obtain ⟨h₁,h₂,h₃,h₄⟩:=h j hj
      exact ⟨h₃,h₄,h₁,h₂⟩
  · obtain ⟨S,hS,h⟩:=Green68NondegenerateTernaryCount.block_or_linear p hp N M hsN hsM hm
    refine ⟨S,hS,?_⟩
    rcases h with h | ⟨_,h⟩
    · exact Or.inl h
    · exact Or.inr h
end Green68AllPencilBlock
end

section
/- Copied from Green68QuadraticPencilExtract.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted). Even finite differences recover the
quadratic matrix of the normalized smooth sheet as a linear pencil
whenever each fixed-leading-coordinate section is quadratic. -/
namespace Green68QuadraticPencilExtract
open Finset MvPolynomial
variable {K:Type*} [Field K]

private noncomputable def qeven (Q:MvPolynomial (Fin 3) K) (r u v:K) : K :=
  eval ![r,u,v] Q + eval ![r,-u,-v] Q - 2*eval ![r,0,0] Q

lemma even_monomial (a b c:ℕ) (h:a+b+c≤3) (r u v:K) :
    r^a*(u^b*v^c+(-u)^b*(-v)^c-2*((0:K)^b*(0:K)^c)) =
    ((1-r)*(0:K)^a+r*(1:K)^a)*(u^b*v^c+(-u)^b*(-v)^c-2*((0:K)^b*(0:K)^c)) := by
  by_cases ha:a≤1
  · have hh:a=0∨a=1:=by omega
    rcases hh with hh|hh <;> subst a <;> simp <;> ring
  · have hh:(b=0∧c=0)∨(b=1∧c=0)∨(b=0∧c=1):=by omega
    rcases hh with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp <;> norm_num

lemma qeven_affine (Q:MvPolynomial (Fin 3) K) (hd:Q.totalDegree≤3) (r u v:K) :
    qeven Q r u v=(1-r)*qeven Q 0 u v+r*qeven Q 1 u v := by
  classical
  have ev (t x y:K) : eval ![t,x,y] Q = ∑ m∈Q.support,Q.coeff m*(t^(m 0)*x^(m 1)*y^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro m hm
    simp [Fin.prod_univ_three]
  simp only [qeven,ev,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m 0+m 1+m 2≤3 := by
    have hh := (MvPolynomial.le_totalDegree hm).trans hd
    simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh
  have hh := even_monomial (m 0) (m 1) (m 2) hdeg r u v
  linear_combination (Q.coeff m)*hh

private def qform (C:K→Fin 10→K) (r t u v:K) : K :=
  C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v

theorem qform_affine (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C r t u v+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9)
    (r t u v:K) : qform C r t u v=(1-r)*qform C 0 t u v+r*qform C 1 t u v := by
  have hdiff (r t u v:K) : qeven Q r u v+2*r*t^2+
      (eval ![u,v] P-eval ![-u,-v] P)*t=2*qform C r t u v := by
    unfold qeven qform
    have h1:=hrep r t u v
    have hm:=hrep r (-t) (-u) (-v)
    have h0:=hrep r 0 0 0
    unfold qform at h1 hm h0
    linear_combination h1+hm-2*h0
  have hh : 2*(qform C r t u v-((1-r)*qform C 0 t u v+r*qform C 1 t u v))=0 := by
    linear_combination -hdiff r t u v+(1-r)*hdiff 0 t u v+r*hdiff 1 t u v+qeven_affine Q hQ r u v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)

theorem coefficients_affine (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C r t u v+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9)
    (r:K) : ∀ i:Fin 6,C r (Fin.castLE (by decide : 6≤10) i)=
      (1-r)*C 0 (Fin.castLE (by decide : 6≤10) i)+r*C 1 (Fin.castLE (by decide : 6≤10) i) := by
  have H:=qform_affine P Q hQ C h2 hrep r
  have h0 : C r 0=(1-r)*C 0 0+r*C 1 0 := by simpa [qform] using H 1 0 0
  have h1 : C r 1=(1-r)*C 0 1+r*C 1 1 := by simpa [qform] using H 0 1 0
  have h2' : C r 2=(1-r)*C 0 2+r*C 1 2 := by simpa [qform] using H 0 0 1
  have h3 : C r 3=(1-r)*C 0 3+r*C 1 3 := by
    have h:=H 1 1 0
    simp [qform] at h
    have hh:2*(C r 3-((1-r)*C 0 3+r*C 1 3))=0 := by linear_combination h-h0-h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h4 : C r 4=(1-r)*C 0 4+r*C 1 4 := by
    have h:=H 1 0 1
    simp [qform] at h
    have hh:2*(C r 4-((1-r)*C 0 4+r*C 1 4))=0 := by linear_combination h-h0-h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h5 : C r 5=(1-r)*C 0 5+r*C 1 5 := by
    have h:=H 0 1 1
    simp [qform] at h
    have hh:2*(C r 5-((1-r)*C 0 5+r*C 1 5))=0 := by linear_combination h-h1-h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2'
  · exact h3
  · exact h4
  · exact h5

end Green68QuadraticPencilExtract
end

section
/- Copied from Green68FixedRCubicTop.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted). Exact fixed-r quadratic/cubic
coefficient decomposition of normalized cubic sheets. -/
namespace Green68FixedRCubicTop
open Finset MvPolynomial
variable {K:Type*} [Field K]

private noncomputable def qCoeff (Q:MvPolynomial (Fin 3) K) (r:K) (b c:ℕ) : K :=
  ∑ m∈Q.support, if m 1=b ∧ m 2=c then Q.coeff m*r^(m 0) else 0

lemma monomial_degree (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (m:Fin 3→₀ℕ) (hm:m∈Q.support) : m 0+m 1+m 2≤3 := by
  have hh:=(MvPolynomial.le_totalDegree hm).trans hQ
  simpa [Finsupp.sum_fintype,Fin.sum_univ_three,add_assoc] using hh

lemma qCoeff_top_constant (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3)
    (r:K) (b c:ℕ) (hbc:b+c=3) :
    qCoeff Q r b c=qCoeff Q 0 b c := by
  classical
  unfold qCoeff
  apply Finset.sum_congr rfl
  intro m hm
  split_ifs with h
  · have hd:=monomial_degree Q hQ m hm
    have hm0:m 0=0:=by omega
    simp [hm0]
  · rfl

private noncomputable def top (Q:MvPolynomial (Fin 3) K) (u v:K) : K :=
  qCoeff Q 0 3 0*u^3+qCoeff Q 0 2 1*u^2*v+qCoeff Q 0 1 2*u*v^2+qCoeff Q 0 0 3*v^3

theorem exact_expansion (Q:MvPolynomial (Fin 3) K) (hQ:Q.totalDegree≤3) (r u v:K) :
    eval ![r,u,v] Q =
      qCoeff Q r 0 0+qCoeff Q r 1 0*u+qCoeff Q r 0 1*v+
      qCoeff Q r 2 0*u^2+qCoeff Q r 1 1*u*v+qCoeff Q r 0 2*v^2+top Q u v := by
  classical
  unfold top
  rw [←qCoeff_top_constant Q hQ r 3 0 (by decide),
      ←qCoeff_top_constant Q hQ r 2 1 (by decide),
      ←qCoeff_top_constant Q hQ r 1 2 (by decide),
      ←qCoeff_top_constant Q hQ r 0 3 (by decide)]
  have ev : eval ![r,u,v] Q = ∑ m∈Q.support,Q.coeff m*(r^(m 0)*u^(m 1)*v^(m 2)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro m hm
    simp [Fin.prod_univ_three]
  rw [ev]
  simp only [qCoeff,Finset.sum_mul,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hd:=monomial_degree Q hQ m hm
  have hcases : (m 1=0∧m 2=0)∨(m 1=1∧m 2=0)∨(m 1=0∧m 2=1)∨
    (m 1=2∧m 2=0)∨(m 1=1∧m 2=1)∨(m 1=0∧m 2=2)∨
    (m 1=3∧m 2=0)∨(m 1=2∧m 2=1)∨(m 1=1∧m 2=2)∨(m 1=0∧m 2=3) := by omega
  rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|
    ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩
  all_goals simp [h1,h2] <;> ring

theorem affine_expansion (P:MvPolynomial (Fin 2) K) (hP:P.totalDegree≤1) (u v:K) :
    eval ![u,v] P =
      eval ![0,0] P+(eval ![1,0] P-eval ![0,0] P)*u+
      (eval ![0,1] P-eval ![0,0] P)*v := by
  classical
  have ev (a b:K):eval ![a,b] P=∑ m∈P.support,P.coeff m*(a^(m 0)*b^(m 1)) := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl; intro m hm
    simp [Fin.prod_univ_two]
  simp only [ev,Finset.sum_mul,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m 0+m 1≤1 := by
    have hh:=(MvPolynomial.le_totalDegree hm).trans hP
    simpa [Finsupp.sum_fintype,Fin.sum_univ_two] using hh
  have hcases:(m 0=0∧m 1=0)∨(m 0=1∧m 1=0)∨(m 0=0∧m 1=1):=by omega
  rcases hcases with ⟨h1,h2⟩|⟨h1,h2⟩|⟨h1,h2⟩ <;> simp [h1,h2]

theorem quadratic_rep_iff_top_zero (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤1) (hQ:Q.totalDegree≤3) (h2:(2:K)≠0) (h3:(3:K)≠0) :
    (∃ C:K→Fin 10→K, ∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        C r 0*t^2+C r 1*u^2+C r 2*v^2+2*C r 3*t*u+2*C r 4*t*v+2*C r 5*u*v+
          2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9) ↔ ∀ u v,top Q u v=0 := by
  constructor
  · rintro ⟨C,hC⟩ u v
    have h0:=hC 0 0 0 0
    have h1:=hC 0 0 u v
    have h2v:=hC 0 0 (2*u) (2*v)
    have h3v:=hC 0 0 (3*u) (3*v)
    simp only [mul_zero,zero_mul,zero_add,zero_pow (by decide : 2≠0),add_zero] at h0 h1 h2v h3v
    rw [exact_expansion Q hQ] at h0 h1 h2v h3v
    unfold top at h0 h1 h2v h3v ⊢
    have hf : (6:K)*(qCoeff Q 0 3 0*u^3+qCoeff Q 0 2 1*u^2*v+
      qCoeff Q 0 1 2*u*v^2+qCoeff Q 0 0 3*v^3)=0 := by
      linear_combination h3v-3*h2v+3*h1-h0
    have h6:(6:K)≠0 := by simpa only [show (6:K)=2*3 by norm_num] using mul_ne_zero h2 h3
    exact (mul_eq_zero.mp hf).resolve_left h6
  · intro ht
    refine ⟨fun r=>![r,qCoeff Q r 2 0,qCoeff Q r 0 2,
      (eval ![1,0] P-eval ![0,0] P)/2,(eval ![0,1] P-eval ![0,0] P)/2,
      qCoeff Q r 1 1/2,eval ![0,0] P/2,qCoeff Q r 1 0/2,qCoeff Q r 0 1/2,qCoeff Q r 0 0],?_⟩
    intro r t u v
    rw [exact_expansion Q hQ,affine_expansion P hP,ht]
    dsimp
    field_simp
    ring
end Green68FixedRCubicTop
end

section
/- Copied from Green68ProjectiveChartLossBound.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Local official reduction support. Credit @eetswa7 with OpenAI Dot agents.
Arbitrary rational projective chart loses at most two q² points of a cap,
with no line-free hypothesis. -/
namespace Green68ProjectiveChartLossBound
open Finset
variable {K : Type*} [Field K]
theorem affine_equiv_collinear (f : (Fin 4→K) ≃ (Fin 4→K)) (D : (Fin 4→K)→(Fin 4→K))
    (hl : ∀ x v (t : K), f (x+t • v)=f x+t • D v)
    (S : Set (Fin 4→K)) (hS : Collinear K S) : Collinear K (f '' S) := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · simpa using hS
  · rw [collinear_iff_of_mem ha] at hS
    obtain ⟨v,hv⟩ := hS
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨f a,D v,?_⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hy
    obtain ⟨s,hs⟩ := hv x hx
    change x=s • v+a at hs
    have hx' : x=a+s • v := by simpa [add_comm] using hs
    refine ⟨s,?_⟩
    change f x=s • D v+f a
    rw [hx',hl,add_comm]

theorem affine_equiv_cap (f : (Fin 4→K) ≃ (Fin 4→K)) (D : (Fin 4→K)→(Fin 4→K))
    (hl : ∀ x v (t : K), f.symm (x+t • v)=f.symm x+t • D v)
    (B : Finset (Fin 4→K)) (cap : (∀ S⊆B,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K)))) :
    (∀ S⊆B.map f.toEmbedding,S.card=3 → ¬ Collinear K (S : Set (Fin 4→K))) := by
  classical
  intro S hS hcard hcol
  let T:=S.map f.symm.toEmbedding
  have hT : T⊆B := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_map.mp hx
    obtain ⟨z,hz,hzy⟩ := mem_map.mp (hS hy)
    have he : f z=y:=hzy
    have he' : f.symm y=x:=hxy
    rw [← he,f.symm_apply_apply] at he'
    simpa [← he'] using hz
  apply cap T hT (by simpa [T] using hcard)
  have h := affine_equiv_collinear f.symm D hl (S : Set (Fin 4→K)) hcol
  simpa [T] using h

variable [Fintype K] [DecidableEq K]

lemma pivot_hyperplane_cap_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (a b c d e:K) (hc:c≠0)
    (hz:∀ x∈S,a+b*x 0+c*x 1+d*x 2+e*x 3=0) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  have hf (w:K×K) : (S.filter fun x=>(x 0,x 2)=w).card≤2 :=by
    by_contra! h
    obtain ⟨T,hTU,hT⟩:=exists_subset_card_eq (by omega:3≤(S.filter fun x=>(x 0,x 2)=w).card)
    have hS:T⊆S:=hTU.trans (filter_subset _ _)
    apply cap T hS hT
    refine (collinear_iff_exists_forall_eq_smul_vadd _).2
      ⟨![w.1,-(a+b*w.1+d*w.2)/c,w.2,0],![0,-e/c,0,1],?_⟩
    intro x hx
    have hxU:=mem_filter.mp (hTU hx)
    have h0:x 0=w.1:=congrArg Prod.fst hxU.2
    have h2:x 2=w.2:=congrArg Prod.snd hxU.2
    have h1:x 1=(-e/c)*x 3+(-(a+b*w.1+d*w.2)/c) :=by
      have h:=hz x hxU.1
      rw [h0,h2] at h
      have he:x 1=(-e*x 3-(a+b*w.1+d*w.2))/c:=by
        apply (eq_div_iff hc).mpr
        linear_combination h
      rw [he]
      ring
    refine ⟨x 3,?_⟩
    funext i;fin_cases i <;> simp [h0,h1,h2] <;> ring
  rw [show S.card=∑ w:K×K,(S.filter fun x=>(x 0,x 2)=w).card from
    card_eq_sum_card_fiberwise (f:=fun x:Fin 4→K=>(x 0,x 2)) (t:=univ) (fun _ _=>mem_univ _)]
  calc
    _≤∑ _w:K×K,2 :=sum_le_sum (fun w _=>hf w)
    _= _ :=by simp [pow_two,mul_comm,mul_left_comm,mul_assoc]

lemma affine_form_cap_bound (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (a:K) (c:Fin 4→K) (hn:a≠0∨c≠0)
    (hz:∀ x∈S,a+∑ i:Fin 4,c i*x i=0) :
    S.card≤2*(Fintype.card K)^2 := by
  classical
  by_cases hc:c=0
  · have ha:a≠0:=by simpa [hc] using hn
    have hS:S=∅ :=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact ha (by simpa [hc] using hz x hx)
    simp [hS]
  · have hi:∃ i:Fin 4,c i≠0 :=by
      by_contra! h
      exact hc (funext h)
    obtain ⟨i,hi⟩:=hi
    let e:Fin 4≃Fin 4:=Equiv.swap 1 i
    let E:(Fin 4→K)≃(Fin 4→K):={
      toFun:=fun x j=>x (e j)
      invFun:=fun y j=>y (e.symm j)
      left_inv:=by intro x;funext j;simp
      right_inv:=by intro x;funext j;simp}
    let T:=S.map E.toEmbedding
    have hcap:∀ U⊆T,U.card=3→¬Collinear K (U:Set (Fin 4→K)) :=
      affine_equiv_cap E E.symm (by intro x v t; rfl) S cap
    have hc':c (e 1)≠0 :=by simpa [e] using hi
    have hT : ∀ y∈T,a+(c (e 0))*y 0+(c (e 1))*y 1+(c (e 2))*y 2+(c (e 3))*y 3=0 :=by
      intro y hy
      obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
      have hsum: (∑ j:Fin 4,c (e j)*(E x) j)=∑ j:Fin 4,c j*x j :=by
        change (∑ j:Fin 4,c (e j)*x (e j))=_
        exact Fintype.sum_equiv e _ _ (fun _=>rfl)
      have he:=hz x hx
      rw [←hsum,Fin.sum_univ_four] at he
      linear_combination he
    have h:=pivot_hyperplane_cap_bound T hcap a (c (e 0)) (c (e 1)) (c (e 2)) (c (e 3)) hc' hT
    simpa [T] using h

/-- Nonzero leading coordinate of a rational projective transform defines
either an empty discarded affine locus or an affine hyperplane. -/
lemma common_chart_discard_bound
    (L:(Fin 5→K)≃ₗ[K](Fin 5→K))
    (S:Finset (Fin 4→K))
    (cap:∀ T⊆S,T.card=3→¬Collinear K (T:Set (Fin 4→K))) :
    (S.filter fun x=>L (Fin.cons 1 x) 0=0).card≤2*(Fintype.card K)^2 :=by
  classical
  let a:=L (Pi.single (0:Fin 5) 1) 0
  let c:Fin 4→K:=fun i=>L (Pi.single i.succ 1) 0
  have expand (v:Fin 5→K) : L v 0=∑ j:Fin 5,v j*L (Pi.single j 1) 0 :=by
    have hv:∑ j:Fin 5,v j•(Pi.single j 1:Fin 5→K)=v:=by
      funext i
      rw [Finset.sum_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j hj hji; simp [Pi.single_eq_of_ne (Ne.symm hji)]
      · simp
    conv_lhs=>rw [←hv]
    simp [map_sum]
  have hn:a≠0∨c≠0:=by
    by_contra! h
    let v:=L.symm (Pi.single (0:Fin 5) 1)
    have he:=expand v
    rw [Fin.sum_univ_succ] at he
    have hv:L v 0=1:=by simp [v]
    rw [hv] at he
    have he':1=v 0*a+∑ j:Fin 4,v j.succ*c j :=he
    simp [h.1,h.2] at he'
  apply affine_form_cap_bound _ (fun T hT hn=>cap T (hT.trans (filter_subset _ _)) hn) a c hn
  intro x hx
  have he:=expand (Fin.cons 1 x)
  rw [(mem_filter.mp hx).2,Fin.sum_univ_succ] at he
  have hh:0=a+∑ j:Fin 4,x j*c j :=by
    simpa [a,c] using he
  simpa [mul_comm] using hh.symm
end Green68ProjectiveChartLossBound
end

section
/- Copied from Green68LinearSubstitution.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted). Linear coordinate substitutions preserve
total degree, and invertible binary changes preserve the exact cap and
no-line hypotheses in normalized smooth sheets. -/
namespace Green68LinearSubstitution
open Finset MvPolynomial
variable {K:Type*} [Field K]

theorem degree_bind_le {σ τ:Type*} [Fintype σ]
    (f:σ→MvPolynomial τ K) (hf:∀ i,(f i).totalDegree≤1)
    (Q:MvPolynomial σ K) : (bind₁ f Q).totalDegree≤Q.totalDegree := by
  classical
  conv_lhs => rw [Q.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i∈m.support,m i := by
      apply sum_le_sum
      intro i hi
      exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hf i))
    _ ≤ Q.totalDegree := by simpa [Finsupp.sum] using MvPolynomial.le_totalDegree hm

theorem eval_bind {σ τ:Type*} (f:σ→MvPolynomial τ K)
    (Q:MvPolynomial σ K) (y:τ→K) : eval y (bind₁ f Q)=eval (fun i=>eval y (f i)) Q := by
  change aeval y (bind₁ f Q)=aeval (fun i=>aeval y (f i)) Q
  rw [aeval_bind₁]

private noncomputable def subP (a b c d:K) (P:MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  bind₁ ![C a*X 0+C c*X 1,C b*X 0+C d*X 1] P

private noncomputable def subQ (a b c d:K) (Q:MvPolynomial (Fin 3) K) : MvPolynomial (Fin 3) K :=
  bind₁ ![X 0,C a*X 1+C c*X 2,C b*X 1+C d*X 2] Q

private lemma deg_lin (a c:K) (i j:Fin 3) :
    (C a*X i+C c*X j : MvPolynomial (Fin 3) K).totalDegree≤1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · exact (totalDegree_mul _ _).trans (by simp)
  · exact (totalDegree_mul _ _).trans (by simp)

theorem subP_degree (a b c d:K) (P:MvPolynomial (Fin 2) K) :
    (subP a b c d P).totalDegree≤P.totalDegree := by
  unfold subP
  apply degree_bind_le
  intro i
  fin_cases i <;> change (_ + _ : MvPolynomial (Fin 2) K).totalDegree≤1 <;>
    apply (totalDegree_add _ _).trans <;> apply max_le <;>
      exact (totalDegree_mul _ _).trans (by simp)

theorem subQ_degree (a b c d:K) (Q:MvPolynomial (Fin 3) K) :
    (subQ a b c d Q).totalDegree≤Q.totalDegree := by
  unfold subQ
  apply degree_bind_le
  intro i
  fin_cases i
  · simp
  · exact deg_lin _ _ _ _
  · exact deg_lin _ _ _ _

theorem subP_eval (a b c d u v:K) (P:MvPolynomial (Fin 2) K) :
    eval ![u,v] (subP a b c d P)=eval ![a*u+c*v,b*u+d*v] P := by
  unfold subP
  rw [eval_bind]
  congr 2
  funext i; fin_cases i <;> simp

theorem subQ_eval (a b c d r u v:K) (Q:MvPolynomial (Fin 3) K) :
    eval ![r,u,v] (subQ a b c d Q)=eval ![r,a*u+c*v,b*u+d*v] Q := by
  unfold subQ
  rw [eval_bind]
  congr 2
  funext i; fin_cases i <;> simp

theorem extension_basis (a b:K) (h:a≠0∨b≠0) : ∃ c d:K,a*d-b*c≠0 := by
  by_cases ha:a=0
  · exact ⟨1,0,by simpa [ha] using h.resolve_left (by simp [ha])⟩
  · exact ⟨0,1,by simpa using ha⟩

private def uvMap (a b c d:K) (x:Fin 4→K) : Fin 4→K :=
  ![x 0,x 1,a*x 2+c*x 3,b*x 2+d*x 3]

private noncomputable def uvInv (a b c d:K) (x:Fin 4→K) : Fin 4→K :=
  ![x 0,x 1,(d*x 2-c*x 3)/(a*d-b*c),(-b*x 2+a*x 3)/(a*d-b*c)]

private noncomputable def uvEquiv (a b c d:K) (h:a*d-b*c≠0) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun:=uvMap a b c d
  invFun:=uvInv a b c d
  left_inv:=by
    intro x; funext i; fin_cases i
    · rfl
    · rfl
    · change (d*(a*x 2+c*x 3)-c*(b*x 2+d*x 3))/(a*d-b*c)=x 2
      apply (div_eq_iff h).mpr; ring
    · change (-b*(a*x 2+c*x 3)+a*(b*x 2+d*x 3))/(a*d-b*c)=x 3
      apply (div_eq_iff h).mpr; ring
  right_inv:=by
    intro x; funext i; fin_cases i
    · rfl
    · rfl
    · change a*((d*x 2-c*x 3)/(a*d-b*c))+c*((-b*x 2+a*x 3)/(a*d-b*c))=x 2
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      apply (div_eq_iff h).mpr; ring
    · change b*((d*x 2-c*x 3)/(a*d-b*c))+d*((-b*x 2+a*x 3)/(a*d-b*c))=x 3
      rw [←mul_div_assoc,←mul_div_assoc,←add_div]
      apply (div_eq_iff h).mpr; ring

theorem uvMap_line (a b c d:K) (x v:Fin 4→K) (s:K) :
    uvMap a b c d (x+s•v)=uvMap a b c d x+s•uvMap a b c d v := by
  funext i; fin_cases i <;> simp [uvMap,Pi.add_apply,Pi.smul_apply] <;> ring

theorem uvInv_line (a b c d:K) (x v:Fin 4→K) (s:K) :
    uvInv a b c d (x+s•v)=uvInv a b c d x+s•uvInv a b c d v := by
  funext i; fin_cases i <;> simp [uvInv,Pi.add_apply,Pi.smul_apply] <;> ring

theorem uvMap_zero (a b c d:K) : uvMap a b c d (0:Fin 4→K)=0 := by
  funext i;fin_cases i <;> simp [uvMap]

theorem uvInv_zero (a b c d:K) : uvInv a b c d (0:Fin 4→K)=0 := by
  funext i;fin_cases i <;> simp [uvInv]

private noncomputable def model (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (x:Fin 4→K) : K :=
  x 0*(x 1)^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q

theorem model_sub (a b c d:K) (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (x:Fin 4→K) :
    model (subP a b c d P) (subQ a b c d Q) x=model P Q (uvMap a b c d x) := by
  unfold model
  rw [subP_eval,subQ_eval]
  simp [uvMap]

theorem cap_sub (a b c d:K) (h:a*d-b*c≠0)
    (V:Finset (Fin 4→K))
    (cap:∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) :
    ∀ T⊆V.map (uvEquiv a b c d h).symm.toEmbedding,T.card=3→¬Collinear K (T:Set (Fin 4→K)) := by
  apply Green68ProjectiveChartLossBound.affine_equiv_cap (uvEquiv a b c d h).symm
    (uvMap a b c d) _ V cap
  intro x v s
  exact uvMap_line a b c d x v s

theorem zero_and_noline_sub (a b c d:K) (h:a*d-b*c≠0)
    (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) (V:Finset (Fin 4→K))
    (hzero:∀ x∈V, model P Q x=0)
    (hnoline:∀ x∈V,∀ v:Fin 4→K,v≠0→∃ s:K,model P Q (x+s•v)≠0) :
    (∀ x∈V.map (uvEquiv a b c d h).symm.toEmbedding, model (subP a b c d P) (subQ a b c d Q) x=0) ∧
    (∀ x∈V.map (uvEquiv a b c d h).symm.toEmbedding,∀ v:Fin 4→K,v≠0→∃ s:K,
       model (subP a b c d P) (subQ a b c d Q) (x+s•v)≠0) := by
  classical
  let e:=uvEquiv a b c d h
  refine ⟨?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩:=mem_map.mp hx
    have hey:uvMap a b c d x=y := by
      change e x=y
      rw [←he]; exact e.apply_symm_apply y
    rw [model_sub,hey]
    exact hzero y hy
  · intro x hx v hv
    obtain ⟨y,hy,he⟩:=mem_map.mp hx
    have hey:uvMap a b c d x=y := by
      change e x=y
      rw [←he]; exact e.apply_symm_apply y
    have hnv:uvMap a b c d v≠0 := by
      intro hz
      apply hv
      apply e.injective
      change uvMap a b c d v=uvMap a b c d 0
      rw [uvMap_zero,hz]
    obtain ⟨s,hs⟩:=hnoline y hy _ hnv
    refine ⟨s,?_⟩
    rw [model_sub,uvMap_line,hey]
    exact hs

end Green68LinearSubstitution
end

section
/- Copied from Green68PencilCapTransport.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted), matrix_diagonal_bridge.
Invertible fixed-label ternary congruence preserves exact Green68 cap and line-free
hypotheses and cubic degree. A zero pencil pivot is a coordinate-linear graph;
the other branch separates a single quadratic coordinate from a binary pencil. -/
open Matrix Finset MvPolynomial
open Green68PencilSimple Green68RegularNilpotentPencil
namespace Green68PencilCapTransport
variable {K:Type*} [Field K]

private def lift (S:Mat K) (x:Fin 4→K) : Fin 4→K :=
  Fin.cons (x 0) (S*ᵥFin.tail x)

lemma lift_comp (S T:Mat K) (x:Fin 4→K) : lift S (lift T x)=lift (S*T) x := by
  simp [lift,Matrix.mulVec_mulVec]

lemma lift_one (x:Fin 4→K) : lift (1:Mat K) x=x := by
  simp [lift,Matrix.one_mulVec,Fin.cons_self_tail]

private noncomputable def liftEquiv (S:Mat K) (hS:S.det≠0) : (Fin 4→K) ≃ (Fin 4→K) where
  toFun:=lift S
  invFun:=lift S⁻¹
  left_inv:=by
    intro x
    rw [lift_comp,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS),lift_one]
  right_inv:=by
    intro x
    rw [lift_comp,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hS),lift_one]

lemma lift_line (S:Mat K) (x v:Fin 4→K) (s:K) :
    lift S (x+s•v)=lift S x+s•lift S v := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [lift,Pi.add_apply,Pi.smul_apply]
  · simp [lift,Fin.tail,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Pi.add_apply,Pi.smul_apply]
    ring

lemma lift_zero (S:Mat K) : lift S (0:Fin 4→K)=0 := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [lift]
  · simp [lift,Fin.tail,Matrix.mulVec,dotProduct]

private noncomputable def substVar (S:Mat K) : Fin 4→MvPolynomial (Fin 4) K :=
  Fin.cons (X 0) (fun i=>∑ j:Fin 3,MvPolynomial.C (S i j)*X j.succ)

private noncomputable def pullback (S:Mat K) (F:MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K := bind₁ (substVar S) F

theorem substVar_degree (S:Mat K) (i:Fin 4) : (substVar S i).totalDegree≤1 := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [substVar]
  · simp only [substVar,Fin.cons_succ]
    apply totalDegree_finsetSum_le
    intro a ha
    exact (totalDegree_mul _ _).trans (by simp)

theorem pullback_degree (S:Mat K) (F:MvPolynomial (Fin 4) K) :
    (pullback S F).totalDegree≤F.totalDegree :=
  Green68LinearSubstitution.degree_bind_le (substVar S) (substVar_degree S) F

lemma substVar_eval (S:Mat K) (x:Fin 4→K) (i:Fin 4) :
    eval x (substVar S i)=lift S x i := by
  refine Fin.cases ?_ (fun j=>?_) i
  · simp [substVar,lift]
  · simp [substVar,lift,Matrix.mulVec,dotProduct,Fin.tail]

theorem pullback_eval (S:Mat K) (F:MvPolynomial (Fin 4) K) (x:Fin 4→K) :
    eval x (pullback S F)=eval (lift S x) F := by
  rw [pullback,Green68LinearSubstitution.eval_bind]
  rw [show (fun i=>eval x (substVar S i))=lift S x from funext (substVar_eval S x)]

theorem cap_pullback
    (S:Mat K) (hS:S.det≠0) (F:MvPolynomial (Fin 4) K)
    (B:Finset (Fin 4→K)) (cap:∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hz:∀ x∈B,eval x F=0)
    (hl:∀ x∈B,∀ v:Fin 4→K,v≠0→∃ s:K,eval (x+s•v) F≠0) :
    ∃ V:Finset (Fin 4→K),V.card=B.card ∧
      (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      (∀ y∈V,eval y (pullback S F)=0) ∧
      ∀ y∈V,∀ v:Fin 4→K,v≠0→∃ s:K,eval (y+s•v) (pullback S F)≠0 := by
  classical
  let e:=liftEquiv S hS
  let V:=B.map e.symm.toEmbedding
  refine ⟨V,card_map _,?_,?_,?_⟩
  · exact Green68ProjectiveChartLossBound.affine_equiv_cap e.symm (lift S) (lift_line S) B cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    rw [pullback_eval]
    change eval (e (e.symm x)) F=0
    rw [e.apply_symm_apply]
    exact hz x hx
  · intro y hy v hv
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    have hne:lift S v≠0 := by
      intro h
      apply hv
      apply e.injective
      change lift S v=lift S 0
      rw [h,lift_zero]
    obtain ⟨s,hs⟩:=hl x hx (lift S v) hne
    refine ⟨s,?_⟩
    rw [pullback_eval,lift_line]
    change eval (e (e.symm x)+s•lift S v) F≠0
    rwa [e.apply_symm_apply]

private def model (N M:Mat K) (l:K→Fin 3→K) (k:K→K) (x:Fin 4→K) : K :=
  Fin.tail x⬝ᵥ((N+x 0•M)*ᵥFin.tail x)+2*(Fin.tail x⬝ᵥl (x 0))+k (x 0)

lemma model_transform (N M S:Mat K) (l:K→Fin 3→K) (k:K→K) (x:Fin 4→K) :
    model N M l k (lift S x) =
      model (Sᵀ*N*S) (Sᵀ*M*S) (fun r=>Sᵀ*ᵥl r) k x := by
  unfold model lift
  simp only [Fin.tail_cons,Fin.cons_zero]
  rw [←congr_add_smul]
  simp [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]
  ring

private def freeze (a:K) (x:Fin 4→K) : Fin 4→K := Function.update x 1 a

theorem model_linear (N M:Mat K) (l:K→Fin 3→K) (k:K→K)
    (hN:N 0 0=0) (hM:M 0 0=0) (x:Fin 4→K) :
    model N M l k x=model N M l k (freeze 0 x)+
      x 1*(model N M l k (freeze 1 x)-model N M l k (freeze 0 x)) := by
  simp [model,freeze,Fin.tail,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    Matrix.add_apply,Matrix.smul_apply,hN,hM,Function.update]
  ring

theorem model_block (N M:Mat K) (l:K→Fin 3→K) (k:K→K)
    (hb:∀ j,j≠0→N 0 j=0∧N j 0=0∧M 0 j=0∧M j 0=0)
    (r t u v:K) :
    model N M l k ![r,t,u,v]=
      (N 0 0+r*M 0 0)*t^2+2*l r 0*t+
      (N 1 1+r*M 1 1)*u^2+(N 2 2+r*M 2 2)*v^2+
      (N 1 2+N 2 1+r*(M 1 2+M 2 1))*u*v+2*l r 1*u+2*l r 2*v+k r := by
  obtain ⟨n01,n10,m01,m10⟩:=hb 1 (by decide)
  obtain ⟨n02,n20,m02,m20⟩:=hb 2 (by decide)
  simp [model,Fin.tail,Matrix.mulVec,dotProduct,Fin.sum_univ_three,
    Matrix.add_apply,Matrix.smul_apply,n01,n10,m01,m10,n02,n20,m02,m20]
  ring

end Green68PencilCapTransport
end

section
/- Copied from Green68PencilAffineDegree.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge). Pointwise affine
evaluation implies actual degreeOf≤1 for cubic polynomials over p>3. -/
namespace Green68PencilAffineDegree
open Matrix Finset MvPolynomial
variable {K:Type*} [Field K]
private def freeze (a:K) (x:Fin 4→K) : Fin 4→K := Function.update x 1 a
private noncomputable def freezeVar (a:K) (i:Fin 4) : MvPolynomial (Fin 4) K := if i=1 then C a else X i
private noncomputable def freezePoly (a:K) (F:MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K := bind₁ (freezeVar a) F
theorem freezePoly_degree (a:K) (F:MvPolynomial (Fin 4) K) : (freezePoly a F).totalDegree≤F.totalDegree := by
  apply Green68LinearSubstitution.degree_bind_le
  intro i
  by_cases h:i=1 <;> simp [freezeVar,h]
theorem freezePoly_eval (a:K) (F:MvPolynomial (Fin 4) K) (x:Fin 4→K) : eval x (freezePoly a F)=eval (freeze a x) F := by
  rw [freezePoly,Green68LinearSubstitution.eval_bind]
  have he : (fun i=>eval x (freezeVar a i))=freeze a x := by
    funext i
    by_cases h:i=1
    · subst i
      simp [freezeVar,freeze]
    · simp [freezeVar,freeze,h]
  rw [he]
theorem freezePoly_degreeOf (a:K) (F:MvPolynomial (Fin 4) K) : (freezePoly a F).degreeOf 1=0 := by
  classical
  apply not_ne_iff.mp
  intro h
  have hv : (1:Fin 4)∈(freezePoly a F).vars := (mem_vars_iff_degreeOf_ne_zero).mpr h
  obtain ⟨j,hj,hv'⟩ := mem_biUnion.mp (vars_bind₁ (freezeVar a) F hv)
  by_cases h:j=1
  · simp [freezeVar,h] at hv'
  · simp [freezeVar,h] at hv'
    exact h hv'.symm
theorem eval_eq_zero_of_degree_lt (p:ℕ) [Fact p.Prime] (F:MvPolynomial (Fin 4) (ZMod p)) (hd:F.totalDegree<p) (hz:∀ x:Fin 4→ZMod p,eval x F=0) : F=0 := by
  classical
  by_contra hn
  have hs:=schwartz_zippel_totalDegree hn (univ:Finset (ZMod p))
  have hfilter : (univ.filter (fun x:Fin 4→ZMod p=>eval x F=0))=univ := by
    ext x
    simp [hz]
  have hs' : ((p:ℚ≥0)^4)/(p:ℚ≥0)^4 ≤ (F.totalDegree:ℚ≥0)/(p:ℚ≥0) := by
    simpa [hfilter,ZMod.card,Fintype.card_fun] using hs
  have hp:(0:ℚ≥0)<p := by exact_mod_cast (Fact.out:Nat.Prime p).pos
  rw [div_self (pow_ne_zero _ hp.ne')] at hs'
  have hle := (le_div_iff₀ hp).mp hs'
  have : p≤F.totalDegree := by exact_mod_cast (by simpa using hle : (p:ℚ≥0)≤F.totalDegree)
  omega
private noncomputable def interpolate (F:MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K := freezePoly 0 F+X 1*(freezePoly 1 F-freezePoly 0 F)
theorem interpolate_degree (F:MvPolynomial (Fin 4) K) : (interpolate F).totalDegree≤1+F.totalDegree := by
  unfold interpolate
  apply (totalDegree_add _ _).trans
  apply max_le
  · have h:=freezePoly_degree 0 F
    omega
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    have h:((freezePoly 1 F-freezePoly 0 F)).totalDegree≤F.totalDegree := (totalDegree_sub _ _).trans (max_le (freezePoly_degree 1 F) (freezePoly_degree 0 F))
    omega
theorem interpolate_degreeOf (F:MvPolynomial (Fin 4) K) : (interpolate F).degreeOf 1≤1 := by
  unfold interpolate
  apply (degreeOf_add_le _ _ _).trans
  apply max_le
  · rw [freezePoly_degreeOf]
    omega
  · apply (degreeOf_mul_le _ _ _).trans
    have h:((freezePoly 1 F-freezePoly 0 F)).degreeOf 1≤0 := by
      apply (degreeOf_sub_le _ _ _).trans
      simp [freezePoly_degreeOf]
    simp
    omega
theorem affine_eval_degreeOf (p:ℕ) [Fact p.Prime] (hp:3<p) (F:MvPolynomial (Fin 4) (ZMod p)) (hd:F.totalDegree≤3) (hlin:∀ x:Fin 4→ZMod p,eval x F=eval (freeze 0 x) F+x 1*(eval (freeze 1 x) F-eval (freeze 0 x) F)) : F.degreeOf 1≤1 := by
  have hdeg:(F-interpolate F).totalDegree≤4 := by
    apply (totalDegree_sub _ _).trans
    apply max_le
    · omega
    · have h:=interpolate_degree F
      omega
  have hp4:p≠4:=by
    intro he
    subst p
    exact (by decide : ¬Nat.Prime 4) Fact.out
  have hzero : ∀ x:Fin 4→ZMod p,eval x (F-interpolate F)=0 := by
    intro x
    simp [interpolate,freezePoly_eval,hlin x]
  have he : F-interpolate F=0 := eval_eq_zero_of_degree_lt p _ (by omega) hzero
  rw [sub_eq_zero.mp he]
  exact interpolate_degreeOf F
end Green68PencilAffineDegree
end

section
/- Copied from Green68AffineTernaryDiscriminant.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit: @eetswa7 (AI-assisted).
Division-free affine ternary quadric discriminant criterion. The
bordered determinant controls tangent lines even for singular quadratic
matrices. At most one critical zero per label can be line-free. -/
namespace Green68AffineTernaryDiscriminant
variable {K : Type*} [Field K]

private structure Coeff (K : Type*) where
  a : K
  b : K
  c : K
  h : K
  i : K
  j : K
  l : K
  m : K
  n : K
  k : K

private def Coeff.model (C : Coeff K) (x y z : K) : K :=
  C.a*x^2+C.b*y^2+C.c*z^2+2*C.h*x*y+2*C.i*x*z+2*C.j*y*z+
    2*C.l*x+2*C.m*y+2*C.n*z+C.k

private def Coeff.gx (C : Coeff K) (x y z : K) : K := C.a*x+C.h*y+C.i*z+C.l
private def Coeff.gy (C : Coeff K) (x y z : K) : K := C.h*x+C.b*y+C.j*z+C.m
private def Coeff.gz (C : Coeff K) (x y z : K) : K := C.i*x+C.j*y+C.c*z+C.n

private def Coeff.det (C : Coeff K) : K :=
  C.a*C.b*C.c+2*C.h*C.i*C.j-C.a*C.j^2-C.b*C.i^2-C.c*C.h^2

private def Coeff.adjForm (C : Coeff K) (x y z : K) : K :=
  (C.b*C.c-C.j^2)*x^2+(C.a*C.c-C.i^2)*y^2+(C.a*C.b-C.h^2)*z^2+
    2*(C.i*C.j-C.h*C.c)*x*y+2*(C.h*C.j-C.b*C.i)*x*z+
    2*(C.h*C.i-C.a*C.j)*y*z

private def Coeff.border (C : Coeff K) : K :=
  C.k*C.det-C.adjForm C.l C.m C.n

private def Coeff.quad (C : Coeff K) (u v w : K) : K :=
  C.a*u^2+C.b*v^2+C.c*w^2+2*C.h*u*v+2*C.i*u*w+2*C.j*v*w

lemma adj_gradient (C : Coeff K) (x y z : K) :
    C.adjForm (C.gx x y z) (C.gy x y z) (C.gz x y z) =
      C.det*C.model x y z-C.border := by
  unfold Coeff.adjForm Coeff.gx Coeff.gy Coeff.gz Coeff.det Coeff.model Coeff.border
  unfold Coeff.det Coeff.adjForm
  ring

lemma tangent_discr (C : Coeff K) (X Y Z : K) :
    let A := C.a*Z^2-2*C.i*Z*X+C.c*X^2
    let B := C.h*Z^2-C.i*Z*Y-C.j*Z*X+C.c*X*Y
    let D := C.b*Z^2-2*C.j*Z*Y+C.c*Y^2
    B^2-A*D = -Z^2*C.adjForm X Y Z := by
  dsimp [Coeff.adjForm]
  ring

lemma tangent_quad (C : Coeff K) (X Y Z U V : K) :
    C.quad (Z*U) (Z*V) (-(X*U+Y*V)) =
    (C.a*Z^2-2*C.i*Z*X+C.c*X^2)*U^2+
      2*(C.h*Z^2-C.i*Z*Y-C.j*Z*X+C.c*X*Y)*U*V+
      (C.b*Z^2-2*C.j*Z*Y+C.c*Y^2)*V^2 := by
  unfold Coeff.quad
  ring

lemma along (C : Coeff K) (x y z u v w t : K) :
    C.model (x+t*u) (y+t*v) (z+t*w) = C.model x y z+
      2*t*(C.gx x y z*u+C.gy x y z*v+C.gz x y z*w)+t^2*C.quad u v w := by
  unfold Coeff.model Coeff.gx Coeff.gy Coeff.gz Coeff.quad
  ring

lemma binary_zero (A B D s : K) (hs:s^2=B^2-A*D) :
    ∃ U V : K, (U≠0∨V≠0) ∧ A*U^2+2*B*U*V+D*V^2=0 := by
  by_cases hA:A=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [hA]⟩
  · refine ⟨s-B,A,Or.inr hA,?_⟩
    linear_combination A*hs

theorem ruled_z_ne (C : Coeff K) (x y z s : K) (hz:C.gz x y z≠0)
    (hq:C.model x y z=0) (hs:s^2=C.border) :
    ∃ u v w:K, (u≠0∨v≠0∨w≠0) ∧
      ∀ t:K,C.model (x+t*u) (y+t*v) (z+t*w)=0 := by
  let X:=C.gx x y z
  let Y:=C.gy x y z
  let Z:=C.gz x y z
  let A:=C.a*Z^2-2*C.i*Z*X+C.c*X^2
  let B:=C.h*Z^2-C.i*Z*Y-C.j*Z*X+C.c*X*Y
  let D:=C.b*Z^2-2*C.j*Z*Y+C.c*Y^2
  have he : B^2-A*D=(Z*s)^2 := by
    rw [show B^2-A*D = -Z^2*C.adjForm X Y Z from tangent_discr C X Y Z]
    change -Z^2*C.adjForm (C.gx x y z) (C.gy x y z) (C.gz x y z)=(Z*s)^2
    rw [adj_gradient,hq,mul_zero,zero_sub,mul_pow,hs]
    ring
  obtain ⟨U,V,hn,hbin⟩ := binary_zero A B D (Z*s) he.symm
  let u:=Z*U
  let v:=Z*V
  let w:=-(X*U+Y*V)
  have hnon : u≠0∨v≠0∨w≠0 := by
    rcases hn with hU|hV
    · exact Or.inl (mul_ne_zero hz hU)
    · exact Or.inr (Or.inl (mul_ne_zero hz hV))
  have ht : X*u+Y*v+Z*w=0 := by dsimp [u,v,w]; ring
  have hquad : C.quad u v w=0 := by
    rw [show C.quad u v w=A*U^2+2*B*U*V+D*V^2 from tangent_quad C X Y Z U V]
    exact hbin
  refine ⟨u,v,w,hnon,?_⟩
  intro t
  rw [along,hq]
  change 0+2*t*(X*u+Y*v+Z*w)+t^2*C.quad u v w=0
  rw [ht,hquad]
  ring

private def Coeff.cycle (C : Coeff K) : Coeff K :=
  ⟨C.b,C.c,C.a,C.j,C.h,C.i,C.m,C.n,C.l,C.k⟩

lemma cycle_model (C : Coeff K) (x y z : K) :
    C.cycle.model y z x = C.model x y z := by
  unfold Coeff.cycle Coeff.model
  ring

lemma cycle_border (C : Coeff K) : C.cycle.border=C.border := by
  unfold Coeff.cycle Coeff.border Coeff.det Coeff.adjForm
  ring

lemma cycle_gz (C : Coeff K) (x y z : K) :
    C.cycle.gz y z x=C.gx x y z := by unfold Coeff.cycle Coeff.gz Coeff.gx; ring

lemma cycle2_gz (C : Coeff K) (x y z : K) :
    C.cycle.cycle.gz z x y=C.gy x y z := by
  unfold Coeff.cycle Coeff.gz Coeff.gy
  ring

theorem noncritical_covered (C : Coeff K) (x y z : K)
    (hq:C.model x y z=0) (hs:IsSquare C.border)
    (hc:C.gx x y z≠0∨C.gy x y z≠0∨C.gz x y z≠0) :
    ∃ u v w:K,(u≠0∨v≠0∨w≠0)∧
      ∀ t:K,C.model (x+t*u) (y+t*v) (z+t*w)=0 := by
  obtain ⟨s,hs⟩:=hs
  have hs' : s^2=C.border := by rw [pow_two,←hs]
  rcases hc with hx|hy|hz
  · obtain ⟨v,w,u,hn,hline⟩ := ruled_z_ne C.cycle y z x s
      (by rwa [cycle_gz]) (by rwa [cycle_model]) (by rwa [cycle_border])
    exact ⟨u,v,w,by tauto,fun t=>by simpa only [cycle_model] using hline t⟩
  · obtain ⟨w,u,v,hn,hline⟩ := ruled_z_ne C.cycle.cycle z x y s
      (by rwa [cycle2_gz]) (by rwa [cycle_model,cycle_model]) (by rwa [cycle_border,cycle_border])
    exact ⟨u,v,w,by tauto,fun t=>by simpa only [cycle_model] using hline t⟩
  · exact ruled_z_ne C x y z s hz hq hs'

private def Coeff.critical (C : Coeff K) (x y z : K) : Prop :=
  C.gx x y z=0 ∧ C.gy x y z=0 ∧ C.gz x y z=0

theorem critical_chord (C : Coeff K) (x y z X Y Z : K)
    (hq:C.model x y z=0) (h1:C.critical x y z) (h2:C.critical X Y Z) :
    ∀ t:K,C.model (x+t*(X-x)) (y+t*(Y-y)) (z+t*(Z-z))=0 := by
  rcases h1 with ⟨hx,hy,hz⟩
  rcases h2 with ⟨hX,hY,hZ⟩
  have hu : C.a*(X-x)+C.h*(Y-y)+C.i*(Z-z)=0 := by
    unfold Coeff.gx at hx hX
    linear_combination hX-hx
  have hv : C.h*(X-x)+C.b*(Y-y)+C.j*(Z-z)=0 := by
    unfold Coeff.gy at hy hY
    linear_combination hY-hy
  have hw : C.i*(X-x)+C.j*(Y-y)+C.c*(Z-z)=0 := by
    unfold Coeff.gz at hz hZ
    linear_combination hZ-hz
  have hq' : C.quad (X-x) (Y-y) (Z-z)=0 := by
    unfold Coeff.quad
    linear_combination (X-x)*hu+(Y-y)*hv+(Z-z)*hw
  intro t
  rw [along,hq,hx,hy,hz,hq']
  ring

end Green68AffineTernaryDiscriminant
end

section
/- Copied from Green68AffineTernaryDiscriminantConverse.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted).
A nonsquare bordered determinant excludes all nonzero tangent-null
directions at a zero of an affine ternary quadratic, even for a singular
quadratic matrix. -/
namespace Green68AffineTernaryDiscriminant
variable {K:Type*} [Field K]
lemma square_of_binary_zero (A B D U V:K) (hn:U≠0∨V≠0)
    (hq:A*U^2+2*B*U*V+D*V^2=0) : IsSquare (B^2-A*D) := by
  by_cases hv:V=0
  · have hu := hn.resolve_right (by simpa using hv)
    have hA:A=0 := by simpa [hv,hu] using hq
    exact ⟨B,by rw [hA,zero_mul,sub_zero,pow_two]⟩
  · refine ⟨(A*U+B*V)/V,?_⟩
    field_simp [hv]
    linear_combination -A*hq

lemma tangent_null_square (C:Coeff K) (x y z u v w:K)
    (hz:C.gz x y z≠0) (hq:C.model x y z=0) (hn:u≠0∨v≠0∨w≠0)
    (ht:C.gx x y z*u+C.gy x y z*v+C.gz x y z*w=0)
    (hquad:C.quad u v w=0) : IsSquare C.border := by
  let X:=C.gx x y z
  let Y:=C.gy x y z
  let Z:=C.gz x y z
  let A:=C.a*Z^2-2*C.i*Z*X+C.c*X^2
  let B:=C.h*Z^2-C.i*Z*Y-C.j*Z*X+C.c*X*Y
  let D:=C.b*Z^2-2*C.j*Z*Y+C.c*Y^2
  have huv:u≠0∨v≠0 := by
    by_contra! hh
    have hw:w=0 := by simpa [hh.1,hh.2,hz] using ht
    tauto
  have hw : -(X*u+Y*v)=Z*w := by linear_combination -ht
  have hbin : A*u^2+2*B*u*v+D*v^2=0 := by
    rw [← show C.quad (Z*u) (Z*v) (-(X*u+Y*v))=A*u^2+2*B*u*v+D*v^2 from tangent_quad C X Y Z u v]
    rw [hw]
    unfold Coeff.quad at hquad ⊢
    linear_combination Z^2*hquad
  have hdisc : B^2-A*D=Z^2*C.border := by
    rw [show B^2-A*D = -Z^2*C.adjForm X Y Z from tangent_discr C X Y Z]
    change -Z^2*C.adjForm (C.gx x y z) (C.gy x y z) (C.gz x y z)=_
    rw [adj_gradient,hq,mul_zero,zero_sub]
    ring
  obtain ⟨s,hs⟩:=square_of_binary_zero A B D u v huv hbin
  rw [hdisc] at hs
  refine ⟨s/Z,?_⟩
  have hZ:Z≠0:=hz
  field_simp [hZ]
  linear_combination hs

theorem full_line_implies_square (C:Coeff K) (x y z u v w:K) (h2:(2:K)≠0)
    (hq:C.model x y z=0) (hn:u≠0∨v≠0∨w≠0)
    (hl:∀ t:K,C.model (x+t*u) (y+t*v) (z+t*w)=0) : IsSquare C.border := by
  have hp := hl 1
  have hm := hl (-1)
  rw [along,hq] at hp hm
  have hquad2 : 2*C.quad u v w=0 := by linear_combination hp+hm
  have hquad := (mul_eq_zero.mp hquad2).resolve_left h2
  have ht2 : 2*(C.gx x y z*u+C.gy x y z*v+C.gz x y z*w)=0 := by
    linear_combination hp-hquad
  have ht := (mul_eq_zero.mp ht2).resolve_left h2
  by_cases hz:C.gz x y z=0
  · by_cases hx:C.gx x y z=0
    · by_cases hy:C.gy x y z=0
      · have he:=adj_gradient C x y z
        rw [hx,hy,hz,hq] at he
        have hb:C.border=0 := by simpa [Coeff.adjForm] using he
        exact ⟨0,by rw [hb]; simp⟩
      · have hq' : C.cycle.cycle.model z x y=0 := by rwa [cycle_model,cycle_model]
        have ht' : C.cycle.cycle.gx z x y*w+C.cycle.cycle.gy z x y*u+
            C.cycle.cycle.gz z x y*v=0 := by
          unfold Coeff.cycle Coeff.gx Coeff.gy Coeff.gz at ht ⊢
          linear_combination ht
        have hquad' : C.cycle.cycle.quad w u v=0 := by
          unfold Coeff.cycle Coeff.quad at hquad ⊢
          linear_combination hquad
        have hs:=tangent_null_square C.cycle.cycle z x y w u v
          (by rwa [cycle2_gz]) hq' (by tauto) ht' hquad'
        rwa [cycle_border,cycle_border] at hs
    · have hq' : C.cycle.model y z x=0 := by rwa [cycle_model]
      have ht' : C.cycle.gx y z x*v+C.cycle.gy y z x*w+
          C.cycle.gz y z x*u=0 := by
        unfold Coeff.cycle Coeff.gx Coeff.gy Coeff.gz at ht ⊢
        linear_combination ht
      have hquad' : C.cycle.quad v w u=0 := by
        unfold Coeff.cycle Coeff.quad at hquad ⊢
        linear_combination hquad
      have hs:=tangent_null_square C.cycle y z x v w u
        (by rwa [cycle_gz]) hq' (by tauto) ht' hquad'
      rwa [cycle_border] at hs
  · exact tangent_null_square C x y z u v w hz hq hn ht hquad

end Green68AffineTernaryDiscriminant
end

section
/- Copied from Green68AffineTernaryRankTwoNormal.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted).
Exact rank-two normal form on nonsquare bordered-determinant labels:
a principal binary minor is nonzero; completing two squares makes the
remaining variable linear with nonzero coefficient, giving an
anisotropic binary paraboloid. -/
namespace Green68AffineTernaryDiscriminant
variable {K:Type*} [Field K]

lemma principal_minor_exists (C:Coeff K) (hd:C.det=0) (hs:¬IsSquare C.border) :
    C.a*C.b-C.h^2≠0 ∨ C.a*C.c-C.i^2≠0 ∨ C.b*C.c-C.j^2≠0 := by
  by_contra! hn
  obtain ⟨h1,h2,h3⟩:=hn
  have hi : (C.i*C.j-C.h*C.c)^2=0 := by
    unfold Coeff.det at hd
    linear_combination -(C.c)*hd+(C.a*C.c-C.i^2)*h3
  have hj : (C.h*C.j-C.b*C.i)^2=0 := by
    unfold Coeff.det at hd
    linear_combination -(C.b)*hd+(C.a*C.b-C.h^2)*h3
  have hh : (C.h*C.i-C.a*C.j)^2=0 := by
    unfold Coeff.det at hd
    linear_combination -(C.a)*hd+(C.a*C.b-C.h^2)*h2
  have hi0 : C.i*C.j-C.h*C.c=0 := by simpa using hi
  have hj0 : C.h*C.j-C.b*C.i=0 := by simpa using hj
  have hh0 : C.h*C.i-C.a*C.j=0 := by simpa using hh
  apply hs
  refine ⟨0,?_⟩
  unfold Coeff.border Coeff.adjForm
  rw [hd,h1,h2,h3,hi0,hj0,hh0]
  ring

private def Coeff.delta (C:Coeff K) : K := C.a*C.b-C.h^2
private def Coeff.radlin (C:Coeff K) : K :=
  C.delta*C.n-(C.b*C.i-C.h*C.j)*C.l-(C.a*C.j-C.h*C.i)*C.m

lemma border_rank_two (C:Coeff K) (hd:C.det=0) :
    C.delta*C.border=-(C.radlin)^2 := by
  unfold Coeff.delta Coeff.border Coeff.radlin Coeff.adjForm
  unfold Coeff.delta
  unfold Coeff.det at hd ⊢
  linear_combination (C.k*(C.a*C.b-C.h^2) - C.b*C.l^2 - C.a*C.m^2 + 2*C.h*C.l*C.m)*hd

theorem anisotropic_pivot (C:Coeff K) (hd:C.det=0) (hs:¬IsSquare C.border)
    (hδ:C.delta≠0) : ¬IsSquare (-C.delta) ∧ C.radlin≠0 ∧ C.a≠0 := by
  have he := border_rank_two C hd
  have hL : C.radlin≠0 := by
    intro hh
    rw [hh,zero_pow (by decide),neg_zero] at he
    have hb := (mul_eq_zero.mp he).resolve_left hδ
    exact hs ⟨0,by rw [hb]; ring⟩
  have hns : ¬IsSquare (-C.delta) := by
    rintro ⟨s,hs'⟩
    apply hs
    refine ⟨s*C.radlin/C.delta,?_⟩
    field_simp [hδ]
    linear_combination C.delta*he + C.radlin^2*hs'
  have ha : C.a≠0 := by
    intro hh
    apply hns
    exact ⟨C.h,by simp [Coeff.delta,hh,pow_two]⟩
  exact ⟨hns,hL,ha⟩

theorem complete_two_squares (C:Coeff K) (hd:C.det=0)
    (ha:C.a≠0) (hδ:C.delta≠0) (x y z:K) :
    let U := x+C.h/C.a*y+C.i/C.a*z+C.l/C.a
    let V := y+(C.a*C.j-C.h*C.i)/C.delta*z+(C.a*C.m-C.h*C.l)/C.delta
    C.model x y z =
      C.a*U^2+(C.delta/C.a)*V^2+2*(C.radlin/C.delta)*z+
      (C.k-C.l^2/C.a-(C.a*C.m-C.h*C.l)^2/(C.a*C.delta)) := by
  dsimp
  unfold Coeff.model Coeff.radlin
  field_simp [ha,hδ]
  unfold Coeff.delta
  unfold Coeff.det at hd
  linear_combination C.a*z^2*hd

lemma cycle_det (C:Coeff K) : C.cycle.det=C.det := by
  unfold Coeff.cycle Coeff.det
  ring

theorem rank_two_after_cycle (C:Coeff K) (hd:C.det=0) (hs:¬IsSquare C.border) :
    ∃ D:Coeff K, (D=C∨D=C.cycle∨D=C.cycle.cycle) ∧ D.det=0 ∧
      D.a≠0 ∧ D.delta≠0 ∧ ¬IsSquare (-D.delta) ∧ D.radlin≠0 ∧
      ∀ x y z:K,
        let U := x+D.h/D.a*y+D.i/D.a*z+D.l/D.a
        let V := y+(D.a*D.j-D.h*D.i)/D.delta*z+(D.a*D.m-D.h*D.l)/D.delta
        D.model x y z =
          D.a*U^2+(D.delta/D.a)*V^2+2*(D.radlin/D.delta)*z+
          (D.k-D.l^2/D.a-(D.a*D.m-D.h*D.l)^2/(D.a*D.delta)) := by
  have pack (D:Coeff K) (hcy:D=C∨D=C.cycle∨D=C.cycle.cycle)
      (hdet:D.det=0) (hns:¬IsSquare D.border) (hδ:D.delta≠0) :
      ∃ E:Coeff K,(E=C∨E=C.cycle∨E=C.cycle.cycle) ∧ E.det=0 ∧
        E.a≠0 ∧ E.delta≠0 ∧ ¬IsSquare (-E.delta) ∧ E.radlin≠0 ∧
        ∀ x y z:K,
          let U := x+E.h/E.a*y+E.i/E.a*z+E.l/E.a
          let V := y+(E.a*E.j-E.h*E.i)/E.delta*z+(E.a*E.m-E.h*E.l)/E.delta
          E.model x y z =
            E.a*U^2+(E.delta/E.a)*V^2+2*(E.radlin/E.delta)*z+
            (E.k-E.l^2/E.a-(E.a*E.m-E.h*E.l)^2/(E.a*E.delta)) := by
    obtain ⟨hd',hL,ha⟩:=anisotropic_pivot D hdet hns hδ
    exact ⟨D,hcy,hdet,ha,hδ,hd',hL,complete_two_squares D hdet ha hδ⟩
  rcases principal_minor_exists C hd hs with h|h|h
  · exact pack C (Or.inl rfl) hd hs h
  · apply pack C.cycle.cycle (Or.inr (Or.inr rfl)) (by rwa [cycle_det,cycle_det])
      (by rwa [cycle_border,cycle_border])
    unfold Coeff.cycle Coeff.delta
    simpa [mul_comm] using h
  · exact pack C.cycle (Or.inr (Or.inl rfl)) (by rwa [cycle_det]) (by rwa [cycle_border]) h

end Green68AffineTernaryDiscriminant

end

section
/- Copied from Green68RankTwoRuled.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted). Exact ruling classification of the
diagonal degenerate ternary affine quadric over fields of odd characteristic. -/
namespace Green68RankTwoRuled
variable {K : Type*} [Field K]
private def model (a b l m n k x y z : K) : K := a*x^2+b*y^2+l*x+m*y+n*z+k
lemma isotropic_pair (a b : K) (hs : IsSquare (-a*b)) : ∃ u v : K, (u≠0 ∨ v≠0) ∧ a*u^2+b*v^2=0 := by
  by_cases ha:a=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [ha]⟩
  · obtain ⟨s,hs⟩:=hs
    have hs' : s^2= -a*b := by rw [pow_two,←hs]
    exact ⟨s,a,Or.inr ha,by rw [hs']; ring⟩
theorem covered (a b l m n k x y z : K) (h : n=0 ∨ IsSquare (-a*b)) :
    ∃ u v w : K, (u≠0 ∨ v≠0 ∨ w≠0) ∧
      ∀ t:K, model a b l m n k (x+t*u) (y+t*v) (z+t*w)=model a b l m n k x y z := by
  by_cases hn:n=0
  · exact ⟨0,0,1,Or.inr (Or.inr one_ne_zero),fun t=>by simp [model,hn]⟩
  · have hs := h.resolve_left hn
    obtain ⟨u,v,huv,hq⟩ := isotropic_pair a b hs
    let w := -((2*a*x+l)*u+(2*b*y+m)*v)/n
    have ht : (2*a*x+l)*u+(2*b*y+m)*v+n*w=0 := by
      dsimp [w]
      field_simp [hn]; ring
    refine ⟨u,v,w,?_,?_⟩
    · rcases huv with hu|hv
      · exact Or.inl hu
      · exact Or.inr (Or.inl hv)
    · intro t
      unfold model
      linear_combination t*ht+t^2*hq

theorem uncovered (a b l m n k x y z u v w : K) (h2:(2:K)≠0) (hn:n≠0)
    (hs:¬IsSquare (-a*b))
    (hline:∀ t:K, model a b l m n k (x+t*u) (y+t*v) (z+t*w)=model a b l m n k x y z) :
    u=0 ∧ v=0 ∧ w=0 := by
  have hp := hline 1
  have hm := hline (-1)
  unfold model at hp hm
  have hq2 : 2*(a*u^2+b*v^2)=0 := by linear_combination hp+hm
  have hq := (mul_eq_zero.mp hq2).resolve_left h2
  have ht : (2*a*x+l)*u+(2*b*y+m)*v+n*w=0 := by linear_combination hp-hq
  have ha:a≠0 := by intro h; apply hs; subst a; exact ⟨0,by ring⟩
  have hv:v=0 := by
    by_contra hv
    apply hs
    refine ⟨a*u/v,?_⟩
    field_simp [hv]
    linear_combination -hq
  have hu:u=0 := by simpa [hv,ha] using hq
  have hw:w=0 := by simpa [hu,hv,hn] using ht
  exact ⟨hu,hv,hw⟩

theorem covered_iff (a b l m n k x y z : K) (h2:(2:K)≠0) :
    (∃ u v w : K, (u≠0 ∨ v≠0 ∨ w≠0) ∧
       ∀ t:K, model a b l m n k (x+t*u) (y+t*v) (z+t*w)=model a b l m n k x y z) ↔
      n=0 ∨ IsSquare (-a*b) := by
  constructor
  · rintro ⟨u,v,w,hnz,hline⟩
    by_contra! h
    obtain ⟨hu,hv,hw⟩ := uncovered a b l m n k x y z u v w h2 h.1 h.2 hline
    tauto
  · exact covered a b l m n k x y z
end Green68RankTwoRuled
end

section
/- Copied from Green68SingularQuadraticPencil.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted).
A linear pencil of singular symmetric ternary forms with an anisotropic
rank-two member has a common radical direction. In coordinates in which
that member is diagonal (a,b,0), compare the determinant coefficients;
the radical is the last coordinate for every member. -/
namespace Green68SingularQuadraticPencil
variable {K:Type*} [Field K]

theorem anisotropic_binary (a b u v:K) (hs:¬IsSquare (-a*b))
    (h2:(2:K)≠0) (hq:a*u^2+b*v^2=0) : u=0∧v=0 := by
  have hline : ∀ t:K, Green68RankTwoRuled.model a b 0 0 1 0 (0+t*u) (0+t*v) (0+t*0)
      =Green68RankTwoRuled.model a b 0 0 1 0 0 0 0 := by
    intro t
    unfold Green68RankTwoRuled.model
    linear_combination t^2*hq
  obtain ⟨hu,hv,_⟩:=Green68RankTwoRuled.uncovered a b 0 0 1 0 0 0 0 u v 0 h2 one_ne_zero hs hline
  exact ⟨hu,hv⟩

theorem common_radical (a b A B C H I J:K)
    (ha:a≠0) (hb:b≠0) (hs:¬IsSquare (-a*b))
    (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hdet:∀ s:K,
       (a+s*A)*(b+s*B)*(s*C)+2*(s*H)*(s*I)*(s*J)-
       (a+s*A)*(s*J)^2-(b+s*B)*(s*I)^2-(s*C)*(s*H)^2=0) :
    C=0 ∧ I=0 ∧ J=0 := by
  let l:=a*b*C
  let m:=a*B*C+A*b*C-a*J^2-b*I^2
  let n:=A*B*C+2*H*I*J-A*J^2-B*I^2-C*H^2
  have he (s:K) : l*s+m*s^2+n*s^3=0 := by
    dsimp [l,m,n]
    linear_combination hdet s
  have hM : m=0 := by
    have hh:2*m=0 := by linear_combination he 1+he (-1)
    exact (mul_eq_zero.mp hh).resolve_left h2
  have hN : n=0 := by
    have hh:(2*3:K)*n=0 := by linear_combination he 2-2*he 1-2*hM
    exact (mul_eq_zero.mp hh).resolve_left (mul_ne_zero h2 h3)
  have hl : l=0 := by linear_combination he 1-hM-hN
  have hC:C=0 := (mul_eq_zero.mp hl).resolve_left (mul_ne_zero ha hb)
  have hq : a*J^2+b*I^2=0 := by
    dsimp [m] at hM
    rw [hC] at hM
    linear_combination -hM
  obtain ⟨hJ,hI⟩:=anisotropic_binary a b J I hs h2 hq
  exact ⟨hC,hI,hJ⟩
end Green68SingularQuadraticPencil
end

section
/- Copied from Green68SingularQuadraticPencilMatrix.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted).
A common radical in diagonal coordinates transports through any
invertible matrix congruence. -/
namespace Green68SingularQuadraticPencil
open Matrix
variable {K:Type*} [Field K]
theorem common_radical_matrix (M N L:Matrix (Fin 3) (Fin 3) K)
    (a b:K) (ha:a≠0) (hb:b≠0) (hs:¬IsSquare (-a*b))
    (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hL:L.det≠0) (hN:N.IsSymm)
    (hdiag:L.transpose*M*L=Matrix.diagonal ![a,b,0])
    (hdet:∀ s:K,(M+s•N).det=0) :
    ∃ v:Fin 3→K,v≠0 ∧ ∀ s:K,(M+s•N)*ᵥv=0 := by
  let P:=L.transpose*N*L
  have hP:P.IsSymm := by
    unfold Matrix.IsSymm
    dsimp [P]
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,hN.eq]
    rw [Matrix.mul_assoc]
  have hT (s:K) : L.transpose*(M+s•N)*L=Matrix.diagonal ![a,b,0]+s•P := by
    rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,hdiag]
  have hD (s:K) : (Matrix.diagonal ![a,b,0]+s•P).det=0 := by
    rw [←hT,Matrix.det_mul,Matrix.det_mul,hdet,mul_zero,zero_mul]
  have hD' (s:K) :
      (a+s*P 0 0)*(b+s*P 1 1)*(s*P 2 2)+2*(s*P 0 1)*(s*P 0 2)*(s*P 1 2)-
      (a+s*P 0 0)*(s*P 1 2)^2-(b+s*P 1 1)*(s*P 0 2)^2-(s*P 2 2)*(s*P 0 1)^2=0 := by
    have he:=hD s
    rw [Matrix.det_fin_three] at he
    simp [Matrix.add_apply,Matrix.diagonal_apply,Matrix.smul_apply] at he
    have hp10 : P 1 0=P 0 1 := congrFun (congrFun hP.eq 0) 1
    have hp20 : P 2 0=P 0 2 := congrFun (congrFun hP.eq 0) 2
    have hp21 : P 2 1=P 1 2 := congrFun (congrFun hP.eq 1) 2
    rw [hp10,hp20,hp21] at he
    linear_combination he
  obtain ⟨hc,hi,hj⟩:=common_radical a b (P 0 0) (P 1 1) (P 2 2) (P 0 1) (P 0 2) (P 1 2)
    ha hb hs h2 h3 hD'
  let e:Fin 3→K := ![0,0,1]
  let v:=L*ᵥe
  have he:e≠0 := by intro hh; have h : (1:K)=0:=congrFun hh 2; exact one_ne_zero h
  have hv:v≠0 := by
    intro hh
    apply he
    exact Matrix.mulVec_injective_of_det_ne_zero hL (by simpa [v] using hh)
  refine ⟨v,hv,?_⟩
  intro s
  have hz : (Matrix.diagonal ![a,b,0]+s•P)*ᵥe=0 := by
    funext i
    fin_cases i <;> simp [e,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.diagonal_apply,
      Matrix.add_apply,Matrix.smul_apply,hc,hi,hj]
  rw [←hT,←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec] at hz
  have hLT:L.transpose.det≠0 := by rwa [Matrix.det_transpose]
  apply Matrix.mulVec_injective_of_det_ne_zero hLT
  simpa [v] using hz

end Green68SingularQuadraticPencil
end

section
/- Copied from Green68AffineTernaryBorderMatrix.lean (private @eetswa7 AI-assisted research; original attribution below). -/

namespace Green68AffineTernaryDiscriminant
open Matrix
variable {K:Type*} [Field K]

theorem Coeff.det_eq (C:Coeff K) :
    (!![C.a,C.h,C.i; C.h,C.b,C.j; C.i,C.j,C.c] : Matrix (Fin 3) (Fin 3) K).det=C.det := by
  rw [Matrix.det_fin_three]
  simp [Coeff.det]
  ring

theorem Coeff.border_eq (C:Coeff K) :
    (!![C.a,C.h,C.i,C.l; C.h,C.b,C.j,C.m; C.i,C.j,C.c,C.n; C.l,C.m,C.n,C.k] :
      Matrix (Fin 4) (Fin 4) K).det=C.border := by
  rw [Matrix.det_succ_row_zero,Fin.sum_univ_four]
  simp [Matrix.det_fin_three,Matrix.submatrix_apply,Fin.succAbove,Coeff.border,Coeff.det,Coeff.adjForm]
  ring

end Green68AffineTernaryDiscriminant
end

section
/- Copied from Green68RankTwoMatrixChart.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted). Explicit triangular diagonalization
of the nonsplit singular ternary form and its transport through a cyclic
coordinate permutation. -/
namespace Green68AffineTernaryDiscriminant
open Matrix
variable {K:Type*} [Field K]

private def Coeff.mat (C:Coeff K) : Matrix (Fin 3) (Fin 3) K :=
  !![C.a,C.h,C.i;C.h,C.b,C.j;C.i,C.j,C.c]

theorem pivot_chart (C:Coeff K) (hd:C.det=0) (ha:C.a≠0) (hδ:C.delta≠0) :
    ∃ L:Matrix (Fin 3) (Fin 3) K,L.det=1 ∧
      L.transpose*C.mat*L=Matrix.diagonal ![C.a,C.delta/C.a,0] := by
  let D := (C.a*C.j-C.h*C.i)/C.delta
  let L : Matrix (Fin 3) (Fin 3) K :=
    !![1,-C.h/C.a,C.h/C.a*D-C.i/C.a;0,1,-D;0,0,1]
  refine ⟨L,?_,?_⟩
  · rw [Matrix.det_fin_three]
    simp [L]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three,
      Coeff.mat,L,D] <;> field_simp [ha,hδ] <;> try unfold Coeff.delta <;> try ring
    all_goals try simp
    unfold Coeff.det at hd
    linear_combination (C.a*(C.a*C.b-C.h^2))*hd

private def rotation : Matrix (Fin 3) (Fin 3) K := !![0,0,1;1,0,0;0,1,0]

lemma rotation_det : (rotation : Matrix (Fin 3) (Fin 3) K).det=1 := by
  rw [Matrix.det_fin_three]
  norm_num [rotation]
  simp

lemma cycle_mat (C:Coeff K) : rotation.transpose*C.mat*rotation=C.cycle.mat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation,Coeff.mat,Coeff.cycle,Matrix.mul_apply,Matrix.transpose_apply,Fin.sum_univ_three]

theorem rank_two_chart (C:Coeff K) (hd:C.det=0) (hs:¬IsSquare C.border) :
    ∃ (L:Matrix (Fin 3) (Fin 3) K) (a b:K),
      L.det=1∧a≠0∧b≠0∧¬IsSquare (-a*b)∧
      L.transpose*C.mat*L=Matrix.diagonal ![a,b,0] := by
  obtain ⟨D,hcy,hdet,ha,hδ,hns,hl,hform⟩ := rank_two_after_cycle C hd hs
  obtain ⟨L,hL,hdiag⟩:=pivot_chart D hdet ha hδ
  have hb:D.delta/D.a≠0:=div_ne_zero hδ ha
  have hns' : ¬IsSquare (-D.a*(D.delta/D.a)) := by
    rw [show -D.a*(D.delta/D.a)= -D.delta by field_simp]
    exact hns
  rcases hcy with rfl|rfl|rfl
  · exact ⟨L,D.a,D.delta/D.a,hL,ha,hb,hns',hdiag⟩
  · refine ⟨rotation*L,_,_,?_,ha,hb,hns',?_⟩
    · rw [Matrix.det_mul,rotation_det,hL,one_mul]
    · calc
        _ = L.transpose*(rotation.transpose*C.mat*rotation)*L := by simp [Matrix.transpose_mul,Matrix.mul_assoc]
        _ = _ := by rw [cycle_mat]; exact hdiag
  · refine ⟨rotation*rotation*L,_,_,?_,ha,hb,hns',?_⟩
    · rw [Matrix.det_mul,Matrix.det_mul,rotation_det,hL,one_mul,one_mul]
    · calc
        _ = L.transpose*(rotation.transpose*(rotation.transpose*C.mat*rotation)*rotation)*L := by
          simp [Matrix.transpose_mul,Matrix.mul_assoc]
        _ = _ := by rw [cycle_mat,cycle_mat]; exact hdiag

theorem common_radical_from_nonsquare_member (M N:Matrix (Fin 3) (Fin 3) K)
    (r₀:K) (C:Coeff K) (hM:M+r₀•N=C.mat) (hN:N.IsSymm)
    (hs:¬IsSquare C.border) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hdet:∀ r:K,(M+r•N).det=0) :
    ∃ v:Fin 3→K,v≠0 ∧ ∀ r:K,(M+r•N)*ᵥv=0 := by
  have hd:C.det=0 := by
    rw [←C.det_eq]
    change C.mat.det=0
    rw [←hM]
    exact hdet r₀
  obtain ⟨L,a,b,hL,ha,hb,hn,hdiag⟩:=rank_two_chart C hd hs
  have hd' (s:K) : (C.mat+s•N).det=0 := by
    rw [←hM,add_assoc,←add_smul]
    exact hdet (r₀+s)
  obtain ⟨v,hv,hv'⟩:=Green68SingularQuadraticPencil.common_radical_matrix C.mat N L a b ha hb hn h2 h3
    (by rw [hL]; exact one_ne_zero) hN hdiag hd'
  refine ⟨v,hv,fun r=>?_⟩
  have hh:=hv' (r-r₀)
  rw [←hM,add_assoc,←add_smul,show r₀+(r-r₀)=r by ring] at hh
  exact hh

end Green68AffineTernaryDiscriminant

end

section
/- Copied from Green68QuadraticPencilMatrixExtract.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted). The affine dependence of the six
quadratic coefficients assembles to a symmetric matrix pencil. -/
namespace Green68QuadraticPencilExtract
open Matrix MvPolynomial
variable {K:Type*} [Field K]

private def qmat (C:K→Fin 10→K) (r:K) : Matrix (Fin 3) (Fin 3) K :=
  !![C r 0,C r 3,C r 4;C r 3,C r 1,C r 5;C r 4,C r 5,C r 2]

lemma qmat_symm (C:K→Fin 10→K) (r:K) : (qmat C r).IsSymm := by
  unfold Matrix.IsSymm
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem qmat_pencil (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C r t u v+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9) :
    ∀ r:K, qmat C r=qmat C 0+r•(qmat C 1-qmat C 0) := by
  intro r
  have h:=coefficients_affine P Q hQ C h2 hrep r
  have h0:=h 0
  have h1:=h 1
  have h2':=h 2
  have h3:=h 3
  have h4:=h 4
  have h5:=h 5
  change C r 0=(1-r)*C 0 0+r*C 1 0 at h0
  change C r 1=(1-r)*C 0 1+r*C 1 1 at h1
  change C r 2=(1-r)*C 0 2+r*C 1 2 at h2'
  change C r 3=(1-r)*C 0 3+r*C 1 3 at h3
  change C r 4=(1-r)*C 0 4+r*C 1 4 at h4
  change C r 5=(1-r)*C 0 5+r*C 1 5 at h5
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
  all_goals first | linear_combination h0 | linear_combination h1 | linear_combination h2' |
    linear_combination h3 | linear_combination h4 | linear_combination h5

private def toCoeff (C:K→Fin 10→K) (r:K) : Green68AffineTernaryDiscriminant.Coeff K :=
  ⟨C r 0,C r 1,C r 2,C r 3,C r 4,C r 5,C r 6,C r 7,C r 8,C r 9⟩

theorem common_radical (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (C:K→Fin 10→K) (h2:(2:K)≠0) (h3:(3:K)≠0)
    (hrep:∀ r t u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C r t u v+2*C r 6*t+2*C r 7*u+2*C r 8*v+C r 9)
    (hdet:∀ r:K,(qmat C r).det=0)
    (r₀:K) (hs:¬IsSquare (toCoeff C r₀).border) :
    ∃ v:Fin 3→K,v≠0 ∧ ∀ r:K,(qmat C r)*ᵥv=0 := by
  let M:=qmat C 0
  let N:=qmat C 1-qmat C 0
  have hform:=qmat_pencil P Q hQ C h2 hrep
  have hN:N.IsSymm := by
    unfold Matrix.IsSymm
    dsimp [N]
    rw [Matrix.transpose_sub,(qmat_symm C 1).eq,(qmat_symm C 0).eq]
  have hm:M+r₀•N=(toCoeff C r₀).mat := (hform r₀).symm
  have hd(r:K):(M+r•N).det=0 := by rw [←hform r]; exact hdet r
  obtain ⟨v,hv,hr⟩ := Green68AffineTernaryDiscriminant.common_radical_from_nonsquare_member
    M N r₀ (toCoeff C r₀) hm hN hs h2 h3 hd
  refine ⟨v,hv,fun r=>?_⟩
  rw [hform r]
  exact hr r
end Green68QuadraticPencilExtract
end

section
/- Copied from Green68PencilDetTransport.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge). -/
open Matrix Finset MvPolynomial Green68PencilSimple Green68QuadraticPencilExtract Green68PencilCapTransport
namespace Green68PencilDetTransport
variable {K:Type*} [Field K]
private def col (l:Fin 3→K) : Matrix (Fin 3) (Fin 1) K := fun i _=>l i
private def borderMat (A:Mat K) (l:Fin 3→K) (k:K) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) K :=
  fromBlocks A (col l) (col l)ᵀ !![k]
private def blockLift (S:Mat K) : Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) K := fromBlocks S 0 0 1
lemma col_mul (A:Mat K) (l:Fin 3→K) : A*col l=col (A*ᵥl) := by
  ext i j
  simp [col,Matrix.mul_apply,Matrix.mulVec,dotProduct]
lemma blockLift_det (S:Mat K) : (blockLift S).det=S.det := by
  simp [blockLift,det_fromBlocks_zero₂₁]
lemma borderMat_transform (A S:Mat K) (l:Fin 3→K) (k:K) :
    (blockLift S)ᵀ*borderMat A l k*blockLift S=borderMat (Sᵀ*A*S) (Sᵀ*ᵥl) k := by
  simp [blockLift,borderMat,fromBlocks_transpose,fromBlocks_multiply,col_mul, ← Matrix.transpose_mul]
  rw [←col_mul,Matrix.transpose_mul,Matrix.transpose_transpose]
theorem det_congr (A S:Mat K) : (Sᵀ*A*S).det=S.det^2*A.det := by
  simp [Matrix.det_mul]
  ring
theorem border_det_congr (A S:Mat K) (l:Fin 3→K) (k:K) :
    (borderMat (Sᵀ*A*S) (Sᵀ*ᵥl) k).det=S.det^2*(borderMat A l k).det := by
  rw [←borderMat_transform]
  simp [Matrix.det_mul,blockLift_det]
  ring
theorem square_mul_iff (a d:K) (ha:a≠0) : IsSquare (a^2*d) ↔ IsSquare d := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x/a,?_⟩
    apply (mul_right_cancel₀ (pow_ne_zero 2 ha))
    calc
      d*a^2 = x*x := by rw [←hx]; ring
      _ = (x/a)*(x/a)*a^2 := by field_simp
  · rintro ⟨x,rfl⟩
    refine ⟨a*x,?_⟩
    ring
lemma borderMat_coeff (A:K→Fin 10→K) (r:K) :
    (borderMat (qmat A r) ![A r 6,A r 7,A r 8] (A r 9)).det=(toCoeff A r).border := by
  let e:Fin 3 ⊕ Fin 1 ≃ Fin 4:=finSumFinEquiv
  let F:Matrix (Fin 4) (Fin 4) K:=!![A r 0,A r 3,A r 4,A r 6;A r 3,A r 1,A r 5,A r 7;A r 4,A r 5,A r 2,A r 8;A r 6,A r 7,A r 8,A r 9]
  have he : (borderMat (qmat A r) ![A r 6,A r 7,A r 8] (A r 9)).submatrix e.symm e.symm=F := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [←Matrix.det_submatrix_equiv_self e.symm,he]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four,Matrix.det_fin_three]
  simp [F,Matrix.submatrix_apply,toCoeff,Green68AffineTernaryDiscriminant.Coeff.border,
    Green68AffineTernaryDiscriminant.Coeff.det,Green68AffineTernaryDiscriminant.Coeff.adjForm]
  have h12: (1:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have h21: (2:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have h22: (2:Fin 4).succAbove (2:Fin 3)=3 := by decide
  have h31: (3:Fin 4).succAbove (1:Fin 3)=1 := by decide
  have h32: (3:Fin 4).succAbove (2:Fin 3)=2 := by decide
  simp [h12,h21,h22,h31,h32]
  ring
end Green68PencilDetTransport
end

section
/- Copied from Green68PencilCapLabelDichotomy.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge). -/
open Matrix Finset MvPolynomial Green68PencilSimple Green68PencilCapTransport Green68PencilDetTransport
namespace Green68PencilCapLabelDichotomy
variable {K:Type*} [Field K]
theorem cap_pullback_label
    (S:Mat K) (hS:S.det≠0) (F:MvPolynomial (Fin 4) K)
    (B:Finset (Fin 4→K)) (cap:∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K)))
    (hz:∀ x∈B,eval x F=0)
    (hl:∀ x∈B,∀ v:Fin 4→K,v≠0→∃ s:K,eval (x+s•v) F≠0) :
    ∃ V:Finset (Fin 4→K),V.card=B.card ∧
      (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      (∀ y∈V,eval y (pullback S F)=0) ∧
      (∀ y∈V,∀ v:Fin 4→K,v≠0→∃ s:K,eval (y+s•v) (pullback S F)≠0) ∧ (∀ y∈V,lift S y∈B) := by
  classical
  let e:=liftEquiv S hS
  let V:=B.map e.symm.toEmbedding
  refine ⟨V,card_map _,?_,?_,?_,?_⟩
  · exact Green68ProjectiveChartLossBound.affine_equiv_cap e.symm (lift S) (lift_line S) B cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    rw [pullback_eval]
    change eval (e (e.symm x)) F=0
    rw [e.apply_symm_apply]
    exact hz x hx
  · intro y hy v hv
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    have hne:lift S v≠0 := by
      intro h
      apply hv
      apply e.injective
      change lift S v=lift S 0
      rw [h,lift_zero]
    obtain ⟨s,hs⟩:=hl x hx (lift S v) hne
    refine ⟨s,?_⟩
    rw [pullback_eval,lift_line]
    change eval (e (e.symm x)+s•lift S v) F≠0
    rwa [e.apply_symm_apply]
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    change e (e.symm x)∈B
    rwa [e.apply_symm_apply]

theorem pencil_label_dichotomy (p:ℕ) [Fact p.Prime] (hp:3<p)
    (F:MvPolynomial (Fin 4) (ZMod p)) (hd:F.totalDegree≤3)
    (B:Finset (Fin 4→ZMod p)) (hB:B.Nonempty)
    (cap:∀ T⊆B,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p)))
    (hz:∀ x∈B,eval x F=0)
    (hl:∀ x∈B,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,eval (x+s•v) F≠0)
    (N M:Mat (ZMod p)) (hsN:N.IsSymm) (hsM:M.IsSymm)
    (l:ZMod p→Fin 3→ZMod p) (k:ZMod p→ZMod p)
    (hr:∀ x,eval x F=model N M l k x)
    (hdet:∀ x∈B,(N+x 0•M).det≠0)
    (hns:∀ x∈B,¬IsSquare (borderMat (N+x 0•M) (l (x 0)) (k (x 0))).det) :
    ∃ (V:Finset (Fin 4→ZMod p)) (G:MvPolynomial (Fin 4) (ZMod p)),
      V.card=B.card ∧ (∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) ∧
      G≠0 ∧ G.totalDegree≤3 ∧ (∀ y∈V,eval y G=0) ∧
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,eval (y+s•v) G≠0) ∧
      (∃ (S:Mat (ZMod p)), S.det≠0 ∧
       (∀ x,eval x G=model (Sᵀ*N*S) (Sᵀ*M*S) (fun r=>Sᵀ*ᵥl r) k x) ∧
       (∀ y∈V,((Sᵀ*N*S)+y 0•(Sᵀ*M*S)).det≠0) ∧
       (∀ y∈V,¬IsSquare (borderMat ((Sᵀ*N*S)+y 0•(Sᵀ*M*S)) (Sᵀ*ᵥl (y 0)) (k (y 0))).det) ∧
       (G.degreeOf 1≤1 ∨ (∀ j,j≠0→(Sᵀ*N*S) 0 j=0 ∧ (Sᵀ*N*S) j 0=0 ∧
          (Sᵀ*M*S) 0 j=0 ∧ (Sᵀ*M*S) j 0=0))) := by
  obtain ⟨S,hS,hcases⟩ := Green68AllPencilBlock.all_pencil_block_or_linear p (by omega) N M hsN hsM
  obtain ⟨V,hcard,hcap,hz',hl',hmem⟩:=cap_pullback_label S hS F B cap hz hl
  let G:=pullback S F
  have hGdeg:G.totalDegree≤3 := (pullback_degree S F).trans hd
  have hr' : ∀ x,eval x G=model (Sᵀ*N*S) (Sᵀ*M*S) (fun r=>Sᵀ*ᵥl r) k x := by
    intro x
    change eval x (pullback S F)=_
    rw [pullback_eval,hr,model_transform]
  have hGne:G≠0 := by
    intro h
    have hpos:0<V.card := by rw [hcard]; exact card_pos.mpr hB
    obtain ⟨y,hy⟩:=card_pos.mp hpos
    have hdirection : (![1,0,0,0] : Fin 4→ZMod p)≠0 := by
      intro he
      have hc := congrFun he (0:Fin 4)
      simpa using hc
    obtain ⟨s,hs⟩:=hl' y hy _ hdirection
    change eval (y+s•![1,0,0,0]) G≠0 at hs
    rw [h] at hs
    simp at hs
  refine ⟨V,G,hcard,hcap,hGne,hGdeg,hz',hl',S,hS,hr',?_,?_,?_⟩
  · intro y hy
    rw [←Green68RegularNilpotentPencil.congr_add_smul,det_congr]
    exact mul_ne_zero (pow_ne_zero 2 hS) (hdet (lift S y) (hmem y hy))
  · intro y hy
    rw [←Green68RegularNilpotentPencil.congr_add_smul,border_det_congr,square_mul_iff _ _ hS]
    exact hns (lift S y) (hmem y hy)
  · rcases hcases with hlin|hblock
    · left
      apply Green68PencilAffineDegree.affine_eval_degreeOf p hp G hGdeg
      intro x
      simp only [hr']
      exact model_linear _ _ _ _ hlin.2 hlin.1 x
    · exact Or.inr hblock
end Green68PencilCapLabelDichotomy
end

section
/- Copied from Green68FixedTPencilExtract.lean (private @eetswa7 AI-assisted research; original attribution below). -/

/-! Credit @eetswa7 (AI-assisted). For the other normalization branch
use fixed t sections: the even difference in (r,u,v) cancels the term
r*t², so the quadratic matrix is again affine in the label t. -/
namespace Green68QuadraticPencilExtract
open Matrix MvPolynomial
variable {K:Type*} [Field K]

theorem fixed_t_qform_affine (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ t r u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C t r u v+2*C t 6*r+2*C t 7*u+2*C t 8*v+C t 9)
    (t r u v:K) :
    qform C t r u v=(1-t)*qform C 0 r u v+t*qform C 1 r u v := by
  have hdiff (t r u v:K) :
      t*(eval ![u,v] P+eval ![-u,-v] P-2*eval ![0,0] P)+
        (eval ![r,u,v] Q+eval ![-r,-u,-v] Q-2*eval ![0,0,0] Q) =
      2*qform C t r u v := by
    have h1:=hrep t r u v
    have hm:=hrep t (-r) (-u) (-v)
    have h0:=hrep t 0 0 0
    unfold qform at h1 hm h0 ⊢
    linear_combination h1+hm-2*h0
  have hh:2*(qform C t r u v-((1-t)*qform C 0 r u v+t*qform C 1 r u v))=0 := by
    linear_combination -hdiff t r u v+(1-t)*hdiff 0 r u v+t*hdiff 1 r u v
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)

theorem fixed_t_qmat_pencil (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (C:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ t r u v,
      r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform C t r u v+2*C t 6*r+2*C t 7*u+2*C t 8*v+C t 9) :
    ∀ t:K,qmat C t=qmat C 0+t•(qmat C 1-qmat C 0) := by
  intro t
  have H:=fixed_t_qform_affine P Q C h2 hrep t
  have h0 : C t 0=(1-t)*C 0 0+t*C 1 0 := by simpa [qform] using H 1 0 0
  have h1 : C t 1=(1-t)*C 0 1+t*C 1 1 := by simpa [qform] using H 0 1 0
  have h2' : C t 2=(1-t)*C 0 2+t*C 1 2 := by simpa [qform] using H 0 0 1
  have h3 : C t 3=(1-t)*C 0 3+t*C 1 3 := by
    have h:=H 1 1 0
    simp [qform] at h
    have hh:2*(C t 3-((1-t)*C 0 3+t*C 1 3))=0 := by linear_combination h-h0-h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h4 : C t 4=(1-t)*C 0 4+t*C 1 4 := by
    have h:=H 1 0 1
    simp [qform] at h
    have hh:2*(C t 4-((1-t)*C 0 4+t*C 1 4))=0 := by linear_combination h-h0-h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  have h5 : C t 5=(1-t)*C 0 5+t*C 1 5 := by
    have h:=H 0 1 1
    simp [qform] at h
    have hh:2*(C t 5-((1-t)*C 0 5+t*C 1 5))=0 := by linear_combination h-h1-h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left h2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qmat,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply]
  all_goals first | linear_combination h0 | linear_combination h1 | linear_combination h2' |
    linear_combination h3 | linear_combination h4 | linear_combination h5
end Green68QuadraticPencilExtract
end

section
/- Copied from Green68PencilNormalizedModel.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge). -/
open Matrix Finset MvPolynomial Green68PencilSimple Green68QuadraticPencilExtract Green68PencilCapTransport
namespace Green68PencilNormalizedModel
variable {K:Type*} [Field K]
private noncomputable def normalizedR (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) :
  MvPolynomial (Fin 4) K := X 0*X 1^2+X 1*rename (![2,3]:Fin 2→Fin 4) P+rename (![0,2,3]:Fin 3→Fin 4) Q
private noncomputable def normalizedT (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K) :
  MvPolynomial (Fin 4) K := X 1*X 0^2+X 0*rename (![2,3]:Fin 2→Fin 4) P+rename (![1,2,3]:Fin 3→Fin 4) Q
theorem normalizedR_eval (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (x:Fin 4→K) : eval x (normalizedR P Q)=x 0*x 1^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q := by
  have hP : x∘(![2,3]:Fin 2→Fin 4)=![x 2,x 3] := by funext i; fin_cases i <;> rfl
  have hQ : x∘(![0,2,3]:Fin 3→Fin 4)=![x 0,x 2,x 3] := by funext i; fin_cases i <;> rfl
  simp [normalizedR,eval_rename,hP,hQ]
theorem normalizedT_eval (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (x:Fin 4→K) : eval x (normalizedT P Q)=x 1*x 0^2+x 0*eval ![x 2,x 3] P+eval ![x 1,x 2,x 3] Q := by
  have hP : x∘(![2,3]:Fin 2→Fin 4)=![x 2,x 3] := by funext i; fin_cases i <;> rfl
  have hQ : x∘(![1,2,3]:Fin 3→Fin 4)=![x 1,x 2,x 3] := by funext i; fin_cases i <;> rfl
  simp [normalizedT,eval_rename,hP,hQ]
theorem normalizedR_degree (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) : (normalizedR P Q).totalDegree≤3 := by
  unfold normalizedR
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have h:(X (1:Fin 4)^2 : MvPolynomial (Fin 4) K).totalDegree≤2 := by
        calc
          _ ≤ 2*(X (1:Fin 4):MvPolynomial (Fin 4) K).totalDegree := totalDegree_pow _ _
          _ = 2 := by simp
      omega
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have h:=totalDegree_rename_le (![2,3]:Fin 2→Fin 4) P
      omega
  · exact (totalDegree_rename_le _ _).trans hQ
theorem normalizedT_degree (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3) : (normalizedT P Q).totalDegree≤3 := by
  unfold normalizedT
  apply (totalDegree_add _ _).trans
  apply max_le
  · apply (totalDegree_add _ _).trans
    apply max_le
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have h:(X (0:Fin 4)^2 : MvPolynomial (Fin 4) K).totalDegree≤2 := by
        calc
          _ ≤ 2*(X (0:Fin 4):MvPolynomial (Fin 4) K).totalDegree := totalDegree_pow _ _
          _ = 2 := by simp
      omega
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_X]
      have h:=totalDegree_rename_le (![2,3]:Fin 2→Fin 4) P
      omega
  · exact (totalDegree_rename_le _ _).trans hQ
private def linearCoeffs (A:K→Fin 10→K) (r:K) : Fin 3→K := ![A r 6,A r 7,A r 8]
theorem qmat_model (A:K→Fin 10→K) (x:Fin 4→K) :
    Fin.tail x⬝ᵥ(qmat A (x 0)*ᵥFin.tail x)+2*(Fin.tail x⬝ᵥlinearCoeffs A (x 0))+A (x 0) 9=
    qform A (x 0) (x 1) (x 2) (x 3)+2*A (x 0) 6*x 1+2*A (x 0) 7*x 2+2*A (x 0) 8*x 3+A (x 0) 9 := by
  simp [qmat,qform,linearCoeffs,Fin.tail,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
  ring
theorem difference_symm (A:K→Fin 10→K) : (qmat A 1-qmat A 0).IsSymm := by
  unfold Matrix.IsSymm
  rw [Matrix.transpose_sub,(qmat_symm A 1).eq,(qmat_symm A 0).eq]
theorem normalizedR_model (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (hQ:Q.totalDegree≤3) (A:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ r t u v,r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform A r t u v+2*A r 6*t+2*A r 7*u+2*A r 8*v+A r 9) :
    ∀ x,eval x (normalizedR P Q)=model (qmat A 0) (qmat A 1-qmat A 0) (linearCoeffs A) (fun r=>A r 9) x := by
  intro x
  rw [normalizedR_eval,hrep]
  unfold model
  rw [←qmat_pencil P Q hQ A h2 hrep]
  exact (qmat_model A x).symm
theorem normalizedT_model (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (A:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ t r u v,r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform A t r u v+2*A t 6*r+2*A t 7*u+2*A t 8*v+A t 9) :
    ∀ x,eval x (normalizedT P Q)=model (qmat A 0) (qmat A 1-qmat A 0) (linearCoeffs A) (fun r=>A r 9) x := by
  intro x
  rw [normalizedT_eval,hrep]
  unfold model
  rw [←fixed_t_qmat_pencil P Q A h2 hrep]
  exact (qmat_model A x).symm
end Green68PencilNormalizedModel
end

section
/- Copied from Green68PencilSwap.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge). -/
open Matrix Finset MvPolynomial
namespace Green68PencilSwap
variable {K:Type*} [Field K]
private def swap01 (x:Fin 4→K) : Fin 4→K := x∘Equiv.swap 0 1
lemma swap01_invol (x:Fin 4→K) : swap01 (swap01 x)=x := by
  funext i
  simp [swap01]
private def swapEquiv : (Fin 4→K) ≃ (Fin 4→K) where
  toFun:=swap01
  invFun:=swap01
  left_inv:=swap01_invol
  right_inv:=swap01_invol
lemma swap01_coord (x:Fin 4→K) : swap01 x=![x 1,x 0,x 2,x 3] := by
  funext i
  fin_cases i <;> rfl
lemma swap01_line (x v:Fin 4→K) (s:K) : swap01 (x+s•v)=swap01 x+s•swap01 v := by rfl
lemma swap01_zero : swap01 (0:Fin 4→K)=0 := rfl
theorem swap_cap (B:Finset (Fin 4→K))
    (cap:∀ T⊆B,T.card=3→¬Collinear K (T:Set (Fin 4→K))) :
    ∃ V:Finset (Fin 4→K),V.card=B.card ∧
      (∀ T⊆V,T.card=3→¬Collinear K (T:Set (Fin 4→K))) ∧
      (∀ y∈V,swap01 y∈B) := by
  classical
  let e: (Fin 4→K) ≃ (Fin 4→K) := swapEquiv
  let V:=B.map e.toEmbedding
  refine ⟨V,card_map _,?_,?_⟩
  · exact Green68ProjectiveChartLossBound.affine_equiv_cap e swap01 swap01_line B cap
  · intro y hy
    obtain ⟨x,hx,rfl⟩:=mem_map.mp hy
    change swap01 (swap01 x)∈B
    rw [swap01_invol]
    exact hx
end Green68PencilSwap
end

section
/- Copied from Green68FixedTSpecial.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge). -/
open Matrix Finset MvPolynomial
open Green68PencilSimple Green68QuadraticPencilExtract Green68PencilNormalizedModel Green68PencilCapTransport
namespace Green68FixedTSpecial
variable {K:Type*} [Field K]
theorem fixed_t_coefficients_special (P:MvPolynomial (Fin 2) K) (Q:MvPolynomial (Fin 3) K)
    (A:K→Fin 10→K) (h2:(2:K)≠0)
    (hrep:∀ t r u v,r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform A t r u v+2*A t 6*r+2*A t 7*u+2*A t 8*v+A t 9) :
    ∀ t, A t 0=A 0 0 ∧ A t 3=A 0 3 ∧ A t 4=A 0 4 ∧ 2*A t 6=t^2+2*A 0 6 := by
  intro t
  have hd (r u v:K) :
      (A t 0-A 0 0)*r^2+2*(A t 3-A 0 3)*r*u+2*(A t 4-A 0 4)*r*v+
      2*(A t 6-A 0 6)*r=r*t^2 := by
    have h1:=hrep t r u v
    have h0:=hrep t 0 u v
    have h1':=hrep 0 r u v
    have h0':=hrep 0 0 u v
    unfold qform at h1 h0 h1' h0'
    linear_combination -h1+h0+h1'-h0'
  have h1:=hd 1 0 0
  have hm:=hd (-1) 0 0
  have h00:2*(A t 0-A 0 0)=0 := by linear_combination h1+hm
  have h0:A t 0=A 0 0:=sub_eq_zero.mp ((mul_eq_zero.mp h00).resolve_left h2)
  have h6:2*A t 6=t^2+2*A 0 6 := by linear_combination h1-h0
  have h3':2*(A t 3-A 0 3)=0 := by linear_combination hd 1 1 0-h1
  have h4':2*(A t 4-A 0 4)=0 := by linear_combination hd 1 0 1-h1
  exact ⟨h0,sub_eq_zero.mp ((mul_eq_zero.mp h3').resolve_left h2),
    sub_eq_zero.mp ((mul_eq_zero.mp h4').resolve_left h2),h6⟩
private def specialShear (A:K→Fin 10→K) : Mat K :=
  !![1,-A 0 3/A 0 0,-A 0 4/A 0 0;0,1,0;0,0,1]
theorem specialShear_det (A:K→Fin 10→K) : (specialShear A).det=1 := by
  simp [specialShear,Matrix.det_fin_three]
theorem specialShear_matrix (A:K→Fin 10→K) (ha:A 0 0≠0)
    (t:K) (h0:A t 0=A 0 0) (h3:A t 3=A 0 3) (h4:A t 4=A 0 4) :
    let S:=specialShear A
    (Sᵀ*qmat A t*S) 0 0=A 0 0 ∧
    (∀ j,j≠0→(Sᵀ*qmat A t*S) 0 j=0 ∧ (Sᵀ*qmat A t*S) j 0=0) := by
  dsimp
  constructor
  · simp [specialShear,qmat,Matrix.mul_apply,Fin.sum_univ_three,h0]
  · intro j hj
    fin_cases j
    · exact False.elim (hj rfl)
    · constructor <;> simp [specialShear,qmat,Matrix.mul_apply,Fin.sum_univ_three,h0,h3,h4] <;> field_simp [ha] <;> ring
    · constructor <;> simp [specialShear,qmat,Matrix.mul_apply,Fin.sum_univ_three,h0,h3,h4] <;> field_simp [ha] <;> ring
theorem specialShear_linear (A:K→Fin 10→K) (t:K) :
    ((specialShear A)ᵀ*ᵥlinearCoeffs A t) 0 = A t 6 := by
  simp [specialShear,linearCoeffs,Matrix.mulVec,dotProduct,Fin.sum_univ_three]
end Green68FixedTSpecial
end

section
/- Copied from Green68PencilFixedTSpecialBlock.lean (private @eetswa7 AI-assisted research; original attribution below). -/
/-! Credit @eetswa7 (AI-assisted, matrix_diagonal_bridge). -/
open Matrix Finset MvPolynomial Green68PencilSimple Green68PencilCapTransport Green68PencilDetTransport
open Green68QuadraticPencilExtract Green68PencilNormalizedModel Green68PencilCapLabelDichotomy
open Green68PencilSwap Green68FixedTSpecial
namespace Green68PencilFixedTSpecialBlock
theorem normalizedT_special_dichotomy (p:ℕ) [Fact p.Prime] (hp:3<p)
    (B:Finset (Fin 4→ZMod p)) (hB:B.Nonempty)
    (cap:∀ T⊆B,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p)))
    (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p))
    (hP:P.totalDegree≤2) (hQ:Q.totalDegree≤3)
    (A:ZMod p→Fin 10→ZMod p)
    (hrep:∀ t r u v,r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform A t r u v+2*A t 6*r+2*A t 7*u+2*A t 8*v+A t 9)
    (hz:∀ x∈B,x 0*x 1^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q=0)
    (hl:∀ x∈B,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,
      let y:=x+s•v
      y 0*y 1^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q≠0)
    (hs:∀ x∈B,¬IsSquare (toCoeff A (x 1)).border)
    (hd:∀ x∈B,(qmat A (x 1)).det≠0) :
    ∃ (V:Finset (Fin 4→ZMod p)) (G:MvPolynomial (Fin 4) (ZMod p)),
      V.card=B.card ∧ (∀ T⊆V,T.card=3→¬Collinear (ZMod p) (T:Set (Fin 4→ZMod p))) ∧
      G≠0 ∧ G.totalDegree≤3 ∧ (∀ y∈V,eval y G=0) ∧
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,eval (y+s•v) G≠0) ∧
      (∃ (N M:Mat (ZMod p)) (l:ZMod p→Fin 3→ZMod p) (k:ZMod p→ZMod p),
       (∀ x,eval x G=model N M l k x) ∧
       (∀ y∈V,(N+y 0•M).det≠0) ∧
       (∀ y∈V,¬IsSquare (borderMat (N+y 0•M) (l (y 0)) (k (y 0))).det) ∧
       ((G.degreeOf 1≤1 ∧ N.IsSymm ∧ M.IsSymm ∧ N 0 0=0 ∧ M 0 0=0 ∧ (∀ j,j≠0→M 0 j=0 ∧ M j 0=0) ∧ (∃ d:ZMod p,∀ t,2*l t 0=t^2+d) ∧ (∃ e f:ZMod p,∀ t,k t=e+f*t)) ∨ (N.IsSymm ∧ M.IsSymm ∧ N 0 0≠0 ∧ M 0 0=0 ∧
         (∀ j,j≠0→N 0 j=0 ∧ N j 0=0 ∧ M 0 j=0 ∧ M j 0=0) ∧
         (∃ d:ZMod p,∀ t,2*l t 0=t^2+d) ∧ (∃ e f:ZMod p,∀ t,k t=e+f*t)))) := by
  have h2:(2:ZMod p)≠0 := by
    intro h
    have hh : ((2:ℕ):ZMod p)=0:=by exact_mod_cast h
    have hle:=Nat.le_of_dvd (by decide : 0<2) ((ZMod.natCast_eq_zero_iff 2 p).1 hh)
    omega
  obtain ⟨W,hcardW,hcapW,hmemW⟩:=swap_cap B cap
  have hwpos:0<W.card := by
    rw [hcardW]
    exact card_pos.mpr hB
  have hW:W.Nonempty := card_pos.mp hwpos
  let N:=qmat A 0
  let M:=qmat A 1-qmat A 0
  let l:=linearCoeffs A
  let k:=fun r=>A r 9
  have hmat : ∀ r,qmat A r=N+r•M := fixed_t_qmat_pencil P Q A h2 hrep
  have hdet:∀ x∈W,(N+x 0•M).det≠0 := by
    intro x hx
    rw [←hmat]
    have he:=hd (swap01 x) (hmemW x hx)
    simpa [swap01_coord] using he
  have hns:∀ x∈W,¬IsSquare (borderMat (N+x 0•M) (l (x 0)) (k (x 0))).det := by
    intro x hx
    rw [←hmat]
    change ¬IsSquare (borderMat (qmat A (x 0)) ![A (x 0) 6,A (x 0) 7,A (x 0) 8] (A (x 0) 9)).det
    rw [borderMat_coeff]
    have he:=hs (swap01 x) (hmemW x hx)
    simpa [swap01_coord] using he
  have heval : ∀ x:Fin 4→ZMod p, eval x (normalizedT P Q)=
      (swap01 x) 0*(swap01 x) 1^2+(swap01 x) 1*eval ![(swap01 x) 2,(swap01 x) 3] P+eval ![(swap01 x) 0,(swap01 x) 2,(swap01 x) 3] Q := by
    intro x
    rw [normalizedT_eval,swap01_coord] <;> rfl
  have hz':∀ x∈W,eval x (normalizedT P Q)=0 := by
    intro x hx
    rw [heval]
    exact hz (swap01 x) (hmemW x hx)
  have hl':∀ x∈W,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,eval (x+s•v) (normalizedT P Q)≠0 := by
    intro x hx v hv
    have hswap : swap01 v≠0 := by
      intro h
      apply hv
      rw [←swap01_invol v,h,swap01_zero]
    obtain ⟨s,hs⟩:=hl (swap01 x) (hmemW x hx) (swap01 v) hswap
    refine ⟨s,?_⟩
    rw [heval,swap01_line]
    exact hs
  have hcoeff:=fixed_t_coefficients_special P Q A h2 hrep
  let S:Mat (ZMod p):=if A 0 0=0 then 1 else specialShear A
  have hS:S.det≠0 := by
    dsimp [S]
    split
    · simp
    · rw [specialShear_det]
      exact one_ne_zero
  obtain ⟨V,hcard,hcap,hzG,hlG,hmem⟩:=cap_pullback_label S hS (normalizedT P Q) W hcapW hz' hl'
  let G:=pullback S (normalizedT P Q)
  let N':=Sᵀ*N*S
  let M':=Sᵀ*M*S
  let l':=fun r=>Sᵀ*ᵥl r
  have hGdeg:G.totalDegree≤3 := (pullback_degree S _).trans (normalizedT_degree P Q hP hQ)
  have hm : ∀ x,eval x G=model N' M' l' k x := by
    intro x
    change eval x (pullback S (normalizedT P Q))=_
    rw [pullback_eval,normalizedT_model P Q A h2 hrep,model_transform]
  have hGne:G≠0 := by
    intro h
    have hpos:0<V.card := by rw [hcard]; exact card_pos.mpr hW
    obtain ⟨y,hy⟩:=card_pos.mp hpos
    have hdirection : (![1,0,0,0] : Fin 4→ZMod p)≠0 := by
      intro he
      have hc := congrFun he (0:Fin 4)
      simpa using hc
    obtain ⟨s,hs⟩:=hlG y hy _ hdirection
    change eval (y+s•![1,0,0,0]) G≠0 at hs
    rw [h] at hs
    simp at hs
  have hfull : ∀ y∈V,(N'+y 0•M').det≠0 := by
    intro y hy
    dsimp only [N',M']
    rw [←Green68RegularNilpotentPencil.congr_add_smul,det_congr]
    exact mul_ne_zero (pow_ne_zero 2 hS) (hdet (lift S y) (hmem y hy))
  have hns' : ∀ y∈V,¬IsSquare (borderMat (N'+y 0•M') (l' (y 0)) (k (y 0))).det := by
    intro y hy
    dsimp only [N',M',l']
    rw [←Green68RegularNilpotentPencil.congr_add_smul,border_det_congr,square_mul_iff _ _ hS]
    exact hns (lift S y) (hmem y hy)
  have hNs:N'.IsSymm := by
    change (Sᵀ*qmat A 0*S)ᵀ=Sᵀ*qmat A 0*S
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,(qmat_symm A 0).eq,Matrix.mul_assoc]
  have hMs:M'.IsSymm := by
    change (Sᵀ*(qmat A 1-qmat A 0)*S)ᵀ=Sᵀ*(qmat A 1-qmat A 0)*S
    rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,(difference_symm A).eq,Matrix.mul_assoc]
  have hk : ∃ e f:ZMod p,∀ t,k t=e+f*t := by
    refine ⟨eval ![0,0,0] Q,eval ![0,0] P,?_⟩
    intro t
    have ht:=hrep t 0 0 0
    simp [qform] at ht
    dsimp [k]
    linear_combination -ht
  refine ⟨V,G,hcard.trans hcardW,hcap,hGne,hGdeg,hzG,hlG,N',M',l',k,hm,hfull,hns',?_⟩
  by_cases ha:A 0 0=0
  · left
    have hunit:S=1:=if_pos ha
    have hN:N' 0 0=0 := by simp [N',N,hunit,qmat,ha]
    have hM:M' 0 0=0 := by simp [M',M,hunit,qmat,(hcoeff 1).1]
    refine ⟨?_,hNs,hMs,hN,hM,?_,⟨2*A 0 6,?_⟩,hk⟩
    · apply Green68PencilAffineDegree.affine_eval_degreeOf p hp G hGdeg
      intro x
      simp only [hm]
      exact model_linear _ _ _ _ hN hM x
    · intro j hj
      fin_cases j
      · exact False.elim (hj rfl)
      · simp [M',M,hunit,qmat,(hcoeff 1).2.1]
      · simp [M',M,hunit,qmat,(hcoeff 1).2.2.1]
    · intro t
      have hL:l' t 0=A t 6 := by simp [l',l,hunit,linearCoeffs]
      rw [hL]
      exact (hcoeff t).2.2.2
  · right
    have hshear:S=specialShear A:=if_neg ha
    have hzero:=specialShear_matrix A ha 0 (hcoeff 0).1 (hcoeff 0).2.1 (hcoeff 0).2.2.1
    have hone:=specialShear_matrix A ha 1 (hcoeff 1).1 (hcoeff 1).2.1 (hcoeff 1).2.2.1
    have hN : N'=(specialShear A)ᵀ*qmat A 0*(specialShear A) := by simp [N',N,hshear]
    have hM : M'=(specialShear A)ᵀ*qmat A 1*(specialShear A)-N' := by
      simp [M',M,hshear,N',N,Matrix.mul_sub,Matrix.sub_mul]
    refine ⟨hNs,hMs,?_,?_,?_,⟨2*A 0 6,?_⟩,hk⟩
    · rw [hN,hzero.1]
      exact ha
    · rw [hM,Matrix.sub_apply,hN,hone.1,hzero.1,sub_self]
    · intro j hj
      obtain ⟨hz01,hz10⟩:=hzero.2 j hj
      obtain ⟨ho01,ho10⟩:=hone.2 j hj
      simp [hM,hN,Matrix.sub_apply,hz01,hz10,ho01,ho10]
    · intro t
      have hL:l' t 0=A t 6 := by
        change (Sᵀ*ᵥlinearCoeffs A t) 0=_
        rw [hshear,specialShear_linear]
      rw [hL]
      exact (hcoeff t).2.2.2
end Green68PencilFixedTSpecialBlock
end

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
open Finset Matrix MvPolynomial Green68PencilSimple Green68PencilCapTransport
open Green68PencilDetTransport Green68PencilFixedTSpecialBlock Green68QuadraticPencilExtract
open scoped Classical

/-- Specialized coordinate-linear fixed-t pencil: the slope has a fixed
radical and the scalar linear coefficient is t²+d, the constant affine. -/
def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (G:MvPolynomial (Fin 4) (ZMod p)),G≠0→G.totalDegree≤3→G.degreeOf 1≤1 →
    (∀ y∈V,eval y G=0) →
    (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,eval (y+s•v) G≠0) →
    ∀ (N M:Matrix (Fin 3) (Fin 3) (ZMod p)) (l:ZMod p→Fin 3→ZMod p) (k:ZMod p→ZMod p),
      (∀ x,eval x G=model N M l k x) →
      (∀ y∈V,(N+y 0•M).det≠0) →
      (∀ y∈V,¬IsSquare (borderMat (N+y 0•M) (l (y 0)) (k (y 0))).det) →
      N.IsSymm → M.IsSymm → N 0 0=0 → M 0 0=0 →
      (∀ j,j≠0→M 0 j=0 ∧ M j 0=0) →
      (∃ d:ZMod p,∀ t,2*l t 0=t^2+d) → (∃ e f:ZMod p,∀ t,k t=e+f*t) →
      (V.card:ℝ)≤C*(p:ℝ)^(2+ε)

/-- Constant scalar pivot with the distinctive t²+d linear coefficient
and affine constant; the binary residual is a symmetric affine pencil. -/
def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (G:MvPolynomial (Fin 4) (ZMod p)),G≠0→G.totalDegree≤3 →
    (∀ y∈V,eval y G=0) →
    (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,eval (y+s•v) G≠0) →
    ∀ (N M:Matrix (Fin 3) (Fin 3) (ZMod p)) (l:ZMod p→Fin 3→ZMod p) (k:ZMod p→ZMod p),
      (∀ x,eval x G=model N M l k x) →
      (∀ y∈V,(N+y 0•M).det≠0) →
      (∀ y∈V,¬IsSquare (borderMat (N+y 0•M) (l (y 0)) (k (y 0))).det) →
      N.IsSymm → M.IsSymm → N 0 0≠0 → M 0 0=0 →
      (∀ j,j≠0→N 0 j=0 ∧ N j 0=0 ∧ M 0 j=0 ∧ M j 0=0) →
      (∃ d:ZMod p,∀ t,2*l t 0=t^2+d) → (∃ e f:ZMod p,∀ t,k t=e+f*t) →
      (V.card:ℝ)≤C*(p:ℝ)^(2+ε)

theorem main : H1 → H2 → OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  classical
  intro h1 h2 ε he
  obtain ⟨C1,hC1⟩:=h1 ε he
  obtain ⟨C2,hC2⟩:=h2 ε he
  let D:=max 0 (max C1 C2)
  have hD:0≤D:=le_max_left _ _
  have hD1:C1≤D:=(le_max_left _ _).trans (le_max_right _ _)
  have hD2:C2≤D:=(le_max_right _ _).trans (le_max_right _ _)
  refine ⟨D,?_⟩
  intro p hp hp3 B cap P Q hP hQ model0 A hrep hz hl hs hd
  by_cases hB:B.Nonempty
  · have hr : ∀ t r u v,r*t^2+t*eval ![u,v] P+eval ![r,u,v] Q =
        qform A t r u v+2*A t 6*r+2*A t 7*u+2*A t 8*v+A t 9 := by
      intro t r u v
      have hh := hrep t r u v
      simpa [model0,qform] using hh
    have hz' : ∀ x∈B,x 0*x 1^2+x 1*eval ![x 2,x 3] P+eval ![x 0,x 2,x 3] Q=0 := hz
    have hl' : ∀ x∈B,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,
      let y:=x+s•v
      y 0*y 1^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q≠0 := hl
    have hs' : ∀ x∈B,¬IsSquare (toCoeff A (x 1)).border := hs
    have hd' : ∀ x∈B,(qmat A (x 1)).det≠0 := hd
    obtain ⟨V,G,hcard,hcap,hGne,hGdeg,hzG,hlG,N,M,l,k,hm,hdm,hsn,hcase⟩ :=
      normalizedT_special_dichotomy p hp3 B hB cap P Q hP.le hQ A hr hz' hl' hs' hd'
    have hnonneg:0≤(p:ℝ)^(2+ε):=by positivity
    rcases hcase with ⟨hlin,hNs,hMs,hN,hM,hcross,hL,hk⟩|⟨hNs,hMs,hN,hM,hcross,hL,hk⟩
    · have hh:=hC1 p hp3 V hcap G hGne hGdeg hlin hzG hlG N M l k hm hdm hsn hNs hMs hN hM hcross hL hk
      rw [←hcard]
      exact hh.trans (mul_le_mul_of_nonneg_right hD1 hnonneg)
    · have hh:=hC2 p hp3 V hcap G hGne hGdeg hzG hlG N M l k hm hdm hsn hNs hMs hN hM hcross hL hk
      rw [←hcard]
      exact hh.trans (mul_le_mul_of_nonneg_right hD2 hnonneg)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
    simp only [card_empty,Nat.cast_zero]
    positivity
end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1
