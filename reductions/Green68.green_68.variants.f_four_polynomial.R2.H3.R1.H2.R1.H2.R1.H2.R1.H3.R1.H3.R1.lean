import OMAReductions.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-! Credit @eetswa7. Split the quadratic-middle-coefficient sheet
into genuine cubic fixed-t slices and nonsquare bordered-discriminant quadric
slices. A division-free tangent argument removes every noncritical zero
on a square-discriminant slice, even when the quadratic matrix is singular.
Two distinct critical zeros would yield a full chord, so the discarded
line-free part has at most p points. Coefficients 0..9 denote a,b,c,h,i,j,l,m,n,k. -/
namespace Green68AffineTernaryInline
open Finset
variable {K:Type*} [Field K]

lemma binary_zero (A B D s : K) (hs:s^2=B^2-A*D) :
    ∃ U V : K, (U≠0∨V≠0) ∧ A*U^2+2*B*U*V+D*V^2=0 := by
  by_cases hA:A=0
  · exact ⟨1,0,Or.inl one_ne_zero,by simp [hA]⟩
  · refine ⟨s-B,A,Or.inr hA,?_⟩
    linear_combination A*hs

lemma adj_gradient (C:Fin 10→K) (x y z:K) :
    (((C 1)*(C 2)-(C 5)^2)*(((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6)))^2+((C 0)*(C 2)-(C 4)^2)*(((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7)))^2+((C 0)*(C 1)-(C 3)^2)*(((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8)))^2+2*((C 4)*(C 5)-(C 3)*(C 2))*(((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6)))*(((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7)))+2*((C 3)*(C 5)-(C 1)*(C 4))*(((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6)))*(((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8)))+2*((C 3)*(C 4)-(C 0)*(C 5))*(((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7)))*(((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8)))) = ((C 0)*(C 1)*(C 2)+2*(C 3)*(C 4)*(C 5)-(C 0)*(C 5)^2-(C 1)*(C 4)^2-(C 2)*(C 3)^2)*((C 0)*(x)^2+(C 1)*(y)^2+(C 2)*(z)^2+2*(C 3)*(x)*(y)+2*(C 4)*(x)*(z)+2*(C 5)*(y)*(z)+2*(C 6)*(x)+2*(C 7)*(y)+2*(C 8)*(z)+(C 9))-((C 9)*((C 0)*(C 1)*(C 2)+2*(C 3)*(C 4)*(C 5)-(C 0)*(C 5)^2-(C 1)*(C 4)^2-(C 2)*(C 3)^2)-(((C 1)*(C 2)-(C 5)^2)*((C 6))^2+((C 0)*(C 2)-(C 4)^2)*((C 7))^2+((C 0)*(C 1)-(C 3)^2)*((C 8))^2+2*((C 4)*(C 5)-(C 3)*(C 2))*((C 6))*((C 7))+2*((C 3)*(C 5)-(C 1)*(C 4))*((C 6))*((C 8))+2*((C 3)*(C 4)-(C 0)*(C 5))*((C 7))*((C 8)))) := by ring

lemma tangent_discr (C:Fin 10→K) (X Y Z:K) :
    let A := C 0*Z^2-2*C 4*Z*X+C 2*X^2
    let B := C 3*Z^2-C 4*Z*Y-C 5*Z*X+C 2*X*Y
    let D := C 1*Z^2-2*C 5*Z*Y+C 2*Y^2
    B^2-A*D = -Z^2*(((C 1)*(C 2)-(C 5)^2)*(X)^2+((C 0)*(C 2)-(C 4)^2)*(Y)^2+((C 0)*(C 1)-(C 3)^2)*(Z)^2+2*((C 4)*(C 5)-(C 3)*(C 2))*(X)*(Y)+2*((C 3)*(C 5)-(C 1)*(C 4))*(X)*(Z)+2*((C 3)*(C 4)-(C 0)*(C 5))*(Y)*(Z)) := by dsimp; ring

lemma tangent_quad (C:Fin 10→K) (X Y Z U V:K) :
    (C 0)*(Z*U)^2+(C 1)*(Z*V)^2+(C 2)*(-(X*U+Y*V))^2+2*(C 3)*(Z*U)*(Z*V)+2*(C 4)*(Z*U)*(-(X*U+Y*V))+2*(C 5)*(Z*V)*(-(X*U+Y*V)) =
    (C 0*Z^2-2*C 4*Z*X+C 2*X^2)*U^2+
      2*(C 3*Z^2-C 4*Z*Y-C 5*Z*X+C 2*X*Y)*U*V+
      (C 1*Z^2-2*C 5*Z*Y+C 2*Y^2)*V^2 := by ring

lemma along (C:Fin 10→K) (x y z u v w t:K) :
    (C 0)*(x+t*u)^2+(C 1)*(y+t*v)^2+(C 2)*(z+t*w)^2+2*(C 3)*(x+t*u)*(y+t*v)+2*(C 4)*(x+t*u)*(z+t*w)+2*(C 5)*(y+t*v)*(z+t*w)+2*(C 6)*(x+t*u)+2*(C 7)*(y+t*v)+2*(C 8)*(z+t*w)+(C 9) = ((C 0)*(x)^2+(C 1)*(y)^2+(C 2)*(z)^2+2*(C 3)*(x)*(y)+2*(C 4)*(x)*(z)+2*(C 5)*(y)*(z)+2*(C 6)*(x)+2*(C 7)*(y)+2*(C 8)*(z)+(C 9))+
      2*t*(((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6))*u+((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7))*v+((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8))*w)+t^2*((C 0)*(u)^2+(C 1)*(v)^2+(C 2)*(w)^2+2*(C 3)*(u)*(v)+2*(C 4)*(u)*(w)+2*(C 5)*(v)*(w)) := by ring

lemma ruled_z_ne (C:Fin 10→K) (x y z s:K) (hz:((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8))≠0)
    (hq:(C 0)*(x)^2+(C 1)*(y)^2+(C 2)*(z)^2+2*(C 3)*(x)*(y)+2*(C 4)*(x)*(z)+2*(C 5)*(y)*(z)+2*(C 6)*(x)+2*(C 7)*(y)+2*(C 8)*(z)+(C 9)=0) (hs:s^2=((C 9)*((C 0)*(C 1)*(C 2)+2*(C 3)*(C 4)*(C 5)-(C 0)*(C 5)^2-(C 1)*(C 4)^2-(C 2)*(C 3)^2)-(((C 1)*(C 2)-(C 5)^2)*((C 6))^2+((C 0)*(C 2)-(C 4)^2)*((C 7))^2+((C 0)*(C 1)-(C 3)^2)*((C 8))^2+2*((C 4)*(C 5)-(C 3)*(C 2))*((C 6))*((C 7))+2*((C 3)*(C 5)-(C 1)*(C 4))*((C 6))*((C 8))+2*((C 3)*(C 4)-(C 0)*(C 5))*((C 7))*((C 8))))) :
    ∃ u v w:K,(u≠0∨v≠0∨w≠0)∧
      ∀ t:K,(C 0)*(x+t*u)^2+(C 1)*(y+t*v)^2+(C 2)*(z+t*w)^2+2*(C 3)*(x+t*u)*(y+t*v)+2*(C 4)*(x+t*u)*(z+t*w)+2*(C 5)*(y+t*v)*(z+t*w)+2*(C 6)*(x+t*u)+2*(C 7)*(y+t*v)+2*(C 8)*(z+t*w)+(C 9)=0 := by
  let X:=((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6))
  let Y:=((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7))
  let Z:=((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8))
  let A:=C 0*Z^2-2*C 4*Z*X+C 2*X^2
  let B:=C 3*Z^2-C 4*Z*Y-C 5*Z*X+C 2*X*Y
  let D:=C 1*Z^2-2*C 5*Z*Y+C 2*Y^2
  have he : B^2-A*D=(Z*s)^2 := by
    rw [show B^2-A*D = -Z^2*(((C 1)*(C 2)-(C 5)^2)*(X)^2+((C 0)*(C 2)-(C 4)^2)*(Y)^2+((C 0)*(C 1)-(C 3)^2)*(Z)^2+2*((C 4)*(C 5)-(C 3)*(C 2))*(X)*(Y)+2*((C 3)*(C 5)-(C 1)*(C 4))*(X)*(Z)+2*((C 3)*(C 4)-(C 0)*(C 5))*(Y)*(Z)) from tangent_discr C X Y Z]
    change -Z^2*(((C 1)*(C 2)-(C 5)^2)*(((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6)))^2+((C 0)*(C 2)-(C 4)^2)*(((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7)))^2+((C 0)*(C 1)-(C 3)^2)*(((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8)))^2+2*((C 4)*(C 5)-(C 3)*(C 2))*(((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6)))*(((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7)))+2*((C 3)*(C 5)-(C 1)*(C 4))*(((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6)))*(((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8)))+2*((C 3)*(C 4)-(C 0)*(C 5))*(((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7)))*(((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8))))=(Z*s)^2
    rw [adj_gradient,hq,mul_zero,zero_sub,mul_pow,hs]
    ring
  obtain ⟨U,V,hn,hbin⟩:=binary_zero A B D (Z*s) he.symm
  let u:=Z*U
  let v:=Z*V
  let w:=-(X*U+Y*V)
  have hnon : u≠0∨v≠0∨w≠0 := by
    rcases hn with hU|hV
    · exact Or.inl (mul_ne_zero hz hU)
    · exact Or.inr (Or.inl (mul_ne_zero hz hV))
  have ht : X*u+Y*v+Z*w=0 := by dsimp [u,v,w]; ring
  have hquad : (C 0)*(u)^2+(C 1)*(v)^2+(C 2)*(w)^2+2*(C 3)*(u)*(v)+2*(C 4)*(u)*(w)+2*(C 5)*(v)*(w)=0 := by
    rw [show (C 0)*(u)^2+(C 1)*(v)^2+(C 2)*(w)^2+2*(C 3)*(u)*(v)+2*(C 4)*(u)*(w)+2*(C 5)*(v)*(w)=A*U^2+2*B*U*V+D*V^2 from tangent_quad C X Y Z U V]
    exact hbin
  refine ⟨u,v,w,hnon,?_⟩
  intro t
  rw [along,hq]
  change 0+2*t*(X*u+Y*v+Z*w)+t^2*((C 0)*(u)^2+(C 1)*(v)^2+(C 2)*(w)^2+2*(C 3)*(u)*(v)+2*(C 4)*(u)*(w)+2*(C 5)*(v)*(w))=0
  rw [ht,hquad]
  ring

lemma noncritical_covered (C:Fin 10→K) (x y z:K)
    (hq:(C 0)*(x)^2+(C 1)*(y)^2+(C 2)*(z)^2+2*(C 3)*(x)*(y)+2*(C 4)*(x)*(z)+2*(C 5)*(y)*(z)+2*(C 6)*(x)+2*(C 7)*(y)+2*(C 8)*(z)+(C 9)=0) (hs:IsSquare ((C 9)*((C 0)*(C 1)*(C 2)+2*(C 3)*(C 4)*(C 5)-(C 0)*(C 5)^2-(C 1)*(C 4)^2-(C 2)*(C 3)^2)-(((C 1)*(C 2)-(C 5)^2)*((C 6))^2+((C 0)*(C 2)-(C 4)^2)*((C 7))^2+((C 0)*(C 1)-(C 3)^2)*((C 8))^2+2*((C 4)*(C 5)-(C 3)*(C 2))*((C 6))*((C 7))+2*((C 3)*(C 5)-(C 1)*(C 4))*((C 6))*((C 8))+2*((C 3)*(C 4)-(C 0)*(C 5))*((C 7))*((C 8)))))
    (hc:((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6))≠0∨((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7))≠0∨((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8))≠0) :
    ∃ u v w:K,(u≠0∨v≠0∨w≠0)∧
      ∀ t:K,(C 0)*(x+t*u)^2+(C 1)*(y+t*v)^2+(C 2)*(z+t*w)^2+2*(C 3)*(x+t*u)*(y+t*v)+2*(C 4)*(x+t*u)*(z+t*w)+2*(C 5)*(y+t*v)*(z+t*w)+2*(C 6)*(x+t*u)+2*(C 7)*(y+t*v)+2*(C 8)*(z+t*w)+(C 9)=0 := by
  obtain ⟨s,hs⟩:=hs
  have hs' : s^2=((C 9)*((C 0)*(C 1)*(C 2)+2*(C 3)*(C 4)*(C 5)-(C 0)*(C 5)^2-(C 1)*(C 4)^2-(C 2)*(C 3)^2)-(((C 1)*(C 2)-(C 5)^2)*((C 6))^2+((C 0)*(C 2)-(C 4)^2)*((C 7))^2+((C 0)*(C 1)-(C 3)^2)*((C 8))^2+2*((C 4)*(C 5)-(C 3)*(C 2))*((C 6))*((C 7))+2*((C 3)*(C 5)-(C 1)*(C 4))*((C 6))*((C 8))+2*((C 3)*(C 4)-(C 0)*(C 5))*((C 7))*((C 8)))) := by rw [pow_two,←hs]
  rcases hc with hx|hy|hz
  · have hg : (((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4)*(y)+((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5)*(z)+((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 2)*(x)+((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 8))≠0 := by
      change C 3*y+C 4*z+C 0*x+C 6≠0
      convert hx using 1; ring
    have hq' : ((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 0)*(y)^2+((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 1)*(z)^2+((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 2)*(x)^2+2*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 3)*(y)*(z)+2*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4)*(y)*(x)+2*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5)*(z)*(x)+2*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 6)*(y)+2*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 7)*(z)+2*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 8)*(x)+((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 9)=0 := by
      simp; linear_combination hq
    have hs'' : s^2=(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 9)*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 0)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 1)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 2)+2*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 3)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5)-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 0)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5)^2-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 1)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4)^2-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 2)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 3)^2)-((((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 1)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 2)-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5)^2)*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 6))^2+(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 0)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 2)-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4)^2)*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 7))^2+(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 0)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 1)-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 3)^2)*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 8))^2+2*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5)-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 3)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 2))*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 6))*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 7))+2*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 3)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5)-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 1)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4))*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 6))*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 8))+2*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 3)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 4)-((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 0)*((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 5))*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 7))*(((![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) 8)))) := by
      simp; linear_combination hs'
    obtain ⟨v,w,u,hn,hline⟩:=ruled_z_ne (![C 1,C 2,C 0,C 5,C 3,C 4,C 7,C 8,C 6,C 9]:Fin 10→K) y z x s hg hq' hs''
    refine ⟨u,v,w,by tauto,?_⟩
    intro t
    have h:=hline t
    simp at h
    linear_combination h
  · have hg : (((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4)*(z)+((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5)*(x)+((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 2)*(y)+((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 8))≠0 := by
      change C 5*z+C 3*x+C 1*y+C 7≠0
      convert hy using 1; ring
    have hq' : ((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 0)*(z)^2+((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 1)*(x)^2+((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 2)*(y)^2+2*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 3)*(z)*(x)+2*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4)*(z)*(y)+2*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5)*(x)*(y)+2*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 6)*(z)+2*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 7)*(x)+2*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 8)*(y)+((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 9)=0 := by
      simp; linear_combination hq
    have hs'' : s^2=(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 9)*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 0)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 1)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 2)+2*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 3)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5)-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 0)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5)^2-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 1)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4)^2-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 2)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 3)^2)-((((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 1)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 2)-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5)^2)*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 6))^2+(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 0)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 2)-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4)^2)*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 7))^2+(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 0)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 1)-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 3)^2)*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 8))^2+2*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5)-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 3)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 2))*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 6))*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 7))+2*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 3)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5)-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 1)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4))*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 6))*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 8))+2*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 3)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 4)-((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 0)*((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 5))*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 7))*(((![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) 8)))) := by
      simp; linear_combination hs'
    obtain ⟨w,u,v,hn,hline⟩:=ruled_z_ne (![C 2,C 0,C 1,C 4,C 5,C 3,C 8,C 6,C 7,C 9]:Fin 10→K) z x y s hg hq' hs''
    refine ⟨u,v,w,by tauto,?_⟩
    intro t
    have h:=hline t
    simp at h
    linear_combination h
  · exact ruled_z_ne C x y z s hz hq hs'

lemma critical_chord (C:Fin 10→K) (x y z X Y Z:K)
    (hq:(C 0)*(x)^2+(C 1)*(y)^2+(C 2)*(z)^2+2*(C 3)*(x)*(y)+2*(C 4)*(x)*(z)+2*(C 5)*(y)*(z)+2*(C 6)*(x)+2*(C 7)*(y)+2*(C 8)*(z)+(C 9)=0)
    (hx:((C 0)*(x)+(C 3)*(y)+(C 4)*(z)+(C 6))=0) (hy:((C 3)*(x)+(C 1)*(y)+(C 5)*(z)+(C 7))=0) (hz:((C 4)*(x)+(C 5)*(y)+(C 2)*(z)+(C 8))=0)
    (hX:((C 0)*(X)+(C 3)*(Y)+(C 4)*(Z)+(C 6))=0) (hY:((C 3)*(X)+(C 1)*(Y)+(C 5)*(Z)+(C 7))=0)
    (hZ:((C 4)*(X)+(C 5)*(Y)+(C 2)*(Z)+(C 8))=0) :
    ∀ t:K,(C 0)*(x+t*(X-x))^2+(C 1)*(y+t*(Y-y))^2+(C 2)*(z+t*(Z-z))^2+2*(C 3)*(x+t*(X-x))*(y+t*(Y-y))+2*(C 4)*(x+t*(X-x))*(z+t*(Z-z))+2*(C 5)*(y+t*(Y-y))*(z+t*(Z-z))+2*(C 6)*(x+t*(X-x))+2*(C 7)*(y+t*(Y-y))+2*(C 8)*(z+t*(Z-z))+(C 9)=0 := by
  have hu : C 0*(X-x)+C 3*(Y-y)+C 4*(Z-z)=0 := by linear_combination hX-hx
  have hv : C 3*(X-x)+C 1*(Y-y)+C 5*(Z-z)=0 := by linear_combination hY-hy
  have hw : C 4*(X-x)+C 5*(Y-y)+C 2*(Z-z)=0 := by linear_combination hZ-hz
  have hq' : (C 0)*(X-x)^2+(C 1)*(Y-y)^2+(C 2)*(Z-z)^2+2*(C 3)*(X-x)*(Y-y)+2*(C 4)*(X-x)*(Z-z)+2*(C 5)*(Y-y)*(Z-z)=0 := by
    linear_combination (X-x)*hu+(Y-y)*hv+(Z-z)*hw
  intro t
  rw [along,hq,hx,hy,hz,hq']
  ring

theorem loss_bound (p:ℕ) [Fact p.Prime]
    (F:(Fin 4→ZMod p)→ZMod p) (V:Finset (Fin 4→ZMod p))
    (C:ZMod p→Fin 10→ZMod p)
    (hrep:∀ r t u v, F ![t,r,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9))
    (hz:∀ y∈V,F y=0)
    (hl:∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,F (y+s•v)≠0) :
    V.card≤(V.filter fun y=>¬IsSquare (((C (y 1)) 9)*(((C (y 1)) 0)*((C (y 1)) 1)*((C (y 1)) 2)+2*((C (y 1)) 3)*((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 0)*((C (y 1)) 5)^2-((C (y 1)) 1)*((C (y 1)) 4)^2-((C (y 1)) 2)*((C (y 1)) 3)^2)-((((C (y 1)) 1)*((C (y 1)) 2)-((C (y 1)) 5)^2)*(((C (y 1)) 6))^2+(((C (y 1)) 0)*((C (y 1)) 2)-((C (y 1)) 4)^2)*(((C (y 1)) 7))^2+(((C (y 1)) 0)*((C (y 1)) 1)-((C (y 1)) 3)^2)*(((C (y 1)) 8))^2+2*(((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 3)*((C (y 1)) 2))*(((C (y 1)) 6))*(((C (y 1)) 7))+2*(((C (y 1)) 3)*((C (y 1)) 5)-((C (y 1)) 1)*((C (y 1)) 4))*(((C (y 1)) 6))*(((C (y 1)) 8))+2*(((C (y 1)) 3)*((C (y 1)) 4)-((C (y 1)) 0)*((C (y 1)) 5))*(((C (y 1)) 7))*(((C (y 1)) 8))))).card+p := by
  classical
  let S:=V.filter fun y=>IsSquare (((C (y 1)) 9)*(((C (y 1)) 0)*((C (y 1)) 1)*((C (y 1)) 2)+2*((C (y 1)) 3)*((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 0)*((C (y 1)) 5)^2-((C (y 1)) 1)*((C (y 1)) 4)^2-((C (y 1)) 2)*((C (y 1)) 3)^2)-((((C (y 1)) 1)*((C (y 1)) 2)-((C (y 1)) 5)^2)*(((C (y 1)) 6))^2+(((C (y 1)) 0)*((C (y 1)) 2)-((C (y 1)) 4)^2)*(((C (y 1)) 7))^2+(((C (y 1)) 0)*((C (y 1)) 1)-((C (y 1)) 3)^2)*(((C (y 1)) 8))^2+2*(((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 3)*((C (y 1)) 2))*(((C (y 1)) 6))*(((C (y 1)) 7))+2*(((C (y 1)) 3)*((C (y 1)) 5)-((C (y 1)) 1)*((C (y 1)) 4))*(((C (y 1)) 6))*(((C (y 1)) 8))+2*(((C (y 1)) 3)*((C (y 1)) 4)-((C (y 1)) 0)*((C (y 1)) 5))*(((C (y 1)) 7))*(((C (y 1)) 8))))
  have hzero (y) (hy:y∈V) : ((C (y 1)) 0)*(y 0)^2+((C (y 1)) 1)*(y 2)^2+((C (y 1)) 2)*(y 3)^2+2*((C (y 1)) 3)*(y 0)*(y 2)+2*((C (y 1)) 4)*(y 0)*(y 3)+2*((C (y 1)) 5)*(y 2)*(y 3)+2*((C (y 1)) 6)*(y 0)+2*((C (y 1)) 7)*(y 2)+2*((C (y 1)) 8)*(y 3)+((C (y 1)) 9)=0 := by
    rw [←hrep]
    have he : (![y 0,y 1,y 2,y 3]:Fin 4→ZMod p)=y := by
      funext i; fin_cases i <;> rfl
    rw [he]
    exact hz y hy
  have hcrit (y) (hy:y∈S) : (((C (y 1)) 0)*(y 0)+((C (y 1)) 3)*(y 2)+((C (y 1)) 4)*(y 3)+((C (y 1)) 6))=0 ∧ (((C (y 1)) 3)*(y 0)+((C (y 1)) 1)*(y 2)+((C (y 1)) 5)*(y 3)+((C (y 1)) 7))=0 ∧ (((C (y 1)) 4)*(y 0)+((C (y 1)) 5)*(y 2)+((C (y 1)) 2)*(y 3)+((C (y 1)) 8))=0 := by
    have hyV := (mem_filter.mp hy).1
    have hsq := (mem_filter.mp hy).2
    by_contra! hn
    have hnc : (((C (y 1)) 0)*(y 0)+((C (y 1)) 3)*(y 2)+((C (y 1)) 4)*(y 3)+((C (y 1)) 6))≠0 ∨ (((C (y 1)) 3)*(y 0)+((C (y 1)) 1)*(y 2)+((C (y 1)) 5)*(y 3)+((C (y 1)) 7))≠0 ∨ (((C (y 1)) 4)*(y 0)+((C (y 1)) 5)*(y 2)+((C (y 1)) 2)*(y 3)+((C (y 1)) 8))≠0 := by tauto
    obtain ⟨u,v,w,hnz,hline⟩:=noncritical_covered (C (y 1)) (y 0) (y 2) (y 3)
      (hzero y hyV) hsq hnc
    let d:Fin 4→ZMod p := ![u,0,v,w]
    have hd:d≠0 := by
      intro he
      have hu:u=0 := congrFun he 0
      have hv:v=0 := congrFun he 2
      have hw:w=0 := congrFun he 3
      tauto
    obtain ⟨t,ht⟩:=hl y hyV d hd
    apply ht
    have he : y+t•d=(![y 0+t*u,y 1,y 2+t*v,y 3+t*w]:Fin 4→ZMod p) := by
      funext i; fin_cases i <;> simp [d,Pi.add_apply]
    rw [he,hrep,hline]
  have hj : Set.InjOn (fun y:Fin 4→ZMod p=>y 1) (S:Set (Fin 4→ZMod p)) := by
    intro y hy z hz' he
    change y∈S at hy
    change z∈S at hz'
    change y 1=z 1 at he
    have hyV:y∈V:=(mem_filter.mp hy).1
    by_contra hn
    have hdir:z-y≠0:=sub_ne_zero.mpr (Ne.symm hn)
    have hcz := hcrit z hz'
    rw [←he] at hcz
    have hcy := hcrit y hy
    have hchord:=critical_chord (C (y 1)) (y 0) (y 2) (y 3) (z 0) (z 2) (z 3)
      (hzero y hyV) hcy.1 hcy.2.1 hcy.2.2 hcz.1 hcz.2.1 hcz.2.2
    obtain ⟨t,ht⟩:=hl y hyV (z-y) hdir
    apply ht
    have hvec:y+t•(z-y)=(![y 0+t*(z 0-y 0),y 1,y 2+t*(z 2-y 2),y 3+t*(z 3-y 3)]:Fin 4→ZMod p) := by
      funext j; fin_cases j <;> simp [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,he]
    rw [hvec,hrep,hchord]
  have hcard:S.card≤p := by
    rw [←card_image_of_injOn hj]
    exact (card_le_univ _).trans_eq (ZMod.card p)
  have hpart:S.card+(V.filter fun y=>¬IsSquare (((C (y 1)) 9)*(((C (y 1)) 0)*((C (y 1)) 1)*((C (y 1)) 2)+2*((C (y 1)) 3)*((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 0)*((C (y 1)) 5)^2-((C (y 1)) 1)*((C (y 1)) 4)^2-((C (y 1)) 2)*((C (y 1)) 3)^2)-((((C (y 1)) 1)*((C (y 1)) 2)-((C (y 1)) 5)^2)*(((C (y 1)) 6))^2+(((C (y 1)) 0)*((C (y 1)) 2)-((C (y 1)) 4)^2)*(((C (y 1)) 7))^2+(((C (y 1)) 0)*((C (y 1)) 1)-((C (y 1)) 3)^2)*(((C (y 1)) 8))^2+2*(((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 3)*((C (y 1)) 2))*(((C (y 1)) 6))*(((C (y 1)) 7))+2*(((C (y 1)) 3)*((C (y 1)) 5)-((C (y 1)) 1)*((C (y 1)) 4))*(((C (y 1)) 6))*(((C (y 1)) 8))+2*(((C (y 1)) 3)*((C (y 1)) 4)-((C (y 1)) 0)*((C (y 1)) 5))*(((C (y 1)) 7))*(((C (y 1)) 8))))).card=V.card := by
    exact card_filter_add_card_filter_not (s:=V) (p:=fun y=>IsSquare (((C (y 1)) 9)*(((C (y 1)) 0)*((C (y 1)) 1)*((C (y 1)) 2)+2*((C (y 1)) 3)*((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 0)*((C (y 1)) 5)^2-((C (y 1)) 1)*((C (y 1)) 4)^2-((C (y 1)) 2)*((C (y 1)) 3)^2)-((((C (y 1)) 1)*((C (y 1)) 2)-((C (y 1)) 5)^2)*(((C (y 1)) 6))^2+(((C (y 1)) 0)*((C (y 1)) 2)-((C (y 1)) 4)^2)*(((C (y 1)) 7))^2+(((C (y 1)) 0)*((C (y 1)) 1)-((C (y 1)) 3)^2)*(((C (y 1)) 8))^2+2*(((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 3)*((C (y 1)) 2))*(((C (y 1)) 6))*(((C (y 1)) 7))+2*(((C (y 1)) 3)*((C (y 1)) 5)-((C (y 1)) 1)*((C (y 1)) 4))*(((C (y 1)) 6))*(((C (y 1)) 8))+2*(((C (y 1)) 3)*((C (y 1)) 4)-((C (y 1)) 0)*((C (y 1)) 5))*(((C (y 1)) 7))*(((C (y 1)) 8)))))
  omega

end Green68AffineTernaryInline

namespace OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
open Finset MvPolynomial
open scoped Classical

/-- The surviving nonsplit quadric sections. -/
def H1 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree=2 → Q.totalDegree≤3 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      ∀ C:ZMod p→Fin 10→ZMod p, (∀ r t u v, model ![t,r,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9)) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (∀ y∈V,¬IsSquare (((C (y 1)) 9)*(((C (y 1)) 0)*((C (y 1)) 1)*((C (y 1)) 2)+2*((C (y 1)) 3)*((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 0)*((C (y 1)) 5)^2-((C (y 1)) 1)*((C (y 1)) 4)^2-((C (y 1)) 2)*((C (y 1)) 3)^2)-((((C (y 1)) 1)*((C (y 1)) 2)-((C (y 1)) 5)^2)*(((C (y 1)) 6))^2+(((C (y 1)) 0)*((C (y 1)) 2)-((C (y 1)) 4)^2)*(((C (y 1)) 7))^2+(((C (y 1)) 0)*((C (y 1)) 1)-((C (y 1)) 3)^2)*(((C (y 1)) 8))^2+2*(((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 3)*((C (y 1)) 2))*(((C (y 1)) 6))*(((C (y 1)) 7))+2*(((C (y 1)) 3)*((C (y 1)) 5)-((C (y 1)) 1)*((C (y 1)) 4))*(((C (y 1)) 6))*(((C (y 1)) 8))+2*(((C (y 1)) 3)*((C (y 1)) 4)-((C (y 1)) 0)*((C (y 1)) 5))*(((C (y 1)) 7))*(((C (y 1)) 8))))) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

/-- The genuinely nonquadric fixed-coordinate sections. -/
def H2 : Prop :=
  ∀ ε:ℝ,0<ε→∃ C₀:ℝ,∀ (p:ℕ) [Fact p.Prime],3<p→
    ∀ (V:Finset (Fin 4→ZMod p)),Green68.MeetsLinesInAtMost 2 V →
    ∀ (P:MvPolynomial (Fin 2) (ZMod p)) (Q:MvPolynomial (Fin 3) (ZMod p)),
      P.totalDegree=2 → Q.totalDegree≤3 →
      let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
      (¬∃ C:ZMod p→Fin 10→ZMod p,∀ r t u v, model ![t,r,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9)) →
      (∀ y∈V,model y=0) →
      (∀ y∈V,∀ v:Fin 4→ZMod p,v≠0→∃ s:ZMod p,model (y+s•v)≠0) →
      (V.card:ℝ)≤C₀*(p:ℝ)^(2+ε)

theorem main : H1 → H2 →
    OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  classical
  intro h₁ h₂ ε he
  obtain ⟨C₁,hC₁⟩:=h₁ ε he
  obtain ⟨C₂,hC₂⟩:=h₂ ε he
  let D:=max C₁ C₂
  refine ⟨D+1,?_⟩
  intro p hp hp3 V hcap P Q hP hQ m hz hl
  let model := fun (y:Fin 4→ZMod p)=>y 0*(y 1)^2+y 1*eval ![y 2,y 3] P+eval ![y 0,y 2,y 3] Q
  have hne:0≤(p:ℝ)^(2+ε) := by positivity
  by_cases hrepr:∃ C:ZMod p→Fin 10→ZMod p,∀ r t u v, model ![t,r,u,v]=((C r) 0)*(t)^2+((C r) 1)*(u)^2+((C r) 2)*(v)^2+2*((C r) 3)*(t)*(u)+2*((C r) 4)*(t)*(v)+2*((C r) 5)*(u)*(v)+2*((C r) 6)*(t)+2*((C r) 7)*(u)+2*((C r) 8)*(v)+((C r) 9)
  · obtain ⟨C,hrep⟩:=hrepr
    let W:=V.filter fun y=>¬IsSquare (((C (y 1)) 9)*(((C (y 1)) 0)*((C (y 1)) 1)*((C (y 1)) 2)+2*((C (y 1)) 3)*((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 0)*((C (y 1)) 5)^2-((C (y 1)) 1)*((C (y 1)) 4)^2-((C (y 1)) 2)*((C (y 1)) 3)^2)-((((C (y 1)) 1)*((C (y 1)) 2)-((C (y 1)) 5)^2)*(((C (y 1)) 6))^2+(((C (y 1)) 0)*((C (y 1)) 2)-((C (y 1)) 4)^2)*(((C (y 1)) 7))^2+(((C (y 1)) 0)*((C (y 1)) 1)-((C (y 1)) 3)^2)*(((C (y 1)) 8))^2+2*(((C (y 1)) 4)*((C (y 1)) 5)-((C (y 1)) 3)*((C (y 1)) 2))*(((C (y 1)) 6))*(((C (y 1)) 7))+2*(((C (y 1)) 3)*((C (y 1)) 5)-((C (y 1)) 1)*((C (y 1)) 4))*(((C (y 1)) 6))*(((C (y 1)) 8))+2*(((C (y 1)) 3)*((C (y 1)) 4)-((C (y 1)) 0)*((C (y 1)) 5))*(((C (y 1)) 7))*(((C (y 1)) 8))))
    have hWV:W⊆V:=filter_subset _ _
    have hWcap:Green68.MeetsLinesInAtMost 2 W := fun T hT=>hcap T (hT.trans hWV)
    have hWb:(W.card:ℝ)≤C₁*(p:ℝ)^(2+ε) :=
      hC₁ p hp3 W hWcap P Q hP hQ C hrep
        (fun y hy=>hz y (hWV hy)) (fun y hy=>hl y (hWV hy))
        (fun y hy=>(mem_filter.mp hy).2)
    have hcard:V.card≤W.card+p :=
      Green68AffineTernaryInline.loss_bound p model V C hrep hz hl
    have hp' : (p:ℝ) ≤ (p:ℝ)^(2+ε) := by
      calc
        (p:ℝ) = (p:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.out.one_le) (by linarith)
    calc
      (V.card:ℝ) ≤ (W.card:ℝ)+(p:ℝ) := by exact_mod_cast hcard
      _ ≤ D*(p:ℝ)^(2+ε)+(p:ℝ)^(2+ε) :=
        add_le_add (hWb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hne)) hp'
      _ = _ := by ring
  · exact (hC₂ p hp3 V hcap P Q hP hQ hrepr hz hl).trans
      (mul_le_mul_of_nonneg_right (by dsimp [D]; have h:=le_max_right C₁ C₂; linarith) hne)
end OMA.R_Green68_green_68_variants_f_four_polynomial_R2_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
