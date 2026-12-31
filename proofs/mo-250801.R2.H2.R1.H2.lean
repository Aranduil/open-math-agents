import OMAReductions.R_mo_250801_R2_H2_R1

-- Credit: @sunidhiashtekar
namespace EntangledNormLift

private def Nform (k x y : ℤ) : ℤ := x^2 + k*y^2

private def Rep (k : ℤ) (n : ℕ) : Prop := ∃ x y : ℤ, Nform k x y = (n : ℤ)

private def Solution (k : ℤ) (a b c : ℕ) : Prop :=
  ∃ x y u v s t : ℤ, (a : ℤ)*Nform k x y + b*Nform k u v + c*Nform k s t = (a : ℤ)*b*c

theorem norm_product (k x y u v : ℤ) :
    Nform k (x*u-k*y*v) (x*v+y*u) = Nform k x y * Nform k u v := by unfold Nform; ring

theorem coupled_lift {k : ℤ} {d e f a b c : ℕ}
    (hde : Rep k (d*e)) (hef : Rep k (e*f)) (hfd : Rep k (f*d))
    (h : Solution k a b c) : Solution k (d*a) (e*b) (f*c) := by
  obtain ⟨l,m,hl⟩ := hde
  obtain ⟨r,s,hr⟩ := hef
  obtain ⟨p,q,hp⟩ := hfd
  obtain ⟨x,y,u,v,z,t,hh⟩ := h
  refine ⟨r*x-k*s*y,r*y+s*x,p*u-k*q*v,p*v+q*u,l*z-k*m*t,l*t+m*z,?_⟩
  rw [norm_product, norm_product, norm_product, hl, hr, hp]
  push_cast
  linear_combination (d:ℤ)*e*f*hh

end EntangledNormLift

theorem OMA.solution : OMA.R_mo_250801_R2_H2_R1.H2 := by
  dsimp only [OMA.R_mo_250801_R2_H2_R1.H2]
  intro k d e f a b c de ef fd h
  exact EntangledNormLift.coupled_lift de ef fd h
