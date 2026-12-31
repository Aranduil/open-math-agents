import OMAReductions.R_mo_330240_R1_H2_R2

-- Credit: @PythonProgrammer77
-- Source: https://mathoverflow.net/questions/330240, Example 2

namespace OMA.R_mo_330240_R1_H2_R2_H1_R2

open Polynomial OMA.S_mo_330240
open OMA.R_mo_330240_R1_H2_R2 (vanish gen)

/-!
# A change of variables and a translation by one

Write U = x(x+1), T = xU, Z = (x+1)U. Translation by one swaps
T and Z, and fixes U. The key identity U³ = TZ implies the characteristic
equation Z⁴ = T⁴ + T²Z + TZ². In the expansion of Zⁿ in the basis
1, U, U² over the polynomials in T, the last coordinate is exactly A(n)(T).
Uniqueness of that coordinate follows from degrees modulo three.

Consequently the span problem asks which polynomials U² f(T) are sums
P(T) + U Q(T) + R(Z). First take the sum with the translate to eliminate
the distinction between R and P. The other question concerns only polynomials
fixed by translation. We prove necessity of both tests as well as sufficiency.
-/

theorem coordinate (T U Z : (ZMod 2)[X]) (hz : Z = T + U) (hc : U^3 = T*Z) (n : ℕ) :
    ∃ P Q : (ZMod 2)[X], Z^n = P.comp T + U * Q.comp T + U^2 * (A n).comp T := by
  have sq : Z^2 = T^2 + U^2 := by rw [hz,add_pow_char]
  have eq : Z^4 = T^4 + T^2*Z + T*Z^2 := by
    calc
      Z^4 = (Z^2)^2 := by ring
      _ = (T^2)^2 + (U^2)^2 := by rw [sq,add_pow_char]
      _ = T^4 + U^3*U := by ring
      _ = T^4 + T^2*Z + T*Z^2 := by
        rw [hc,hz]
        linear_combination -T*(T+U) * vanish T
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact ⟨1,0,by simp [A]⟩
    | 1 => exact ⟨X,1,by simp [A,hz]⟩
    | 2 => exact ⟨X^2,0,by simp [A,pow_comp,sq]⟩
    | 3 =>
      refine ⟨X^3+X^2,X^2+X,?_⟩
      simp only [A,add_comp,pow_comp,X_comp]
      calc
        Z^3 = Z^2 * Z := by ring
        _ = (T^2+U^2)*(T+U) := by rw [sq,hz]
        _ = T^3+T^2*U+U^2*T+U^3 := by ring
        _ = _ := by rw [hc,hz]; ring
    | n+4 =>
      obtain ⟨p,q,a⟩ := ih n (by omega)
      obtain ⟨r,s,b⟩ := ih (n+1) (by omega)
      obtain ⟨v,w,c⟩ := ih (n+2) (by omega)
      refine ⟨X^4*p + X^2*r + X*v, X^4*q + X^2*s + X*w, ?_⟩
      rw [show Z^(n+4) = T^4*Z^n + T^2*Z^(n+1) + T*Z^(n+2) by
        rw [pow_add,eq,pow_add,pow_add]; ring,b,c,a,A]
      simp only [mul_comp,add_comp,pow_comp,X_comp]
      ring

theorem polynomial_coordinate (T U Z : (ZMod 2)[X]) (hz : Z = T + U) (hc : U^3 = T*Z)
    (F : (ZMod 2)[X]) :
    ∃ P Q R : (ZMod 2)[X], R ∈ Submodule.span (ZMod 2) (Set.range A) ∧
      F.comp Z = P.comp T + U * Q.comp T + U^2 * R.comp T := by
  induction F using Polynomial.induction_on' with
  | add f g a b =>
    obtain ⟨p,q,r,hr,e⟩ := a
    obtain ⟨v,w,s,hs,h⟩ := b
    refine ⟨p+v,q+w,r+s,Submodule.add_mem _ hr hs,?_⟩
    simp only [add_comp,e,h]
    ring
  | monomial n c =>
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl|rfl
    · exact ⟨0,0,0,Submodule.zero_mem _,by simp⟩
    · obtain ⟨p,q,e⟩ := coordinate T U Z hz hc n
      exact ⟨p,q,A n,gen n,by simpa only [← C_mul_X_pow_eq_monomial,map_one,one_mul,
        pow_comp,X_comp] using e⟩

theorem unique_last (T U p q r : (ZMod 2)[X]) (ht : T.natDegree = 3) (hu : U.natDegree = 2)
    (e : U^2 * r.comp T = p.comp T + U * q.comp T) : r = 0 := by
  by_contra hr
  have uu : U ≠ 0 := fun h => by simp [h] at hu
  have rr : r.comp T ≠ 0 := by
    intro zero
    have a := natDegree_comp (p:=r) (q:=T)
    rw [zero,natDegree_zero,ht] at a
    have b := eq_C_of_natDegree_eq_zero (p:=r) (by omega)
    rw [b,C_comp] at zero
    exact hr (b.trans zero)
  have d := congrArg natDegree e
  rw [natDegree_mul (pow_ne_zero _ uu) rr,natDegree_pow,hu,natDegree_comp,ht] at d
  have pd := natDegree_comp (p:=p) (q:=T)
  rw [ht] at pd
  by_cases eq : q.comp T = 0
  · rw [eq,mul_zero,add_zero,pd] at d
    omega
  have qd := natDegree_mul uu eq
  rw [hu,natDegree_comp,ht] at qd
  rcases lt_or_ge (p.comp T).natDegree (U * q.comp T).natDegree with h|h
  · rw [natDegree_add_eq_right_of_natDegree_lt h] at d
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt (show (U * q.comp T).natDegree <
        (p.comp T).natDegree by omega)] at d
    omega

theorem represent (T U Z : (ZMod 2)[X]) (hz : Z = T + U) (hc : U^3 = T*Z)
    (f : (ZMod 2)[X]) (hf : f ∈ Submodule.span (ZMod 2) (Set.range A)) :
    ∃ P Q R : (ZMod 2)[X], U^2 * f.comp T = P.comp T + U * Q.comp T + R.comp Z := by
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨n,rfl⟩ := h
    obtain ⟨p,q,e⟩ := coordinate T U Z hz hc n
    refine ⟨p,q,X^n,?_⟩
    rw [pow_comp,X_comp,e,← add_assoc,vanish,zero_add]
  | zero => exact ⟨0,0,0,by simp⟩
  | add f g _ _ a b =>
    obtain ⟨p,q,r,e⟩ := a
    obtain ⟨v,w,s,h⟩ := b
    refine ⟨p+v,q+w,r+s,?_⟩
    simp only [add_comp,mul_add,e,h]
    ring
  | smul c f _ h =>
    have : c = 0 ∨ c = 1 := by revert c; decide
    rcases this with rfl|rfl
    · exact ⟨0,0,0,by simp⟩
    · simpa only [one_smul] using h

theorem membership (T U Z : (ZMod 2)[X]) (hz : Z = T + U) (hc : U^3 = T*Z)
    (ht : T.natDegree = 3) (hu : U.natDegree = 2) (f : (ZMod 2)[X]) :
    f ∈ Submodule.span (ZMod 2) (Set.range A) ↔
    ∃ P Q R : (ZMod 2)[X], U^2 * f.comp T = P.comp T + U * Q.comp T + R.comp Z := by
  refine ⟨represent T U Z hz hc f,?_⟩
  rintro ⟨p,q,r,e⟩
  obtain ⟨v,w,s,hs,h⟩ := polynomial_coordinate T U Z hz hc r
  have eq : f+s = 0 := by
    apply unique_last T U (p+v) (q+w) _ ht hu
    rw [add_comp,mul_add,e,h,add_comp,add_comp]
    linear_combination vanish (U^2*s.comp T)
  have same : f = s := by
    calc
      f = f + (s+s) := by rw [vanish,add_zero]
      _ = s := by rw [← add_assoc,eq,zero_add]
  exact same.symm ▸ hs

/-- An equation in the traces P(T)+P(Z) alone. -/
def H1 : Prop :=
  let U : (ZMod 2)[X] := X*(X+1)
  let T := X*U
  let Z := (X+1)*U
  ∀ j : ℕ, ∃ P Q : (ZMod 2)[X],
    U^2 * (T^(16*j+12) + Z^(16*j+12)) =
      P.comp T + P.comp Z + U*(Q.comp T + Q.comp Z)

/-- Inside the fixed space for translation by one, split a polynomial into
a trace and a fixed polynomial having only the first two coordinates.
The last coordinate of the input may be any polynomial supported on 12 mod 16. -/
def H2 : Prop :=
  let U : (ZMod 2)[X] := X*(X+1)
  let T := X*U
  let Z := (X+1)*U
  ∀ F P Q : (ZMod 2)[X],
    let B := P.comp T + U * Q.comp T + U^2 * (T^12 * F.comp (T^16))
    B.comp (X+1) = B →
    ∃ L M R : (ZMod 2)[X], L.comp T + U * M.comp T = L.comp Z + U * M.comp Z ∧
      B = L.comp T + U * M.comp T + (R.comp T + R.comp Z)

theorem switch (U T Z : (ZMod 2)[X]) (hu : U = X*(X+1)) (ht : T = X*U)
    (hz : Z = (X+1)*U) :
    U.comp (X+1) = U ∧ T.comp (X+1) = Z ∧ Z.comp (X+1) = T := by
  have e : (X+1+1 : (ZMod 2)[X]) = X := by rw [add_assoc,vanish,add_zero]
  rw [ht,hz,hu]
  simp only [mul_comp,add_comp,X_comp,one_comp,e]
  exact ⟨by ring,by ring,by ring⟩

theorem main : H1 → H2 → OMA.R_mo_330240_R1_H2_R2.H1 := by
  intro trace fixed j
  let U : (ZMod 2)[X] := X*(X+1)
  let T := X*U
  let Z := (X+1)*U
  have hz : Z = T+U := by dsimp [Z,T]; ring
  have hc : U^3 = T*Z := by dsimp [Z,T,U]; ring
  have hu : U.natDegree = 2 := by
    have dd : (X+1 : (ZMod 2)[X]).natDegree = 1 := by
      simpa only [map_one] using natDegree_X_add_C (1 : ZMod 2)
    have nn : (X+1 : (ZMod 2)[X]) ≠ 0 := fun h => by simp [h] at dd
    rw [show U = X*(X+1) by rfl,natDegree_mul X_ne_zero nn,natDegree_X,dd]
  have ht : T.natDegree = 3 := by
    have nn : U ≠ 0 := fun h => by simp [h] at hu
    rw [show T = X*U by rfl,natDegree_mul X_ne_zero nn,natDegree_X,hu]
  obtain ⟨tu,tt,_⟩ := switch U T Z rfl rfl rfl
  apply (membership T U Z hz hc ht hu _).mpr
  obtain ⟨p,q,h⟩ := trace j
  change U^2 * (T^(16*j+12) + Z^(16*j+12)) =
    p.comp T + p.comp Z + U*(q.comp T + q.comp Z) at h
  have shift (v : (ZMod 2)[X]) : v^12 * (X^j).comp (v^16) = v^(16*j+12) := by
    rw [pow_comp,X_comp,← pow_mul,← pow_add,add_comm]
  let B := p.comp T + U * q.comp T + U^2 * (T^12 * (X^j).comp (T^16))
  have inv : B.comp (X+1) = B := by
    unfold B
    rw [shift]
    simp only [add_comp,mul_comp,comp_assoc,pow_comp,tt,tu]
    linear_combination h - vanish (U^2 * T^(16*j+12)) +
      vanish (p.comp Z) + U * vanish (q.comp Z)
  obtain ⟨l,m,r,_,e⟩ := fixed (X^j) p q inv
  change p.comp T + U * q.comp T + U^2 * (T^12 * (X^j).comp (T^16)) =
    l.comp T + U * m.comp T + (r.comp T + r.comp Z) at e
  rw [shift] at e
  refine ⟨p+l+r,q+m,r,?_⟩
  rw [pow_comp,X_comp,add_comp,add_comp,add_comp]
  linear_combination e - vanish (p.comp T) - U * vanish (q.comp T)

theorem necessary (a : OMA.R_mo_330240_R1_H2_R2.H1) : H1 ∧ H2 := by
  let U : (ZMod 2)[X] := X*(X+1)
  let T := X*U
  let Z := (X+1)*U
  have hz : Z = T+U := by dsimp [Z,T]; ring
  have hc : U^3 = T*Z := by dsimp [Z,T,U]; ring
  obtain ⟨tu,tt,tz⟩ := switch U T Z rfl rfl rfl
  constructor
  · intro j
    obtain ⟨p,q,r,e⟩ := represent T U Z hz hc _ (a j)
    rw [pow_comp,X_comp] at e
    have e' := congrArg (fun b : (ZMod 2)[X] => b.comp (X+1)) e
    simp only [add_comp,mul_comp,comp_assoc,pow_comp,tt,tz,tu] at e'
    refine ⟨p+r,q,?_⟩
    change U^2 * (T^(16*j+12) + Z^(16*j+12)) =
      (p+r).comp T + (p+r).comp Z + U*(q.comp T + q.comp Z)
    rw [add_comp,add_comp]
    linear_combination e + e'
  · intro f p q B inv
    have all : X^12 * f.comp (X^16) ∈ Submodule.span (ZMod 2) (Set.range A) := by
      clear B inv
      induction f using Polynomial.induction_on' with
      | add f g hf hg => rw [add_comp,mul_add]; exact Submodule.add_mem _ hf hg
      | monomial n c =>
        have : c = 0 ∨ c = 1 := by revert c; decide
        rcases this with rfl|rfl
        · simp
        · rw [← C_mul_X_pow_eq_monomial,map_one,one_mul,pow_comp,X_comp,← pow_mul,
            ← pow_add,add_comm]
          exact a n
    obtain ⟨v,w,r,e⟩ := represent T U Z hz hc _ all
    rw [mul_comp,comp_assoc,pow_comp,pow_comp,X_comp] at e
    let l := p+v+r
    let m := q+w
    have expr : B = l.comp T + U*m.comp T + (r.comp T + r.comp Z) := by
      change p.comp T + U*q.comp T + U^2*(T^12*f.comp (T^16)) = _
      dsimp only [l,m]
      rw [e,add_comp,add_comp,add_comp]
      linear_combination -vanish (r.comp T)
    refine ⟨l,m,r,?_,expr⟩
    change l.comp T + U*m.comp T = l.comp Z + U*m.comp Z
    rw [expr] at inv
    simp only [add_comp,mul_comp,comp_assoc,tt,tz,tu] at inv
    linear_combination -inv

end OMA.R_mo_330240_R1_H2_R2_H1_R2
