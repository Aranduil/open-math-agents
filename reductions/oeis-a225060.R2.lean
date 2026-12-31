import OMAStatements.S_oeis_a225060

/-!
# A225060: an explicit descent for absolute discriminants 28 mod 32

Source: https://oeis.org/A225060 (conjecture of Ralf Stephan)
Credit: @winsid96

For n congruent to 7 mod 8 we prove h(4n) ≤ h(n) directly on
primitive reduced forms. Thus 4n cannot be a strict record.

Given a form (a,b,c) of discriminant −4n, sort its data as
s = |b|/2 ≤ t = a−s ≤ r = c−s. Then st+sr+tr = n. Exactly one
entry x is even. Write the remaining entries as y ≤ z. Since
(x+y)(y+z) = n+y² is divisible by 8 and x+y is odd, 8 divides y+z.

Sort y, v = y+2x, w = (z−y)/2 to obtain p ≤ q ≤ r'. They are positive
odd integers, and their pairwise products again sum to n. The new
form has coefficients ((p+q)/2, ±p, (p+r')/2), using a negative sign
precisely when b is negative. A tie forces x=0 and b=0. The pair
y,v is recognizable by its common residue mod 4, unlike w. This
recovers x,y,z and the original form. The argument includes the
primitivity and boundary checks required by the definition of h.

The remaining comparisons at other even discriminants and at
absolute discriminants 3 mod 8 above 3 are open.
-/

namespace OMA.R_oeis_a225060_R2

open Finset
open scoped Classical

section

lemma commonDivisor {a b c d : ℤ} (prim : Int.gcd (Int.gcd a b) c = 1)
    (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c) : d ∣ 1 := by
  simpa only [prim, Int.natCast_one] using Int.dvd_coe_gcd (Int.dvd_coe_gcd ha hb) hc

lemma transferGcd {a b c x y z v w A B C : ℤ}
    (prim : Int.gcd (Int.gcd a b) c = 1) (odd : y % 2 = 1)
    (hv : v = y+2*x) (hz : z = y+2*w)
    (src : ((|b| = 2*x ∧ a = x+y ∧ c = x+z) ∨
      (|b| = 2*y ∧ a = y+x ∧ c = y+z) ∨
      (|b| = 2*y ∧ a = y+z ∧ c = y+x)))
    (tgt : ((|B| = w ∧ 2*A-|B| = y ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = w ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = v ∧ 2*C-|B| = w))) :
    Int.gcd (Int.gcd A B) C = 1 := by
  let d : ℤ := Int.gcd (Int.gcd A B) C
  have da : d ∣ A := dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_left _ _)
  have db : d ∣ |B| := (dvd_abs _ _).mpr
    (dvd_trans (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _))
  have dc : d ∣ C := Int.gcd_dvd_right _ _
  have dq := dvd_sub (dvd_mul_of_dvd_right da 2) db
  have dr := dvd_sub (dvd_mul_of_dvd_right dc 2) db
  obtain ⟨dy, dv, dw⟩ : d ∣ y ∧ d ∣ v ∧ d ∣ w := by
    rcases tgt with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨dq,dr,db⟩
    · exact ⟨db,dr,dq⟩
    · exact ⟨db,dq,dr⟩
  have dz : d ∣ z := by rw [hz]; exact dvd_add dy (dvd_mul_of_dvd_right dw _)
  have double : d ∣ 2*x := by rw [show 2*x = v-y by omega];exact dvd_sub dv dy
  have dx : d ∣ x := by
    have eq : x = y*x - 2*x*(y/2) := by
      have eq' : y = 1+2*(y/2) := by omega
      conv => rhs; lhs; lhs; rw [eq']
      ring
    rw [eq]
    exact dvd_sub (dvd_mul_of_dvd_left dy _) (dvd_mul_of_dvd_left double _)
  have abc : d ∣ a ∧ d ∣ |b| ∧ d ∣ c := by
    rcases src with ⟨hs,rfl,rfl⟩ | ⟨hs,rfl,rfl⟩ | ⟨hs,rfl,rfl⟩
    · rw [hs];exact ⟨dvd_add dx dy,double,dvd_add dx dz⟩
    · rw [hs];exact ⟨dvd_add dy dx,dvd_mul_of_dvd_right dy _,dvd_add dy dz⟩
    · rw [hs];exact ⟨dvd_add dy dz,dvd_mul_of_dvd_right dy _,dvd_add dy dx⟩
  have done := commonDivisor prim abc.1 ((dvd_abs _ _).mp abc.2.1) abc.2.2
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa only [Int.natCast_one] using done))

end

section

lemma evenMiddle {b : ℤ} (d : 4 ∣ b^2) : 2 ∣ |b| := by
  by_contra h
  have t : b%2 = 1 := by rw [dvd_abs] at h; omega
  obtain ⟨u,hu⟩ : ∃ u : ℤ, b = 2*u+1 := ⟨b/2,by omega⟩
  rw [hu, show (2*u+1)^2 = 4*(u^2+u)+1 by ring] at d
  omega

lemma chooseEven {s t r : ℤ} (par : (s*t+s*r+t*r)%2 = 1)
    (prim : ¬ (s%2 = 1 ∧ t%2 = 1 ∧ r%2 = 1)) :
    (s%2 = 0 ∧ t%2 = 1 ∧ r%2 = 1) ∨
    (t%2 = 0 ∧ s%2 = 1 ∧ r%2 = 1) ∨
    (r%2 = 0 ∧ s%2 = 1 ∧ t%2 = 1) := by
  rw [Int.add_emod, Int.add_emod (s*t), Int.mul_emod s t, Int.mul_emod s r,
    Int.mul_emod t r] at par
  rcases (show s%2 = 0 ∨ s%2 = 1 by omega) with hs | hs <;>
    rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with ht | ht <;>
    rcases (show r%2 = 0 ∨ r%2 = 1 by omega) with hr | hr <;>
    rw [hs,ht,hr] at par <;> omega

/-- Separate the unique even entry of the sorted triple
(|b|/2, a−|b|/2, c−|b|/2). -/
lemma encode {a b c n : ℤ} (hn : n%8 = 7) (disc : b^2-4*a*c = -(4*n))
    (lo : |b| ≤ a) (hi : a ≤ c) (prim : Int.gcd (Int.gcd a b) c = 1) :
    ∃ x y z : ℤ, 0 ≤ x ∧ 0 < y ∧ y ≤ z ∧ x%2 = 0 ∧ y%2 = 1 ∧ z%2 = 1 ∧
      x*y+x*z+y*z = n ∧
      ((|b| = 2*x ∧ a = x+y ∧ c = x+z) ∨
      (|b| = 2*y ∧ a = y+x ∧ c = y+z) ∨
      (|b| = 2*y ∧ a = y+z ∧ c = y+x)) := by
  let s := |b|/2
  let t := a-s
  let r := c-s
  have hb : |b| = 2*s := by
    have := evenMiddle (b := b) ⟨a*c-n,by linarith⟩
    unfold s; omega
  have hst : s ≤ t := by unfold t; omega
  have htr : t ≤ r := by unfold t r; omega
  have hs : 0 ≤ s := by have := abs_nonneg b; omega
  have eq : s*t+s*r+t*r = n := by
    have hh := sq_abs b
    rw [hb] at hh
    unfold t r
    linarith
  have np : ¬ (s%2 = 1 ∧ t%2 = 1 ∧ r%2 = 1) := by
    rintro ⟨ps,pt,pr⟩
    unfold t at pt
    unfold r at pr
    have key := commonDivisor (d := 2) prim (by omega) ((dvd_abs _ _).mp (by omega)) (by omega)
    omega
  rcases chooseEven (s:=s) (t:=t) (r:=r) (by omega) np with h|h|h
  · exact ⟨s,t,r,hs,by omega,htr,h.1,h.2.1,h.2.2,eq,Or.inl ⟨hb,by unfold t;omega,by unfold r;omega⟩⟩
  · exact ⟨t,s,r,by omega,by omega,by omega,h.1,h.2.1,h.2.2,by linarith,
      Or.inr (Or.inl ⟨hb,by unfold t;omega,by unfold r;omega⟩)⟩
  · exact ⟨r,s,t,by omega,by omega,hst,h.1,h.2.1,h.2.2,by linarith,
      Or.inr (Or.inr ⟨hb,by unfold t;omega,by unfold r;omega⟩)⟩

end

section

lemma oddSquare (y : ℤ) (hy : y%2 = 1) : y^2%8 = 1 := by
  rw [pow_two,Int.mul_emod]
  rcases (show y%8 = 1 ∨ y%8 = 3 ∨ y%8 = 5 ∨ y%8 = 7 by omega) with h|h|h|h <;>
    rw [h] <;> decide

lemma modEight {n x y z : ℤ} (hn : n%8 = 7) (hx : x%2 = 0) (hy : y%2 = 1)
    (eq : x*y+x*z+y*z = n) : 8 ∣ y+z := by
  have hy2 := oddSquare y hy
  have hxy2 := oddSquare (x+y) (by omega)
  have d : 8 ∣ (x+y)*(y+z) := by
    rw [show (x+y)*(y+z) = n+y^2 by linarith]
    omega
  have e : 8 ∣ (x+y)^2-1 := by omega
  rw [show y+z = (x+y)*((x+y)*(y+z)) - ((x+y)^2-1)*(y+z) by ring]
  exact dvd_sub (dvd_mul_of_dvd_right d _) (dvd_mul_of_dvd_left e _)

lemma sendTriple {x y z n : ℤ} (hn : n%8 = 7)
    (x0 : 0 ≤ x) (y0 : 0 < y) (yz : y ≤ z)
    (hx : x%2 = 0) (hy : y%2 = 1) (eq : x*y+x*z+y*z = n) :
    ∃ v w : ℤ, v = y+2*x ∧ z = y+2*w ∧ 0 < w ∧ 0 < v ∧
      y ≤ v ∧ v%4 = y%4 ∧ w%4 ≠ y%4 ∧ v%2 = 1 ∧ w%2 = 1 ∧
      y*v+y*w+v*w = n := by
  have d := modEight hn hx hy eq
  let w := (z-y)/2
  have hz : z = y+2*w := by unfold w;omega
  refine ⟨y+2*x,w,rfl,hz,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,?_⟩
  rw [hz] at eq
  linarith

end

section

lemma resort {y v w : ℤ} (hyv : y ≤ v) :
    ∃ p q r : ℤ, p ≤ q ∧ q ≤ r ∧
      ((p = w ∧ q = y ∧ r = v) ∨ (p = y ∧ q = w ∧ r = v) ∨ (p = y ∧ q = v ∧ r = w)) := by
  by_cases h : w ≤ y
  · exact ⟨w,y,v,h,hyv,Or.inl ⟨rfl,rfl,rfl⟩⟩
  by_cases k : w ≤ v
  · exact ⟨y,w,v,by omega,k,Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)⟩
  exact ⟨y,v,w,hyv,by omega,Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)⟩

lemma build {p q r n b : ℤ} (p0 : 0 < p) (pq : p ≤ q) (qr : q ≤ r)
    (op : p%2 = 1) (oq : q%2 = 1) (orr : r%2 = 1)
    (eq : p*q+p*r+q*r = n) (tie : p = q ∨ q = r → 0 ≤ b) :
    ∃ A B C : ℤ, (1 ≤ A ∧ A ≤ n) ∧ ((-n ≤ B ∧ B ≤ n) ∧ 1 ≤ C ∧ C ≤ n) ∧
      B^2-4*A*C = -n ∧ |B| ≤ A ∧ A ≤ C ∧
      ((|B| = A ∨ A = C) → 0 ≤ B) ∧ (b < 0 ↔ B < 0) ∧
      |B| = p ∧ 2*A-|B| = q ∧ 2*C-|B| = r := by
  let A := (p+q)/2
  let C := (p+r)/2
  let B := if b < 0 then -p else p
  have hA : 2*A = p+q := by unfold A;omega
  have hC : 2*C = p+r := by unfold C;omega
  have signs : (b < 0 ↔ B < 0) ∧ |B| = p := by
    unfold B
    split
    · rw [abs_neg, abs_of_pos p0]; omega
    · rw [abs_of_pos p0]; omega
  have rn : r ≤ n := by nlinarith
  have hB := (abs_le.mp (le_of_eq signs.2))
  have disc : B^2-4*A*C = -n := by
    have h := congrArg₂ (· * ·) hA hC
    have g := sq_abs B
    rw [signs.2] at g
    linarith
  refine ⟨A,B,C,by omega,by omega,disc,by omega,by omega,?_,signs.1,signs.2,
    by omega,by omega⟩
  intro edge
  have := tie (by omega)
  omega

end

section

lemma decode {A B C y v w y' v' w' : ℤ}
    (yv : v%4 = y%4)
    (yv' : v'%4 = y'%4) (yw' : w'%4 ≠ y'%4)
    (h : ((|B| = w ∧ 2*A-|B| = y ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = w ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = v ∧ 2*C-|B| = w)))
    (h' : ((|B| = w' ∧ 2*A-|B| = y' ∧ 2*C-|B| = v') ∨
      (|B| = y' ∧ 2*A-|B| = w' ∧ 2*C-|B| = v') ∨
      (|B| = y' ∧ 2*A-|B| = v' ∧ 2*C-|B| = w'))) :
    y = y' ∧ v = v' ∧ w = w' := by
  rcases h with h|h|h <;> rcases h' with g|g|g <;> omega

lemma unsort {a b c a' b' c' x y z : ℤ}
    (lo : |b| ≤ a) (hi : a ≤ c) (lo' : |b'| ≤ a') (hi' : a' ≤ c')
    (signs : b < 0 ↔ b' < 0)
    (h : ((|b| = 2*x ∧ a = x+y ∧ c = x+z) ∨
      (|b| = 2*y ∧ a = y+x ∧ c = y+z) ∨
      (|b| = 2*y ∧ a = y+z ∧ c = y+x)))
    (h' : ((|b'| = 2*x ∧ a' = x+y ∧ c' = x+z) ∨
      (|b'| = 2*y ∧ a' = y+x ∧ c' = y+z) ∨
      (|b'| = 2*y ∧ a' = y+z ∧ c' = y+x))) :
    a = a' ∧ b = b' ∧ c = c' := by
  have e : |b| = |b'| ∧ a = a' ∧ c = c' := by
    rcases h with h|h|h <;> rcases h' with g|g|g <;> omega
  by_cases hb : b < 0
  · rw [abs_of_neg hb,abs_of_neg (signs.mp hb)] at e
    omega
  · rw [abs_of_nonneg (show 0 ≤ b by omega),abs_of_nonneg (show 0 ≤ b' by omega)] at e
    omega

end

section

/-- An explicit relation from forms for -4n to forms for -n.
The sorted triple keeps the sign on the middle coefficient. -/
lemma move {n a b c : ℤ} (hn : n%8 = 7) (h : (1 ≤ a ∧ a ≤ 4*n) ∧ ((-(4*n) ≤ b ∧ b ≤ 4*n) ∧ 1 ≤ c ∧ c ≤ 4*n) ∧
    b^2-4*a*c = -(4*n) ∧ |b| ≤ a ∧ a ≤ c ∧
    ((|b| = a ∨ a = c) → 0 ≤ b) ∧ Int.gcd (Int.gcd a b) c = 1) :
    ∃ A B C : ℤ, ((1 ≤ A ∧ A ≤ n) ∧ ((-n ≤ B ∧ B ≤ n) ∧ 1 ≤ C ∧ C ≤ n) ∧
    B^2-4*A*C = -n ∧ |B| ≤ A ∧ A ≤ C ∧
    ((|B| = A ∨ A = C) → 0 ≤ B) ∧ Int.gcd (Int.gcd A B) C = 1) ∧
      (∃ x y z v w : ℤ, v = y+2*x ∧ z = y+2*w ∧ v%4 = y%4 ∧ w%4 ≠ y%4 ∧
    (b < 0 ↔ B < 0) ∧ ((|b| = 2*x ∧ a = x+y ∧ c = x+z) ∨
      (|b| = 2*y ∧ a = y+x ∧ c = y+z) ∨
      (|b| = 2*y ∧ a = y+z ∧ c = y+x)) ∧
    ((|B| = w ∧ 2*A-|B| = y ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = w ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = v ∧ 2*C-|B| = w))) := by
  obtain ⟨_,_,disc,lo,hi,_,prim⟩ := h
  obtain ⟨x,y,z,x0,y0,yz,hx,hy,_,eq,src⟩ := encode hn disc lo hi prim
  obtain ⟨v,w,hv,hz,w0,_,yv,v4,w4,v2,w2,eq'⟩ := sendTriple hn x0 y0 yz hx hy eq
  obtain ⟨p,q,r,pq,qr,out⟩ := resort (w := w) yv
  have p0 : 0 < p := by omega
  have rel : p*q+p*r+q*r = n := by
    rcases out with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> linarith
  have tie : p = q ∨ q = r → 0 ≤ b := by
    intro edge
    have zv : v = y := by omega
    have zero : |b| = 0 := by omega
    exact le_of_eq (abs_eq_zero.mp zero).symm
  obtain ⟨A,B,C,aB,bcB,d,le₁,le₂,edge,sgn,hp,hq,hr⟩ :=
    build p0 pq qr (by omega) (by omega) (by omega) rel tie
  have tgt : ((|B| = w ∧ 2*A-|B| = y ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = w ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = v ∧ 2*C-|B| = w)) := by
    rw [hp] at hq hr ⊢
    rw [hq,hr]
    exact out
  exact ⟨A,B,C,⟨aB,bcB,d,le₁,le₂,edge,transferGcd prim hy hv hz src tgt⟩,
    x,y,z,v,w,hv,hz,v4,w4,sgn,src,tgt⟩

end

section

lemma recover {a b c a' b' c' A B C : ℤ}
    (lo : |b| ≤ a) (hi : a ≤ c) (lo' : |b'| ≤ a') (hi' : a' ≤ c')
    (h : ∃ x y z v w : ℤ, v = y+2*x ∧ z = y+2*w ∧ v%4 = y%4 ∧ w%4 ≠ y%4 ∧
    (b < 0 ↔ B < 0) ∧ ((|b| = 2*x ∧ a = x+y ∧ c = x+z) ∨
      (|b| = 2*y ∧ a = y+x ∧ c = y+z) ∨
      (|b| = 2*y ∧ a = y+z ∧ c = y+x)) ∧
    ((|B| = w ∧ 2*A-|B| = y ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = w ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = v ∧ 2*C-|B| = w)))
    (h' : ∃ x y z v w : ℤ, v = y+2*x ∧ z = y+2*w ∧ v%4 = y%4 ∧ w%4 ≠ y%4 ∧
    (b' < 0 ↔ B < 0) ∧ ((|b'| = 2*x ∧ a' = x+y ∧ c' = x+z) ∨
      (|b'| = 2*y ∧ a' = y+x ∧ c' = y+z) ∨
      (|b'| = 2*y ∧ a' = y+z ∧ c' = y+x)) ∧
    ((|B| = w ∧ 2*A-|B| = y ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = w ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = v ∧ 2*C-|B| = w))) :
    (a,b,c) = (a',b',c') := by
  obtain ⟨x,y,z,v,w,hv,hz,v4,_,sign,src,tgt⟩ := h
  obtain ⟨x',y',z',v',w',hv',hz',v4',w4',sign',src',tgt'⟩ := h'
  obtain ⟨rfl,rfl,rfl⟩ := decode v4 v4' w4' tgt tgt'
  have ex : x = x' := by omega
  have ez : z = z' := by omega
  rw [← ex, ← ez] at src'
  obtain ⟨rfl,rfl,rfl⟩ := unsort lo hi lo' hi' (sign.trans sign'.symm) src src'
  rfl

lemma countRelation {α β : Type} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) (existsOut : ∀ a ∈ s, ∃ b ∈ t, R a b)
    (unique : ∀ a ∈ s, ∀ a' ∈ s, ∀ b, R a b → R a' b → a = a') :
    s.card ≤ t.card := by
  have lift : ∀ a : ↥s, ∃ b : ↥t, R a b := by
    intro a
    obtain ⟨b,hb,e⟩ := existsOut a a.property
    exact ⟨⟨b,hb⟩,e⟩
  let f : ↥s → ↥t := fun a => Classical.choose (lift a)
  have spec (a : ↥s) : R a (f a) := Classical.choose_spec (lift a)
  apply card_le_card_of_injective (f := f)
  intro a a' eq
  apply Subtype.ext
  apply unique a a.property a' a'.property (f a) (spec a)
  rw [eq]
  exact spec a'

end

open OMA.S_oeis_a225060

/-- The inequality from the split case at 2, directly for the
finite sets of primitive reduced triples used by the statement. -/
lemma classNumber_le (n : ℕ) (hn : n%8 = 7) : h (4*n) ≤ h n := by
  let R := fun (a b c A B C : ℤ) =>
    ∃ x y z v w : ℤ, v = y+2*x ∧ z = y+2*w ∧ v%4 = y%4 ∧ w%4 ≠ y%4 ∧
    (b < 0 ↔ B < 0) ∧ ((|b| = 2*x ∧ a = x+y ∧ c = x+z) ∨
      (|b| = 2*y ∧ a = y+x ∧ c = y+z) ∨
      (|b| = 2*y ∧ a = y+z ∧ c = y+x)) ∧
    ((|B| = w ∧ 2*A-|B| = y ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = w ∧ 2*C-|B| = v) ∨
      (|B| = y ∧ 2*A-|B| = v ∧ 2*C-|B| = w))
  unfold h
  apply countRelation _ _ (fun t u => R t.1 t.2.1 t.2.2 u.1 u.2.1 u.2.2)
  · rintro ⟨a,b,c⟩ ha
    have hs : (1 ≤ a ∧ a ≤ 4*(n:ℤ)) ∧ ((-(4*(n:ℤ)) ≤ b ∧ b ≤ 4*(n:ℤ)) ∧ 1 ≤ c ∧ c ≤ 4*(n:ℤ)) ∧
    b^2-4*a*c = -(4*(n:ℤ)) ∧ |b| ≤ a ∧ a ≤ c ∧
    ((|b| = a ∨ a = c) → 0 ≤ b) ∧ Int.gcd (Int.gcd a b) c = 1 := by
      simpa only [mem_filter, mem_product, mem_Icc, Nat.cast_mul, Nat.cast_ofNat, and_assoc] using ha
    obtain ⟨A,B,C,g,rel⟩ := move (n := (n:ℤ)) (by omega) hs
    refine ⟨(A,B,C),?_,rel⟩
    simpa only [mem_filter, mem_product, mem_Icc, and_assoc] using g
  · rintro ⟨a,b,c⟩ ha ⟨a',b',c'⟩ ha' ⟨A,B,C⟩ rel rel'
    have hb := (mem_filter.mp ha).2
    have hb' := (mem_filter.mp ha').2
    exact recover hb.2.1 hb.2.2.1 hb'.2.1 hb'.2.2.1 rel rel'

lemma notRecord {N : ℕ} (hr : N%32 = 28) : ¬ IsTerm N := by
  intro recd
  have d : IsDisc (N/4) := by unfold IsDisc; omega
  have le := classNumber_le (N/4) (by omega)
  rw [show 4*(N/4) = N by omega] at le
  exact le.not_gt (recd.2 (N/4) d (by omega))

/-- The even discriminants left after excluding the full class
28 modulo 32 by descent. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n%4 = 0 → n%32 ≠ 28 →
    ∃ m : ℕ, IsDisc m ∧ m < n ∧ h n ≤ h m

/-- The competing odd discriminants after the initial record. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → n%8 = 3 →
    ∃ m : ℕ, IsDisc m ∧ m < n ∧ h n ≤ h m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225060.main := by
  intro evenCase oddCase n recd ne
  have hd := recd.1
  unfold IsDisc at hd
  have skip : n%32 ≠ 28 := fun e => notRecord e recd
  by_contra hbad
  obtain ⟨m,dm,mn,bound⟩ : ∃ m : ℕ, IsDisc m ∧ m < n ∧ h n ≤ h m := by
    rcases hd.2 with e|e
    · exact evenCase n (by omega) e skip
    · exact oddCase n (by omega) (by omega)
  exact bound.not_gt (recd.2 m dm mn)

end OMA.R_oeis_a225060_R2
