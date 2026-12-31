import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1

-- Reduction OeisA160324.conjecture2.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2.R1 of step OeisA160324.conjecture2.R1.H1.R1.H1.R2.H1.R1.H2.R1.H2
-- Credit: @Daikine-yurp

/-!
# An unbounded family for squares, pentagonal and hexagonal numbers

If the three-square norm 12n+2 is a nonzero square modulo 13, the two
isotropic planes through its projective residue give denominator-13
moves. Intersect the sign requirements after both of them and at the
original point. The certificate uses two further reflections of
denominator 3. At each surviving cone their matrices transport a short
axis, and the cross product with that axis is divisible by every power
of 3. Primitivity bounds n.

The lower reduction already supplies primitive three-square points and
converts between sign sectors and ordinary polygonal numbers. This file
uses those theorems directly. The finite geometry below is the parent's
certificate argument with local records and new data for 13.
-/

namespace OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1

-- Credit: @jmillertasirio for the sign tests, cone verifier and axis argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/266b4ed76028c78a3642b4857d8cef4649afe3ec/reductions/OeisA160324.conjecture2.R1.H1.R1.H1.R2.lean#L576-L1980 (via LTS Wiki)
/- Integer vector calculations for the square, pentagonal and hexagonal problem. -/
namespace Cover13

private structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

private structure M where
  u : V
  v : V
  w : V
  deriving DecidableEq

private def V.dot (u t : V) : ℤ := u.x*t.x + u.y*t.y + u.z*t.z

private def V.sub (r s : V) : V := ⟨r.x-s.x, r.y-s.y, r.z-s.z⟩

private def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

private def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

private def V.zero : V := ⟨0,0,0⟩

private def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

private def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
private def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
private def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
private def V.row (r : V) (A : M) : V := ⟨r.dot A.c₁, r.dot A.c₂, r.dot A.c₃⟩
private def M.mul (A B : M) : M := ⟨A.u.row B, A.v.row B, A.w.row B⟩
private def M.scale (A : M) (k : ℤ) : M := ⟨A.u.scale k, A.v.scale k, A.w.scale k⟩
private def M.sub (A B : M) : M := ⟨A.u.sub B.u, A.v.sub B.v, A.w.sub B.w⟩

private def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

private def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

private def M.det (A : M) : ℤ := A.u.dot (A.v.cross A.w)

private def M.tr (A : M) : M := ⟨A.c₁, A.c₂, A.c₃⟩

private def red (v : V) (p : ℤ) : V := ⟨v.x%p,v.y%p,v.z%p⟩

private def norm (v : V) : ℤ := v.dot v

private def Primitive (t : V) : Prop := ∃ u : V, u.dot t = 1

theorem V.ext {x y : V} (a : x.x=y.x) (b : x.y=y.y) (c : x.z=y.z) : x=y := by
  cases x
  cases y
  simp_all

theorem sqs (v : V) : norm v=v.x^2+v.y^2+v.z^2 := by simp [norm,V.dot,sq]

theorem ev_mul (A B : M) (x : V) : (A.mul B).ev x=A.ev (B.ev x) := by
  apply V.ext <;> simp only [M.mul,M.ev,V.row,V.dot,M.c₁,M.c₂,M.c₃] <;> ring

theorem dot_row (r x : V) (A : M) : (r.row A).dot x=r.dot (A.ev x) := by
  simp only [V.dot,V.row,M.ev,M.c₁,M.c₂,M.c₃]
  ring

theorem transpose (A : M) (x v : V) : (A.ev x).dot v=x.dot (A.tr.ev v) := by
  simp only [M.ev,V.dot,M.tr,M.c₁,M.c₂,M.c₃]
  ring

theorem dot_scale (t u : V) (s : ℤ) : (t.scale s).dot u=s*t.dot u := by
  simp only [V.dot,V.scale]
  ring

theorem right_scale (t u : V) (s : ℤ) : t.dot (u.scale s)=s*t.dot u := by
  simp only [V.dot,V.scale]
  ring

theorem dot_add (u v t : V) : (u.add v).dot t=u.dot t+v.dot t := by
  simp only [V.dot,V.add]
  ring

theorem norm_scale (x : V) (s : ℤ) : norm (x.scale s)=s^2*norm x := by
  rw [norm,dot_scale,right_scale,norm,sq,mul_assoc]

theorem ev_scale (A : M) (d : ℤ) (x : V) : (A.scale d).ev x=(A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev, M.scale, V.dot, V.scale] <;> ring

theorem scale_ev (A : M) (x : V) (d : ℤ) : A.ev (x.scale d)=(A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev, V.dot, V.scale] <;> ring

theorem ev_id (x : V) : ident.ev x=x := by
  simp [ident,M.ev,V.dot]

theorem similar {A : M} {k : ℤ} (h : A.tr.mul A=ident.scale k) (x : V) :
    norm (A.ev x)=k*norm x := by
  rw [norm,transpose,←ev_mul,h,ev_scale,ev_id,right_scale,norm]

theorem primitive_sphere (n : ℕ) : ∃ t, Primitive t ∧ norm t=12*(n:ℤ)+2 := by
  obtain ⟨⟨x,y,z⟩, ⟨⟨a,b,c⟩, h⟩, e⟩ := OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.primitive_sphere n
  exact ⟨⟨x,y,z⟩, ⟨⟨a,b,c⟩, h⟩, e⟩

open OeisA160324

private def Good (n : ℕ) : Prop :=
  ∃ x y z : ℕ, x^2+OeisA160324.pentagonal y+hexagonal z=n

private def J : V := ⟨1,1,0⟩
private def K : V := ⟨3,3,2⟩

private structure Pt (n : ℕ) (t : V) : Prop where
  eqn : norm t=12*(n:ℤ)+2
  par : red t 4=J ∨ red t 4=K

theorem even_sq (t : ℤ) : t^2%4=t%2 := by
  rw [sq,Int.mul_emod]
  rcases (show t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 by omega) with e|e|e|e <;> rw [e] <;> omega

theorem sort_seed (n : ℕ) : ∃ t, Primitive t ∧ norm t=12*(n:ℤ)+2 ∧
    t.x%2=1 ∧ t.y%2=1 ∧ t.z%2=0 := by
  obtain ⟨t,ht,e⟩ := primitive_sphere n
  have g := congrArg (·%4) e
  rw [sqs,Int.add_emod (t.x^2+t.y^2),Int.add_emod (t.x^2),even_sq,even_sq,even_sq] at g
  obtain ⟨w,hw⟩ := ht
  by_cases a : t.x%2=0
  · refine ⟨⟨t.z,t.y,t.x⟩,⟨⟨w.z,w.y,w.x⟩,?_⟩,?_,?_,?_,a⟩
    · dsimp [V.dot] at hw ⊢
      linear_combination hw
    · rw [sqs]
      rw [sqs] at e
      dsimp
      linear_combination e
    · dsimp;omega
    · dsimp;omega
  by_cases b : t.y%2=0
  · refine ⟨⟨t.x,t.z,t.y⟩,⟨⟨w.x,w.z,w.y⟩,?_⟩,?_,?_,?_,b⟩
    · dsimp [V.dot] at hw ⊢
      linear_combination hw
    · rw [sqs]
      rw [sqs] at e
      dsimp
      linear_combination e
    · dsimp;omega
    · dsimp;omega
  exact ⟨t,⟨w,hw⟩,e,by omega,by omega,by omega⟩

theorem turn {a c : ℤ} (ha : a%2=1) (hc : c%2=0) :
    ∃ b : ℤ, (b=a ∨ b= -a) ∧ b%4=c%4+1 := by
  by_cases h : a%4=c%4+1
  · exact ⟨a,Or.inl rfl,h⟩
  exact ⟨-a,Or.inr rfl,by omega⟩

theorem start (n : ℕ) : ∃ t, Pt n t ∧ Primitive t := by
  obtain ⟨t,⟨w,hw⟩,e,ha,hb,hc⟩ := sort_seed n
  obtain ⟨a,sa,pa⟩ := turn ha hc
  obtain ⟨b,sb,pb⟩ := turn hb hc
  refine ⟨⟨a,b,t.z⟩,⟨?_,?_⟩,?_⟩
  · rw [sqs]
    rw [sqs] at e
    rcases sa with rfl|rfl <;> rcases sb with rfl|rfl <;> simpa using e
  · simp only [red,J,K,V.mk.injEq]
    omega
  · rcases sa with rfl|rfl <;> rcases sb with rfl|rfl
    · exact ⟨w,hw⟩
    · exact ⟨⟨w.x,-w.y,w.z⟩,by simpa [V.dot] using hw⟩
    · exact ⟨⟨-w.x,w.y,w.z⟩,by simpa [V.dot] using hw⟩
    · exact ⟨⟨-w.x,-w.y,w.z⟩,by simpa [V.dot] using hw⟩

end Cover13

/- Integral similarities acting on the two residue classes modulo four. -/
namespace Cover13

theorem red_dot {t u : V} {m : ℤ} (h : red t m = red u m) (r : V) :
    r.dot t ≡ r.dot u [ZMOD m] := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact ((x.mul_left _).add (y.mul_left _)).add (z.mul_left _)

theorem red_ev {t u : V} {m : ℤ} (h : red t m = red u m) (A : M) :
    red (A.ev t) m = red (A.ev u) m :=
  V.ext (red_dot h A.u) (red_dot h A.v) (red_dot h A.w)

theorem red_self (v : V) (m : ℤ) : red (red v m) m = red v m := by
  simp [red]

theorem scale2 (t : V) (s k : ℤ) : (t.scale s).scale k=t.scale (s*k) := by
  simp [V.scale,mul_assoc]

theorem red_right {t u : V} {p : ℤ} (e : red t p=red u p) (c : ℤ) :
    red (t.scale c) p=red (u.scale c) p := by
  have h : t.x ≡ u.x [ZMOD p] := congrArg V.x e
  have i : t.y ≡ u.y [ZMOD p] := congrArg V.y e
  have j : t.z ≡ u.z [ZMOD p] := congrArg V.z e
  exact V.ext (h.mul_right c) (i.mul_right c) (j.mul_right c)

theorem red_factor (t : V) {p k : ℤ} (h : k%p=1%p) : red (t.scale k) p=red t p := by
  have f : k ≡ 1 [ZMOD p] := h
  apply V.ext <;> simp only [red,V.scale]
  · simpa [Int.ModEq] using f.mul_left t.x
  · simpa [Int.ModEq] using f.mul_left t.y
  · simpa [Int.ModEq] using f.mul_left t.z

theorem red_zero (d : ℤ) (t : V) : red (t.scale d) d=V.zero := by
  simp [red,V.scale,V.zero]

theorem get_scale {d : ℤ} {t : V} (e : red t d=V.zero) :
    ∃ y : V, t=y.scale d := by
  obtain ⟨a,ha⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.x%d=0 from congrArg V.x e)
  obtain ⟨b,hb⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.y%d=0 from congrArg V.y e)
  obtain ⟨c,hc⟩ := Int.dvd_iff_emod_eq_zero.mpr (show t.z%d=0 from congrArg V.z e)
  exact ⟨⟨a,b,c⟩,V.ext (ha.trans (mul_comm _ _)) (hb.trans (mul_comm _ _)) (hc.trans (mul_comm _ _))⟩

theorem left_red {a b p : ℤ} (f : a ≡ b [ZMOD p]) (t : V) :
    red (t.scale a) p=red (t.scale b) p :=
  V.ext (f.mul_left _) (f.mul_left _) (f.mul_left _)

theorem red_norm {t u : V} {m : ℤ} (h : red t m=red u m) :
    norm t ≡ norm u [ZMOD m] := by
  have comm : u.dot t=t.dot u := by dsimp [V.dot];ring
  have g := red_dot h u
  rw [comm] at g
  exact (red_dot h t).trans g

theorem add_red {t u v w : V} {m : ℤ} (h : red t m=red u m) (g : red v m=red w m) :
    red (t.add v) m=red (u.add w) m := by
  have x : t.x ≡ u.x [ZMOD m] := congrArg V.x h
  have y : t.y ≡ u.y [ZMOD m] := congrArg V.y h
  have z : t.z ≡ u.z [ZMOD m] := congrArg V.z h
  exact V.ext (x.add (congrArg V.x g)) (y.add (congrArg V.y g)) (z.add (congrArg V.z g))

theorem cancel_scale {t u : V} {d : ℤ} (h : t.scale d=u.scale d) (hd : d≠0) : t=u :=
  V.ext (mul_right_cancel₀ hd (congrArg V.x h)) (mul_right_cancel₀ hd (congrArg V.y h))
    (mul_right_cancel₀ hd (congrArg V.z h))

private def form (d : ℤ) (A : M) : Bool :=
  decide (A.tr.mul A=ident.scale (d^2)) && decide (d%2=1) &&
    (decide (red (A.ev J) 4=red (J.scale d) 4) || decide (red (A.ev J) 4=red (K.scale d) 4)) &&
    (decide (red (A.ev K) 4=red (J.scale d) 4) || decide (red (A.ev K) 4=red (K.scale d) 4))

theorem back {A : M} {d : ℤ} {t y : V} (f : form d A) (e : A.ev t=y.scale d) :
    A.tr.ev y=t.scale d := by
  simp only [form,Bool.and_eq_true,decide_eq_true_eq] at f
  apply cancel_scale (d:=d) _ (by have := f.1.1.2;omega)
  rw [←scale_ev,←e,←ev_mul,f.1.1.1,ev_scale,ev_id,scale2,sq]

theorem forward {A : M} {d : ℤ} {t y : V} {n : ℕ} (f : form d A)
    (h : Pt n t) (e : A.ev t=y.scale d) : Pt n y := by
  simp only [form,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  obtain ⟨⟨⟨fa,odd⟩,fj⟩,fk⟩ := f
  have hd : d≠0 := by omega
  constructor
  · have g := similar fa t
    rw [e,norm_scale,h.eqn] at g
    exact mul_left_cancel₀ (pow_ne_zero _ hd) g
  have h4 : (d*d)%4=(1:ℤ)%4 := by
    rw [Int.mul_emod]
    rcases (show d%4=1 ∨ d%4=3 by omega) with g|g <;> rw [g] <;> decide
  have ok {a b : V} (ha : red t 4=a) (hb : red (A.ev a) 4=red (b.scale d) 4) :
      red y 4=red b 4 := by
    have l := red_ev (red_self t 4) A
    rw [ha,e,hb] at l
    have r := red_right l d
    rw [scale2,scale2,red_factor _ h4,red_factor _ h4] at r
    exact r.symm
  rcases h.par with q|q
  · rcases fj with g|g
    · exact Or.inl (ok q g)
    · exact Or.inr (ok q g)
  rcases fk with g|g
  · exact Or.inl (ok q g)
  · exact Or.inr (ok q g)

theorem unit_move {t : V} {n : ℕ} {A : M} (h : Pt n t) (f : form 1 A) : Pt n (A.ev t) :=
  forward f h (by simp [V.scale])

theorem unit_primitive {t : V} {A : M} (h : Primitive t) (f : form 1 A) : Primitive (A.ev t) := by
  obtain ⟨w,hw⟩ := h
  have b := back (t:=t) (y:=A.ev t) f (by simp [V.scale])
  exact ⟨A.ev w,by rw [transpose,b,right_scale,hw,one_mul]⟩

private def Line (p : ℤ) (t r : V) : Prop := ∃ k : ℤ, red t p=red (r.scale k) p

theorem Line.symm_map {p : ℤ} {t r : V} (h : Line p t r) (A : M) :
    Line p (A.ev t) (A.ev r) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,by rw [←scale_ev];exact red_ev h A⟩

theorem Line.trans {p : ℤ} {t r x : V} (h : Line p t r) (g : Line p r x) : Line p t x := by
  obtain ⟨k,h⟩ := h
  obtain ⟨l,g⟩ := g
  refine ⟨l*k,?_⟩
  rw [h,red_right g,scale2]

theorem Line.divisible {p : ℤ} {t r : V} (h : Line p t r) (e : red r p=V.zero) :
    red t p=V.zero := by
  obtain ⟨k,h⟩ := h
  have f := red_right (e.trans (show V.zero=red V.zero p by simp [V.zero,red])) k
  rw [h,f]
  simp [red,V.zero,V.scale]

theorem Line.unscale {p d a : ℤ} {t r : V} (g : (d*a)%p=1%p)
    (h : Line p (t.scale d) r) : Line p t r := by
  apply Line.trans _ h
  exact ⟨a,by rw [scale2,red_factor _ g]⟩

private def Tag (p : ℤ) (t w r : V) : Prop := red t 3=w ∧ Line p t r

theorem move_p {p b : ℤ} {t w r : V} {n : ℕ} (h : Pt n t) (e : Tag p t w r)
    (g : (p*b)%3=1) {A : M} (f : form p A) (d : red (A.ev r) p=V.zero) :
    ∃ y, Pt n y ∧ A.ev t=y.scale p ∧ red (A.tr.ev y) p=V.zero ∧
      red y 3=red ((A.ev w).scale b) 3 := by
  obtain ⟨y,eq⟩ := get_scale ((e.2.symm_map A).divisible d)
  refine ⟨y,forward f h eq,eq,by rw [back f eq,red_zero],?_⟩
  have l := red_ev (red_self t 3) A
  rw [e.1,eq] at l
  rw [red_right l b,scale2,red_factor _ (show (p*b)%3=1%3 from g)]

end Cover13

/-
# The two sign conditions

A test has rows r,s,h with 3r(t)^2+s(t)^2+2h(t)^2=6‖t‖².
Use u = -r(t), v = -s(t)/3 and x = h(t)/6. If n is missed,
at least one of r(t),s(t) must be strictly positive.
-/
namespace Cover13

private def tests : List M := [
  ⟨⟨-1,0,-1⟩,⟨1,-2,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨-1,0,-1⟩,⟨1,2,-1⟩,⟨1,-1,-1⟩⟩,
  ⟨⟨-1,0,1⟩,⟨1,-2,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨-1,0,1⟩,⟨1,2,1⟩,⟨1,-1,1⟩⟩,
  ⟨⟨0,-1,-1⟩,⟨-2,1,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨0,-1,-1⟩,⟨2,1,-1⟩,⟨-1,1,-1⟩⟩,
  ⟨⟨0,-1,1⟩,⟨-2,1,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨0,-1,1⟩,⟨2,1,1⟩,⟨-1,1,1⟩⟩,
  ⟨⟨0,1,-1⟩,⟨-2,1,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨0,1,-1⟩,⟨2,1,1⟩,⟨-1,1,1⟩⟩,
  ⟨⟨0,1,1⟩,⟨-2,1,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨0,1,1⟩,⟨2,1,-1⟩,⟨-1,1,-1⟩⟩,
  ⟨⟨1,0,-1⟩,⟨1,-2,1⟩,⟨1,1,1⟩⟩,
  ⟨⟨1,0,-1⟩,⟨1,2,1⟩,⟨1,-1,1⟩⟩,
  ⟨⟨1,0,1⟩,⟨1,-2,-1⟩,⟨1,1,-1⟩⟩,
  ⟨⟨1,0,1⟩,⟨1,2,-1⟩,⟨1,-1,-1⟩⟩]

private def testShape (A : M) : Bool :=
  decide (A.tr.mul ⟨A.u.scale 3,A.v,A.w.scale 2⟩=ident.scale 6) &&
    [J,K].all fun x => decide (A.u.dot x%2=1) && decide (A.v.dot x%4=3) &&
                      decide (A.w.dot x%2=0)

theorem shapes : tests.all testShape := by decide +kernel

private def pass (w : V) (A : M) : Bool := decide (red (A.ev w) 3=⟨1,0,0⟩)

private def clauses (w : V) : List (V × V) :=
  (tests.filter (pass w)).map fun A => (A.u,A.v)

private def Forces (L : List (V × V)) (t : V) : Prop :=
  ∀ q ∈ L, 0<q.1.dot t ∨ 0<q.2.dot t

theorem sign_eq {A : M} (ok : testShape A) (t : V) :
    3*(A.u.dot t)^2+(A.v.dot t)^2+2*(A.w.dot t)^2=6*norm t := by
  let S : M := ⟨A.u.scale 3,A.v,A.w.scale 2⟩
  have g : A.tr.mul S=ident.scale 6 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok).1
  have e : (A.ev t).dot (S.ev t)=6*norm t := by
    rw [transpose,←ev_mul,g,ev_scale,ev_id,right_scale,norm]
  rw [←e]
  simp only [S,M.ev,V.dot,V.scale]
  ring

theorem sign_res {n : ℕ} {t : V} (pt : Pt n t) {A : M} (ok : testShape A) :
    A.u.dot t%2=1 ∧ A.v.dot t%4=3 ∧ A.w.dot t%2=0 := by
  have mem : red t 4 ∈ [J,K] := by simpa using pt.par
  have j := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp ok).2 _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at j
  have v : A.v.dot (red t 4)%4=A.v.dot t%4 := red_dot (red_self t 4) _
  have u : A.u.dot (red t 4)%4=A.u.dot t%4 := red_dot (red_self t 4) _
  have w : A.w.dot (red t 4)%4=A.w.dot t%4 := red_dot (red_self t 4) _
  omega

theorem signs {n : ℕ} {t w : V} (pt : Pt n t) (e : red t 3=w)
    (bad : ¬Good n) : Forces (clauses w) t := by
  rintro q hq
  obtain ⟨A,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨ha,hg⟩ := List.mem_filter.mp ha
  have ok := List.all_eq_true.mp shapes A ha
  have eq := sign_eq ok t
  rw [pt.eqn] at eq
  have r := sign_res pt ok
  have f : red (A.ev t) 3=⟨1,0,0⟩ := by
    rw [←red_ev (red_self t 3) A,e]
    exact of_decide_eq_true hg
  simp only [red,M.ev,V.mk.injEq] at f
  change 0<A.u.dot t ∨ 0<A.v.dot t
  by_contra! h
  let x := A.w.dot t/6
  let v := -(A.v.dot t/3)
  have k : A.w.dot t=6*x := by dsimp [x];omega
  have l : A.v.dot t= -3*v := by dsimp [v];omega
  apply bad
  refine OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.squares (x:=x) (u:= -A.u.dot t) (v:=v) ?_ (by omega) (by omega) (by omega) (by omega)
  rw [k,l] at eq
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination -eq

private def pull (A : M) (q : V × V) := (q.1.row A,q.2.row A)

theorem pulled {x y : V} {L : List (V × V)} {d : ℤ} {A : M}
    (e : A.ev x=y.scale d) (hd : 0<d) (h : Forces L y) : Forces (L.map (pull A)) x := by
  intro q hq
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hq
  simp only [pull,dot_row,e,right_scale]
  exact (h z hz).imp (mul_pos hd) (mul_pos hd)

private def remote (w : V) (A : M) (b : ℤ) :=
  (clauses (red ((A.ev w).scale b) 3)).map (pull A)

theorem foreign {p b : ℤ} {t w r : V} {n : ℕ} (h : Pt n t)
    (e : Tag p t w r) (bad : ¬ Good n) (g : (p*b)%3=1) (hp : 0<p)
    {A : M} (f : form p A) (d : red (A.ev r) p=V.zero) :
    Forces (remote w A b) t := by
  obtain ⟨y,py,eq,_,wy⟩ := move_p h e g f d
  exact pulled eq hp (signs py wy bad)

theorem Forces.join {L R : List (V × V)} {x : V} (h : Forces L x) (g : Forces R x) :
    Forces (L++R) x := by
  intro q hq
  exact (List.mem_append.mp hq).elim (h q) (g q)

end Cover13

/- Linear certificates for sign obstructions. -/
namespace Cover13

private def Positive (v : V) (C : List V) : Prop := ∀ r ∈ C, 0 < r.dot v

private def witness (a b c d : V) (w x y z : ℤ) : Bool :=
  decide (0 < w) && decide (0 ≤ x) && decide (0 ≤ y) && decide (0 ≤ z) &&
  decide ((((a.scale w).add (b.scale x)).add (c.scale y)).add (d.scale z) = V.zero)

theorem witness_false {a b c d : V} {w x y z : ℤ} {t : V}
    (ha : 0 < a.dot t) (hb : 0 < b.dot t) (hc : 0 < c.dot t) (hd : 0 < d.dot t)
    (h : witness a b c d w x y z) : False := by
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨hw,hx⟩,hy⟩,hz⟩,e⟩
  have g := congrArg (fun i : V => i.dot t) e
  rw [dot_add,dot_add,dot_add,dot_scale,dot_scale,dot_scale,dot_scale] at g
  have q := add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos hw ha) (mul_nonneg hx hb.le))
      (mul_nonneg hy hc.le)) (mul_nonneg hz hd.le)
  rw [g] at q
  simp [V.zero,V.dot] at q

/-- Up to four indices. Use the minors or the Gram
identity to recover the integer weights, then verify them directly. -/
private def circuit (C : List V) (E : V) (w : ℕ) : Bool :=
  let a := C[w%64]?.getD E
  let b := C[(w >>> 6)%64]?.getD E
  let c := C[(w >>> 12)%64]?.getD E
  let d := C[(w >>> 18)%64]?.getD E
  if (w >>> 12)%64 = 63 then
    witness a b c d (b.dot b) (-(a.dot b)) 0 0
  else if (w >>> 18)%64 = 63 then
    let f := a.cross b
    witness a b c d ((b.cross c).dot f) ((c.cross a).dot f) (f.dot f) 0
  else
    let f := a.cross b
    let g := c.cross d
    witness a b c d |b.dot g| |a.dot g| |d.dot f| |c.dot f|

private def conflict (C : List V) (w : ℕ) : Bool :=
  match C with
  | [] => false
  | a::as => circuit (a::as) a w

theorem conflict_false {C : List V} {v : V} {w : ℕ}
    (h : Positive v C) (g : conflict C w) : False := by
  cases C with
  | nil => contradiction
  | cons E D =>
  let C := E::D
  change circuit C E w = true at g
  have ok (i : ℕ) : 0 < (C[i]?.getD E).dot v := by
    cases e : C[i]? with
    | none => exact h E (List.mem_cons_self ..)
    | some r => exact h r (List.mem_of_getElem? e)
  unfold circuit at g
  dsimp only at g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  split at g
  · exact witness_false (ok _) (ok _) (ok _) (ok _) g
  exact witness_false (ok _) (ok _) (ok _) (ok _) g

/-- The two data fields store homogeneous inequalities and the leaf certificate. -/
private structure Cell where
  rows : List V
  code : ℕ

private def Cell.rank (c : Cell) : ℕ := c.code%32
private def Cell.lane (c : Cell) : ℕ := (c.code >>> 5)%4
private def Cell.axis (c : Cell) : V :=
  ⟨((c.code >>> 7)%64 : ℕ)-(32:ℤ), ((c.code >>> 13)%64 : ℕ)-(32:ℤ), ((c.code >>> 19)%64 : ℕ)-(32:ℤ)⟩

private structure Tree where
  nodes : ℕ
  cuts : List V
  leaves : List ℕ

private def branch (q : V × V) (i : ℕ) :=
  if i%2=0 then (q.1, some q.2) else (q.2, some q.1)

private def splitAt (F : List (V × V)) (cuts : List V) (i : ℕ) : V × Option V :=
  let q := if i<24 then
    match F[i/2]? with
    | some z => branch z i
    | none => (V.zero,none)
  else (cuts[i-24]?.getD V.zero, none)
  if (q.1.x+q.1.y)%2=1 then q else (⟨1,0,0⟩,none)

private def reject (q : V × Option V) (L : List V) : List V :=
  (q.1.scale (-1)) :: (q.2.toList ++ L)

theorem odd_row {n : ℕ} {t a : V} (pt : Pt n t) (e : (a.x+a.y)%2=1) :
    a.dot t≠0 := by
  have g : red t 2=red J 2 := by
    have f := pt.par
    simp only [red,J,K,V.mk.injEq] at f ⊢
    omega
  have r : a.dot t%2=a.dot J%2 := red_dot g _
  rw [show a.dot J=a.x+a.y by simp [V.dot,J],e] at r
  intro k
  rw [k] at r
  contradiction

theorem branch_forced {t : V} {F : List (V × V)} (h : Forces F t)
    (cuts : List V) (i : ℕ) :
    let q := splitAt F cuts i
    (q.1.x+q.1.y)%2=1 ∧ (0<q.1.dot t ∨ Positive t q.2.toList) := by
  have aux (q : V × Option V) (g : 0<q.1.dot t ∨ Positive t q.2.toList) :
      let u := if (q.1.x+q.1.y)%2=1 then q else (⟨1,0,0⟩,none)
      (u.1.x+u.1.y)%2=1 ∧ (0<u.1.dot t ∨ Positive t u.2.toList) := by
    dsimp only
    split
    · exact ⟨by assumption,g⟩
    simp [Positive]
  unfold splitAt
  apply aux
  split
  · split
    next z hz =>
      have k := h z (List.mem_of_getElem? hz)
      unfold branch
      split
      · simpa [Positive] using k
      · simpa [Positive] using k.symm
    · simp [Positive]
  · simp [Positive]

theorem alternatives {n : ℕ} {t : V} {F : List (V × V)} {L : List V}
    (pt : Pt n t) (h : Forces F t) (g : Positive t L)
    (cuts : List V) (i : ℕ) :
    let q := splitAt F cuts i
    Positive t (q.1::L) ∨ Positive t (reject q L) := by
  let q := splitAt F cuts i
  obtain ⟨f,b⟩ := branch_forced h cuts i
  by_cases e : 0 < q.1.dot t
  · exact Or.inl (by simpa only [Positive,List.forall_mem_cons] using And.intro e g)
  have z : 0 < (q.1.scale (-1)).dot t := by
    rw [dot_scale]
    have := odd_row pt f
    change q.1.dot t≠0 at this
    omega
  right
  have k : Positive t q.2.toList := b.resolve_left e
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact z
  exact (List.mem_append.mp hr).elim (k r) (g r)

/-- Preorder with 32-bit words. A fork holds its row selector and the
offset to the right subtree. A leaf holds a contradiction or a table index. -/
private def readCells (F : List (V × V)) (T : Tree) : ℕ → ℕ → List V → List Cell
  | 0, _, L => [⟨L,0⟩]
  | d+1, i, L =>
    let j := (T.nodes >>> (i*32))%4294967296
    if j%2=0 then
      [⟨L,if j%4=0 then (j >>> 2)*128 else T.leaves[j >>> 2]?.getD 0⟩]
    else
      let q := splitAt F T.cuts ((j >>> 1)%256)
      readCells F T d (i+1) (q.1::L) ++ readCells F T d (i+(j >>> 9)) (reject q L)

theorem covered {n : ℕ} {t : V} {F : List (V × V)}
    (pt : Pt n t) (h : Forces F t) (T : Tree) (d i : ℕ) {L : List V}
    (g : Positive t L) : ∃ c ∈ readCells F T d i L, Positive t c.rows := by
  induction d generalizing i L with
  | zero => exact ⟨_,List.mem_singleton_self _,g⟩
  | succ d ih =>
    rw [readCells]
    dsimp only
    split
    · exact ⟨_,List.mem_singleton_self _,g⟩
    let j := (T.nodes >>> (i*32))%4294967296
    rcases alternatives pt h g T.cuts ((j >>> 1)%256) with a|a
    · obtain ⟨c,hc,e⟩ := ih (i+1) a
      exact ⟨c,List.mem_append_left _ hc,e⟩
    obtain ⟨c,hc,e⟩ := ih (i+(j >>> 9)) a
    exact ⟨c,List.mem_append_right _ hc,e⟩

end Cover13

/-
# Rigidity along the two reflections

At each surviving cell the certificate proposes a short axis. Both
3-reflections transport the axis (up to sign) into the next axis.
Induct on the exponent to show that the cross product is divisible by
every power of 3. The two mirrors and the axis are independent modulo 3.
-/
namespace Cover13

private def co (A : M) : M := ⟨A.v.cross A.w, A.w.cross A.u, A.u.cross A.v⟩

theorem cross_ev (A : M) (t a : V) :
    (A.ev t).cross (A.ev a)=(co A).ev (t.cross a) := by
  apply V.ext <;> simp only [co,M.ev,V.dot,V.cross] <;> ring

theorem cross_scale (t a : V) (d e : ℤ) :
    (t.scale d).cross (a.scale e)=(t.cross a).scale (d*e) := by
  apply V.ext <;> simp only [V.scale,V.cross] <;> ring

private def mirror (g : V) : M :=
  (ident.scale 3).sub ⟨g.scale (2*g.x), g.scale (2*g.y), g.scale (2*g.z)⟩

theorem mirror_ev (g v : V) :
    (mirror g).ev v=(v.scale 3).add (g.scale (-2*g.dot v)) := by
  apply V.ext <;> simp only [mirror,M.ev,V.dot,V.scale,V.add,M.sub,V.sub,M.scale,ident] <;> ring

private def coTest (A : M) : Bool := decide (co A=A.scale 3) || decide (co A=A.scale (-3))

private def aligned (A : M) (a b : V) : Bool :=
  decide (A.ev a=b.scale 3) || decide (A.ev a=b.scale (-3))

theorem cross_step {t a y b u v : V} {A : M} {m : ℤ} (hm : m≠0)
    (ha : coTest A) (hb : aligned A a b) (e : A.ev t=y.scale 3)
    (h : t.cross a=u.scale m) (g : y.cross b=v.scale m) :
    red (A.ev u) 3=V.zero := by
  simp only [coTest,aligned,Bool.or_eq_true,decide_eq_true_eq] at ha hb
  obtain ⟨i,hi,f⟩ : ∃ i : ℤ, i*i=1 ∧ co A=A.scale (3*i) := by
    rcases ha with h|h
    · exact ⟨1,by decide,h⟩
    exact ⟨-1,by decide,by simpa using h⟩
  obtain ⟨j,k⟩ : ∃ j : ℤ, A.ev a=b.scale (3*j) := by
    rcases hb with h|h
    · exact ⟨1,h⟩
    exact ⟨-1,by simpa using h⟩
  have w := cross_ev A t a
  rw [e,k,cross_scale,g,h,f,ev_scale,scale_ev,scale2,scale2] at w
  have hv : (A.ev u).scale i=(v.scale j).scale 3 := by
    apply cancel_scale (d:=m*3) _ (by exact mul_ne_zero hm (by decide))
    rw [scale2,scale2,scale2,show i*(m*3)=m*(3*i) by ring,show j*(3*(m*3))=m*(3*(3*j)) by ring]
    exact w.symm
  have r := congrArg (fun t : V => t.scale i) hv
  simp only [scale2] at r
  rw [hi,show j*3*i=j*i*3 by ring,←scale2] at r
  simpa [V.scale] using (show red ((A.ev u).scale 1) 3=V.zero by rw [r,red_zero])

theorem mirror_zero {g v : V} (hx : g.x=1) {P : M} (f : form 1 P)
    (h : red ((P.mul (mirror g)).ev v) 3=V.zero) : g.dot v%3=0 := by
  rw [ev_mul] at h
  let w := (mirror g).ev v
  obtain ⟨y,ey⟩ := get_scale h
  have e : w=(P.tr.ev y).scale 3 := by
    have k := back (t:=w) (y:=P.ev w) f (by simp [V.scale])
    rw [ey,scale_ev] at k
    rw [show w.scale 1=w by simp [V.scale]] at k
    exact k.symm
  have hx3 := congrArg V.x e
  dsimp [w] at hx3
  rw [mirror_ev] at hx3
  simp only [V.add,V.scale,hx] at hx3
  omega

theorem orth_axis {t a u : V} {m : ℤ} (hm : m≠0) (e : t.cross a=u.scale m) :
    a.dot u=0 := by
  apply mul_left_cancel₀ hm
  rw [mul_zero,←right_scale,←e]
  simp only [V.cross,V.dot]
  ring

private def independent (g h a : V) : Bool :=
  decide (g.dot (h.cross a)%3≠0)

theorem dual_sum (g h a u : V) :
    u.scale (g.dot (h.cross a)) =
      (((h.cross a).scale (g.dot u)).add ((a.cross g).scale (h.dot u))).add
        ((g.cross h).scale (a.dot u)) := by
  apply V.ext <;> simp only [V.cross,V.scale,V.dot,V.add] <;> ring

theorem pin {g h a u : V} (ok : independent g h a)
    (e : g.dot u%3=0) (f : h.dot u%3=0) (k : a.dot u=0) :
    ∃ v : V, u=v.scale 3 := by
  obtain ⟨i,hi⟩ := Int.dvd_iff_emod_eq_zero.mpr e
  obtain ⟨j,hj⟩ := Int.dvd_iff_emod_eq_zero.mpr f
  let v := ((h.cross a).scale i).add ((a.cross g).scale j)
  have eq : u.scale (g.dot (h.cross a))=v.scale 3 := by
    rw [dual_sum,hi,hj,k]
    apply V.ext <;> simp only [v,V.add,V.scale] <;> ring
  apply get_scale
  have d : g.dot (h.cross a)%3≠0 := of_decide_eq_true ok
  have d2 : (g.dot (h.cross a)*g.dot (h.cross a))%3=1%3 := by
    rw [Int.mul_emod]
    rcases (show g.dot (h.cross a)%3=1 ∨ g.dot (h.cross a)%3=2 by omega) with r|r <;>
      rw [r] <;> decide
  rw [←red_factor u d2,←scale2,eq,scale2,mul_comm,←scale2,red_zero]

theorem pow_vanish {x : ℤ} (h : ∀ k : ℕ, (3:ℤ)^k ∣ x) : x=0 := by
  by_contra hx
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt x.natAbs (show 1 < (3:ℕ) by decide)
  have g := Nat.le_of_dvd (Int.natAbs_pos.mpr hx) (Int.natAbs_dvd_natAbs.mpr (h k))
  rw [Int.natAbs_pow] at g
  exact Nat.not_le.mpr hk g

theorem parallel {t a : V} (h : ∀ k : ℕ, ∃ v : V, t.cross a=v.scale (3^k)) :
    t.cross a=V.zero := by
  apply V.ext <;> apply pow_vanish <;> intro k <;> obtain ⟨v,e⟩ := h k <;>
    rw [e] <;> simp only [V.scale] <;> exact dvd_mul_left _ _

theorem short {t a : V} {n : ℕ} (pt : Pt n t) (pr : Primitive t)
    (h : t.cross a=V.zero) (lo : 0<norm a) (hi : norm a≤314) : n≤26 := by
  obtain ⟨u,e⟩ := pr
  have l : t.scale (u.dot a)=(a.scale (u.dot t)).add (u.cross (t.cross a)) := by
    apply V.ext <;> simp only [V.scale,V.dot,V.add,V.cross] <;> ring
  rw [e,h,show (a.scale 1).add (u.cross V.zero)=a by simp [V.scale,V.add,V.cross,V.zero]] at l
  rw [←l,norm_scale,pt.eqn] at lo hi
  have g : 1≤(u.dot a)^2 := by
    have pos := sq_nonneg (u.dot a)
    by_contra! k
    rw [show (u.dot a)^2=0 by omega,zero_mul] at lo
    omega
  have z := mul_le_mul_of_nonneg_right g (show 0≤12*(n:ℤ)+2 by omega)
  omega

end Cover13

/- Tables of projective residues and instructions for normalizing a point. -/
namespace Cover13

private structure State where
  w : V
  r : V
  g : V
  h : V
  A : M
  B : M
  T : Tree
  l₀ : ℕ
  l₁ : ℕ
  l₂ : ℕ
  l₃ : ℕ

private structure Book where
  p : ℕ
  b : ℤ
  f : ℤ
  residues : List ℤ
  lines : List V
  proj : ℕ
  states : List State
  roots : ℕ

private def State.cells (s : State) (b : ℤ) : List Cell :=
  readCells (clauses s.w ++ remote s.w s.A b ++ remote s.w s.B b) s.T 32 0 []

private def Hit (B : Book) (n : ℕ) : Prop := (12*(n:ℤ)+2)%B.p∈B.residues

private def rounds (p : ℕ) : List V :=
  (List.range p).flatMap fun (x : ℕ) => (List.range p).flatMap fun (y : ℕ) =>
    (List.range p).map fun (z : ℕ) => ⟨x,y,z⟩

theorem rounds_mem (t : V) {p : ℕ} (hp : 0<(p:ℤ)) : red t p∈rounds p := by
  have aux (z : ℤ) : (z%p).toNat∈List.range p :=
    List.mem_range.mpr (by have := Int.emod_lt_of_pos z hp;omega)
  refine List.mem_flatMap.mpr ⟨_,aux t.x,List.mem_flatMap.mpr ⟨_,aux t.y,
    List.mem_map.mpr ⟨_,aux t.z,?_⟩⟩⟩
  simp only [red,Int.toNat_of_nonneg (Int.emod_nonneg _ hp.ne')]

private def residues3 : List V := (rounds 3).filter fun v => decide (norm v%3=2)

theorem mod3 {n : ℕ} {t : V} (pt : Pt n t) : red t 3∈residues3 := by
  refine List.mem_filter.mpr ⟨rounds_mem t (by decide),decide_eq_true ?_⟩
  have g : norm (red t 3)%3=norm t%3 := red_norm (red_self t 3)
  rw [g,pt.eqn]
  omega

private def projection (B : Book) (v : V) : Bool :=
  if norm v%B.p∈B.residues then
    let i := v.x.toNat+B.p*(v.y.toNat+B.p*v.z.toNat)
    let j := B.proj >>> (16*i)
    match B.lines[j%256]? with
    | none => false
    | some r =>
      decide (v=red (r.scale ((j >>> 8)%16 : ℕ)) B.p) &&
      decide (red r B.p=red (v.scale ((j >>> 12)%16 : ℕ)) B.p)
  else true

private def projects (B : Book) : Bool := (rounds B.p).all (projection B)

theorem project {B : Book} {n : ℕ} {t : V} (ok : projects B)
    (hp : 0<(B.p:ℤ)) (hit : Hit B n) (pt : Pt n t) :
    ∃ r ∈ B.lines, Line B.p t r ∧ Line B.p r t := by
  have rv : norm (red t B.p)%B.p=norm t%B.p := red_norm (red_self t B.p)
  have f := List.all_eq_true.mp ok _ (rounds_mem t hp)
  unfold projection at f
  rw [if_pos (by rw [rv,pt.eqn];exact hit)] at f
  dsimp only at f
  split at f
  · contradiction
  next r hr =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at f
    exact ⟨r,List.mem_of_getElem? hr,⟨_,f.1⟩,⟨_,f.2.trans (red_right (red_self t B.p) _)⟩⟩

private def symmetries : List M :=
  [ident, ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,-1⟩⟩,
   ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,1⟩⟩, ⟨⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,-1⟩⟩]

private structure Link where
  src : V × V
  code : ℕ

private def Link.P (l : Link) := symmetries[l.code%4]?.getD ident
private def Link.toState (l : Link) (B : Book) := B.states[(l.code >>> 2)%4096]?
private def Link.coeff (l : Link) := (l.code >>> 14)%64

private def links : List (V × V) → ℕ → List Link
  | [], _ => []
  | x::xs, k => ⟨x,k%1048576⟩ :: links xs (k >>> 20)

theorem has_link {x : V × V} {S : List (V × V)} (h : x∈S) (k : ℕ) :
    ∃ l ∈ links S k, l.src=x := by
  induction S generalizing k with
  | nil => contradiction
  | cons a s ih =>
    rw [links]
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨_,List.mem_cons_self ..,rfl⟩
    obtain ⟨l,g,f⟩ := ih h (k >>> 20)
    exact ⟨l,List.mem_cons_of_mem _ g,f⟩

private def checkLink (B : Book) (l : Link) : Bool :=
  match l.toState B with
  | none => false
  | some s =>
    form 1 l.P && decide (red (l.P.ev l.src.1) 3=s.w) &&
    decide (red (l.P.ev l.src.2) B.p=red (s.r.scale l.coeff) B.p)

private structure Here (B : Book) (n : ℕ) (s : State) (t : V) : Prop where
  mem : s∈B.states
  pt : Pt n t
  tag : Tag B.p t s.w s.r

theorem link_sound {B : Book} {n : ℕ} {x : V × V} {L : List (V × V)} {k : ℕ}
    (ok : (links L k).all (checkLink B)) (hx : x∈L)
    {t : V} (h : Pt n t) (tag : Tag B.p t x.1 x.2) :
    ∃ l ∈ links L k, ∃ s, l.toState B=some s ∧ form 1 l.P ∧ Here B n s (l.P.ev t) := by
  obtain ⟨l,hl,rfl⟩ := has_link hx k
  have g := List.all_eq_true.mp ok _ hl
  unfold checkLink at g
  split at g
  · contradiction
  next s hs =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at g
    refine ⟨l,hl,s,hs,g.1.1,List.mem_of_getElem? hs,unit_move h g.1.1,?_,
      (tag.2.symm_map l.P).trans ⟨_,g.2⟩⟩
    rw [←red_ev (red_self t 3) l.P,tag.1,g.1.2]

private def entries (B : Book) : List (V × V) := residues3.product B.lines

private def ready (B : Book) : Bool := decide (0<(B.p:ℤ)) && decide ((B.p*B.b)%3=1) &&
  decide ((3*B.f)%B.p=1%B.p) && projects B && (links (entries B) B.roots).all (checkLink B)

theorem initial {B : Book} {n : ℕ} (ok : ready B) (hit : Hit B n) :
    ∃ s t, Here B n s t ∧ Primitive t := by
  obtain ⟨t,h,p⟩ := start n
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨r,hr,f,_⟩ := project ok.1.2 ok.1.1.1.1 hit h
  obtain ⟨l,_,s,_,u,k⟩ := link_sound (x:=(red t 3,r)) ok.2
    (List.mem_product.mpr ⟨mod3 h,hr⟩) h ⟨rfl,f⟩
  exact ⟨s,l.P.ev t,k,unit_primitive p u⟩

end Cover13

/- Transport of points between projective states. -/
namespace Cover13

private def targets3 (s : State) (g : V) :=
  ([0,1,2] : List ℤ).map fun k => (red (s.w.add (g.scale k)) 3,(mirror g).ev s.r)

private def targetsp (B : Book) (s : State) (A : M) :=
  (B.lines.filter fun v => decide (red (A.tr.ev v) B.p=V.zero)).map fun v =>
    (red ((A.ev s.w).scale B.b) 3,v)

private def valid3 (B : Book) (s : State) (g : V) (k : ℕ) : Bool :=
  let L := links (targets3 s g) k
  decide (g.x=1) && decide (g.dot s.w%3=0) && form 3 (mirror g) &&
    L.all (checkLink B) && L.all (fun l => coTest (l.P.mul (mirror g)))

private def validp (B : Book) (s : State) (A : M) (k : ℕ) : Bool :=
  form B.p A && decide (red (A.ev s.r) B.p=V.zero) &&
    (links (targetsp B s A) k).all (checkLink B)

private def valid (B : Book) (s : State) : Bool :=
  valid3 B s s.g s.l₀ && valid3 B s s.h s.l₁ &&
    validp B s s.A s.l₂ && validp B s s.B s.l₃

private def goals (B : Book) (A : M) (L : List Link) : List (M × Cell) :=
  L.flatMap fun l =>
    match l.toState B with
    | none => []
    | some s => (s.cells B.b).map fun c => (l.P.mul A,c)

private def reach3 (B : Book) (s : State) (g : V) (k : ℕ) :=
  goals B (mirror g) (links (targets3 s g) k)

private def reachp (B : Book) (s : State) (A : M) (k : ℕ) :=
  goals B A (links (targetsp B s A) k)

private def reach (B : Book) (s : State) (i : ℕ) : List (M × Cell) :=
  if i=0 then reach3 B s s.g s.l₀
  else if i=1 then reach3 B s s.h s.l₁
  else if i=2 then reachp B s s.A s.l₂
  else reachp B s s.B s.l₃

private structure Live (B : Book) (n : ℕ) (s : State) (c : Cell) (t : V) : Prop where
  loc : Here B n s t
  mem : c∈s.cells B.b
  pos : Positive t c.rows

private structure Setup (B : Book) (n : ℕ) : Prop where
  ok : ready B
  hit : Hit B n
  paths : B.states.all (valid B)
  bad : ¬Good n

theorem land {B : Book} {s : State} {t : V} {n : ℕ} (cfg : Setup B n)
    (h : Here B n s t) : ∃ c, Live B n s c t := by
  have a := cfg.ok
  have b := List.all_eq_true.mp cfg.paths _ h.mem
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at a
  simp only [valid,validp,Bool.and_eq_true,decide_eq_true_eq] at b
  have j := signs h.pt h.tag.1 cfg.bad
  have k := foreign h.pt h.tag cfg.bad a.1.1.1.2 a.1.1.1.1 b.1.2.1.1 b.1.2.1.2
  have l := foreign h.pt h.tag cfg.bad a.1.1.1.2 a.1.1.1.1 b.2.1.1 b.2.1.2
  obtain ⟨c,e,f⟩ := covered h.pt ((j.join k).join l) s.T 32 0 (L:=[]) (by simp [Positive])
  exact ⟨c,h,e,f⟩

theorem on_road {B : Book} {n : ℕ} {s : State} {v : V} {L : List Link} {l : Link}
    (cfg : Setup B n) (hl : l∈L) (hs : l.toState B=some s)
    (loc : Here B n s (l.P.ev v)) {A : M} {t : V} {d : ℤ}
    (e : A.ev t=v.scale d) :
    ∃ c, Live B n s c (l.P.ev v) ∧ (l.P.mul A,c)∈goals B A L ∧
      (l.P.mul A).ev t=(l.P.ev v).scale d := by
  obtain ⟨c,m⟩ := land cfg loc
  refine ⟨c,m,List.mem_flatMap.mpr ⟨l,hl,?_⟩,by rw [ev_mul,e,scale_ev]⟩
  rw [hs]
  exact List.mem_map.mpr ⟨c,m.mem,rfl⟩

theorem go3 {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) {g : V} {k : ℕ} (check : valid3 B s g k) :
    ∃ s' c y P, Live B n s' c y ∧ (M.mul P (mirror g),c)∈reach3 B s g k ∧
      (P.mul (mirror g)).ev t=y.scale 3 ∧ g.x=1 ∧ form 1 P ∧ coTest (P.mul (mirror g)) := by
  have r := cfg.ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  simp only [valid3,Bool.and_eq_true,decide_eq_true_eq] at check
  have f := red_dot (red_self t 3) g
  rw [loc.tag.1] at f
  have h3 : g.dot t%3=0 := (show g.dot t%3=g.dot s.w%3 from f.symm).trans check.1.1.1.2
  obtain ⟨z,hz⟩ := Int.dvd_iff_emod_eq_zero.mpr h3
  let v := t.add (g.scale (-2*z))
  have eq : (mirror g).ev t=v.scale 3 := by
    rw [mirror_ev,hz]
    apply V.ext <;> simp only [v,V.add,V.scale] <;> ring
  have pv := forward check.1.1.2 loc.pt eq
  let a := (-2*z)%3
  have ha : a∈([0,1,2] : List ℤ) := by simp only [List.mem_cons,List.not_mem_nil];dsimp [a];omega
  have e : red v 3=red (s.w.add (g.scale a)) 3 := by
    exact add_red (by rw [←loc.tag.1,red_self])
      (left_red (show -2*z ≡ a [ZMOD 3] from (Int.emod_emod ..).symm) _)
  have m := loc.tag.2.symm_map (mirror g)
  rw [eq] at m
  have vr := Line.unscale r.1.1.2 m
  obtain ⟨l,hl,s',hs,fp,hy⟩ := link_sound (x:=(_, _)) check.1.2
    (List.mem_map.mpr ⟨a,ha,rfl⟩) pv ⟨e,vr⟩
  obtain ⟨c,hc,he,w⟩ := on_road cfg hl hs hy eq
  exact ⟨s',c,l.P.ev v,l.P,hc,he,w,check.1.1.1.1,fp,List.all_eq_true.mp check.2 _ hl⟩

theorem gop {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) {A : M} {k : ℕ} (check : validp B s A k) :
    ∃ s' c y P, Live B n s' c y ∧ (M.mul P A,c)∈reachp B s A k ∧
      (P.mul A).ev t=y.scale B.p := by
  have r := cfg.ok
  simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
  simp only [validp,Bool.and_eq_true,decide_eq_true_eq] at check
  obtain ⟨v,pv,eq,f,w⟩ := move_p loc.pt loc.tag r.1.1.1.2 check.1.1 check.1.2
  obtain ⟨u,hu,a,b⟩ := project r.1.2 r.1.1.1.1 cfg.hit pv
  have hg : red (A.tr.ev u) B.p=V.zero := (b.symm_map A.tr).divisible f
  obtain ⟨l,hl,s',hs,_,hy⟩ := link_sound (x:=(red ((A.ev s.w).scale B.b) 3,u)) check.2
    (List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,decide_eq_true hg⟩,rfl⟩) pv ⟨w,a⟩
  obtain ⟨c,hc,he,e⟩ := on_road cfg hl hs hy eq
  exact ⟨s',c,l.P.ev v,l.P,hc,he,e⟩

theorem go {B : Book} {n : ℕ} (cfg : Setup B n) {s : State} {t : V}
    (loc : Here B n s t) (i : ℕ) :
    ∃ s' c y, ∃ (A : M) (d : ℤ), Live B n s' c y ∧ (A,c)∈reach B s i ∧
      A.ev t=y.scale d ∧ 0<d := by
  have h := List.all_eq_true.mp cfg.paths _ loc.mem
  simp only [valid,Bool.and_eq_true] at h
  have hp : 0<(B.p:ℤ) := by
    have r := cfg.ok
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at r
    exact r.1.1.1.1
  unfold reach
  split
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h.1.1.1
    exact ⟨u,c,y,_,3,g,w,f,by decide⟩
  split
  · obtain ⟨u,c,y,P,g,w,f,_⟩ := go3 cfg loc h.1.1.2
    exact ⟨u,c,y,_,3,g,w,f,by decide⟩
  split
  · obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h.1.2
    exact ⟨u,c,y,_,_,g,w,f,hp⟩
  obtain ⟨u,c,y,P,g,w,f⟩ := gop cfg loc h.2
  exact ⟨u,c,y,_,_,g,w,f,hp⟩

end Cover13

/-
# The finite verification

Ranks 1 to 30 specify a direction in which the next point must have
strictly lower rank. Rank zero gives a local contradiction. At rank 31
both mirrors must carry the proposed axis into the next axis, up to sign.
-/
namespace Cover13

private def combination (L R : List V) (A : M) := L ++ R.map (fun v => v.row A)

private def contact (c : Cell) : List (M × Cell) → ℕ → Bool
  | [], _ => true
  | (A,e)::L, w =>
    if e.rank < c.rank then contact c L w
    else ((decide (c.rank=31) && aligned A c.axis e.axis) ||
      conflict (combination c.rows e.rows A) (w%16777216)) &&
      contact c L (w >>> 24)

private def both (B : Book) (s : State) :=
  reach3 B s s.g s.l₀ ++ reach3 B s s.h s.l₁

private def checkCell (B : Book) (s : State) (c : Cell) : Bool :=
  if c.rank=0 then conflict c.rows (c.code >>> 7)
  else if c.rank=31 then
    decide (0<norm c.axis) && decide (norm c.axis≤314) && independent s.g s.h c.axis &&
    contact c (both B s) (c.code >>> 25)
  else contact c (reach B s c.lane) (c.code >>> 7)

private def checkState (B : Book) (s : State) : Bool :=
  (s.cells B.b).all (checkCell B s)

private def checked (B : Book) : Bool := B.states.all (checkState B)

end Cover13

/- Soundness of the orbit certificate. -/
namespace Cover13

theorem compatible {t y : V} {L R : List V} {A : M} {d : ℤ}
    (a : Positive t L) (b : Positive y R) (e : A.ev t=y.scale d) (hd : 0<d) :
    Positive t (combination L R A) := by
  intro r hr
  rcases List.mem_append.mp hr with h|h
  · exact a _ h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
  rw [dot_row,e,right_scale]
  exact mul_pos hd (b _ hv)

theorem inspect {L : List (M × Cell)} {c e : Cell} {A : M} {w : ℕ}
    (h : contact c L w) (ha : (A,e)∈L)
    {t : V} (ok : Positive t (combination c.rows e.rows A)) :
    e.rank < c.rank ∨ (c.rank=31 ∧ aligned A c.axis e.axis) := by
  induction L generalizing w with
  | nil => contradiction
  | cons a L ih =>
    obtain ⟨M,f⟩ := a
    rw [contact] at h
    split at h
    next p =>
      rcases List.mem_cons.mp ha with g|g
      · cases g
        exact Or.inl p
      exact ih h g
    next p =>
      obtain ⟨z,r⟩ := (Bool.and_eq_true ..).mp h
      rcases List.mem_cons.mp ha with g|g
      · cases g
        rw [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at z
        exact Or.inr (z.resolve_right (conflict_false ok))
      exact ih r g

theorem cell_ok {n : ℕ} {B : Book} {s : State} {t : V} {c : Cell}
    (ok : checked B) (live : Live B n s c t) : checkCell B s c :=
  List.all_eq_true.mp (List.all_eq_true.mp ok _ live.loc.mem) _ live.mem

theorem surviving {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    {s : State} {t : V} {c : Cell} (live : Live B n s c t) : c.rank=31 := by
  suffices aux : ∀ r : ℕ, ∀ {s t c}, Live B n s c t → c.rank=r → c.rank=31 from
    aux _ live rfl
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro s t c v e
    have h := cell_ok ok v
    unfold checkCell at h
    split at h
    · exact (conflict_false v.pos h).elim
    split at h
    · assumption
    obtain ⟨s',f,y,A,d,w,z,p,q⟩ := go cfg v.loc c.lane
    rcases inspect h z (compatible v.pos w.pos p q) with l|l
    · rw [←e] at ih
      have g := ih f.rank l w rfl
      unfold Cell.rank at l g
      omega
    exact l.1

theorem active {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    {s : State} {t : V} {c : Cell} (live : Live B n s c t) :
    ((0<norm c.axis ∧ norm c.axis≤314) ∧ independent s.g s.h c.axis) ∧
      contact c (both B s) (c.code >>> 25) := by
  have h := cell_ok ok live
  simp only [checkCell,surviving cfg ok live,show (31:ℕ)≠0 by decide,if_false,if_true,
    Bool.and_eq_true,decide_eq_true_eq] at h
  exact h

theorem powers {n : ℕ} {B : Book} (cfg : Setup B n) (ok : checked B)
    (k : ℕ) {s : State} {t : V} {c : Cell} (live : Live B n s c t) :
    ∃ u : V, t.cross c.axis=u.scale (3^k) := by
  induction k generalizing s t c with
  | zero => exact ⟨t.cross c.axis,by simp [V.scale]⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih live
    have ne : (3:ℤ)^k≠0 := pow_ne_zero _ (by decide)
    have flag := List.all_eq_true.mp cfg.paths _ live.loc.mem
    simp only [valid,Bool.and_eq_true] at flag
    obtain ⟨⟨_,det⟩,h⟩ := active cfg ok live
    have side {g : V} {j : ℕ} (f : valid3 B s g j)
        (sub : ∀ a∈reach3 B s g j, a∈both B s) : g.dot u%3=0 := by
      obtain ⟨v,b,y,P,w,m,e,hx,fp,co⟩ := go3 cfg live.loc f
      obtain ⟨z,hz⟩ := ih w
      have a := inspect h (sub _ m) (compatible live.pos w.pos e (by decide))
      have eq : b.rank=c.rank := (surviving cfg ok w).trans (surviving cfg ok live).symm
      have f := a.resolve_left (not_lt.mpr eq.ge)
      exact mirror_zero hx fp (cross_step ne co f.2 e hu hz)
    obtain ⟨v,hv⟩ := pin det
      (side flag.1.1.1 (fun _ h => List.mem_append_left _ h))
      (side flag.1.1.2 (fun _ h => List.mem_append_right _ h)) (orth_axis ne hu)
    exact ⟨v,by rw [hu,hv,scale2,pow_succ,mul_comm]⟩

theorem fromBook {B : Book} (r : ready B) (p : B.states.all (valid B)) (h : checked B)
    {n : ℕ} (a : Hit B n) (l : 26<n) : Good n := by
  by_contra bad
  have cfg : Setup B n := ⟨r,a,p,bad⟩
  obtain ⟨s,t,loc,pr⟩ := initial r a
  obtain ⟨c,hc⟩ := land cfg loc
  obtain ⟨lo,hi⟩ := (active cfg h hc).1.1
  exact Nat.not_le.mpr l (short loc.pt pr (parallel (fun k => powers cfg h k hc)) lo hi)

end Cover13

namespace Cover13
theorem splitStates {B : Book} {L : List State} {i : ℕ}
    (h : (L.take i).all (checkState B)) (k : (L.drop i).all (checkState B)) :
    L.all (checkState B) := by
  rw [←List.take_append_drop i L,List.all_append,h,k]
  rfl

/- The 91 projective directions, coordinate table and 287 states modulo 3 and 13. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private def book13 : Book :=
  ⟨13,1,9,[1,3,4,9,10,12],[⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,3⟩,⟨0,1,4⟩,⟨0,1,9⟩,⟨0,1,10⟩,⟨1,0,0⟩,⟨1,0,3⟩,⟨1,0,4⟩,⟨1,0,9⟩,⟨1,0,10⟩,⟨1,1,1⟩,⟨1,1,5⟩,⟨1,1,6⟩,⟨1,1,7⟩,⟨1,1,8⟩,⟨1,1,12⟩,⟨1,2,2⟩,⟨1,2,3⟩,⟨1,2,5⟩,⟨1,2,8⟩,⟨1,2,10⟩,⟨1,2,11⟩,⟨1,3,0⟩,⟨1,3,2⟩,⟨1,3,5⟩,⟨1,3,8⟩,⟨1,3,11⟩,⟨1,4,0⟩,⟨1,4,5⟩,⟨1,4,6⟩,⟨1,4,7⟩,⟨1,4,8⟩,⟨1,5,1⟩,⟨1,5,2⟩,⟨1,5,3⟩,⟨1,5,4⟩,⟨1,5,5⟩,⟨1,5,6⟩,⟨1,5,7⟩,⟨1,5,8⟩,⟨1,5,9⟩,⟨1,5,10⟩,⟨1,5,11⟩,⟨1,5,12⟩,⟨1,6,1⟩,⟨1,6,4⟩,⟨1,6,5⟩,⟨1,6,8⟩,⟨1,6,9⟩,⟨1,6,12⟩,⟨1,7,1⟩,⟨1,7,4⟩,⟨1,7,5⟩,⟨1,7,8⟩,⟨1,7,9⟩,⟨1,7,12⟩,⟨1,8,1⟩,⟨1,8,2⟩,⟨1,8,3⟩,⟨1,8,4⟩,⟨1,8,5⟩,⟨1,8,6⟩,⟨1,8,7⟩,⟨1,8,8⟩,⟨1,8,9⟩,⟨1,8,10⟩,⟨1,8,11⟩,⟨1,8,12⟩,⟨1,9,0⟩,⟨1,9,5⟩,⟨1,9,6⟩,⟨1,9,7⟩,⟨1,9,8⟩,⟨1,10,0⟩,⟨1,10,2⟩,⟨1,10,5⟩,⟨1,10,8⟩,⟨1,10,11⟩,⟨1,11,2⟩,⟨1,11,3⟩,⟨1,11,5⟩,⟨1,11,8⟩,⟨1,11,10⟩,⟨1,11,11⟩,⟨1,12,1⟩,⟨1,12,5⟩,⟨1,12,6⟩,⟨1,12,7⟩,⟨1,12,8⟩,⟨1,12,12⟩],0xcc0b00000000000058402754b6118525000000000000115a000000006b0e4a290000581a00000000854c0000933c72570000000000006b3f00000000585200000000851300000000722600004a0400000000000000005830272bb63a853500000000000000003905cc216b484a313953580f271bb64b8556a4129334721e11440000cc2d000000003942584900000000851da4230000000011380000cc3300000000392a5820000000008546a43b0000000011320000cc396b1f4a3739155859274eb618850ca450932e7247112c0000000000000000000058362743b622852f0000000000000000a40200006b2700000000581400000000855100000000723e0000930300006b584a410000584d00000000851900009324720d00000000cc5500000000000058282716b64f853d00000000000011100000000000004a09390a0000000000000000a407930800000000cc0000006b334a460000583b00000000852a00009320723200000000cc116b0b4a250000000000000000000000009340725a11540000cc186b394a0c391f58502737b62e8515a4479359722c114e0000000000004a4c390e00002729b63c0000a457931a000000000000cc2200004a2f0000000000000000000000009336000011435802000000004a13393f0000000000000000a4269352000000002704000000004a5139270000000000000000a43e931400000000b603cc3a00004a3500000000000000000000000093300000112b8505000000004a19395800002741b6240000a40d934d000000000000cc4b6b214a56394858122731b6348553a41e930f7244111b0000cc4f6b554a3d000000000000000000000000932872101116000000006b2d4a1d0000582300000000854200009349723800000000000000000000000058072709b608850a00000000000000006b0000006b3600000000584300000000852200000000722f0000cc02cc126b0f4a213934581b2748b61e854ba431934472561153000000006b404a0b000058540000000085110000935a72250000000000006b140000000000002727b63e000000000000725100003903cc236b494a2d0000000000000000000000009338721d1142000000006b1a0000393c0000270eb6570000a4290000724c0000000000006b4d0000392400002758b60d0000a4410000721900000000cc3b6b204a3300000000000000000000000093327246112a000000006b52000000000000273fb62600000000000072130000a40400006b284a550000581600000000854f00009310723d00000000cc506b594a39392e584e271fb6478518a437932c720c1115000000006b3000000000582b00000000853a00000000723500001105cc070000000039080000000000000000a40900000000110a4a000000000000000000583e2751b61485270000000000000000cc03000000004a2a393300002746b6200000a432933b00000000000000006b3a0000000000002735b630000000000000722b00004a0500006b110000390b00002725b6400000a45a0000725400000000cc24000000000000580d2719b64d855800000000000011410000cc2e6b184a1539395847270cb659851fa42c9350724e11370000cc346b4b4a533921581e2756b60f8548a4449312721b11310000cc3c0000000000005857274cb61a850e0000000000001129000000006b4f000039550000273db6280000a410000072160000000000006b22000000000000272fb636000000000000724300009302000000004a42392d0000271db6490000a4389323000000000000000000000000000058262713b652853f00000000000000001104cc0800004a0a0000000000000000000000009307000011093900cc0c6b374a47394e58392750b615852ca418931f722e11590000cc1300004a26000000000000000000000000933f000011526b04cc196b414a0d00000000000000000000000093587224114d0000cc1d000000000000582d2723b642853800000000000011490000cc25000000003954580b00000000855aa4110000000011400000cc2f0000000039430000000000000000a4220000000011362702cc3500000000392b0000000000000000a43a000000001130b605cc3d0000000039165855000000008510a44f0000000011280000cc460000000000005833273bb62a853200000000000011200000cc4c6b294a57000000000000000000000000930e723c111a0000cc5100004a3e0000000000000000000000009327000011147203cc566b314a1e391b58212712b6538544a44b93487234110f000000006b090000000000002707b60a000000000000720800005800cc0d00000000394d5841000000008524a4190000000011580000000000004a2239360000000000000000a42f9343000000006b0200006b3b0000392000002733b6320000a4460000722a00000000cc1e6b124a4b390f58312721b6448534a456931b725311480000cc260000000039520000000000000000a41300000000113f5804000000004a1139400000270bb65a0000a4259354000000000000000000004a4f392800002755b6100000a43d9316000000000000cc3e0000000039140000000000000000a4510000000011278503cc476b504a18395958372739b62c852ea40c934e7215111f000000006b23000039490000272db6380000a41d0000724200000000000000004a3a39300000000000000000a435932b000000007205cc5700000000391a582900000000853ca44c00000000110e000000006b0700000000580900000000850800000000720a00002700cc0e00000000394c583c000000008529a41a0000000011570000000000004a2b39350000000000000000a430933a000000006b0500006b420000391d00002738b62d0000a4490000722300000000cc1f6b154a4e390c582e272cb6398537a4599318725011470000cc270000000039510000000000000000a41400000000113e5803000000004a16393d00002710b6550000a428934f000000000000000000004a5439250000275ab60b0000a4409311000000000000cc3f0000000039130000000000000000a4520000000011268504cc486b534a1b395658342744b6218531a40f934b7212111e000000006b2a0000394600002732b6330000a4200000723b00000000000000004a43392f0000000000000000a4369322000000007202cc580000000039195824000000008541a44d00000000110d000000006b0a0000000058080000000085090000000072070000b600cc0f6b344a48394b58442753b6128521a41b931e723111560000cc1400004a27000000000000000000000000933e000011516b03cc1a6b3c4a0e00000000000000000000000093577229114c0000cc200000000000005832272ab63b853300000000000011460000cc2800000000394f5810000000008555a41600000000113d0000cc3000000000393a0000000000000000a42b0000000011352705cc360000000039220000000000000000a44300000000112fb602cc40000000003911585a00000000850ba4540000000011250000cc4900000000000058382742b623852d000000000000111d0000cc4d6b244a58000000000000000000000000930d724111190000cc5200004a3f0000000000000000000000009326000011137204cc596b2e4a1f3918582c2715b6508539a44e93477237110c000000006b08000000000000270ab6070000000000007209000085000000000000000000583f2752b61385260000000000000000cc04000000004a23393800002749b61d0000a42d934200000000000000006b430000000000002736b62f000000000000722200004a0200006b160000391000002728b63d0000a4550000724f00000000cc29000000000000580e271ab64c8557000000000000113c0000cc316b1b4a1239445848270fb656851ea4219353724b11340000cc376b4e4a50392c581f2759b60c8547a43993157218112e0000cc410000000000005858274db619850d0000000000001124000000006b540000395a00002740b6250000a40b000072110000000000006b2b0000000000002730b635000000000000723a00009305000000004a3b393200002720b6460000a433932a000000000000000000000000000058272714b651853e00000000000000001103cc0900004a07000000000000000000000000930a00001108a40000006b3500000000583a00000000852b0000000072300000cc05cc156b0c4a2c393758182747b61f854ea42e933972591150000000006b3d4a100000584f0000000085160000935572280000000000006b130000000000002726b63f000000000000725200003904cc2a6b464a3200000000000000000000000093337220113b000000006b19000039410000270db6580000a4240000724d0000000000006b4c0000392900002757b60e0000a43c0000721a00000000cc426b1d4a38000000000000000000000000932d72491123000000006b51000000000000273eb62700000000000072140000a40300006b254a5a000058110000000085540000930b724000000000cc536b564a443931584b271eb648851ba4349321720f1112000000006b2f00000000582200000000854300000000723600001102cc0a0000000039090000000000000000a408000000001107930000006b384a49000058420000000085230000931d722d00000000cc166b104a28000000000000000000000000933d7255114f0000cc1b6b444a0f391e58532734b6318512a44893567221114b0000000000004a4d390d00002724b6410000a4589319000000000000cc2b00004a3000000000000000000000000093350000113a5805000000004a14393e0000000000000000a4279351000000002703000000004a5239260000000000000000a43f931300000000b604cc4300004a36000000000000000000000000932f000011228502000000004a1a39570000273cb6290000a40e934c000000000000cc4e6b2c4a5939475815272eb6378550a41f930c723911180000cc546b5a4a400000000000000000000000009325720b1111000000006b324a200000582a00000000853b000093467233000000000000000000000000580a2708b609850700000000000000007200cc10000000000000583d274fb61685280000000000001155000000006b0d4a240000581900000000854d0000934172580000000000006b3e00000000585100000000851400000000722700004a030000000000000000582f2722b643853600000000000000003902cc2c6b474a2e3950580c2718b64e8559a4159337721f11390000cc3200000000393b5846000000008520a42a0000000011330000cc38000000003923581d000000008549a44200000000112d0000cc446b1e4a3439125856274bb61b850fa453933172481121000000000000000000005835273ab62b85300000000000000000a40500006b2600000000581300000000855200000000723f0000930400006b574a3c0000584c00000000851a00009329720e00000000cc5a00000000000058252711b6548540000000000000110b0000000000004a0839070000000000000000a40a9309000000001100000000004a45394a0000000000000000a417931c00000000cc01000000000000000058172745b61c854a00000000000000006b01cc1700000000391c0000000000000000a44500000000114a4a01cc1c00004a4a000000000000000000000000931700001145390100006b450000000000002717b64a000000000000721c0000580100006b1700000000584500000000851c00000000724a0000270100006b4a00000000581c0000000085450000000072170000b60100006b1c000000000000274ab617000000000000724500008501cc4500004a17000000000000000000000000934a0000111ca401cc4a0000000039450000000000000000a41c00000000111793010000000000000000584a271cb645851700000000000000007201000000004a1c39170000000000000000a44a9345000000001101cc066b064a06390658062706b6068506a4069306720611060000,[⟨⟨0,1,1⟩,⟨0,0,1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x3042000040420c03f1010000308100000004090000082700000c2d03f08100003081000051010c0040020403ffc00800000419000008050050c2040040420c00504210004083040000000600000002000004310000080700000c2f0000100d0000142100001815000024130000280b00002c03,[⟨-94,11,13⟩],[0x16106012106012106018106014106014106001,0x7ff80822]⟩,0x2c4780815f2c15c,0x81a30836d08038,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d⟩,
  ⟨⟨0,1,1⟩,⟨0,1,0⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨0x304200003081000000000a00000006000004310000082500000c1103f0810000308004003040080040c10003f1010000718304003042000000042100304008000000020000042d00000807000010130000141d0000180d00001c1b0000200b00002403,[⟨79,-26,47⟩],[0x1020201420201020207e50801828201020201420201220207ff88414202010202001,43,0x7ff882fff8040c08800c088021]⟩,0x442a0405b080cc,0x42bf2c3ad2c0c8,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x416404148041340412404100040d8040c0040a00408004068040500403c04004⟩,
  ⟨⟨0,1,1⟩,⟨0,1,3⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f0c108003081000050c110004081000000041d0000082500000c1303f0800403f0c10803f0c2040040c10800304008005080040000000a0000000600000002000004330000083100000c1f000010270000140d0000180700001c0b0000201900002403,[⟨-86,7,41⟩,⟨-2,-1,7⟩],[0x114b01f,0x120080960080fff804920080960080c5,0x1201027ff8059000831601427ff8847e58031000837e50627e40627ff8841a006621]⟩,0x1c4571c08f240e8,0x1c25b10399100ac,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨0,1,4⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3042000040420c0040430800404300003001080000040d0000080900000c110000102303f0810000308100003002040040c1080000000a000004130000081d00300204004043080040010c0000000600000002000004170000081900000c0d0000101f000014070000202f0000240b00002803,[],[0x10006089,0x1a50e61208e29208e29a08e2980942fe48e281,0xe30609401209230608e306092306090306081]⟩,0x1c44d241031c0b0,0x2420f183c4180e4,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨0,1,9⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f081000050011003f0c00403f1c1180030010803f081000000000a00000006000004230000081f00000c130000101b0000142d0000182b00001c0f0000200903f0810003f0800400308100005080040040c2040060c20400000002000004110000082d00000c270000101d000014150000180b00001c03,[],[0x1010008e10009610c390100082,0x14008285,0x1a60e09a60211c582103]⟩,0x1846a180c728144,0x1824b0c3790c050,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨0,1,10⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810003f08100005040100060c2040040830000000411000000020000042900000c2f0000100f0000140903f0810000308100005103040050c008000004110050c1080040400c00504310003001080000040d0000081b00000c15000010230000182d00001c0b00002003,[],[0x7e38429c29009630a48c00a0a5]⟩,0x20421200332003c,0x202c71440414158,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,0,0⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3f081000040400c03f0c1080040830400708100006003140000041d0000081300000c2b000010190000140903f08100003080040030810000508304005084040040c00403f10100000004150000080500000c230000101b000014250000180b00001c03,[],[]⟩,0x4429080cf04058,0x2c223043f40413c,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184⟩,
  ⟨⟨0,1,1⟩,⟨1,0,3⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f08100003081000060420000504010000004150000081300000c0f0000100903f08100003080040040c204003001080050440800504310005100040000040d0000082500000c070000101f000014290000180b00001c03,[],[]⟩,0x204202003f20030,0x101f71c3cd1c108,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,0,4⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080040810c03f1010000504308003081000000041d0000081700000c2b0000101303f0800403f0c10803f0c2040040c1080030020400510004003081000040830400000002000004230000082d00000c1f000010270000140d0000180700001c0b0000201900002403,[],[0x163064fe50201230601630601650a19448601620057e486016504012306021]⟩,0x1846928147180c4,0x1827f243a424094,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,0,9⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f0c10003f0810003f101000000000600000002000004310000082700000c23000010090000142d03f081000040400c03ffc00400000419003080040040c20403f100040030020400614100000004290000081700000c11000010050000141d00001c0b00002003,[⟨-25,-4,49⟩],[0x12102029,0x1010c08e10c09010e30e10c09210c0fff823fff8051010c09010c09a10c08e10c0a1]⟩,0x1c44e1c0b324100,0xc1bb183bc180d0,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,0,10⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30420003f0c1000040c2040040430803f10100004001080000001a00000016000004350000081b00000c0f0000102b000014130000180900001c2303f0810003f0800400308100004083040030810003f08100000000120000040d03f081000000000e0000000a0000043303f081000000000600000002000004310000082b00000c250000140f000018050000202f000024110000281d00002c150000300b00003403,[⟨-11,-2,-19⟩,⟨-83,-154,-227⟩,⟨-1,-2,-7⟩],[0x1609401e09401609406e,0x1600831850831650837ff8061600831610837ff8869811637ff80622,0x7e60659618201e10201610601618201610206a,0x7e60659618809e0080960080961880960080ea,0x1230011230011448017e48017e58017e50017e50017e50017e58011230011230011230017e480112300147,0x12300214482216300216180209,0x2079221a50a21448027ff8449858857ff806fff806fff80483]⟩,0x1c454240eb1c08c,0x142d32040520164,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,1,1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3042000040420c03f101000000000e000004090000082b00000c1303f08100003081000040c1000061410c0000000a000000060000042b00000805003001080030010800504310000000020000040d0000080700000c270000102300001c1f0000202d0000240b00002803,[],[0x1650c190004190004184,0x1a382610382190382198382190382190382192382192400181,0x1a09021209021209021a090212090212090214090214090201,0x1408020a08020a08027e30020a08020a08020c08020a080201]⟩,0x444c140f704084,0x41ab0436804030,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,1,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3042000040400c03f081000060421400304200000004210000082f00000c290000101103f0810000308004003040080040c10003f10100007183040050430800308100000004210000081500710204004001080000000600000002000004310000082700000c170000100700001c130000201d0000240d0000281b00002c0b00003003,[⟨0,-7,17⟩],[39,0x7ff8067ff806142840fe50c1fff8e57e58c1a07806a1]⟩,0x18416180171801c,0x241af243642402c,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184⟩,
  ⟨⟨0,1,1⟩,⟨1,1,6⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0810003f08100005001100030010803f0c1000000000a00000006000004110000082f00000c2b000010230000140f0000180903f0810003f080040030800403f08004005100040030020400000002000004110000082100000c170000101d000014250000180b00001c03,[],[0xe10c00e10c00e10c00e10c01010c044,0x16210125,0x1628c09428c09228c0fe50a09628c09428c09228c09428c09428c09228c09428c0fff8c59228c09428c081]⟩,0x842e08057100d8,0x2c19f2c3692c03c,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,1,7⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f0c1080040420c03f1010000308004000004090000082100000c1303f0800403f0c10803f0c2040040c1080040c004004002040000000600000002000004250000082900000c1f0000100d000014070000180b00001c1900002003,[],[0x1600a21400a21200a21000a21200a21000a21400a221,0x1809229608e11821411208e11408e11208e11608e121]⟩,0x842d100db08054,0x816f2c3482c000,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,1,1⟩,⟨1,1,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3f0810003f0810000504200003081000070c1180081010800000006000004110000082700000c2b000010190000140f0000180903f081000030800403f081000070450c003001080000040d003080040040c20400000002000004130000080500000c230000142f0000182500001c0b00002003,[],[0xe10200e102024,0x7e486025]⟩,0x184151801f18014,0x81a70836c08034,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184⟩,
  ⟨⟨0,1,1⟩,⟨1,1,12⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f0c10003f0810003f1010c03f08100000004110000082300000c090000102d03f08100003080040061010c0040c0080000040d004083040040c20403f0c00403f081000000041d0000082b00000c05000010170000181900001c0b00002003,[],[]⟩,0x444f04087140f4,0x2819b2836528040,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,2,2⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f0c10003f0810003f1010003f1c118000000120000041b0000082700000c23000010090000142d03f0810003f08004003081000040830403f081000000000e0000040d03f081000000000a0000000600000431000000020000042900000c23000010050000181100001c1d000020150000240b00002803,[⟨2,-7,1⟩],[0x1008e01208e01208e01008e07e48207e40207e40207e50201008e01208e01208e07e402021,0x14108285,0x14108005,0x7e50a49a50011028011228011640017ff80412280102,0xe10200e10201010200e10201010200e10200e10201238201210239a38201238200e102021]⟩,0x204632009b040f0,0x102a70438d04080,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,2,3⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f0810003f081000050011003f0c1080000000a0000041f0030800400000006000004210000081b000010170000140f0000180903f081000030800403f081000060400c03ffc0040000042903f080040051020400000002000004210000082700000c2d0000141f0000181500001c0b00002003,[],[0x7ff8041208c01408c01008c00e08c001,0x7ff8041408c00e08c002,0x100083960083fe490392008392008381]⟩,0x3043d2811f30068,0x182430c3740c048,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f⟩,
  ⟨⟨0,1,1⟩,⟨1,2,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x304200004043000000000e000004230000081103f0810000308004003040080040c10003f10100007183040000000a00000415007102040000000600000002000004310000081700000c07000014130000181d00001c0d0000201b0000240b00002803,[⟨-7,-8,15⟩],[0x1438009238009638009448009238009850e592380081,0x1448c1122000fff8059448c17e50a11c21a0fff8c49420409c200621,0x1651007e48601a404016404014404016404012404001,0x808018e2821880801880801fe2881fe202190080301]⟩,0x20459040fb200a4,0x281bf1c3bd1c0dc,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,2,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f08100005042000060811403f1000403f10100009141100000000a00000006000004230000081100000c1f0000102d0000142b0000181900001c0f0000200903f08100003080040061010c0040c0080000040d0040830403f080040051020400000002000004130000082d00000c05000010270000182900001c0b00002003,[],[0xe18008e18009818c40e18009418c082,107,0x1a18e09818e09618e09618e09818e09618e081]⟩,0x1c44b1c07b08130,0xc18f0c3550c010,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,2,10⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c1080040810c03f0c1080040420c0040420c0040c1080000000a0000040f0000081100000c1f000010270000142d0000182303f0800403f0c10803f0c2040040c1080040c0040000000600000002000004310000082f00000c0d000010070000140b0000182900001c03,[⟨0,-7,17⟩],[0x7e40e0922001fff8641020038e2001a4,0xe2062fff8067ff8067ff883fff8069038019410a48e00629020629811647ff843fff8641010039c10060e1002a1,0x121000901000921000fe4840101000961000901000961000901000901000941000901000921000901000941000a1]⟩,0x2c4252c0372c038,0x1c26b103a010090,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023⟩,
  ⟨⟨0,1,1⟩,⟨1,2,11⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810003f08100003081000060420000504010000004150000081300000c0f0000100903f08100003081000051010c003081000000000e0000000a0000042b0000081300000c0503f0c10800300108005043100000000600000002000004150000080d00000c0700001027000014230000242d0000280b00002c03,[],[0x1000c21600c27ff8c5fff8c59200c201,0x12086216094192086214086214086201,0x18080210080210080214080210080201,0x1a090292090292090296090292090281]⟩,0x244122400724018,0x241f3183d4180f4,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,3,0⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c108004083040040c1080040420c000000020000040f0000082700000c130000102303f0800403f0c10803f0c204004043080040400800300204000004190000081f00000c070000100b0000142900001803,[],[0x1000210c00210e00210c00210c00211400210e00210c00211400210c00211000210c00210c002110002121]⟩,0x1444a1407f1c134,0x42632039420084,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023⟩,
  ⟨⟨0,1,1⟩,⟨1,3,2⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f081000040400c0050421000304200003002040000040d0000082100000c190000100903f0810000308100003002040040c108003081000000000a000004130000082300000c2d00300204004043080040010c003001080000000600000002000004270000081700000c290000100d0000142f000018070000281b00002c0b00003003,[],[0x7e500104,0x1409031609037ff8251a09031609031409031809031609031409037e810314090301,0x1038817e78e21038811238811038811638811038811038811438817ff80416388101]⟩,0xc438241270c060,0x1421b303cc300ec,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,1,1⟩,⟨1,3,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30420000304200005043100000000e0000000a000004330000082700000c230000101103f0810000308004003040080040c10003f0c00400304200008143040050430803f0c2000000042d00000815008142040000000600000002000004310000081700000c070000181300001c2b0000201d0000240d0000281b00002c0b00003003,[⟨94,-13,-11⟩,⟨-25,-4,49⟩],[0x1800e0fe58e094384087,0x1828201630201430201430207ff80714282016502001,41,0xe10a08c10a0fff803fff8039210a09610a08e10a0a1]⟩,0x84530808b28108,0x2c1df143e814128,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,3,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810003f0810000504200006081140060850400404300000004110000082b00000c190000100f0000140903f08100003081000061010c0040c2000000041103f0c1080040400c00504310000000020000040d0000081d00000c27000010230000182d00001c0b00002003,[],[0x7e50008e00409200408e00409400408e00409a00409000408e00408e004081]⟩,0x1042c200d710048,0x102332c3fc2c144,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,3,11⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0810003f081000050011003f181140030010803f0810003f0c1080000000a0000041f000000060000041b00000c2f000010230000142b0000181700001c0f0000200903f0810003f080040030810000508004005084040040c2040081030400000002000004150000080500000c21000010130000142d0000182500001c0b00002003,[],[3,0x12006114012194006102,0x1600629800629838629600e29c00e29600629a006281]⟩,0x2c465041532c0c8,0x281cf103e110124,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,4,0⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30420003f0c1000040c1080040430803f1000403f081000000000e0000000a00000006000004310000081300000c0f0000101d0000142b0000181b00001c090000202303f081000030800400308100004083040050840403f0800400404308000000020000042b0000081d00000c05000010170000142f0000181900001c0b00002003,[⟨-1,-2,-7⟩],[0x1628e09018e09218e09018e09418e09018e09028e09018e0a1,0x200805140802fe502283,0x140862fe502284,0x1620409420409820409c216098504098582516204094204081]⟩,0x2445c1811324094,0x81d7183e41811c,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,4,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3042000030420000504010003040080000000a0000040f0000081f00000c290000101103f0810000308004003002040040c10003f1010003f101000050810000a1c10c00000006000004050070c1080000000200000407000008170000100d0000142b0000181300001c1d000020270000241b0000280b00002c03,[],[0x1828031641409810c0964140964140a061437e70a0fe60a09410c081,0x1650011c69411850011a50017e59401650012450011650011a500101,0xc10a083]⟩,0xc4470c0773012c,0x3029b0c38c0c074,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,4,6⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f0810003f08100003081000060420000504010000004250000082300000c0f0000100903f08100003080040040c204003001080050440800504310005004040000040d0000081100000c070000102f000014150000180b00001c03,[],[]⟩,0x1443214053280dc,0x4217143c91410c,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,1,1⟩,⟨1,4,7⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f081000040400c03f081000060421400504408000000060000040f0000081100000c1f000010190000140903f0810003f080040030810000408304000000020040830400300108000004050000081500000c210000102d000014250000180b00001c03,[],[0xe18808e18808e18809418809618808e188081,0x121000fff8241650408e10008e100092100081]⟩,0x1c4361c05f20114,0xc2af1c3b51c0c0,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,4,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f0c10003f0810003f101000040c1000000000a000004150000082700000c23000010090000142d03f0810003f08004005084040050440000000006000004150000081300000c2b004043080040420c0050c108000000020000040d0000081d00000c17000010070000200b00002403,[],[0xe00c0fe3801a3,0xe1080fe6000a3,0xe00c08e00c08e00c08e00c08e00c09000e09038c09c00c0a1]⟩,0x24456240ab1810c,0x1424f2437024044,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,5,1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3f081000030020403f0c10003f0c004007046080040420c03f08100000000020000042b0000082d00000c110000101f0000140f0000181900001c0903f0810000308004003002040050430800604408004002040000040d0000082100000c15000010250000140b00001803,[],[0x12010192010194010194010192010192010181]⟩,0x2441c240432402c,0x142831837c1805c,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184⟩,
  ⟨⟨0,1,1⟩,⟨1,5,2⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810000300204003040080060450c00000006000004110000082900000c190000100903f0810000308100003081000061010c0040020403ffc0080000041900000805006101080040420c000000020000040d0000082700000c150000181300001c2d0000200b00002403,[],[0xe00210e28211000217ff8a58e00210e00211c69208e28210e002101,0x1808040c08a00c08a01008a00c08a01008a002]⟩,0x2c43f2c0671c120,0x1c1db203e020118,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,5,3⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f081000030020403f0c10003f0c00400704608003001080000000e0000000a000004310000082b00000c110000101f0000140f0000181900001c0903f0810003f0800400308100004083040030020403f080040051010c03f08100000000060000040d03f08100000000020000040f00000805000010130000141f0000181500001c210000202d000024250000280b00002c03,[⟨-4,-1,55⟩],[0xe4519f,0x7e58017e70011a58011840017e58011840017e58011a40017e60e11640017e780116400102,0x122001922001a8,0x7ff805922060942044a5]⟩,0x144171400b14028,0x241eb283f128134,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,5,4⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30420003f0c1000030020403f080040050440803f0c2040040400c0000040d0000082b00000c1f00001019000014090000182303f08100003081000040c1000061410c0040020403ffc00800000419000008050030400803f08100000000120000000e0000000a00000433000000060000000200000431000008070000100d000014270000182900001c150000282f00002c130000300b00003403,[⟨-29,-2,-91⟩,⟨-5,2,-5⟩],[43,0x144022941022960042fe5040fe6040941022fe590094102283,0x1618401618407ff845a6,0x1620437ff845fff808a2204316204318204305,0x1210201210201a10201210201210201810201810201210201210207e48207ff84498102012102014102012102014102021]⟩,0xc458080ff0c090,0x2c2473037530054,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,5,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨0x3042000040400c0050c11000404308000000120000000e0000000a000004350000083300000c0f0000101f000014110000182103f081000030800400304008003002040040c1080060c204007141080000000600000002000004310000082d00000c15000010070000141b0000180d00001c2b0000200b00002403,[⟨2,-29,-91⟩,⟨-61,124,-91⟩,⟨17,-52,7⟩],[0x1200a19a00c19200a19200c19400a19200a19600a19400c4a1,0x1208611639211858011228017ff805fff8e69850059228611628017e48a194286101,0x114519f,0x1010801010807ff804fff80522,0x7ff80405]⟩,0x44401012b04070,0x417f0436004020,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004⟩,
  ⟨⟨0,1,1⟩,⟨1,5,6⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c1080040810c03f0c1080030010800504408003002040000040d0000081f00000c270000102d0000142303f0800403f0c10803f0c2040040c108004083040050c1080000000600000002000004310000081300000c150000100d000014070000180b00001c2900002003,[⟨4,-1,1⟩],[0x1a01811000c11800c11600c11000c17ff8861000c11400c11000c11600c11200c17e400221,0x7e50a37ff8047ff8449028c116484402]⟩,0x1842b18047300e0,0x825f0c3a80c098,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023⟩,
  ⟨⟨0,1,1⟩,⟨1,5,7⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f081000030020403f0c10003f0c004007046080040810c0000000a0000000600000002000004330000083100000c21000010110000141f0000180f00001c190000200903f08100003081000051010c0040020403ffc00800000419000008050050c10803f080040050400800400308000004290000082f00000c250000101500001c130000200b00002403,[⟨9,-16,-1⟩,⟨1,-14,17⟩],[0x7ff82511,0x140801960801965004940121fff8059608051408019859219e0801a2,0x1220401421207e512014200492204016204023]⟩,0x2846d20143280c0,0x102b3143b1140c4,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f⟩,
  ⟨⟨0,1,1⟩,⟨1,5,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨0x3f081000030020403f0c1000060420003f100040000000e0000041f0000082900000c0f000010190000140903f081000030810000300204006141100051000400000405000008210030400803f0c0040000000a0000000600000431003081000040c20400000002000004070000080d00000c270000141f0000182d00001c150000281300002c0b00003003,[⟨5,12,13⟩],[6,0x12100283,0x121001fe4801fff80592100182,0x1208038e08c00e08c00e08c07ff8239008c021]⟩,0x28467280b72013c,0x182c31c4001c154,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x416404148041340412404100040d8040c0040a00408004068040500403c04004⟩,
  ⟨⟨0,1,1⟩,⟨1,5,9⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f08100003002040050440803f101080060420c004043080000000600000002000004310000081f00000c110000100f000014210000181900001c0903f0810000308004003002040050430800610108004002040000040d0000082500000c15000010290000140b00001803,[⟨1,-4,1⟩],[0x12008088,0x1200427ff808a2484214180212184214184218184212184214180201]⟩,0x18430300d31804c,0x20237243f524150,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,5,10⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f081000030020403f0c10000308100007046100060400c000004110000082300000c0f000010190000140903f08100003081000051010c0040020403ffc00800000419000008050050c1080051010c003081000050c11000000002000004290000080d00000c270000102f00001415000020130000240b00002803,[],[0x7e484004]⟩,0x44460408310138,0x281fb2c3c82c0e8,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,1,1⟩,⟨1,5,11⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f0c10003f081000040010c000000120000000e000004310000081f00000c23000010090000142d03f08100003081000060450c0040c0080000042d03f0800403f0800403f1010c0000000a000004230000082903f080040000000600000002000004070000082b00000c0d0000181f00001c15000024130000280b00002c03,[⟨-25,-4,49⟩],[0x7e50a22b,0x181022941022fe6040921022961022a5,0x160100920100fff8c4920100980100920100940100fe6000920100fe6000920100920100960100a1,0xe10200e10200e102029,0xe10c08e10c09410c09010c08e10c0fff823fff8041210c09010239038c09410c09010c08e10c0a1]⟩,0xc4520c0af080ec,0x301973035030008,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,5,12⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3f08100003002040050440803f0810003f1000400304008005003100000040d0000081f00000c2f00001029000014190000180903f08100003081000060450c0040c0080000042100300108004043080040810c00000002000004070000080d00000c27000010150000181300001c0b00002003,[],[0x1208610e08617e40e103]⟩,0x14418140271400c,0x41b3083b9080e0,0x425104255042590425d0426104265042690426d0427104275042790427d3016d,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184⟩,
  ⟨⟨0,1,1⟩,⟨1,6,1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f0c10003f08100006081100040400c000004110000082300000c090000102d03f0810003f0800400400304005101080000000a000004130000081d00000c2b0040c204004043080040400c005001080000000600000002000004170000081900000c270000100d0000141f000018070000280b00002c03,[],[0x100080940080a5,0x1808e59808c19208e19208e19608e1a1,0xe00409210808e00408e10808e00409000408e108090004094108081]⟩,0x2845e280a32c0e4,0x181ff103d9100fc,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,6,4⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f081000040400c03f0810000604214005044080040810c00000002000004230000080f00000c110000101f000014190000180903f081000030810003f0c1080061410803f08004000004290000082f03f0c204004002040051000400408004000004150000082100000c050000102700001c1b0000200b00002403,[],[0x12080110080112080112080112080110080114080110080110080112080121]⟩,0xc46b0c0bb14148,0x301d3283e528120,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f⟩,
  ⟨⟨0,1,1⟩,⟨1,6,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3042000040420c0040c1080050420c000000020000041f0000080f00000c210000101103f08100003080040030020403f080040050010800604510005002040000040d0000082500000c070000102f0000141b0000180b00001c03,[],[0xc08011c18010c08010e18010e080110180101]⟩,0xc46c1414f0c0bc,0x42cf3040930160,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,6,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30420003f0c100003042000040830403f101000040420c03f081000000001a00000016000000120000000e000004350000083300000c310000101f000014190000180f00001c110000202b000024090000282303f0810000308100005103040040430003f0c1080000000a00000427000000060000042b00000c150000101300304008004043080050810c000000020000040d0000081700000c1d000010070000242f0000280b00002c03,[⟨79,-26,47⟩,⟨-55,4,-1⟩,⟨-7,0,-17⟩],[0xe08011000617ff84392004383,0x10008114388112388110008110388122,0x1418009800c09600c09400c09400c0a2,0x1a1000981000a3,0x7ff80691,0x1800e2a000e2a001629858e29a00e29600e29c0146980162fff806fff8071600e281,0x7ff8061651201431207ff8071650c01611201851201a51601850659811601610c021]⟩,0x284612c1072809c,0x1c2a3143911407c,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,6,9⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c108003081000050c110000000020000042d0000081b00000c2303f0800403f0c10803f0c2040030010800510108003002040000040d0000081100000c070000100b0000142900001803,[],[0xa08807e40400a08800a10807e30400e08800e08c01038c07e28400e10828a08807e40400a108021]⟩,0x2041a2001320020,0x242731c3a91c09c,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023⟩,
  ⟨⟨0,1,1⟩,⟨1,6,12⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810003f0810000500110004043080040010c00504310000000020000042f0000081b00000c29000010130000140f0000180903f0810003f080040030810000408304006142040040c10800300204000004050000082700000c110000101d000014150000180b00001c03,[],[0x122000961000921000901000941000a1]⟩,0x84391811b0806c,0x81870834c08004,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,7,1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f081000050011003f0c004000000120000000e0000000a0000043100000811004083040000000600000413000008230000142d0000182b00001c0f0000200903f08100003080040050400c03ffc0040000041903f080040040c0040051020400000002000004110000082d00000c170000101d0000182900001c0b00002003,[⟨1,-4,1⟩],[0x1610c00e10c07ff8c57ff8c51010c001,0x12084010084012084010084014084001,0x140060fe60c0140060fe50c1a2,0x143001fff808943001fe6004fe500481,0x163060fe50c096306094306098306081]⟩,0x2c4102c01b2c004,0x1c1e3083ec0812c,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,7,4⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f0c10003f081000030810003f1410000000006000004270000081b00000c23000010090000142d03f081000030800403f081000070450c003001080000040d0030800400510304000000020000042b0000080500000c130000141f0000181500001c0b00002003,[],[0x1000808e0080900080a3,0x1008c00e08c01008c00e08c01408c00e08c00e08c001]⟩,0x1045a100a71c0f8,0x2017b2036120024,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,7,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3042000040400c003042000060420c00504008000004250000082300000c1f0000101103f0810000308004003040080040c10003f10100007183040050430800308004000004210000081500710204004001080000000600000002000004270000082900000c170000100700001c130000201d0000240d0000281b00002c0b00003003,[],[0x1400e09400e09800e09800e0a1,0x7ff8261a09219c09219a096198092181]⟩,0x1843e1806b1411c,0x8213283d8280f8,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,1,1⟩,⟨1,7,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0810003f0810000504200006081140030010803f1010000000016000000120000000e000004350000083300000c1f0000102b000014230000181900001c0f0000200903f0810003f08004003080040040810000304200005043100000000a0000041d00000817003042000000000600000002000004310000081500000c050000182d00001c13000020250000240b00002803,[⟨-7,-52,-17⟩,⟨7,-8,-15⟩,⟨-1,2,7⟩],[0x16388009,0x7ff80490084218080227,0x7e50201230201408607e48207e482002,0x1408022a,0x1428021a28027e5021fff8257ff808a5,0x7ff80492200186]⟩,0x304243003b30034,0x201c30c3c10c0d8,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,7,9⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f081000040400c005042100050420c00304200000004110000082b00000c190000100903f0810000308100005103040000000a000000060000042b0000081303f0c1080030010800504310000000020000040d0000080700000c270000102300001c2d0000200b00002403,[],[0xe00419000439840a1900043fe508182,0x1008018e08019408019208018e080192080181,0x1208e21008e21608e21408e21008e214092201]⟩,0x284480413328078,0x2823f143781404c,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,7,12⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f0c1080040810c03f0c10800304200005042100000000a000004230000080f00000c170000101d0000141303f0800403f0c10803f0c2040040c1080040c0040000000600000002000004310000081f00000c0d000010070000140b0000181900001c03,[⟨-7,-8,15⟩],[0x1008601808600e20601020600e20601038607e388182,0x102062fff803fff805fff805fff883fff8061038018e20628e10628e00629a2044fe388296204521,0xe20c1fe48818e10c1fff8647ff8847e38431200419240419201019008c18e20419648c1fe4023a1]⟩,0x104601c0f310098,0xc26f2c3952c0b0,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,8,1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f0810000308100003002040040c10800000006000004230000081300300204004043080061411003f081000060011400000002000004270000081f00000c190000100d00001411000018070000242b0000280b00002c03,[],[0x1c61429208a01208601208602009e292086021,0x7ff8039600c08e00c09600c0fff8039400c08e00c09000c0fff8039400c081]⟩,0x84643013f080b4,0x20193203542000c,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184⟩,
  ⟨⟨0,1,1⟩,⟨1,8,2⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c1080040810c03f1010000308100000004090000081700000c2303f0800403f0c10803f0c2040040c1080040420c03f081000000000a0000000600000002000004330000083100000c1f000010190000140d0000180700001c0b0000202900002403,[⟨-86,7,41⟩,⟨-2,-1,7⟩],[0x1410a09410a08b,0x120080960080fff804920080960080e5,0x1601021400c41201021000637ff80692008314008321]⟩,0x44140402b04008,0x2827b0839d080a8,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023⟩,
  ⟨⟨0,1,1⟩,⟨1,8,3⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f0810000308100003002040040430800000006000004150000081300300204004043080061411003f08100000000020000041f0000081900000c0d00001011000014070000202f0000240b00002803,[],[0x140122100041900081a2,0xe30608e30609830609430608e30608e30609030609230608e30608e30608e306090306081]⟩,0x2c4510c0ef2c0ac,0x302931038010060,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,8,4⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f0810003f08004003081000040830400614204003001080040420c000000020000040d0000080700000c11000010210000142d0000182500001c0b00002003,[],[0x12282110282114282118202118004402]⟩,0x24428140e324044,0x4227183fd18148,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,8,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x30420000404300003081000040010c000004250000082d00000c1103f0810000308004003040080040c10003f1010000718304004043080000000a00000425000008150070440803f08100004003040000000600000002000004310000081700000c2f0000102900001407000020130000241d0000280d00002c1b0000300b00003403,[⟨2,-1,7⟩],[0x115719f,0x7e60e07e58e07ff845fff8079638801638801638807ff9059838807e58e0204007a1,0x18012098012094012094012096012096012081]⟩,0x1c41d1c02f1c040,0xc23b2037120058,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d⟩,
  ⟨⟨0,1,1⟩,⟨1,8,6⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f08100003081000051010c003042000040830400904808000000060000042b0000081300000c150000100503f0c1080051010c0040810c0040c108000000020000040d0000080700000c1f00001027000014230000282d00002c0b00003003,[],[0x1411209000219200219010219010219c6941901021901021fe480081,0x124060fe6901924060944060fe590192406094406096500092406081]⟩,0x244332404f140d0,0x141b7283c0280d4,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,8,7⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x304008004043080050420c0050c11000308100000004090000081700000c1d0000102d03f081000030020403f103040030800400304008000004290000082f00000c130040c204004043080050421003f081000000000a0000000600000002000004330000083100000c1f000010190000140d0000181100001c0700002c0b00003003,[⟨2,-1,7⟩,⟨-1,0,1⟩],[0x1410037e58057ff8049e100307,0x1408031e08030c,0x7ff80610180222]⟩,0x2c45b2c0930c0fc,0x1c2ab303ac300b4,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,8,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x3042000040420c03f1010000308100000004090000082700000c2d03f081000030020400300108004083000000041100000823004043080040420c0050c10800304200000000020000042f0000080d00000c1d00001017000014070000200b00002403,[],[34]⟩,0x441b0400f04024,0x241cb043dc04114,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d⟩,
  ⟨⟨0,1,1⟩,⟨1,8,9⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f081000030020403f181080030800400000421000008130040c204004043080050421003f08100006001140000000600000002000004270000082900000c1f000010190000140d0000182f00001c070000280b00002c03,[],[0x1a01431200a09200a0a2,0x1418239418239818239a1823941823a1]⟩,0x846e080c330140,0x2c20b0c3d10c104,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,1,1⟩,⟨1,8,10⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f08100003080040040c204003001080050440800504310005100040000040d0000082500000c0700001011000014290000180b00001c03,[],[]⟩,0x2843c1012328064,0x141831435c1401c,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,8,11⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f081000040400c03ffc0040000042900308004003002040051030400510004000004210000081300000c050000102d0000180b00001c03,[],[]⟩,0x204451813b20080,0x829f1c3901c078,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f⟩,
  ⟨⟨0,1,1⟩,⟨1,8,12⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3042000040420c03f1010000308100000004090000081700000c1d03f08100003080040040c204003001080050440800504310005004040000040d0000082100000c0700001011000014250000180b00001c03,[],[]⟩,0x204422007318128,0x102d72440124168,0x41f1041f5041f9041fd0420104205042090420d0421104215042190421d3016d,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184⟩,
  ⟨⟨0,1,1⟩,⟨1,9,0⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0810003f08100003081000060420000504010000004150000081300000c0f0000100903f0810003f080040030810000308004005102040040810c00300108000004050000082100000c1b0000102d000014250000180b00001c03,[],[]⟩,0x184492c1371807c,0x1c21f243d524100,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,9,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x30420003f1010c005081100000000a0000042d0000082300000c1103f0800403f0c10803f0c2040040c204004083040060c1100040010c0000000600000002000004310000082f00000c0d000010170000141d0000180700001c0b0000202900002403,[⟨-86,7,41⟩],[3,0x7ff8069200419a00461401219401219400449200e19400e19400e1980045a1,0x7ff802fff8237e28421010e01208801008400c08800a08407e28207e284221]⟩,0x20466200cb24150,0x102771839818088,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023⟩,
  ⟨⟨0,1,1⟩,⟨1,9,6⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f081000040400c03f0810000604214005044080040420c00000002000004210000080f00000c110000101f000014190000180903f0810000308004003081000040420c005100080000040d005084040040c00403f0c004005101000000042d0000081500000c05000010270000181b00001c290000200b00002403,[],[0x7e58611018211018211018211018217e50201818211018217e482010182121]⟩,0x2842f2804b1c0d4,0x182972038820070,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,9,7⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3042000030420003f081000050c40400000006000004170000081b00000c1d0000102303f081000030800400308100004083040050840400000002000004050000081300000c2f000010150000140b00001803,[],[0xe08a00e08630c086044,0xc18a01018a00c08a00c08a01218a00c08a00e18a00c08a00c08a07e48201439228c08a01038a00c08a021]⟩,0x144503010b14088,0x202b7283b0280b8,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,9,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f0810003f08100005042000060850403f0c1000000000a00000006000004210000081f00000c11000010190000140f0000180903f0810000304008003001080000041d0030800403f0c0040030020400000002000004210000082700000c130000102d0000180b00001c03,[],[0xc08a00e08a07ff8031208a00e08a00c08a01808a00c08a00c08a01008a00e08a001,0x1418e01018e01218e01418e01218e01218e01618e021,0x1c58c09228c09428c09628c09428c09428c09828c0a1]⟩,0x443b040630c124,0x28287303813006c,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f⟩,
  ⟨⟨0,1,1⟩,⟨1,10,0⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x30400803f0c1000030420003f0c10000000006000004130000082900000c090000101d03f0810000308100005103040040800400308100000004190000081f03f0c10800300108005043100030400800000002000004170000080d00000c0700001027000014230000202d0000240b00002803,[],[0x10086210080218080218310002,0xe00228c00229000228c00229000228c00228e00228c002281]⟩,0x3045f3009720110,0x2028f1c3841c064,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,10,2⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f081000050011003f0c0040070010c03f0c108003042000000000a000004210000081f0090880400000006000004230000081b0000142b0000182d00001c170000200f0000240903f08100003080040040800403f081000080450c003001080000040d0030800403f08004000000020000042d0000080500000c130000141f0000181500001c290000200b00002403,[],[0x10108012108014108018112012108010108012108012108014408001,0x1208011809017ff9049609011c09011209017ff805a2,0x1608e01a08e01839401839401639401a08e01a39401e39401608e001]⟩,0x104440c12f10074,0x301c72c3b82c0cc,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,10,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3042000040400c00300204003040080000000600000002000004310000080f00000c210000101f0000141103f0810000308004003002040040010800300108006044080050020c000004290000082f00000c07000010230000141b0000180b00001c03,[⟨209,-182,-73⟩],[0x1c00c12a,43]⟩,0x2c431240df2c050,0x1422b103f91014c,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f⟩,
  ⟨⟨0,1,1⟩,⟨1,10,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c1080040810c03f0c108003042000050401003f081000000000e0000000a00000006000004330000083100000c1f000010190000140f0000182700001c2d0000202303f0800403f0c10803f0c2040040c1080040420c000000020000041d0000080d00000c070000100b0000142900001803,[⟨-1,2,7⟩,⟨-73,46,41⟩],[0x7e48207ff8839208831230201408020c080201,0xf4919f,0x1400231400231400237ff80594002318014301,0x123002984802940102943002923002944802fff80921]⟩,0x14434081171405c,0x2c2572839c2808c,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023⟩,
  ⟨⟨0,1,1⟩,⟨1,10,11⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30420003f0c10000304200006042140040c1080000000a0000040f0000081100000c1f000010090000142303f0810000308100003080040040c2040000000600000413000008150030010800404308000000020000040d0000081700000c070000182f00001c0b00002003,[],[75,0x7e40008e30609230647e50008e306090306081,0xe10009010008e1000fe58409010008e10009010008e10008e10009210008e10008e10009410009210009010008e1000a1]⟩,0x304552010f300a8,0x101ef0c3ed0c138,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,11,2⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30420003f0c1000030420003f0c1000000000a00000006000004130000080f00000c2b000010090000142303f081000030810003f0c10800504310003002040000040d0000081b0040c2040040020400000002000004110000080500000c170000182f00001c0b00002003,[],[0xc10a00e10a00c10a00c10a00c10a00c10a00c10a00e10a00c10a00e10a021,0x1408600e08601008601008039808601008601208600e08601008600e086021,0x1018a09218a09218a09018a09618a09218a09418a09018a09218a09018a0a1]⟩,0x1845d100e7180a0,0x241732435824018,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0⟩,
  ⟨⟨0,1,1⟩,⟨1,11,3⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3040080040430803f0810003f101000060441400308004000004090000082700000c1f000010190000142d03f081000030810003f080040040c004005102040000000a000004130000081500000c2b003001080040430803f08100005040100000000600000002000004310000082700000c0d0000102100001417000018070000281b00002c0b00003003,[⟨0,-7,17⟩],[0x1638009238009238009e3805a3,0x1610a49210021210021e1005a3,0x1610809210809210847e6000fe4042121080fff824101080fe5000fff80418108081]⟩,0x184621809f10104,0x82cb2c4082c15c,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,11,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3042000040400c03f1411000404308000000060000040f0000082b00000c1f0000101103f0810003f080040040c0040040c2040030010800510204000000020000042d0000080700000c210000101b000014250000180b00001c03,[],[0x1020608e20609420609420608e206090206090206081,36]⟩,0x284192802328010,0x1828b0838508068,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,11,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f0810003f08100003081000030810000504010000004150000082300000c0f0000100903f08100003002040060c10800408300000004110000082d004043080040420c0050c108003042000050c1100040c108000000020000042f0000082900000c270000100d0000141d0000181700001c070000280b00002c03,[],[0xf4f19f]⟩,0x1c4680c14b1c0b8,0x30207203d0200f0,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,1,1⟩,⟨1,11,10⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810003f0810000500110003040080070420c03f0810000904014000000020000042f0000081f00000c1900001029000014170000180f00001c0903f0810000308100004080040040c2040060c50400508004000004150000082100000c130000102d0000140b00001803,[],[0x18090012090012090016090014090014090001]⟩,0x1c46f1c0bf0c14c,0xc1e7303f030130,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,11,11⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0c1080040810c03f0c1080030420003f080040000000600000002000004230000082d00000c0f000010170000141d0000181303f0800403f0c10803f0c2040030010800510108003002040000040d0000082500000c070000100b0000141900001803,[],[0x1000221600221000221400221000227e480094002492010221,0x123080fe5860923080fe50609230809a3080963080923080a1]⟩,0x2443a2406f04118,0x14267043a1040a4,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350⟩,
  ⟨⟨0,1,1⟩,⟨1,12,1⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0c1080040810c03f0c1080030420000504210003001080000000600000002000004310000082300000c2b0000100f000014170000181d00001c1303f0800403f0800403f0810003f0c008000004090000082700000c1900001003,[⟨16,-9,1⟩],[0x1820a0943004a4,0x1a30801431201448807ff8657ff805fff8057ff805fff805fe5064a1]⟩,0x284700c15728154,0x30253143a5140a0,0x301572c0c72405f2009b1c05718153140eb101370c11b080e30403b0400b04023,0x44702c4662844a2443a204571c42b0446904460044340442d044250441a04414⟩,
  ⟨⟨0,1,1⟩,⟨1,12,5⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3042000040400c0030420003f08100000000020000042b0000082d00000c1f0000101103f08100003080040030020400400204005043080050440c005003040000040d0000082100000c17000010250000141b0000180b00001c03,[],[0x1000e28e006281]⟩,0x84792c16308160,0x1c18b1c3511c014,0x4158041440413004118040f4040d4040bc0409404074040640404c0403004004,0x42c4042b8042980428c0427c0423c04230041f0041e4041d8041b4041a804184⟩,
  ⟨⟨0,1,1⟩,⟨1,12,6⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3040080040430803f0c100005042100040400c00300108000004190000080f00000c27000010130000142d03f081000030810003f0800403f103040000000a0000042f0000082b003042000030400803f1000403f0c1080000000600000423000000020000040d00000c290000102700001417000018070000241f0000280b00002c03,[],[0x1030012b,0x1800a19400a19800a19400a19800a19400a19400a19600a19400a19400a19400a19600a1a1,0xe0021900021a8]⟩,0x840c2c00308000,0x2422f083f808140,0x43442c33a2830e203271c2ff043300431d0431104308042f4042e9042e7042e0,0x302cf2c237281e3241d7201f71c1c7182bb14267102970824b0419b041830418f⟩,
  ⟨⟨0,1,1⟩,⟨1,12,7⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810003f0810000500110004043080030420000504310000000020000042f0000081100000c290000101b0000140f0000180903f08100003080040040c20400300204003001080050440c005001080000040d0000081500000c2300001027000014190000180b00001c03,[],[0x121000901000fe404020100090100096200081]⟩,0x2c4740815b2c158,0x2c2bb103b4100bc,0x4408043f8043e8043d9043bc043ac043990438d0438404370043650436104350,0x301632c0cb280772406b2008b1c05b1814f140fb1012b080df0402f0401704023⟩,
  ⟨⟨0,1,1⟩,⟨1,12,8⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3f081000040400c03f0810000604214005044080040420c03f08100000000060000041f0000081900000c0f000010210000142f0000182900001c0903f0810000308100003080040040c2040051030000000411000008250050c1080040420c0050c1080040810c00000002000004270000080d00000c1d00001017000014070000202b0000240b00002803,[],[0x1608401008407e506101,0x144801940864942021920021920021942021920021920021960021920021940021a1]⟩,0x244711016b24168,0x181771835d18028,0x416404148041340412404100040d8040c0040a00408004068040500403c04004,0x42d0042ac042a4042880425004248042240421c041e8041cc041c00419c04184⟩,
  ⟨⟨0,1,1⟩,⟨1,12,12⟩,⟨1,-1,1⟩,⟨1,1,-1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f0810003f08100003081000060420000504010000004250000082300000c0f0000100903f081000040400c03ffc0040000041900308004003002040051030400510004000004110000082d00000c050000101d0000180b00001c03,[],[]⟩,0x44753016704164,0x20203043c504110,0x302c32c233241cb202071c1c3182bf14257102a30c2870824f041a7041770418f,0x304032c3ae28392243822039f1c373183ff143d30c3de083c20436f043560435e⟩,
  ⟨⟨0,2,1⟩,⟨0,0,1⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x300108004043080040810c0040c10803f0c100000000060000040f0000082f00000c090000101d00001417004081000040830403f0c1000030800400000002000004150000082b00000c130000102303f0c108004083040040810000304008000004190000082b00000c0b0000100700002403,[],[0x7e38010e30a11030a10e30a11630a10e30a11430a10e30a101,0x1218009200240e1800901800fff864101800901823a1]⟩,0x2c2cf08345082cc,0x2c36e2c03b2c1a0,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001⟩,
  ⟨⟨0,2,1⟩,⟨0,1,0⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨0x3042000040400c003040080000000e0000000a000004310000080f00000c1f0000101100408100004003040051020400000006000004250000082300000c1b03f0c10800308100004083040060440800000002000004130000082100000c2f0000100b0000140700002403,[⟨-226,-143,103⟩],[0xc1000fe30409200e08c10009210c08e10008c10008c1000a1,0x1010808c1080a3,19,0xc00629400a4fff80303]⟩,0x41b3042f70824c,0x43f70413f2c220,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170⟩,
  ⟨⟨0,2,1⟩,⟨0,1,3⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30020403f08004003081000050010c0000000a00000006000004310000081f00000c270050810c000000020000040f0000081b0000182b00001c2100308004004083040050c2040050c100000004110000082300000c29003080040030810003f0c008000004090000081d00000c0700001c03,[⟨-25,-74,55⟩],[0xc08028c08028e08028e08028c08028c08028c08029208028c08028c08029408028e08029008028c08028c08028e080281,0x1210201811601210201210201410201210201421201210201210201a11601810201210201410201220207e482012102012102021,0x7ff8c69220231420231400849421237ff8c49220237ff8077ff80712202302]⟩,0x201ab202ec2019c,0x2040620167142d0,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨0,1,4⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f08100004003040040c108000000120000000e0000000a000004330000082900000c0f000010270000142f03f0810003f0c00403f081000000000600000002000004310000080f00000c1703f0c10800408304004043080040420c00408004003040080000041d0000082900000c230000101b0000140b000018070000282d00002c03,[⟨49,4,25⟩,⟨-4,-25,-49⟩],[20,0xe08c01208c39208c41008c01608c51438c00e08c00e08c07ff8049008c00e08c021,0x1008c00e08c01408c01208c00e08c00e08c00e08c01008c00e08c01008c066,0x142001fe38807ff804fe48818e20018e20c1a2,0x1209030e08430e08431008431008431008430e08430e08431008431008430e08437e80431008430e08431008430e084301]⟩,0x1822718337282b4,0x183bf180d30c1b8,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨0,1,9⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3040080040430800304008003081000040020c000004150000080d00000c2500001019004081000040c00403f1410003f08004000000120000000e000004330000081303f080040000000a000004110000081f0000140f0000182f00001c1b03f0c1080040810c003040080040810c004042000000000600000002000004310000082900000c11000010150000142d0000180b00001c0700003c03,[⟨64,-491,-35⟩,⟨-20,31,-41⟩],[0xe4301f,0x7ff804a6,0x1200e31000e31400e31418e49218e47e50e31018e31408e49000e314010321,0x14206014206018206014206022,0x7e5060940080980080942060942060982060942060fff805942060980080a1]⟩,0x242631c3181c1f0,0x243a7240971827c,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨0,1,10⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080040810c0040c10803f0c0040050c110000000120000000e000004310000080f00000c1700001023000014190000182703f0810003ffc1080040400c0000000a000004190000080b03f081000040810000308004000000060000041f003001080000000200000417000008290000101b0000140f000018050000242100002803,[⟨7,28,-47⟩],[0xe18c023,0x1018017e4802fff8a49600a11000a112180121,0x1020601020200c20607e40200e20200c08607e30200e20200c08607e48200c086001,0x12280123,0x7ff8059008017e482112080116290010080121]⟩,0x1c2171c32224278,0x1c3ce1c10b101f4,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,0,0⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3001080040c10803f0c100003002040000041d000008210040420c0040400c00304008000004290000080f00000c19000018170030800403f1010800604308003002040000040d0000082700000c1503f0c1080040420c003040080040810c00000002000004130000081f00000c210000100b0000140700002403,[],[0x1400220c00221200220c002221]⟩,0x824f042f4041b0,0x2c3ae2c0cb042bc,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018⟩,
  ⟨⟨0,2,1⟩,⟨1,0,3⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x300108006043100050800c000004210040420c03f081000050c4040000000e0000041b0000080b00000c0d000010250000181f03f0c00403f081000000000a0000040f0000081703f0c10800408304004043080040020403f080040000000600000002000004310000081f00000c11000010290000141b0000180b00001c0700002803,[⟨2,7,1⟩],[48,0x162800902800922800902800982800902800fff8247ff80710280092280090280081,0xa00808c008283,48]⟩,0x2427b1c3211c214,0x144071415b202c4,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,0,4⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080030810003f1010003f18114003001080000000a0000041f0000082d00000c23000010190000142703f08100004080040040810003ffc008000004090000081d03f0810000710304000000060000042b0030020403f08004000000020000041f0000081500000c130000140f000018050000242100002803,[],[0xe30400e30401430400e30401230400e30400e30401230400e304021,0x1608c01808c01808c00e08c01608c00e08c01408c01008c01208c00e08c01008c01030e00e08c07e38211e08c10e08c001,0x1438240c]⟩,0x1c1f31c31b24260,0xc37a0c05318248,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,0,9⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3042000040420c03f0800400304008005002100000040d005081100000000a00000006000004310000080f00000c27000014170000181900001c1300308004004083040060c20403f08004000000020000041f0000081500000c230000102903f0c1080040420c0030400800308004000004250000081900000c0b0000100700002403,[⟨74,55,25⟩],[0xe00a10e00a10e00a10e00a11000a17ff863fe6002fe3802a1,0x120041920041920041980041900041900041fff864160041a1,0x7ff8447ff8059028201028207ff8051028207e48219028201e28201028201028201028207e70219028601228207e402181]⟩,0x282b71833418224,0x183c7180e72420c,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,0,10⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f081000040400c003042000051010c005044080000001a000004170000082700000c1f000010190000142f03f08100003080040030810003f1410000000016000000120000000e0000000a000004330000081300000c1d0000100f0000141b0000182503f0c10803f0c0040050c4040051010c0040c1080000000600000002000004310000082900000c2700001015000014230000180b00001c070000382d00003c03,[⟨34,-89,7⟩,⟨-74,-25,-55⟩],[0x14188496006214006212006216006212006268,0x1218401418401218401418401218407ff8057ff80692184014184012184016184021,0x1a20658a,0x140040940040940040fff8079400409400409a0040940040960040fff805940040fff8051c004094004094004096004081,0x1408e29e08429408429a08e29408e29608e29608429408429c08e294084282,0x1240021c08021c09049840021240021408021408021208021a400212400202,0x1010c00e10c07e58407e38830e20401010c07e40831610c07e38837ff8441410c021]⟩,0x2019f202ed201a8,0x1039a100af1c258,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0810003f1010c03f081000000042d0000081f03f0810003f0800403f080040040c0040030020400404308000000020000040f0000082900000c1500001005000014110000182100001c03,[],[0x1400c09000c0a1]⟩,0x421f0431a1426c,0x283662804328198,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,1,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3042000040420c0050421000404200003002040000042d0000081f00000c2900001011004081000040c0040060c20400000006000004230000082500000c1b03f0c1080040420c0040810c0040c1080040810c00000002000004270000082d00000c15000010130000140b0000180700002803,[],[0x1419000e18201208e00e18201619401218239819639018239038211018e002,0x7ff8a50c0080fe58a21400831000830e282310282321]⟩,0x18197182e018174,0x836f08037081a4,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018⟩,
  ⟨⟨0,2,1⟩,⟨1,1,6⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3042000040420c004043080040800400300108000004150000082700000c19000010130040810003f1010000308100003080040000000a0000042103f080040040010c0050420c0000000600000002000004310000082d00000c23000010170000141d00001c1b0000200f0000242b03f0c1080040420c003001080040430000300108000004250000082100000c190000100b0000140700003c03,[⟨47,28,7⟩],[0x160041a40065a40041fe58009a0021fe60211a0041a1,0x1638c07e58e01638c01838c07ff8062038c01a38c01638c01838c002,0x7e5843921843981843921843961843fe6043961843a1]⟩,0x10243082f8081b4,0x834a2c0030816c,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,1,7⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3001080040c20403f0800400400108000000060000041f0000082b00000c250040810c000000020000040f0000081b0000182f03f0c0040040c108004080040000041100000827003080040030810003f0c008000004090000081d00000c0700001803,[],[0xc08020c08020a08020c080203,0x1220009420009020009e2000902000902000922000a1]⟩,0x81b7082fb10240,0x2c36a2c03f2c19c,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨0,2,1⟩,⟨1,1,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x30020403f08004004040080040810c03f0c108000000060000041b000000020000041f00000c210000102f000014170000181100308004005080040050c20400408300000004110000082500000c1503f0c1080040420c00304008003080040000041d0000082100000c0b0000100700002003,[],[0x1200409000409e11808e00409000409000408e0040a1,0x162000942000a22000922000942000942000922000a1]⟩,0x18177182e318194,0x243672402f241ac,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018⟩,
  ⟨⟨0,2,1⟩,⟨1,1,12⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30020403f08004007043100040800c0000041100304008006043140050400c000004250000080d00000c150000142b0000182100308004004083040000000600000002000004310000082300000c2903f0c108003081000050c110004042000000041d0000082700000c0b0000100700002003,[⟨-1,-16,9⟩],[0xe108006,0xe288086]⟩,0x1426f043190421c,0x436b04033041a8,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,2,2⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400800300108000000120040420c004081000000000e0000041f0000080f00000c17000010210000141900308004004083040030810003f080040000000a0000041303f0800400000006000004110000081f0000101b000014230000182903f0c10800308100004083040061010800000002000004150000082100000c270000100b0000140700003003,[],[0xc10a09410a08c10a0fe48008e10a0fe38008e10a08c10a09428e08c10a08c10a09611208c10a0a1,0x1000c184,0x12284004,0x1440c11440439000c102,0x7ff8830e08810c08810c08810c08811208810c088122]⟩,0x24173242de24184,0x24396240b31826c,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,2,3⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3042000040420c00304008003002040000000e03f081000000000a0000040f0000080900000c110000101f000014290000182303f0c100005080040040c2040040830400000006000004130000082f00000c150000100f03f0c1080040420c00000002000004290000080b00000c0700002003,[],[0x7e30207e20207e20207e20200a08400a18400808407e40200a20407e28200808400818407e30207e202062,0xe00228e0022fe4822920022a1,0x14180114180110180112180121,0x1408c11408c11008c11008c121]⟩,0x2c1a72c2f02c1a0,0x1c3db1c0fb10210,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192⟩,
  ⟨⟨0,2,1⟩,⟨1,2,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f08100004003040040c1080040420c005042100000001a00000016000004370000081100000c290000101f000014270000182f03f08100004081000040c004000000120000000e0000000a000004350000083300000c250000101b03f0c10803f0c0040030400800604414004083040000000600000002000004310000082700000c1300001029000014230000180b00001c070000302d00003403,[⟨-1,-94,17⟩,⟨22,91,19⟩,⟨32,13,43⟩,⟨-4,-25,-49⟩],[0x14188496180214180212180216180212180268,0x121000961000921000fff805161000921000941000941000921000a1,19,0x1208e01208e01008e01008e07ff8247ff8071008e002,0x1030800e30800e10801210800e30800e10801430800e30807ff804a1,0x1210e01010e01610e01410e01010e01010e01010e01210e01010e01210e066,0x1208027ff80490080223]⟩,0x1c1eb1c316082a0,0xc3620c0270c178,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,2,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x30020403f08004007043100040800c000004210030400800408100005043100000000e0000042d0000081f00000c0d000010250000181700001c1100308004004083040000000a00000006000004310000081300000c1503f0c108003081000050c110000000020000042d0000081f00000c0b0000100700002003,[⟨-5,-2,-5⟩],[0xc08800e08800a08800a08800c08800c08800c08800c08800a08800c088001,0xe10a00e10a022,0xe00808e28808c00808e00808e3080fff8437ff806944900a1,0x12086014086010086010086012086012086012086012086010086012306001]⟩,0x426b20324201fc,0x2837b2804f1c23c,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,2,10⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x300108004001080051010000308100000000060000041d0000081b00000c2f0040810c00304200000000020000041f0000080f00000c2b00001c17003080040040c204004081000000042100000815003080040030810003f0c008000004090000082d00000c0700001803,[],[0xc10229210228c10228c10229010228c10228e10228c10229410228c10228c10229210228c10228c102281,0x120902fe480284]⟩,0x2828f30308301d0,0x183c2180db0c1c0,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026⟩,
  ⟨⟨0,2,1⟩,⟨1,2,11⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c10803f0c100003002040060440803f0c100000000120000000e000004330000080f00000c2d00001017000014230000182703f081000030800403ffc1080000000a0000040b0030020403f0c1000000000600000002000004310000080f00000c29000010050000181300001c2100002003,[⟨-4,-1,-1⟩,⟨46,47,-7⟩],[0x1208c027,0x1008c10e08c17ff8239208c10e08c17ff823fff8051608c11000c10e08c11608c10e08c11008c121,0x140041fe30810e00418c00419600418c00418e20418c00418e00418c00418c00419400418c00419000418c004181,0x1200a41228418e,0x7e48241228600e]⟩,0x2020b2032e04270,0x103ef1012f041e0,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,3,0⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3042000040420c0040c10000300204000004290000081900000c1303f0c1000030810000300204007102000000041d0040c20400400108003081000000041d0000082500000c230000141b0000180f003080040030810003f0c008000004090000082d00000c0700002803,[],[]⟩,0x141e7143171c29c,0x43d6041032021c,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026⟩,
  ⟨⟨0,2,1⟩,⟨1,3,2⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3001080040010803f081000051030400504010000004250000081d0050421003f0c100000000060000041f0000080f00000c190000181700001c2f03f0c0040050400800604008005001080000040d0000081100000c2703f0c10800408304003040080040810c00000002000004130000081f00000c2b0000100b0000140700002403,[],[0xc00220c00221800220c00220e00220e00220e00220c00220e00220c002201,0x1200e37e50248e00231000231000230e00231200237e78230e00230e002301]⟩,0x42ab2c3302c220,0x283822806f10284,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨0,2,1⟩,⟨1,3,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3042000040400c00304008003002040000000e0000000a000004310000082100000c0f0000101f0000141100408100004003040051020400000006000004290000082300000c1b03f0c10800308100004083040060440800000002000004130000082100000c270000100b0000140700002403,[⟨101,-182,-197⟩],[0x7ff8031800408e00409000408c0040900040fff8238c00409000408c00408e004090004092004081,0xe10808c00808e28809639408c00808e1080a3,9,0x1221008e20201238801238809010039038c0fff80418408082]⟩,0x20247102f9101c0,0x103b3100bb2c2b4,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,3,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c10803f0c10003f14110003001080040400803f0c1080000000a0000041b0000000600000002000004310000081f0000100f000014110000182d00001c230000202703f0810003ffc108004081000050840400504300000004110000081f00000c0b00308004005102040040c1080040c100000004110000082b00000c15000010050000202100002403,[⟨-89,-26,-23⟩],[0xf3919f,0x7ff8059e014225,0x7ff8259838009a38009438009438009e38009e3800943800963800963800a1]⟩,0x821b0831e28258,0x2c38a2c07314294,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,3,11⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x304008003042000050810c0060811000404300000004110000082500000c1f0000102900408100005080040051020400000006000004130000081500000c2b03f0c1080040420c0040c1080040810c00000002000004250000082100000c110000100b0000140700002403,[],[0xc00211200210c00211400211631211600430c00211858210c00210e002101,0xe28230e30220c28220e28227e38009240221428247e30221448220e282321]⟩,0x242870c3050c1d8,0x1439b1408b30274,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,4,0⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f0810000308100005042000040400c000004110000081700000c2f03f081000030800403f101000000000e0000000a000004330000080f00000c2503f0c10803f0c0040050c1100040420c0000000600000002000004310000082900000c1d000010230000140b000018070000282d00002c03,[⟨86,-41,7⟩,⟨-5,-2,-5⟩],[0x120864140041920041900041940041900041e8,0x1208c01008c01608c01008c01208c01008c07ff8051230401208c412404001,0x7e48c228,0xe30810e00810e00811200847ff8078e00c121]⟩,0x18253243292420c,0x8387080671828c,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,4,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x30420003f1010c03f14110003042000000042d0000082700000c1103f0810000308100004083040040c100006043000000000a0000000600000002000004050000081500000c130000100b0000142b0000181b00001c2100002003,[],[0x7e5040903800923800903800963800fe4040fff8447e404081,0x7e58611238211438211238211838217e48617ff864fe486101,0x1240e21208e21208e21208e21008e21408e21008e21208e21408e21008e21208e21008e21008e21008e21208e221]⟩,0x241fb2432318254,0x143bb140cf241c4,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,4,6⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3001080060c1100040010c0000040d0050810c0000000e03f081000000000a0000040f0000080900000c110000101f0000182f03f0c0040030010800604008005002040000040d0000081700000c2703f0c1080040420c0000000603f08004000000020000042f0000082100000c110000100b0000140700002403,[],[70,0xc18809018809618230e18808c18808c188081,0x1418010e18011618010e18011018010e18010e18010e18010e180114180121,0x1408a10e08a17ff8a58e08a11008a10e08a11008a10e08a10e08a11208a121]⟩,0x1c1cb1c30220280,0xc3fa0c14f1c228,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨0,2,1⟩,⟨1,4,7⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x30400800300108006043080060421403f1000c0000041d0000080f003081000000000e000004250000081b00001417000018290030800400308100004083040000000a000004130000082b00000c1503f0c108004083040040c00400504200006085040000000600000002000004310000081700000c1d00001021000014250000180b00001c0700002c03,[⟨34,-89,7⟩],[0x10004090004087,0x1238207ff8447ff80590382014382012202010382021,0xc28810c00817e50a2160044fe30a27e38017e380121,0xe00810c00811200810c00811000810e00810e00c121]⟩,0x141bb142ff2823c,0x439f0408f14254,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,4,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30020403f08004003001080030400800608010000004250030810003f0c1080000001600000012000004330000081b0000000e0000000a000004310000081f000014270000180f0000202100002417000028110030800400408304003002040040830400000006000004290000082300000c130000101503f0c108003081000040830400000002000004110000082700000c0b0000100700002403,[⟨79,26,47⟩,⟨2,7,1⟩],[0xa08801608800c08800a08801008800c08800a08800c08800a08800a08801208800a08800c08800a08800a08800c088021,0xf3f19f,0x1200e314012232,0x7ff844fff80594490011,0x7e58217e70211600211801611800211a00211800211800211a58211a01611800217ff846fff84648,0x1829411628011628011829411628011829411629417ff809fff8099628011c28011628017e80a518294118280101]⟩,0xc1ef0c312302a4,0x303ee3013b0c1ec,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,5,1⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x30010800404308003042000050c11003f08100000000060000040f0000080900000c2f0000101d0000141703f0c100004002040040c00400000002000004230000081300000c0f03f0c1080040420c0030400800300204000004190000081700000c0b0000100700002003,[],[0xe00a09800a09000a09400a08e00a08c00a08e00a08c00a09000a09000a08e00a08c00a09200a09400a08c00a081,0x1010021610021e10020e10020e10021210021010020e10020e100214100212100221]⟩,0x1418f142e51417c,0x43720405b08238,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018⟩,
  ⟨⟨0,2,1⟩,⟨1,5,2⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080040810c0040c10800408100000000060000040f0000082300000c170000102703f0810003ffc1080040420c0030800400400304000004150000081b00000c0b03f08100003002040050c00400000002000004150000081300000c0f000010050000202100002403,[],[0x102860962860fe3000942860fe3000fe58008c28608c28608e28608c286092286081,0x1818011618e31618e10e18010c180110180121]⟩,0xc1f70c31f08274,0x3035f3001f30180,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,5,3⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x300108004043080040420c00404008003080040000042d0000082700000c1d0000101700408100004083040040c20400000002000004150000081300000c2b03f0c1080040420c0030400800300204000004190000081700000c0b0000100700002003,[],[0xc28808c28809028809228808c28808e2880fff8030e28809228808e28808c28808e288081]⟩,0x41e30431310298,0x2839e280ab2c278,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,5,4⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f081000040010c005044080040420c00500108000004290000081d00000c170000102f03f08100003080040050c20400304008004002040000040d0000081100000c2503f0c1080040420c0030400800300204000004190000081700000c0b000010070000202d00002403,[],[]⟩,0x3024b182fd181bc,0x203af200b7242a8,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,5,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨0x30420000404300005042100000000a000004170000081d00000c2100408100004083040040c2040000000600000002000004250000081500000c130000102b03f0c1080040420c0030400800300204000004190000081700000c0b0000100700002403,[],[0xe08c01008c01008c00e08c01408c00e08c01208c00e08c00e08c01008c001,0x1208e19208e19208e19008e19a08e19008e19408e19008e19008e19208e181,0x1010800a10200e10800a10800a102010102021]⟩,0x2823728332202bc,0x184021816b1c2d4,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170⟩,
  ⟨⟨0,2,1⟩,⟨1,5,6⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x300108003040080050440c0050811000304200000004090000081d00000c2b0000101703f0c1000040020400300108000000020000042f0000081300000c0f003080040030810003f0c008000004090000082d00000c0700001c03,[],[0x1028008c28009828008c28009028008c28008c28008c28008c28009228008c28008c28008c28008c28009228008e28008c280081]⟩,0x202bb2833828228,0x103fe1014b14224,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026⟩,
  ⟨⟨0,2,1⟩,⟨1,5,7⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3042000040810c0040c10803f081000050431000000002000004270000080f00000c09000010170000142303f0c100004002040040c10000308004006100080000042d0000082b00000c130000100f03f0c1080040420c0050c10800300204000004190000082900000c0b0000100700002403,[],[0x408080000000000000f3349f]⟩,0x181c7182f630238,0x83d2081070c208,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192⟩,
  ⟨⟨0,2,1⟩,⟨1,5,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨0x300108004043080040810c03f081000000000a03f081000000000600000002000004310000082b00000c2d0000100f000014090000181d00001c170030800400408304006101080040c004000004210000081300000c2503f0c1080040420c0030400800300204000004190000081700000c0b0000100700002003,[⟨22,19,91⟩],[0x14004322,0x1428c022,0x1c0182900802920802920802900802900802a1]⟩,0x102970430c041dc,0x43570400f04190,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170⟩,
  ⟨⟨0,2,1⟩,⟨1,5,9⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x30010800404308003042000050c11000308004000004090000082500000c1d0000101703f0c1000040020403f1810800408004000004250000081300000c0f03f0c1080040420c0030400800300204000004190000081700000c0b0000100700002003,[],[]⟩,0x82670c3250c210,0x2c3c32c0d7301b4,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,5,10⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x300108004043080040810c03f08100000000020000040f0000080900000c1d0000101703f0c0040050c10800404008003001080000040d0000081100000c2703f0c1080040420c0030400800300204000004190000081700000c0b0000100700002003,[],[0xe00a19000a19200a18e10037e38418c00a1a1]⟩,0x14183142e214188,0x243932407b2829c,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨0,2,1⟩,⟨1,5,11⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x300108004043080040810c03f081000000000a0000000600000002000004330000083100000c0f000010090000141d0000181700308004004002040040c1080040c004000004210000081300000c2903f0c1080040420c0030400800300204000004190000081700000c0b0000100700002003,[⟨22,19,91⟩,⟨-5,-12,13⟩],[0x1210028a,0x1240229210a47ff80684,0x1018807ff805fff805a2]⟩,0x2c1d72c30a1c288,0x1c3831c06320290,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,5,12⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x300108004043080040400c00304008000004290000081d00000c17003080040050c20400304008004002040000040d0000081100000c2503f0c1080040420c0030400800300204000004190000081700000c0b0000100700002003,[],[]⟩,0x2419b242e9241ac,0x143de14117181c8,0x40e5040e9040ed040f1040f5040f9040fd0410104105041090410d0411130001,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018⟩,
  ⟨⟨0,2,1⟩,⟨1,6,1⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3001080040010803f0800400304008006080140000042503f08004003040080000000a00000006000004310000082700000c170000100f0000182100001c2b0000201f03f0c0040030020400000002000004290000081703f0c108003081000050c40400304200000004150000082700000c0b0000100700001c03,[⟨-4,25,49⟩],[0x7e48c08a00808c00808a00808e20c08e00a30a008082,0xe2b49f,0x7e6804140064120064120064140064161904fff805fff805fe60059200647ff805fff805fe786412006401]⟩,0x1829308304081cc,0x835a0801b08170,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,6,4⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x304200003081000050431000510108003080040000041d0000082900000c1b000010230030800403f101000060830400408304000000020000042f0000081300000c0f0000101503f0c1080040420c003040080030400800304008000004110000081f00000c290000100b0000140700002803,[],[0x1200a18e00a1fe58218e00a1a1]⟩,0x2017b202e720190,0x243d3240f31c204,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192⟩,
  ⟨⟨0,2,1⟩,⟨1,6,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3042000040400c003042000060420000504008000004210000082700000c1f00001011004081000040c004000000120000042f0000081b03f0c1080040810c003001080040420c0000000e0000000a0000000600000002000004350000083300000c3100001013000014150000182d00001c0b0000200700002c03,[⟨2,7,1⟩,⟨-55,4,1⟩,⟨-35,8,-13⟩],[0x1a184012184012184018486018184014184012184014184012184014184018184012184012184012184046,0x12184094184489,0x1000221000221400221000221000221850021000221800259200221000221200241000227ff80490002210002201,0x7e38818e0841922041fe38818e0841fe48010e2041fff803fe4001102003fe40210e0841fff805fff805fe382101,0xa0881fe30818a08818c0082a5]⟩,0x2c25f2832c28204,0x1c3f31c133141e4,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,6,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f08100004003040040c108000000120000000e000004290000080f00000c270000102f03f0810000308004004083040000000a00000006000004310000081300000c1503f0c10800308100004083040030010800000002000004230000082700000c1f0000100b000014070000242d00002803,[⟨35,-26,85⟩],[0x1010a09611409010a38e10a09811607e38a01240008e10a09210a08e10a0a1,44,0xe10207ff8247ff8057ff8041010201430201010c390388002,0xc18017e30010c00a10c00a10c18011000a11618a10c18a102,0xe08431008431208e31008431208430e08431008431008431008431008431008430e08431208437e68430e08431208430e084312084301]⟩,0x142af0c3390c22c,0x440b0415f302c8,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,6,9⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x40c1080060440c00304008000004190000080f0040810c00304200000004110000082903f0c100005080040030020403f080040061440400000002000004130000082f00000c25000010150000140f003080040030810003f0c008000004090000082d00000c0700002403,[],[0x103840963840923840903840a1]⟩,0xc2330c336142b0,0x303863006b28288,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026⟩,
  ⟨⟨0,2,1⟩,⟨1,6,12⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c10803f0c10003f141100040c10800000012000004150000082d00000c230000102703f08100003081000040c0040000000e0000041103f081000060420c0000000a00000006000004310000081d000000020000042b0000100f0000140500001c1b0000202100002403,[⟨-4,-1,-1⟩],[0xe28400c28401228407e30a10c28401238401028400c284021,0x14308018308012308012308018308012308014308012308012308012308001,0x122021fff8c4fff808122021962021922021942021922021a1,41,0xe00408c0040920040fe38408c00408e00409000408c0040a1]⟩,0x282032832b2c27c,0x183a2180a710264,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,7,1⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3042000040420c003042000050440c00000012000004190000080b00000c250000101303f0c100003080040000000e03f080040000000a00000006000004310000081700000c1d0000102f0000140f03f0c1080040420c0040430800000002000004290000081900000c0b0000100700002803,[⟨-86,7,-41⟩],[0x1010009010237ff883941023fe28408a10008a2000a1,0xb3719f,0x7ff80523,0x101022901022fe3822fe3822921022fe5022901022a1,0xc20400c20401408807ff8857e30200c08800c088021]⟩,0x1c2731032d10208,0xc3d70c0f72c1f0,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,7,4⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30020403f080040040400800308004000004090040810c0040c10803f0810000308100000000020000040f0000082700000c2d000010110000141f00001c2b0000202100308004005080040050c20400408300000004210000081500000c2903f0c108003081000050431000304200000004110000082700000c0b0000100700002003,[],[0x162001942001a02001922001942001942001922001942001942001a1]⟩,0x42a328315281e8,0x283be280df141bc,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,7,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3042000040400c00304008000000120000040f0000081f00000c1103f0c0040050c1000000000e0000041b0000082703f0c10800408304004043080040420c0050030403f080040000000a0000000600000002000004330000083100000c2f00001021000014130000181500001c2b0000200b0000240700003003,[⟨2,7,1⟩,⟨-163,-226,-67⟩],[0x14202014202014202014202016202026,0x1a20211420211420211420217ff80594202114202116202123,0x123000943000923000943000943004fff824fff80792300092300092300081,0xa00808a00808a00808e00808c008082,0x113719f]⟩,0x301a3302f1301a4,0x203772004b0c240,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨0,2,1⟩,⟨1,7,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x30400800300204000000120040420c004081000000000e0000042f0000080f00000c270000101100001429003080040040830403f080040000000a0000042303f0800400000006000004210000082f000010130000141503f0c10800308100004083040061010800000002000004250000081100000c1f0000100b0000140700002c03,[],[0x1210a08c10a08e10a0fe38409010a0fff8a38e00c09030a09010008c10009228e08c10a08c10a09411208c10a0a1,0x1008a11038a104,0x12204010204004,0x1648c10e00c11000c11000c11600c11448c11000c102,0x1208810c08810e08810e08811008811208810c08817ff8838c08810c08811208810c08810c08811208810c088121]⟩,0x181d31830b1428c,0x83a30809328268,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,7,9⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080030810003f1010000610114004043080000000a0000042d0000081700000c230000101b0000142703f0810003ffc108004003040030400800000006000000020000041d0000081300000c170000100b0030020400300204004043080070420c004003040000040d0000081100000c2900001015000014050000282100002c03,[],[0x7e40011030011630011431211230011030011230011430011030011030a101,0x14102312102316102312102316102312102314102316102312102312102301,6]⟩,0x101ff103271c268,0x20356200132018c,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,7,12⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f0810000400304003040080051010c00304200000000020000042b0000080f00000c1b000010270000142f03f08100003080040040c204004081000000041100000825003080040030810003f0c008000004090000081d00000c070000182d00001c03,[],[0xe00231200230e002302]⟩,0x2c1872c2dc2c170,0x1c38e1c083082a4,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,8,1⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x304008004040080040400c0060451000304200003002040000042d0000081100000c0f0000102900001419003080040030810000608304003080040040c20400000002000004170000081d00000c23000010130000142503f0c108004083040040800400304200000004150000081b00000c0b0000100700002803,[],[0x1008c21608c27e40421408c27e48421008c221]⟩,0x201df2030e18294,0x1040310157242c0,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018⟩,
  ⟨⟨0,2,1⟩,⟨1,8,2⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x304008004040080040400c0060451000308100000004110000080f00000c2b000010190040810003f1010003f0c100000000060040c20403f08004000000020000042f0000082500000c230000101b0000140f00001813003080040030810003f0c008000004090000082d00000c0700002803,[],[0x14404014404002,0x1200e09a00e09200e09200e09000e09200e09000e09200e09640e0fff8051000e0fe512081]⟩,0x1829b20310201e0,0x83f2081371c1e8,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026⟩,
  ⟨⟨0,2,1⟩,⟨1,8,3⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f081000040400c005044080040420c00708304003040080000041d0000082900000c11000010190000142f03f08100003080040030810003f1410003f08004000000060000041703f0800400000002000004150000081f0000100f000014130000182503f0c108004083040040800400304200000004150000081b00000c0b0000100700002c2d00003003,[],[0xe3d19f,0x16100294100286]⟩,0x1028b28309281d4,0x143531400b14194,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,8,4⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x304008003040080040810c03f0c204003040080000041d0000082f00000c0f000010190040810003f10100003081000040420c000000120000042d0050440c0000000e0000000a000004310000082303f08100000000060000042d03f08100000000020000042f000008210000101700001c1d0000241b0000280f00002c2b03f0c108004083040040800400304200000004150000081b00000c0b0000100700004003,[⟨-74,-25,-55⟩],[0x7e58811621057e50811a094406,0x1818011618011618017e708186,0x18202016202027,0x180021960021960021fff80886,0x7ff82492282127]⟩,0x822b0833b302b8,0x2c3ab2c09b0c25c,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,8,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x3042000040400c0050c110004043080000001e0000001a00000016000004350000083300000c0f0000102f0000142100001811004081000050c100000000120000000e0000000a0000000600000002000004310000081700000c270000102d0000142b0000181b03f0c108004083040040010c00304200000004150000082b00000c0b0000100700002c03,[⟨-1,2,-7⟩,⟨-61,-124,-91⟩,⟨1,4,1⟩],[0x7e58612b,0x120103fe5061120903940103920103fe4903fe48617ff805140904a1,0x1240e09640e09a40e09840e09240e09640e09440e09240e0fe5103fff8e49640e09240e09240e09421009240e081,0x1010c09010c09010c09810c09010c09010c09610c0fe40409010c0a1,0x1018008e18008e18008e1800901800fff8239218008e18009018008e18009a180090180094180090180098180081,0x113d19f,0x1410021010027ff8a47ff80712100214100214100214100216100221,0x7ff80412008126]⟩,0x417f042e60418c,0x2437e2405f04280,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001⟩,
  ⟨⟨0,2,1⟩,⟨1,8,6⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080040420c03f08004004040080040c0080000040d0000081f00000c190000102703f081000030810003f081000040420c0040400803ffc008000004090000081503f0810000000006000000020000042b0000080f00000c050000181b00001c130000202100002403,[],[0xe30401030407e38c17e40c17e40c10e30400e30401630400e304021,0x1210e09410e09010e09210e09210e09210e09210e09010e09010e0a1]⟩,0x2c2132c3260c264,0x1c3f61c15330234,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,8,7⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3040080030400803f0c0040060450800000016000004110000081f00000c0f00001019003080040040830400308100000000120000000e000004330000000a0000000600000431000000020000041700000c1d000014130000182300001c2903f0c108004083040040800400304200000004150000081b00000c0b0000100700003003,[⟨-5,-2,-5⟩,⟨1,0,1⟩],[0x7e48201800c19408c19008c1a5,0x1a306003,0x1a306103,0x12002118002102,0x1229017ff8069228011229011229011828011218011629011828017ff8a4fe698001,0xc10008c100082]⟩,0x241bf242fe14248,0x143761405728244,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,8,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x3040080030400803f0c004006045080000001a00000016000004350000082100000c2f0000100f000014290030800400408304000000120000000e000004330000000a0000000600000431000000020000042700000c2d000014130000181503f0c1080040830400408100003042000000041d0000082b00000c0b0000100700002c03,[⟨-5,-2,-5⟩,⟨1,0,1⟩,⟨12,13,5⟩],[0x7ff82425,0x12286025,0x12006125,0x10002125,0x1020017ff8061438011020e11020e11a20011420e101,0x1200c11200c11800439000439200439000c169,0x7ff8067ff805fff84412182123]⟩,0x1c1af1c2e81c198,0xc3ba0c0e3201b0,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001⟩,
  ⟨⟨0,2,1⟩,⟨1,8,9⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3040080030400803f0c00400604508000000120000000e0000000a000004350000083300000c110000101f0000140f0000181903f0c0040050c10003f0c100004001080000000600000002000004310000081f00000c0f000010130000142703f0c108004083040040800400304200000004150000081b00000c0b0000100700002803,[⟨14,17,-1⟩,⟨-4,25,49⟩,⟨-4,-5,-11⟩],[0x1000e21018222c,0x1818421218021018421418427ff80490180223,0x16214413,0x160081fff80494008194400188,0x1418248e00611418211218217ff8059218239238c11a006102]⟩,0x1423b242f5241c4,0x43b2040c7182b0,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨0,2,1⟩,⟨1,8,10⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3040080030400800308100006045100050400c000004110000082700000c0f00001019004081000040c00403f141000000000e0000000a0000000600000431000000020000041700000c1d0000100f0000142f0000181303f0c108004083040040800400304200000004150000081b00000c0b0000100700002c03,[⟨-20,31,-41⟩],[0x7ff8041408031408031008037e48201208037e482021,36,0x7e68047e50617e58611401017ff8077e580418190121,36]⟩,0xc2772c31c2c1f4,0x303e33011b101d8,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,8,11⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3042000040400c03f080040051010c000000120000040f0000081f00000c1900001023004081000040c10003f141000000000e0000000a0000041703f080040000000600000002000004310000082700000c2d0000140f0000182b00001c1303f0c1080040420c0050430800308004000004150000082900000c0b0000100700003003,[⟨-86,7,-41⟩],[44,0x180060940060920060fff805fff805940060a1,0x7e48439a0043920043942043962043fff8e49c0043fe5043922043984843fe5843fe48817e4843fe60817e484381,0x7e6064161900941900941900981900961900a1,0x1018008e18008c1800a2]⟩,0x418b042e104180,0x283cb280eb081f8,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192⟩,
  ⟨⟨0,2,1⟩,⟨1,8,12⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x304008003040080050420c00308004003040080000041d0000082f00000c0f0000101900408100005080040051020400308004000000020000041d0000082300000c250000101303f0c108004083040040800400304200000004150000081b00000c0b0000100700002403,[],[0xe3042923042fe40e17e38429a00458e30428e3042903042a1]⟩,0x302bf0833108234,0x20363200232017c,0x4085040890408d0409104095040990409d040a1040a5040a9040ad040b130001,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018⟩,
  ⟨⟨0,2,1⟩,⟨1,9,0⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x300108003040080040420c005081100000000a0000042f0000080f00000c270000101f03f0c0040050c1080060810c03f101000050420c00000006000004230000080f00000c2d0000102b0000141703f0c10800408304003040080040810c0040c20403f08004000000020000041f0000081100000c21000010250000141b0000180b00001c0700003403,[],[0x12184010184010184012184016184010184012184010184010184014184010184014184018184010184018184010184001,10,0xe00a10c00a105]⟩,0x2c29f18314181e4,0x1c3971c08724260,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,9,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x304200004042000050421000304008003080040000040d0000081f00000c2b00001011004081000040830403f080040000000600000002000004170000082f00000c250000101b003080040030810003f0c008000004090000082d00000c0700002003,[],[0x1030408e30409230408e30408e30409030408e3040a1,0x143840903840923840903840943840903840923840903840fff84412384081]⟩,0x41db043060c284,0x283e228127301cc,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026⟩,
  ⟨⟨0,2,1⟩,⟨1,9,6⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x300108006043100030800400000421003040080050421000508110003042000000042d0000081d00000c0d00001025000018170030800403f101000060830400000002000004130000080f00000c1503f0c1080040810c005043080040400c00304008000004290000081f00000c2d0000100b0000140700002403,[],[0xc00817e30a27e30017e400121]⟩,0x3025b1431d14218,0x203ff2014728230,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,9,7⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f0810000308100005081000060811400408100000004110000081f00000c1b0000102f03f08100003080040040c10800604308003002040000040d0000081700000c2503f0c1080040420c003042000040800400400308000004210000082b00000c110000100b000014070000242d00002803,[],[]⟩,0x281c3282fa1c244,0x183ea1812b201dc,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,9,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3042000040420c03f0800403f0c108000000160000040b000000120000000e000004330000080f0050421003f0c1000000000a00000006000004310000081b00000c0f0000101d00002027000024290000282300308004005083040050c40400000002000004130000082f00000c1503f0c1080040420c00504308003080040000041d0000082900000c0b0000100700002003,[⟨-1,-2,7⟩,⟨7,28,-47⟩],[0x1008807e30220c08800c08807e30220c08807e48227e38220c088021,43,0x1230021430021448021230021830021230021230021230027ff8c4fff80901,0x14004214004212004214004202,0x7ff884fff8051408021408021e11a21808027ff884fff804fe584021,0x1420031620031820031420031e20031420037ff8c57e680314200316200301]⟩,0x2022320333242a8,0x103cf100ef18218,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192⟩,
  ⟨⟨0,2,1⟩,⟨1,10,0⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c10803f0c10003f141100030010800510100003081000000000a00000006000004310000080f00000c17000010110000142d0000182300001c2703f0810003ffc108004081000050840400504300000004110000081700000c0b00308004004083040040c20400000002000004290000081300000c19000010050000202100002403,[⟨-73,-46,41⟩],[0x1038a00e10a00c10a00c10a01210a00c10a00e10a00c10a01010a00e10a001,11,0x120081fff805920081fe50027e48a2200182120081940081a1]⟩,0x3020f3032a20250,0x203e72011f1c1d4,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,10,2⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x5043100040800c00000419003040080040420c03f0c1000000000a0000040b0000081100000c0d0000102503f0c100005080040040c004000000060000042f0000081500000c0f03f0c1080040420c0040430800000002000004290000081100000c0b0000100700002003,[],[70,0xc28220e28220c28220c28220c00a21028227e30a27e30a21638220c28220e28220c282221,0xc00808e00808e00809200808e00808c00809600808e0080fff8830c00808c0080900080a1]⟩,0x2025730320301f8,0x1038f100770c298,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,10,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x30420000404300003080040040020c000004250000082300000c110040810000308004005101000040800400000006000004170000082b00000c2f0000101b03f0c1080040420c004043080040420c00000002000004130000081500000c290000100b0000140700002803,[],[0xc00211018211000210c00210c18217e300081,0x7e4042fe3842fe4842a1]⟩,0x828314300141c8,0x2c3ca2c10f28214,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192⟩,
  ⟨⟨0,2,1⟩,⟨1,10,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x30020403f080040040010800404200000000120000000e0000000a00000006000004350000083300000c310000101f0000142f0050810c000000020000040f0000082b000020170000241100308004004083040050c1080050c100000004210000081300000c15003080040030810003f0c008000004090000082d00000c0700001c03,[⟨0,1,-1⟩,⟨242,97,-119⟩,⟨112,-65,103⟩],[0xc08029208028c08029208028c08028c08029008029008028e08028c08029008028c080281,50,0x1808c07ff8061609001858c41a31001a60c022,0x1428201a28207ff8a57ff80596282002,0x184843182004fff884fff80714204302]⟩,0x2423f2c2fc2c1b8,0x143b6140c3102ac,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026⟩,
  ⟨⟨0,2,1⟩,⟨1,10,11⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f081000040010c003040080051010c0000000a0000040f0000082b00000c170000102f03f081000030800403f10100006081000040830400000006000004150000081300000c0f0000102503f0c10803f0c004003040080051010c00000002000004270000081d00000c230000100b000014070000282d00002c03,[],[0x1008a00e08a01829401008a00e08a01008a00e08a01008a00e08a01008a00e08a00e08a01648a01808a00e08a001,0x7ff8e61238a19408a4fe60207e48e29038a1fe48e2960921a1,0xc08029008e28e08028c08029208028c08029208028c08028e0802fe80028c08028e08028c08028c080290080281]⟩,0xc2a710311101ec,0x30373300472c24c,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,11,2⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f0810000404300005042100040c00400308004000004150000081900000c130000102f03f081000030800403f101000000000e03f080040000000a0000000600000002000004330000083100000c170000101d0000140f0000182503f0c1080040420c003040080040800400400308000004210000082b00000c190000100b000014070000302d00003403,[⟨-86,7,-41⟩,⟨94,-1,17⟩],[0x7e70817e70810c,0x1621201421201421201c21201421201621201421201c21201421201421201821207ff9257ff80814212001,0x180060980060fff864fff805fff805a1,0x1608a51608a1fe40229008a19408a1a1]⟩,0x241cf2430704290,0x143da140ff041fc,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e⟩,
  ⟨⟨0,2,1⟩,⟨1,11,3⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x300108003001080030810003f0c1000000000e0000041d000008270050420c03f0c1000000000a0000041f0000080f00000c190000182b00001c1700308004004083040060c20400000006000004130000082300000c2903f0c108003081000040830400000002000004170000082700000c0b0000100700002003,[],[0x1008807ff8828a08800a08800c08800a08800c08800c08800c08800a08800a088021,0x7e30a27ff8a30e2823142880fe30a20c0080fff8830c28809628231600251000c0a1,0x1200230e00230e00231200230e00231600230e00231000231000231000231200230e00231600230e00230e00237e68230e002312002301,0x7e5862fe68629609029018c29200c29000c29218c29419229218c29000c29018c2a1]⟩,0x1c22f1c33a0c2ac,0xc3920c07f302a0,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,11,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3042000040400c003042000060440c00000026000004270000082f00000c2900001011004081000050430003f08004000000220000042303f080040000001e0000001a0000001600000012000004390000083700000c17000010210000142f00001c130000201b03f0c108004083040040010c0060c1140040810c0000000e0000000a0000000600000002000004350000083300000c3100001021000014130000181500001c250000200b0000240700004803,[⟨34,-89,7⟩,⟨2,7,1⟩,⟨-89,26,23⟩,⟨-2,-1,-7⟩,⟨22,91,19⟩],[0x1c302632,0x1e11641801629400429400429401029e11c41800429401029400429800429611447e7802940042fff845140102fff80814004296004296004501,0x1410021610021228021228021210027e60027e50021210021210021610021210027e68021228421228027ff8087ff80812100214100212280201,0x1020c01410c01020c01020c07ff8067e48801020c07e50801410c01020c022,0x1a2120fe5120942120eb,0x1418201418201418201a18207e51001c18259619051620201618201418201618207ff8257ff80721,0x160903fff904fff8091840e59209039c09069201039c502392090382,0x1c40e09440e09240e0fff9049240e09c40e09640e09240e09640e09220e09440e09440e09240e09c40e09240e09440e0fe50809220e0fe508081,0x1020401020401020407e40401020407e50401220401020401220401020401220401020407e484021,0xc08a01008a00c08a00c08a00c08a00e08030c08a01008a00c08a00e08a00c08a00c08a00c08a00e08a00c08a065]⟩,0xc2b31c3351c230,0x303aa3009f20270,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,11,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3001080040010803f0800403f1030403f0c00403f141100000001a00000016000004350000080b00000c2b0000101f03f0800403f0c108000000120000041b0000000e0000000a00000006000004330000083100000c1f000014270000180f00002c11000030170000342f03f0c0040040c10800000002000004150000082703f0c108003081000050830400408300000004290000081f00000c0b0000100700001c03,[⟨-4,25,49⟩,⟨-4,-1,-55⟩,⟨79,26,47⟩],[0xe00808a00808e00809200808a00808a008082,0x1e512013,0x7e58057ff8052d,0x7ff824940804180905fff8059208047ff824fff8069208041801247ff8049e09061208041850041c080612080401,0x1648257ff8267ff826144800a5,0x1600617ff8659800611600611a006118006102,0x7ff865fff806fe58211608401a08407ff8659808401608401c08401808401608401608407e68211608407e602101]⟩,0x28193282e428178,0x183e618123081d0,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨0,2,1⟩,⟨1,11,10⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c10803f0c10003f1411000300108004043080040420c0000000a0000041f0000080f00000c110000102d000014230000182703f0810003ffc1080040010c00000006000004110000080b03f0810000508004003002040061030400000002000004130000082b00000c150000100f000014050000202100002403,[],[0x7e48c27ff884163080923080923080a1,0x1208600c08601008600c08600c20600e20601020601008600c20601020200e08600e08600c08601008600e086001,0x16002112002110002112002112002121]⟩,0x182071832f1025c,0x840a081632c2cc,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,11,11⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x5043000040800c00000421003040080040420c003042000050440c0000000600000002000004310000082d00000c190000101f0000140d0000182503f0c100003080040030020400504200000004110000082f00000c0f003080040030810003f0c008000004090000081d00000c0700001c03,[⟨4,1,1⟩],[0x1000609000608a,0x101001fff8647ff806121001901001a1]⟩,0x1027f1832818200,0x2434e2400724184,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414⟩,
  ⟨⟨0,2,1⟩,⟨1,12,1⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x304008003001080050c108003080040000040d006081100000000a00000425000008190000101f000014290040810003f10100000000060030020403f08004000000020000041f0000081500000c130000100f0000142b003080040030810003f0c008000004090000081d00000c0700002403,[],[0x1038401438401a384010384010384010384012384016384010384021,0x1a00c08e00c09000c08e00c09038c09a00c47ff80381,0xc00a10e00a104]⟩,0x302c704340042c4,0x203a6200a304250,0x3016a2c0ba2405e2009e1c04a1813e1410e101320c126080ce040360401604026,0x4400043f5043f1043e0043c8043b9043b1043a80437c043750436d0436004350⟩,
  ⟨⟨0,2,1⟩,⟨1,12,5⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3042000040400c005042000060810c00304200000004210000082f00000c1f000010110040810000508004005102040030800400000006000004170000082300000c250000101b03f0c1080040420c004043080040420c00000002000004130000081500000c210000100b0000140700002803,[],[0x7e3000fe400084,0x7e38c29230428e30429030429230439200c41030428e30429200c39230428e30428e30429030428e30428e3042903042fe40c28e30429230429038429400c4103842903042c3]⟩,0x102c32433c242c0,0x183521801718188,0x42c4042b00429c0428404260042400422804200041e0041d0041b80419c04170,0x41580414c0412c0412004110040d0040c404084040780406c040480403c04018⟩,
  ⟨⟨0,2,1⟩,⟨1,12,6⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f08100004003040040c1080000000e0000000a000004190000080f00000c210000101f03f0810000308004004083040000000600000002000004310000082300000c2903f0c108003081000050830400304200000004150000082700000c0b000010070000201d00002403,[⟨46,11,83⟩],[11,0x1210c39238207e4040fff883fff8057e614002,0x7e38628c18017e4862fe40628c18010c18010c18a10e00a30e30611018a146,0x1008430e08431008431208e30e08430e08431208431208437e38831008437e70430e08430e084301]⟩,0x82d32c3412c2d0,0x2c3fb2c1431022c,0x3040b2c3b62838a203a31c37b183f7143cf103ee0c3e6083ba04367043570435e,0x302ca2c222281ee241d22021a1c1b2182ae1426a102960823e041ae0417604192⟩,
  ⟨⟨0,2,1⟩,⟨1,12,7⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080040810c0030420000308004000004210000081500000c2703f081000030400800300108004081000000041d0000081903f081000040c0040061420400000002000004290000081f00000c0f0000100500001c2100002003,[],[40]⟩,0x816f2c2d82c16c,0x243b7240bf082b8,0x44782c46e284422045b1c4330446404451044450443c044280441d0441b04414,0x3015e2c0b62808224066200ae1c04618142140fe1012a080d2040420400a04026⟩,
  ⟨⟨0,2,1⟩,⟨1,12,8⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3001080030010803f0800403f08100000000120000000e000004310000082d0060421003f0c1000000000a0000042f0000080f00000c290000181100001c170000202700308004004083040060c10000000006000004230000081300000c1503f0c10800308100004083040040c108000000020000042d0000081100000c1f0000100b0000140700002403,[⟨0,1,-1⟩],[0xc00a09400a087,0xe2880fe40a20c00809600a0fe48a20c28809028e08c00809200a38c28809000c0a1,0x1400239000239000239400239800239000239200239000239200239a0023fe702390002394002390002381,0x1218031418031c1804aa,0x1419237ff80687]⟩,0x2c2cb08344082c8,0x1c35e1c02b1c174,0x42d0042b4042a0042900426c042440422c0420c041ec041d4041bc041a804170,0x416404140041380411c040e4040dc040b8040b00407c04060040540403004018⟩,
  ⟨⟨0,2,1⟩,⟨1,12,12⟩,⟨1,-1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3042000040420c03f080040000001203f081000000000e0000040f0000080900000c17000010190000141303f0c00403f0810003f0c1080000000a000004170000080f00000c2703f0c1080040420c0000000603f08004000000020000042f0000082100000c190000100b0000140700002403,[],[0x1018401418407e30611018400c18400e184021,0x7e30611418211218810c18817e48617e38610c18211618817e30617e38617e50620c188101,0xc08a00c08a022,0x7e38011420017e400116200103,0x1208a19608a1fe38219208a18e08a19008a1a1]⟩,0xc2d72833d282d4,0x303c63011314200,0x302d62c226241ca2020a1c1b6182aa1427a1029e0c2920823a041a20418204192,0x433c2c3322831624306203231c2f7043350432c04300042f9042f1042e6042e0⟩,
  ⟨⟨1,1,0⟩,⟨0,0,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x3f0c10800300204004040080040420c006043100000000e0000042d0000080b00000c29000010130000140f003080040050c1100000000a00000407000008110030010803f0810000308100000000060000042b0040430800000002000004290000082d0000101f000014130000181700002403,[],[0x1628008c28008c28009228008c28009428009428008c280081,0xe00828e10828e10829000828e10829600828e008292108281,9,9]⟩,0x82cc2c2cf08345,0x2c2cd082ce2c344,0x2045f2045620453204622044e2045b2045a2044f2046320452204572045e0440c,0x444d0445104455044590445d04461044600445c0445804454044500444c0440c⟩,
  ⟨⟨1,1,0⟩,⟨0,1,0⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨0x3f0c108003042000040420000408304006085040000000a000004110000082900000c23000010150000140f00308004004001080030010803f1410800000006000004230000081100000c2d0000101b003001080040400803f1020400608404000000020000041d0000081700000c21000010190000142500002803,[],[0xc08021008021008e20c08021808020e08020c08020c08020e08020e08020c080221,0xe00c09200c09200c08e00c09a00c09000c08e00c08e00c09000c09000c08e00c081,0xe10201210207ff8a40e10201a10201010200e10200e10201010201010200e102001]⟩,0x824c041b3042f7,0x824d041b2042f6,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a,0x304062c3b32839224383203961c376183fb143c7103ee0c3e7083be0436b0435a⟩,
  ⟨⟨1,1,0⟩,⟨0,1,3⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f0c108003002040040430003f08004000000160000042d03f080040000001203f0810003f0c2040000000e0000041f0000000a00000006000004310000081b0000100b000014050000182f00001c25000024230000281100002c0f03f0c10803f1010c0060440800300204000004210000081b00000c170030020403f0c100003002040030010800000002000004110000082b00000c07000010270000141f00002403,[⟨-154,-83,227⟩],[0xc28600e28600c28600e28600c28601228601028600c28600e28600e28600c286021,0x1630402d,0x1c0040fff805fe5840960040960040a2,0x18008318008323,0x12080112086123,0x10004214012223]⟩,0x2019c201ab202ec,0x242791c2161c323,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,1,0⟩,⟨0,1,4⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30400803f1010c00308100005043100000001a00000016000000120000000e000004350000083300000c3100001029000014110000180f00001c2503ffc10800308100003080040000000a03f0810000000006000004070000080900000c210000102b0000141b03f08004003040080040420c0060c10800000002000004110000082900000c25000010170000141d00002c03,[⟨-34,-89,-7⟩,⟨-4,1,-1⟩,⟨55,74,-25⟩],[0xe30418e28431830a40c28219a28239028238c00218c00218c00219200218c2841fe48408c2841fe4040fe30408e2841a1,0x1018031618031018031018031418031018031218031018031018031e18031018031018031018031a180314012310180301,0x1008431608431008431008431408431008431208431008431008437e788310202310084310084316084314202310084301,114,0x1228607ff80594286012286014206006,0x7e4003100040fff807100040fff807940040900040900040900040960040900040960040900040940040900040920040a1,0x7ff804900042940042940042920042a3]⟩,0x282b41822718337,0x1c1f1242621c319,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b⟩,
  ⟨⟨1,1,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x30400803f1010c003042000050431000304008003002040000000e0000000a000004310000082500000c0700001019000014210000180f00001c15004042000040420000000006000004150000081d003002040030400800408004004003080000042d0050c1100040800c0000042d00308004000000020000042d0000081d000010130000180b00001c2b0000202700002c03,[⟨-34,-89,-7⟩],[0x1000a11000a17e48028e00a10e00a104,0xa20018e20018e20018a20018c28018c20028c20019038629028818e30628e28818a200190388181,10,0x7ff805fff805fff8059200c39220c3fe50037e50031848e59850c49648e51600c49200c39820c5a1]⟩,0x1426c0421f0431a,0x421d1426e04318,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,1,0⟩,⟨1,1,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3f0c108003042000030420003f081000000002e03f081000000002a00000026000004370000080b00000c050000102d00304200000000220000001e0000001a00000016000004350000083300000c1100001007000014210000282b00002c150000300f00304200000000120000000e0000042100000815003042000040830400304200003002040000000a00000423000000060000000200000431000008250000102d0000141d0000181700001c1300002803,[⟨23,-26,89⟩,⟨-65,-70,1⟩,⟨2,7,-1⟩,⟨-26,23,89⟩],[0xe18228e1822a9,0xe30a07ff8058e30a024,0x7ff8c41618c01020c01420c01020c01829601428841a29841220c412408102,0x1220018a20018c20018a20018a20019820018c20018a20018a20018e2001fff8030a20018a20018c20018a200190200181,0x1210a08c10a09610a08c10a08c10a0fff8a61010a09210a08e10a08c10a082,14,0x141800fe61617ff80624,0x12006096006094480084,0x7ff8249630e09430e09430e09230e09430e0fff8249430e09230e09630e09430e09230e09230e09230e09e30251630e081,0x16380296380289,0x160042fff80796004284,0x1608021408021608027ff8851608021408021808027ff8851c600216080216080214080214080214080220088598080221]⟩,0x1817418197182e0,0x1819518176182e2,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a,0x4405043f8043ed043e4043c4043bd043b0043950439104380043750436804358⟩,
  ⟨⟨1,1,0⟩,⟨1,1,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0c10803f0c00403f14110003040080050431003f08100000000120000000e000004330000080b00000c29000010230000140f0000181b00001c1703f0800400308100003002040000000a00000006000004310000082f0040c108000000020000042700000811000014210000181f00001c03,[⟨-41,-46,73⟩,⟨-46,-41,73⟩],[0x134309f,0xe3060143064a7,0xe3060903060fff8c3fff8048e00c08e30609430609030609030609030608e30609631408e30609200c08e00c0a1,0x12086018086587,0x120862980862940862940862920862940862fff824fff8059200229408629208629a602292086296002292002281]⟩,0x81b410243082f8,0x10241081b6082fa,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a⟩,
  ⟨⟨1,1,0⟩,⟨1,2,2⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f0c108003042000040400c03f0c0040040c2040040800403ffc0080000041d0000082d03f0810003f0800400000012000004170000080b00000c190000182b00001c13000020230000240f004080040050c20403f0c2000000041d0000082b03f08100004001080000000e000004250040830403f080040000000a0000000600000002000004330000083100000c2f000010290000141100001c0b0000201700002c03,[⟨-4,1,1⟩,⟨-89,-34,7⟩],[114,0x7ff8847ff8247ff805900080fff804920024185080900080980025900080942120920024122100fff824140080a1,0x160084fff8067ff8067e40e10e00409200408e004090380101,0x1228421228430e284202,0x7ff8e57ff8e514088002]⟩,0x2418424173242de,0x42712020a2032f,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,1,0⟩,⟨1,2,3⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f0c1080030420003f100040060440003f1c118000000160000040f0000081900000c2b0000101f0000142703f080040030800400400204000000120000000e000004350000000a0000000600000002000004330000083100000c15000014210000181100001c2f00002003,[⟨-73,46,-41⟩,⟨13,-274,83⟩,⟨-65,-70,-1⟩],[0xe00c088,0x7e38c01030408e3000fff803fe384002,0x1a50211028431030211428440e28211240211038c17ff804fff8048c282101,0xe30401030400e30400e30400e304002,0xe30a10e30a11230a11600c49030a11030a10e30a17ff8040e30a10e30a101,0x7ff823fe38010e18010e18010e180102]⟩,0x2c1a02c1a72c2f0,0x301d12828e30309,0x4404043f9043ec043e5043c5043bc043b1043940439004381043740436904358,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179⟩,
  ⟨⟨1,1,0⟩,⟨1,2,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30400803f1010c003081000050431003f14100003002040000000e000004110000082f00000c29000010070000140f0000182503ffc10800408100006084040000000a0000041d0000081700000c270030800400308004000000060040c204000000020000042b0000081300000c1b0000101d0000142100002403,[],[0xc00409c00440c00408c00408e00408e00408c00408e00408c00408c0040a1,0xc28808c28809828808c28808e28809028809428808c28808e28808c28809428809030a09038230c28809028809028808c28808c288090288081,0xc08020c08020e08021008020c08020c08020c08020c080212080210080221,0x7e40831a18041c48a01008401218a01808651818c01008407e5024fe40219858a01850401448c47e40837e508014480414484010084016088501]⟩,0x82a01c1eb1c316,0x201fd0426a20325,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b⟩,
  ⟨⟨1,1,0⟩,⟨1,3,0⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c10803f0c00403f141100030010803f0c1080000000a00000407000000060000040b00000c2b0000100f0000141b0000181703f080040030020400400204004043080030010800000002000004270000082b00000c11000010230000141f00001803,[],[0x1028008c28009028008c28008e28008c28008c28008e28009428008c2800fe48008c28008c28009028008c2800902800a1,0xe004087,0x1600c29200c29600c29200c29400c29200c29200c29400c29a00c29200c2fe60c29200c29200c29600c29200c29600c281]⟩,0x1c29c141e714317,0x1c29d141e614316,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179⟩,
  ⟨⟨1,1,0⟩,⟨1,3,2⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f0c1080030420000408100003080040000001600000012000004310000081100000c210000101b0000140f03ffc108004080040000000e0000000a000004330000081500000c2b03f080040040430000308100003080040000000600000002000004310000081100000c210000101b000014270000182d00002803,[⟨26,-89,23⟩,⟨-83,-154,227⟩],[0xa3739f,0x1630239230200e30201650227ff8839830801630250e30207ff883fff805a1,0xc28200c28200e28201428200c28201228201828200c28200e28200e28201228200c28200c28200c28200c282010282048,0xe28227e38a27ff8038c282202,0xa3739f,0xe08a07e61607ff805a9]⟩,0x2c220042ab2c330,0xc1d9242860c304,0x4405043f8043ed043e4043c4043bd043b0043950439104380043750436804358,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a⟩,
  ⟨⟨1,1,0⟩,⟨1,3,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f0c108003042000030420003f080040050010800000026000000220000001e000004350000083303f081000000001a0000040b000008050050421000000016000000120000000e000004310000082d00000c0700001027000024110000282b00002c23000030150000340f003042000000000a00000006000004250000081500300204004043080050440800608304000000020000041d0000081700000c19000010290000141300002003,[⟨-41,86,-7⟩,⟨-37,-86,-19⟩,⟨2,7,1⟩],[0x1000818e08018c0041fff8631208419008030e08419008037e40e20c0041a1,0x1430200e08800a08800e08800e08800a08800c08800c088282,0xe28220c28221028221028220c28221628220e28221028221628220c28220c28221028220c282201,0x18086016086020586016086003,0x1800221600221a00221800221600222001621800227ff8072000227e58009600221a002216002201,0x7e58609a10609e10609810609610609610609a1060961060961060fe6060961060a2106096106081,0x183921fff9261638219a38219a592198380598092198092582,9,0x1c18029e1802a218029c18029a18029a18029e18029a18029a1802fff8a71a1802fff8099a180281,0x1810227ff8291810227ff8867ff8089a10221810221a10221a102218102221]⟩,0x101c020247102f9,0x282590821a0831f,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,1,0⟩,⟨1,4,0⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30400803f1010c0030810000504310003042000040810c03f1c100000000120000000e000004330000082f00000c130000101d000014290000180700001c0f000020250040420c03f0c1000050440c03f101000000000a00000006000004310000081f00000c190000102d00001415003002040040830403f1010000308100000000020000041b0000082f00000c2b000010110000142100002c03,[⟨-55,4,1⟩,⟨-55,4,-1⟩],[0xc10620c10620e100204,0x101880121880101880141880144084a3,0x1650831000831218831200431000437e58811000431200431000437ff80481,0x1418e01618e01418e01818e01850e583,0x1a60e11400e11618e11600811400817e68e21400811600811400817ff805a1]⟩,0x2420c1825324329,0x2420d1825224328,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b⟩,
  ⟨⟨1,1,0⟩,⟨1,4,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c108003042000040420000508304005101080040400c0030010800000016000000120000000e000004330000083100000c2f00001007000014110000182900001c21000020150000240f00304200003002040000000a00000006000004210000081100000c15003002040040c2040040010c00000002000004190000081d00000c2b0000102700002003,[⟨-70,-65,1⟩,⟨7,2,-1⟩],[0xc08600a08601440600c08600a08600a08601238601408600a08600c08600a08600c08600a08600c08600a086021,0x1000a09000a08e00a08c00a09200a09200a30c00a08e00a081,0x1c08611208617e3822920863943821140863fff86396184481,0x7e6800960040960040980040d0,0x1a31609c69001831009a3180964000fff80696180098180081,0x1829419a01819600a19800a57ff806fff8069400a19600a181]⟩,0x18254241fb24323,0x302a50c1ee0c313,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,1,0⟩,⟨1,4,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f0c1080030020400304008000000260000002200000437003042000000001e0000001a000004350000081f00000c23000014190000181300001c0f03ffc108003080040000001603f0810000000012000004070000080900000c110000102b03f080040030010800300108008043140000000e0000000a000004330000081f00000006000000020000043100000821000014170000181300001c270000202d00003403,[⟨1,-4,-1⟩,⟨-13,-32,43⟩,⟨-26,23,-89⟩,⟨91,2,29⟩],[0x103801fe70c01c38c18e30019230018e30019230018e3001903001903001963001903001a1,0x7ff8061208011408617ff8c41008010e086101,0x1a40021440021240021240c21240021640021240021a400212400212400212400216400221,0x1240627ff8059240627ff90514010214010201,0x1000428e00428e00428e00429200428e004281,0x1018228e18228e18228e1822921822fe386281,0x1408c029,0x1800a31200a31000a31018a31000a31418a31000a37ff8061000a31000a31000a31400a321,0x1e01021000c21000c224,0x7ff8041410601610601610607ff8c410106001]⟩,0x202801c1cb1c302,0x2823d141ba142fe,0x4404043f9043ec043e5043c5043bc043b1043940439004381043740436904358,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a⟩,
  ⟨⟨1,1,0⟩,⟨1,5,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3f0c10800300204004040080040400c0000001600000012000004310000082900000c2f000010130000140f00300204004040080000000e0000000a000004310000082f00000c13003002040030020400304200000000060000041f0060450800000002000004070000081500001011000014210000182500002803,[⟨-13,-32,43⟩],[0x7ff8230e00608c00608e0060a2,0x1030a00e30a00e30a01230a00e30a00e30a01030a021,0xc28020e28021240a20c28020e28020c280203,0xc00a27ff804fe30220c08a20e08a21000a20e08a21400a20e08a21028e20e28830e30221000a20e00a20e08a201,0xe20a01020a01220a00e20a01020a00e20a003,0xe0042fff8050e00428e0042900042920042900042fff8a51038429200441000428e0042920042fff8a390004281]⟩,0x1417c1418f142e5,0x241ad2419a242e8,0x2045f2045620453204622044e2045b2045a2044f2046320452204572045e0440c,0x4404043f9043ec043e5043c5043bc043b1043940439004381043740436904358⟩,
  ⟨⟨1,1,0⟩,⟨1,5,2⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0c1080030020400304008000000120000000e000004230000081b00000c130000100f0030020403f081000000000a0000000600000002000004310000082300000c1f0000101300300204004043080040830400304008000004150000081d00000c2b0000102700002403,[⟨-1,-2,7⟩],[0x1848028e30029630a424,0x7ff8070e3002903002903002924002fe38228e30029630028e30028e080298300281,0x1008c18e08a19008a19008a19008a1fe40228e08a1fe48228e08a18e30a1fe482281,0x1601020c0062165003a4,0x1608640e08a19008a19008a1fff8a39008a18e08a19208a18e08a18e08a19208a181]⟩,0x82740c1f70c31f,0x1c2892c1d62c30b,0x2045f2045620453204622044e2045b2045a2044f2046320452204572045e0440c,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,1,0⟩,⟨1,5,3⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0c10800300204004040080050440c03f0c10003f0800400000012000004270000080b00000c2300001029000014130000180f003002040050c1100040810c0000000e0000000a000004310000081100000c070000102f0030020403f08004004043080000000600000002000004210000081f00000c270000102d0000141700002803,[⟨-41,-46,73⟩],[0xc00810e008102,0x1030219030218e30218e30219c30218e30219030218e30219030219230218e302194302181,17,0x7ff8058e0021fff8c3fff8040e00c19800219000218e00219a00218e00218e00c18e00218e00219a00219030e0a1,0x1008407e490002]⟩,0x10298041e304313,0x1418914182142e3,0x2045f2045620453204622044e2045b2045a2044f2046320452204572045e0440c,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a⟩,
  ⟨⟨1,1,0⟩,⟨1,5,4⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x30400803f1010c004083040040c1000030420003f181000000000e0000042f0000081b00000c07000010130000140f000018250030400803ffc10c003081000050c4040000000a00000006000004310000081700000c2d000010270000141f0030020400400304005103040060450c00000002000004070000082b00000c15000010110000142100002c03,[⟨0,1,-1⟩],[0xc08010c080102,0x10180316180402,0x1010237ff8061010031010231600847ff8447e61607e40431600237ff8c414202301,0x140024102821fe50049400241400249c0025fe51029200219240a194282194002481]⟩,0x181bc3024b182fd,0xc211082660c324,0x2045f2045620453204622044e2045b2045a2044f2046320452204572045e0440c,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b⟩,
  ⟨⟨1,1,0⟩,⟨1,5,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨0x3f0c1080030020400404308003042000000001603f08100000000120000000e000004310000080700000c090000101b000014250000181300001c0f003042000040c2040000000a00000006000004310000081300000c2500304200003080040050c204004003040070c204000000020000042d0000081100000c2b00001015000014270000182300002803,[⟨-5,2,5⟩],[0xe0040a9,0xe10a20a,0xe00a0fff80403,0x1448400a,0x144803fff80583,0x1240631808031c180402]⟩,0x202bc2823728332,0x41dd102960430c,0x2045f2045620453204622044e2045b2045a2044f2046320452204572045e0440c,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a⟩,
  ⟨⟨1,1,0⟩,⟨1,5,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0c108003002040030400803f0c204000000220000001e000004350000082f03f0c1080000001a000004070000001600000012000004330000080b0000102b00001c1b000020130000240f03f0c10803f1010c0000000e0000042b0000082703f081000000000a00300204005103040000000600000002000004310000081500000c2300001011000014070000182f00002403,[⟨-5,-4,-11⟩,⟨-1,-2,-7⟩,⟨-53,8,13⟩],[0x7ff8039020010e200107,0x1400849220439238217ff80428,0xc20608a20608a20608e20609220a08a2060a3,0xc20200a20200a20201821400e20200c20200a20201020e00c20200a20200a20200a20200c20200c20200a202021,13,0x1200a11000a11000a17ff8079000a11200a11000a11600a11240a11200a11000a11000a11240a11240a11400a121,0x140081fff804920081920081980081940081920081920081940081fff8649400819400819400819a0081920081fe500194008181,13,0x1400e29200e29200e2fff8059a01229a00a4a3]⟩,0x28228202bb28338,0x30239181c6182f7,0x2045f2045620453204622044e2045b2045a2044f2046320452204572045e0440c,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179⟩,
  ⟨⟨1,1,0⟩,⟨1,6,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f0c1080030420000408100003080040040c2040000000a000004270000082d00000c11000010230000140f03ffc10800408004003040080000042d0000081b03f08004004043000050800403f0c004003042000000000600000413000000020000042700000c2b0000102d000014230000181700001c1d00002803,[],[0x7e58c21030e07e40400e30021230021038c20e300202,0x12280312280312280314280318280312280316280312280316280316280321,0x7e38207e40201858057ff8a47ff8a47ff8a49008e01608a07e40200e08a01208041208e47e40200e08a001]⟩,0x81cc1829308304,0x2c27d282022832a,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,1,0⟩,⟨1,6,4⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f0c108004043080040810c0040c10800704408003080040000040503f0c1080000001e0000040b0000001a0000001600000413000008070000101d0000180f00001c2b0000201b0000242703f080040030420000500304000000120000000e0000000a000004350000083300000c230050c1080040810c003001080000000600000002000004310000082100000c130000101d00001417000024190000282f00002c03,[⟨26,-89,23⟩,⟨-130,-35,-253⟩,⟨52,107,-115⟩],[0x10002214006207,0x7e68a01428049028011028011028011a28011428011028011028011428011240011228017e68a01028017ff8069028017ff80710280112280121,0x1038c0b3,0x103800963800fff80410380092388012400082,0x1000a0fff8049000a08e2860a8,0x1c088012088012088012088016088012088012088014088012088016088014088012088016088012088014088001,0x1e10239410239410239410239810239410239410239610239410239810239610239410239c102394102396102381,0x1e3002943002943002fff8651830029430029430029630029650c298180596300294300298300294300296180281]⟩,0x201902017b202e7,0x142b10c2320c337,0x4405043f8043ed043e4043c4043bd043b0043950439104380043750436804358,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179⟩,
  ⟨⟨1,1,0⟩,⟨1,6,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0c1080030810000308100000000220000001e0000001a00000433000000160000041100000012000004230000102d000014070000182700001c0f003081000050c1100000000e000004230000082700304200004083040040c0040000000a0000000600000431000000020000041900000c210000101d000014170000181300002403,[⟨-32,-13,-43⟩,⟨-70,-65,1⟩],[0x7e30600c10807ff8831010800c10801218c01410238c10800e18401010800c18400c10807ff8230e18400c102001,0x1238c01038c01238c008,0x1611437ff8047ff8c41800457ff8041000431000431200431000437e50011000437e400110004312004310004301,0xc08800c08800a08800c08807e38200c20a00e08800a08800e088304,0x1448a4100803ec,0x1430401430401230401630401230401230401430401230407ff84494304012184002,0x1840407ff8459840401a404016404016404018404016404016404018404016404002,0x1c41211841217ff8459841211a41211641211641211841211641217ff8069641217ff80596412118412116412101,0x1208839008800e08807e48240e08807ff8039a08858e08801208839608838e08807e40201a08800e08800e08800e08807ff8058e088021]⟩,0x282042c25f2832c,0xc22d142ae0c338,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b⟩,
  ⟨⟨1,1,0⟩,⟨1,12,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0c10800300204004040080050420c03f0c00403f1010803f0c108000000060000041b0000080b00000c1d00001023000014290000181100001c0f03f0c1080050c11000300204000004210000081703f0800403f0c1080050810c00000002000004130000080700000c2f0000101f00001c03,[],[0x7e28211208017e30210a080123,0x1a08607e48201808607e502023]⟩,0x42c4302c704340,0x282d50c2d62833c,0x42d5042b50428104271042410422104215041e5041cd041c5041a50418904179,0x302d62c222281e6241ce202161c1c6182b6142720c28208242041a60417a0418a⟩,
  ⟨⟨1,1,0⟩,⟨1,12,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3f0c108003042000040420000508404005044080000000a000004290000082300000c2d000010150000140f0030420000404200004003040040c10800000006000004230000081100000c2d000010150030020400304200005083040040c2040050c10800000002000004190000081300000c1d00001017000014210000182500002c03,[],[0x7e48607ff863fe38607e38607e50601218400e10a01210a001,0x7e38407e50401210c07e48407ff803fe38400e10c00e10c001,0x7e3840fe50409200a0fe4840fff823fe38408e00408e00a081]⟩,0x242c0102c32433c,0x82c92c2ca08345,0x304072c3b22839324382203971c377183fa143c6103ef0c3e6083bf0436a0435a,0x4404043f9043ec043e5043c5043bc043b1043940439004381043740436904358⟩,
  ⟨⟨1,1,0⟩,⟨1,12,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x30400803f1010c003081000050431003f1410000000016000000120000000e000004270000082d00000c1f00001019000014070000180f00001c1503ffc10803f0c100005043000000000a000004210000081d00000c170030020403f0c1000070810c03f10004000000060000042f0000080b0040400800000002000004190000082b0000141f0000182700001c1100002c03,[],[0xe30601028601228038e28601030e00e28601448600c286021,0x1208c01008c01208c07e50849008c01008c07ff8c51e20269008c01608c01008c01008c01008c001,0x1038c21000c27e38220c080212080216012202,0x120801980801fe4820144801fff8e6160801923801fff8e51a08e07e502016080196080196080501,0x1418a0fff8267e78409418a09a18a09618a09418a09618a0fe58409418a09818a09818a09818a081,0x122000fff8052021c0922000fff804942000922000942000fe5940922000fff80496200096200081]⟩,0x2c2d0082d32c341,0x2c16d0816e082d8,0x3015f2c0c328073200931c04f1813f140ef1013b0c123080e30402f0400f0402b,0x415d0413d0413904121040ed040e1040c104091040710404d0402d040290400d⟩,
  ⟨⟨1,2,0⟩,⟨0,0,1⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x300204004043080040810c00408304003001080000000a0000041f0000081b00000c290000102d0000142300300204004040080050810c00708504003040080000000600000002000004310000080900000c1d000010170000142f0000181900304200003081000040800400408300000004050000081300000c2b0000100f00002c03,[⟨-94,11,13⟩],[0x1238201638201238201e382012382012382014382021,0x1200a11600a11208a17ff8087e48011208a11438a101,0xe1060901060fff86410106090182392106092106081]⟩,0x8038081a30836d,0x2c0392c1a22c36c,0x203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a60434a,0x143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d70434a⟩,
  ⟨⟨1,2,0⟩,⟨0,1,0⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨0x3080040040c204003040080060450c03f08100000004150000082100000c11000010050030420000508100006081000070811400000002000004070000080900000c2b00001017003002040040430000304200006045100050400c000004150000082100000c1d000010190000140f00002803,[],[0x1238a37e4902fff823fe38a081]⟩,0x2c0c8042bf2c3ad,0x2c0c9042be2c3ac,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x44752c46b2844a2443b2044e1c42e0446d0445d044450443d044310442104410⟩,
  ⟨⟨1,2,0⟩,⟨0,1,3⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f080040040c00400300204004043080000000a000004150000082100000c050000102f03f0800400400108004043080000000600000002000004310000080b00000c1f03f0c108004083040030420000308004000004250000080700000c2b0000100f0000202d00002403,[⟨28,-47,7⟩],[0x1000810e20c129,0x1038800e08401020401640800e08401240217e50840e08407ff807fff8061240801240210e084021,0xe18a07e3862fe3062fe3062e4]⟩,0x100ac1c25b10399,0x14159202c614405,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨0,1,4⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3002040040c100003080040040c008000004150000081300000c29004040080040c2040060800400504008000004050000081900000c2100308100004081000040800400404300000004050000082f00000c130000100f00002003,[],[]⟩,0x180e42420f183c4,0xc0511824a0c378,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,0,0⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x30800403f101080030810003f0c108000000160000041303f0c10800000012000004270000000e0000000a000004330000082b0000101f0000181700001c23000020050040420000508100006081100000000600000002000004310000080700000c090000102f003042000030800400308100000004050000081500000c0f00002003,[⟨13,-8,53⟩,⟨-65,-152,7⟩],[0xe00431000430e00431440030e00430e0043120043100043a1,0xe28c07e40a37e38a01650c00e28c00e28c01228c07ff80401,0x102739f,0x7ff80428,0x140100920100920100920100fff8257e4800920100920100a1,0x1200a09000a09000a09000a0fff824fe40009000a09000a081]⟩,0x413c2c223043f4,0x413d2c222043f5,0x43412c33a283122430a2032a1c2fe04334043190431504304042f9042ec042de,0x43402c33b283132430b2032b1c2ff04335043180431404305042f8042ed042de⟩,
  ⟨⟨1,2,0⟩,⟨1,0,3⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3081000040830403f0c108004040080040c008000004210000081700000c1d0000101303f08100003001080040420c003040080030810000308100004083040030400800000002000004090000081d00000c130000100f000014270000181b00001c070000202100002403,[],[0x7ff8049a00e09400e09400e0a018e09218e09200e0a5]⟩,0x1c108101f71c3cd,0x20165142d220404,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,0,4⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3080040060c404004042000000000600000411000008210050430803f08004000004290000082d0000140500400108004043080060810c00304008000004290000082700000c1f0030420000404200005084040051020400000002000004210000080700000c11000010290000140f00002403,[],[0x1010e08e1020141120fff8030c10200c10201010200e10200c10200c102010102021,0x120080fe38621000809c008082]⟩,0x240941827f243a4,0x180d10c1ba183bd,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,1,1⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x30020403f0800403f081000040c200000004110000082d00000c19003002040050400803f0810003f0810000000002000004090000082500000c110000102300304200004081000040830400404300000004050000081500000c290000100f00002403,[],[0xe00c19400c1a1]⟩,0x4030041ab04368,0x280412819a28364,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,1,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3080040040c204005044080040420c0000000a0000042f0000081500000c1100001005003042000050010c0000000600000002000004090000080700000c17003042000030800400308100000004050000082500000c0f00001c03,[],[0x7e30828c2022fe38829858049000229000230c200281,0x1618231818231418230e18230e18231218230e18230e18231818230e18230e18231618230e18231018231018231018231218230e182344,0xe00211c00210c00217e30210e00210c002110002101]⟩,0x2402c241af24364,0x8035081a60836d,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x43412c33a283122430a2032a1c2fe04334043190431504304042f9042ec042de⟩,
  ⟨⟨1,2,0⟩,⟨1,1,6⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x308004004002040040c1000030810000000006000004110000082300000c270000100500400108004043080040420c00400304006044000000042d0000081100000c0b0000101f003042000040c108004043080050440800000002000004090000082b00000c07000010210000140f00002803,[],[0x7e48609000409200408e00408e00409200408c004081,0xe00a10c00a10c00a10c00a11200a10e00a10c00a121]⟩,0x2c03c2c19f2c369,0x2c0010816e08348,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,2,2⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f080040040c004005002040050c10000000006000004130000081700000c050000102f03f08004004001080050400800404308003002040040c10800000002000004130000081d00000c0b0000101b0000140703f0c108004083040030420000308004000004250000080700000c2b0000100f0000282d00002c03,[],[0x123100983100a2,0x1418a09618a50c18a08c18a08c18a08c18a08c18a0a1]⟩,0x4080102a70438d,0x180f5241f2183d5,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,2,3⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x30800403f10108004040080000001e0000041b03f0810003f0c1080000001a0000041b000000160000041700000c21000010270000181300001c05004001080050430803f0c20400400308000004090000081f00000c2f003042000030420000610304006085000000040503f080040060431003f1010c000000120000041f000008090000000e0000000a0000000600000002000004330000083100000c050000101300001c2f000020250000282300002c1b0000300f00004003,[⟨26,47,-79⟩,⟨1,-14,17⟩],[0x1808029408029408029a0802940802960802960802940802960802980802fff8a5960802940802980802940802960802e5,0x7e80407e5040161002fff8257ff8059a180294080298184296184298100294100282,0x1611247ff806fff8069210801410801411001211007ff88514110012110018110012110018108012110012408021,0x1210219610251210219210219210219410219810219210219410219210219210219210219a1025121021c9,0x1408811800259408811408811a08811408811408811a0025ca,0x1000c3a7,0x1a2000922000922000942000922000942000942000fff82523,0x1000a11a28449a00a11200e11000a10e00a11600a10e00a11200a11000a11201011200a11000a10e00a11200a10e00a101]⟩,0xc048182430c374,0x100911c26a103a1,0x43402c33b283132430b2032b1c2ff04335043180431404305042f8042ed042de,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c⟩,
  ⟨⟨1,2,0⟩,⟨1,2,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3002040040c1080040c1080040810c0000000a000004270000082300000c1100001029003042000050010c03f081000000000600000002000004090000082100000c070000101700300204004040080050440c0060431000304200000004210000081500000c27000010190000140f00002803,[],[0xe28431028031858051038430e28037e48011038437e40a318280581,3,0xc08010c080102]⟩,0x1c0dc281bf1c3bd,0xc0110c18e0c354,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,3,0⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x30800400300108006045100040810c00000012000004230000081300000c15003080040000000e0000000a00000006000004330000083100000c170000102700002005004001080040430000300204000004110000082f0030420000510304005084000000040503f080040040400800000002000004230000081f00000c15000014130000180f00002403,[⟨20,41,31⟩,⟨20,41,-31⟩],[0x1000629018e28c00628e00628c0062fff8031400628e00628c00629800628c00629000628c00628c006281,0x103f21f,0x7ff823fff8067e502322,0x7ff8057ff80592084002,0x7e50021430421030421230427ff8847ff8041808c21208421030421c30427e400214304210304210304201]⟩,0x200840426320394,0x200850426220395,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c⟩,
  ⟨⟨1,2,0⟩,⟨1,3,2⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3081000040830403f0c1080030400800300204000004110000082700000c2d0000102300400108005043080050400c03f0c1080000000600000417000000020000041b00000c210000102b00001407003042000030800400308100000004050000081500000c0f00002403,[],[0xe28c11400c11600c10e28c11028c10e28c11228c121,0x120100980100fe6804120100940100920100fe5000a1]⟩,0x300ec1421b303cc,0x10125281ce103e0,0x43412c33a283122430a2032a1c2fe04334043190431504304042f9042ec042de,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,3,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f0800400304200003080040061400400510004000004050000081300000c170000102f03f08004003042000050010c00308100000000060000040b00404308000000020000040900000823000010070000141703f0c108004083040030420000308004000004250000080700000c2b0000100f0000282d00002c03,[],[0x10284090280090284092004090284092004090284081,0x12210116210103]⟩,0x141282c1df143e8,0x2c145102322c3fd,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,4,0⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3002040040c204003080040040c20403f0c10003f181000000000a000004270000081700000c1300001019000014230000182903f081000030010803f081000050431000308100000000060000040b00000827003081000070811000000002000004090000081f00000c0d0000182100001c070000201100002403,[],[0x7e40431651037e38021440031038031210037e38020e100301,0x1600621000621418c27e40021800627e40021200627e506301,0x103711f]⟩,0x1811c081d7183e4,0x1811d081d6183e5,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,4,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3080040040c2040050440803f080040000001600000012000004330000082f00000c29000010110000140500304200005042000040c20403f0c1000000000e000004090000082300000c250000101700300204004043080030420003f0c00403f081000000000a0000000600000002000004310000080700000c090000102f0000141d0000182900001c190000200f00003403,[⟨-2,7,-1⟩,⟨-89,-26,23⟩],[0x142000922000a3,0x7e5040920040a3,38,0x7e38a37e38a31800240e00c09000c08e00c08e00c09000c08e00c08e00c08e00c09200c081,38,0x1808819408818e00818e00818e0881920081fff823fff804100881fff805100881fe382201]⟩,0xc0743029b0c38c,0x240451424e24371,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,4,6⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3081000040830403f0c1080051010c0000000e000004050000082700000c2d000010230040420000408304006080040050400c000004050000082900000c1f00308100004083040030400803f1010c0000000a03f0c1080000000600000413000000020000041f00000c0700001027000014090000182d00001c230000200f00003003,[],[6,0x143860943860fff82681,0x10282390282394282381,0xc18008c180090180081]⟩,0x1410c04217143c9,0x1c0c10c2ae1c3b4,0x43402c33b283132430b2032b1c2ff04335043180431404305042f8042ed042de,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,5,1⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x30800403f101080070450c00304008000004250030400803f08100000000120000041303f081000000000e000004110000081f0000102b0000141b00001c2300002005004042000050810000508404003002040000000a00000006000004310000081d00000c19000010090000142f00304200003002040040c0040060800c000004050030420003f081000040830400000002000004050000082300000c2d000010110000181b00001c2b0000200f00003803,[⟨-94,11,13⟩],[0x1408e19208e19008e19608019008e19208e19240e19208e41008e181,0x1230601030601230601030601030601a306590306012306010306012306014306010306016306021,0x101840900040fff80592304092304090304096004090004096304081,0x1640219631419000219210c1fe5001fff8649610051010c19a58241a58219010c198402198300421,0x1600c17e48011400c17e58011600c11400c11400c11200c11650c101]⟩,0x1805c142831837c,0x80e1041b2083b8,0x203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a60434a,0x43402c33b283132430b2032b1c2ff04335043180431404305042f8042ed042de⟩,
  ⟨⟨1,2,0⟩,⟨1,5,2⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x30800400308004006105040000000e000004130000081d0050430803f08004000004290000082d000014050030020403f081000050810c00708100006102040000000a0000041d0000080900000c170000102b0000142300304200004083040050400803f1000403f081000000000600000002000004070000080900000c2f00001011000014210000182900001c0f00003403,[],[0x1c0801920801900801900801980801940801920801900801940801900801900801920801900801a1,0x1418221618221218221218221218221c182212182201,0x14088010088012088012088012088010302014088001,0x1200809018808e18808e18809400808e00809218808e18809448608e18808e18808e0080921880a1]⟩,0x201181c1db203e0,0x300093019630351,0x203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a60434a,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,5,3⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x308004004002040040c1000040420c00000002000004150000082300000c27000010050030020400504008006043080070450800500108000004210000081500000c2b00001019003042000040c108004040080050440800300204000004090000081100000c07000010210000140f00002803,[],[0x1608010e08010c08011008a31008a3100803fe38210c08010c08011208017ff8a39208010c08010c08a110080101]⟩,0x28134241eb283f1,0x2c0e9281fa2c3c9,0x203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a60434a,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,5,4⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3002040040c2040050830403f10100003002040000000e0000041f0000082700000c1b00001023000014290040400800404200005084040040c204004043080000000a00000006000004310000080900000c1d000010190000141700001821003002040040400803f081000060421003f10108000000020000040b0000082100000c270000102d0000141b0000180f00003403,[⟨-94,11,-13⟩],[0x1200a09200a08e00a0fe48409000a08e00a09200a0fe40408e00a08e00a09400a08e00a08e00a09200a08e00a09000a081,0x1238201238201438201238201238201a38201238201438201838201838201238202239a016382012382016382012382001,0x1208611408611408611238617ff8e4fff80792086112006114386121,0x12188114184414188412182146]⟩,0x300542c24730375,0x2415120236243f4,0x203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a60434a,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,5,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨0x3080040040c204005044080040420c0000000e000004110000082500000c21000010050030420000408100005084040070c504004043080000000a000004090000081d00000c19000010170000142700300204004040080050440c0030420003f08004000000060000040703f0800400000002000004050000080b0000102d000014250000181100001c290000200f00003803,[],[0x1440e225,0x121002941002961002921002921002921002a1,0x160040900040fe48c0120040924040944040a1,0xc08810e08010c08810c20011608857e40e121]⟩,0x40200417f04360,0x1c155182c21c401,0x203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a60434a,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410⟩,
  ⟨⟨1,2,0⟩,⟨1,5,6⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x30800403f0810000000012000004230050830403f0c10003f081000000000e0000041303f081000000000a000004110000081f000010210000141b0000182700002005004001080040400800000006000004150000082f003002040000000200508100004080040050800c000004050000081300000c210000101b0000140f00002003,[],[0x100862fe40620c08628c08620a08620c08629208620a08621608848a08620e08830a086201,0xa18801618800a18800c18800a18800a18801218800a18801218800a18800a18800a188001,0x142000922000962000941000c6,0x1200c11800c11200c11a00c11800c17e48011200c17e580102,0x1028c10c00a10e30011820451438010e28c10e00c11430841620a38c00a11820e41038011828c11a00e10c00a11038a11620a421]⟩,0xc0980825f0c3a8,0x140c5102b2143b0,0x203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a60434a,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c⟩,
  ⟨⟨1,2,0⟩,⟨1,6,1⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f080040040c100005084040040c20403f08004000004150000081d00000c130000102f03f0800400400108005043080050400c00000002000004110000081b00000c0703f0c108004083040030420000308004000004250000080700000c2b0000100f0000202d00002403,[],[0x7e40008e20c09220c09020c09020c0a1]⟩,0x100fc181ff103d9,0x8005081860834c,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,6,4⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3080040030420003f0810000508110000000160000041f0000082303f08100000000120000000e0000000a00000006000004350000083300000c310000102100001427000020170000240500400108004043080040420c00000002000004210000080b00000c2f003042000030800400308100000004050000081500000c0f00001c03,[⟨2,-1,-7⟩,⟨-65,-152,7⟩,⟨-1,-4,55⟩],[0xc00228c00228e00228e00229448228c00229000a382,52,0x1820009420009e20051c20009a2000942000cb,0x1400a39000a3fff8049618a427,0xe10c01608c39638c4fff8057ff805fff805fff8048e10c01210c01010c01210c01240c01610c021,0x100801fe5821fe5821900801fe5821900801fe4821fe4821940801940121965121fe4021fe5021a1]⟩,0x28120301d3283e5,0x1c09d242721c3a8,0x43412c33a283122430a2032a1c2fe04334043190431504304042f9042ec042de,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c⟩,
  ⟨⟨1,2,0⟩,⟨1,6,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f1030400300108003001080050440c00400204000004150000081100000c19000010290000142303f081000030010800304200003081000040c1000070c11400000002000004090000080d00000c2f0000101f000014070000182100001c03,[],[0x140803a7]⟩,0x30160042cf30409,0x1407d1c2a214390,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,7,1⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f103040030010803f0c100000000120000000e000004330000000a0000041500000c2700001005000014290000182303f08100003001080040430803f0810000304200006081100000000600000002000004310000080900000c130000100f0000142d0000181f00001c2100002003,[⟨4,55,1⟩,⟨-46,-73,-41⟩],[0x10006290006296006290006282,0x1418c29218c29208c29018c29418c2a4,0xe20201220201c20200e20200e20201220201420200e20201220200e20200e20201220200e202001,42,0x121082961082981082921082921082961082921082921082921082fff80612108292108296108281]⟩,0x812c1c1e3083ec,0x2c0b10c26e2c394,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,7,4⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f0800400308100005100040040020400000006000004210000080500000c170000102f03f0800400404200003080040040c1080040420c00000002000004090000080700000c230000101f03f0c108004083040030420000308004000004250000080700000c2b0000100f0000242d00002803,[],[0x10282112280114002110282112002112002110280110002114002101,0x1218a01218a00c10600e10a00c18a01010a00c18a00e106021]⟩,0x200242017b20361,0x1404d2823e14379,0x43402c33b283132430b2032b1c2ff04335043180431404305042f8042ed042de,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,7,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3081000040830403f0c1080051010c0000000a000004050000082700000c2d000010230030420000408304006080040050400c000004050000082900000c1700308100004083040030420003f1010c0000000600000002000004050000082700000c1d0000102d000014230000180f00002803,[],[0xe20030e200312200312200301,0x1219021428249240221228221028221a502214286223,0xc18008c180090180090180081]⟩,0x280f808213283d8,0xc0d9201c20c3c0,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,8,1⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x300204004043080040810c004083040000000a000004170000081900000c1d0000101300400108004042000030420000604400003002040000000600000417000000020000040900000c190000102b0000141f00001807003042000030800400308100000004050000082500000c0f00002803,[],[0x1030039e70039030039a480390008390300381,40,0xe084002]⟩,0x2000c2019320354,0x24169102d624400,0x143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d70434a,0x43412c33a283122430a2032a1c2fe04334043190431504304042f9042ec042de⟩,
  ⟨⟨1,2,0⟩,⟨1,8,2⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x300204004043080040810c0030800400000006000004270000081900000c1d0000101300400108004043000050440c0030420000000002000004190000080b00000c1f0000102f0030420000408304004043080030800400304008000004050000082100000c130000101b0000140f00002803,[],[0xe28c185,0xe00218c00218e00219000219238018e002321]⟩,0x80a82827b0839d,0x1c0790829e1c391,0x143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d70434a,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c⟩,
  ⟨⟨1,2,0⟩,⟨1,8,3⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x300204004043000050810c0040c1080000000e0000000a000004310000081900000c170000101d000014290040400803f08004003002040000000600000417000000020000040900000c070000102100304200003081000040800400408300000004050000082f00000c1b0000100f00002403,[⟨19,22,-91⟩],[0xc20029038028c200282,0x12108405,0xe00221200221000220e00220e00221a002221,0x1018017ff805fff80582]⟩,0x100603029310380,0x1401d141821435d,0x143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d70434a,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,8,4⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x300204003040080030020400604508003080040000041d0000082700000c230000101300400108005040080040430800300204005043100040810c00000006000004190000081f00000c2d0000100b0000142b0000180700304200004083040030010800304008006045100030810000000002000004090000081d00000c2b00001007000014130000181b00001c0f00003803,[],[0x10006114006110006101,0x50e404000000000000d4329f]⟩,0x1814804227183fd,0xc1052c20a0c3d0,0x143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d70434a,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,8,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x30020400404308003002040050c11000300204000004290000081100000c2d000010230030420000308004003040080040810c00000006000004070000080900000c25000010170030420000408304004043080040010c00000002000004070000081d00000c230000102b0000140f00002803,[],[0x10086010086021,34]⟩,0x200580c23b20371,0x4115241ca043dc,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d70434a⟩,
  ⟨⟨1,2,0⟩,⟨1,8,6⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x30020400404308003080040050c11000300204000004190000082f00000c1d000010130030020403f081000060420003f0810000000006000004090000082500000c2b000010230030420000408304003001080050440c0040810c00000002000004090000081d00000c07000010130000141b0000180f00002c03,[],[4,0x1a00650e00c1fff8a39400c19028019000c19400c18e00c19200c181]⟩,0x280d4141b7283c0,0x300b51c2aa303ad,0x143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d70434a,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,9,0⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x308100004083040040c00400308004000004250000081d00000c130040010800504308005043080040810c00000006000004110000082300000c1b00001007003042000040c10800404308005044080040810000000002000004130000080900000c2b00001007000014210000180f00002c03,[],[0x1038819008617e408101,0x1038031028c17e400121]⟩,0x241001c21f243d5,0x241011c21e243d4,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,9,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3080040040c20400504408003001080000000600000002000004230000082500000c15000010110000140500400108004043000030810000400308000004090000081700000c2f00300204004043000050440c006042000040830400604010000004050000082100000c150000101d000014190000180f00002803,[],[0x7e3800fff823fff86382,0x1a08a21008a21008a21808a27ff8841008a21008a21608a21608a21008a201]⟩,0x180881027718398,0x3006d2828630380,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c⟩,
  ⟨⟨1,2,0⟩,⟨1,9,6⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f103040030010803f0c10003f0c1080000000e000004130000000a00000006000004310000081f00001027000014050000182900001c2303f081000030010800504210003080040000041503f102040060811000000002000004090000082f00000c0d000014070000182100001c03,[⟨13,12,-5⟩],[0x7e3042fe40428c1002fe38429238028e30419000628e1002fff8440c100281,0x10006214002274,0x7ff8068c,0x7ff826fe6800d4]⟩,0x200701829720388,0x280b9202b6283b1,0x43412c33a283122430a2032a1c2fe04334043190431504304042f9042ec042de,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,10,0⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3f0800400300204005001080060400800500204000004290000082d00000c230000101f03f080040030020403f08100006042000050840403f0c10000000002000004090000081300000c250000102b0000142303f0c108004083040030420000308004000004150000080700000c1b0000100f0000281d00002c03,[],[0x1200809430009c3025120080fe488092008081]⟩,0x1c0642028f1c384,0x1c0652028e1c385,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,10,2⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f0810003f10304003001080030420003f101000000001a00000016000000120000000e000004310000083500000c33000010270000141b0000180500001c290000202303f081000030420000408100005081100000000a0000000600000002000004310000080d00000c07000010090000141f0000182100001c03,[⟨2,-1,7⟩,⟨-74,-53,29⟩,⟨91,22,-19⟩],[0x1650030e00631000630e00630e00630e00630e006326,0x1208407e40207e40201208407e38207ff8040e18407e38207ff863fff80410084010382110084010084010180381,0x1018228e182290182290184285,15,0x1638011438011638011438011438017ff8059438011438011438017ff8059438011838011438011e380114380101,0x1430601230607ff8c59230601e3064fff8067ff8061430601630649a30601230601630601230601c306012306001,0x1228621000621200a21028621000a27ff806fff8069000621000621a60621000621400621028627e70a210006201]⟩,0x2c0cc301c72c3b8,0xc139101ee0c3ec,0x43402c33b283132430b2032b1c2ff04335043180431404305042f8042ed042de,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,10,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3080040040c204005044080040010c0000001a000004250000081500000c110000100500400108004043080040420c0050811000000016000004170000082100000c0b0000102f00300204004043000050440c0060450803f0c00403f08100000000120000040903f081000000000e0000000a0000000600000002000004350000083300000c310000100b0000140500001c2f00002015000024250000281d00002c190000300f00004403,[⟨-74,55,-25⟩,⟨1,-14,17⟩,⟨112,-65,-103⟩],[0x2630210a,0x1830607ff80698306022306018306018306026306002,0x1618037ff806fff806a018031618037ff8c5a4100302,0x240122940122940122940082fff806fff8069e0122940122fff8a522012281,0x160041940041fe500123,0x1608431808431408430e08430e08431208430e08430e08431808430e08430e08431608430e08431008431008431008431208430e084344,0x1c20050c08800c08800c08801208831208801608800c08807ff8037ff88501]⟩,0x1014c1422b103f9,0x2808d2c2562839d,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c⟩,
  ⟨⟨1,2,0⟩,⟨1,11,2⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3002040040c20403f0c1000030800400000006000004170000082700000c230000102900400108004043080040420c0050421000000002000004210000081100000c0b0000101f003042000050c404005084000000040503f081000060420c00304200000004210000082700000c2d000014130000180f00002c03,[],[0x1609200e08401010c01808040e084002,0xe1001a7]⟩,0x240182417324358,0x40a514266043a0,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197⟩,
  ⟨⟨1,2,0⟩,⟨1,11,3⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f080040040c00400300204005042000000000e000004170000082100000c050000102f03f0800400400108003002040000000a00000423003002040000000603f08100000000020000041b0000081500000c210000100b00001807003042000030800400308100000004050000081500000c0f0000282d00002c03,[],[0x1231011600c51231011231011809011231011231011800c54a,0x18080498080414080427,0x10286014284010106010286003,0xc18a09818a41038a0a7]⟩,0x2c15c082cb2c408,0x301310c1e6303f1,0x43412c33a283122430a2032a1c2fe04334043190431504304042f9042ec042de,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨1,2,0⟩,⟨1,11,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x308004004002040040c1000060440c00304008000004150000082300000c270000100500304200003080040030400800408100008081100040800c000004050000082900000c090000102f00001417003042000040c10800404308003040080050c11000000002000004090000082b00000c1d00001007000014210000180f00003003,[],[0xe00609000609600608e006081]⟩,0x80681828b08385,0x200f130206203d1,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,12,1⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x308004004002040040c1000040010c00504400000004150000082300000c2700001005004001080040c1080050440800308100000000020000040b0000082300000c2d0000101f003042000040c108004043000050840400400308000004290000081100000c07000010210000140f00002803,[],[7]⟩,0x140a030253143a5,0x411120202043c4,0x42c0042b0042800425c0424404234041f8041e8041d8041b0041a0041940417c,0x3016a2c0b62807a24062200aa1c05a1814a141060c116080d60403a0400e0401e⟩,
  ⟨⟨1,2,0⟩,⟨1,12,5⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3080040040c204005044080040810000000026000000220000001e000004370000083100000c230000101500001411000018050040420000508100006081100000001a000004070000080900000c2f00300204004043000050440c03f0810003f0c1080000001600000012000004350000082f0000000e0000042300001009003042000000000a0000000600000002000004330000083100000c2300001005000024150000281d00002c190000300f00004003,[⟨-5,-2,5⟩,⟨1,-14,17⟩,⟨-2,7,-1⟩,⟨26,23,-89⟩],[47,0x7e70601c1800fe48607ff80492100096180082,0x1a0043fff804900043fff806fff80690004390004394004381,0x1400649800a19200a1940064a8,0x1a40011e400118400118400128,0x2208011a08011808017ff8469808012208011808017ff80901,0xc20228e20228c0802fe40828c200284,47,0x1a30807ff8041219021030807ff80610308010108014308001,0x182881fff8040e00819828e1fff8060e28818e008194488181]⟩,0x1c0141c18b1c351,0x18029181761835c,0x44742c46a2844b2443a2044f1c42f0446c0445c044440443c044300442004410,0x43402c33b283132430b2032b1c2ff04335043180431404305042f8042ed042de⟩,
  ⟨⟨1,2,0⟩,⟨1,12,6⟩,⟨1,1,-1⟩,⟨1,1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f080040040030400510204003080040000000a000004210000081300000c190000102f03f080040040400803f0800400300204000000060000042100300204000000020000042300000809000010070000141103f0c108003081000040800400408300000004050000081f00000c2b0000100f0000282d00002c03,[],[0x7e482110284012284012284010284021,0x14312222,0x1018a00c08600e08600c18a010086021]⟩,0x81402422f083f8,0x100bd2c2ba103b5,0x302cb2c22f281df201ff1c1bb182ab1425b102a70c28f0824f0419b0417b04197,0x4160041500412c0411c04108040cc040bc040a40407004050040400401c04010⟩,
  ⟨⟨2,2,0⟩,⟨0,0,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,-12,0⟩,⟨12,5,0⟩,⟨0,0,-13⟩⟩,⟨0x3042000040420c003040080051010c0040400800308100000004050000080d00000c250000101b0000142d03f081000030810003f0810003f0c108000000220000001e000004370000082303f0c1080000001a00000016000004350000081b03f0c108000000120000000e000004330000081f03f0c1080000000a000000060000043100000827000000020000042b0000101300001c170000282f0000340b0000380700003c0f00004003,[⟨4,-1,-1⟩,⟨-1,4,-1⟩,⟨-1,4,1⟩,⟨4,-1,1⟩],[12,12,0x1a09811a08811a60801608811e08812008817ff8059a38011608811a60801808811608811808811608811608811608811c39869608811608811808811a396618088144,12,0x1c48009e48009a6160984800984800985160964800944800964800944800fff805184800944800984800944800944800964800944800944800944800984800964800e4,12,0x123000923000923000923000923000943000fff8049630009230009630009430009230009430009230009630009630009630009859409a30009c3000923000fff8c5e4,12,0x1008c11008c11208c11631251008c11008c11208c11008c11208c11008c17ff8041430011008c11431201809611a08c11008c11409211408c11408041008c116090144]⟩,0x2c15e0815d08479,0x815f2c15c2c478,0x2032b203222031f2032e2031a20327203262031b2032f2031e203232032a042d8,0x43190431d0432104325043290432d0432c0432804324043200431c04318042d8⟩,
  ⟨⟨2,2,0⟩,⟨0,1,0⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨5,0,-12⟩,⟨0,13,0⟩,⟨-12,0,-5⟩⟩,⟨0x3f081000040400c00504210004043000030020400000421003081000000000600000002000004310000082100000c15000014090000180500001c0d03f0810000308100004083040040c1080030810003f0c108003080040030400803f1000c000004050000082500000c1b0000102d0000141d0000181300001c290000200f00002403,[⟨35,-26,85⟩],[16,0x7ff80483]⟩,0x405a080cd0442b,0x405b080cc0442a,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c,0x4405043fd043f1043e1043d5043c1043b5043a50438d0438504379043690434c⟩,
  ⟨⟨2,2,0⟩,⟨0,1,3⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f081000040400c005042100060430803f08100000000120000000e000004330000081d03f081000000000a0000041f000008150000142b0000180500001c130000200d03f08100003081000040c1000050c2040030400803f141000000000600000002000004310000082f00000c1f00001023000014070000182500001c0f00002003,[⟨4,-1,-1⟩,⟨-2,-1,7⟩],[0x14004188,0x7ff8071028011028011028011209007e48a010280112280114280101,0x14202114282110282112282129,0x140801980801980801940801960801a6,0x7ff8071c50a1fe5002fff8051438a19850a1983941fe58219c09419c50e19638a196086521]⟩,0x200322003d20420,0x1c08f240e81c457,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩,
  ⟨⟨2,2,0⟩,⟨0,1,4⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f081000040400c005042100040420c0040810c003001080000000a00000006000004310000081f00000c1b0000102f000014090000180500001c0d03f0810003f0800403f0800400510100003080040040830400000002000004290000082300000c0b0000101f000014150000180f00001c03,[⟨-1,10,95⟩],[0x1008c39240038e08c19608c382,17,0x1200211418017ff805fff805960021141804a1]⟩,0x180c6281451846b,0x241031c0b01c44d,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a⟩,
  ⟨⟨2,2,0⟩,⟨1,1,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x304008004043080030420003f0810003f14100000000060000042b0000081f00000c15000010090000142d03f08100003080040040c2040051010800308100003080040061011400308100000000020000042f0000081700000c130000100b000014250000182300001c190000200f00002403,[],[0xd4f39f,0x12090391]⟩,0x4086140f50444e,0x140f7040840444c,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩,
  ⟨⟨2,2,0⟩,⟨1,1,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨0x3f081000040400c0050421003f08004000000120000000e000004330000082903f0800403f081000000000a00000006000004310000081903f08100000000020000041b000008150000142b00001825000024090000280500002c0d03f08100003080040030810000508304006084040040c100005080040040c008000004290000081b00000c13000010230000140b0000182d00001c0f00002003,[⟨35,-26,-85⟩,⟨-26,35,-85⟩],[10,0x7e586096190087,0x1619001619001819007ff80698190016190021,0x7e486092182027,0x120062920062940062fff80594006292006281]⟩,0x1801e1801518414,0x180171801c18416,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c,0x304062c3b62838e24386203a61c37a183fe143d6103f20c3e2083c20436a0434e⟩,
  ⟨⟨2,2,0⟩,⟨1,1,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f081000040010c00504408003081000000000e00000423003040080000000a0000042100000815000010090000142b0000181303f0800403f0c10803f0c100003002040040810c03f0c0040000000600000002000004310000082f00000c07000010250000141f0000180f00001c1900002003,[⟨79,-22,49⟩],[0x1610831801447e406108,0x7ff8641640401618a07ff8067ff8061018401c50a690184025,17,0x1200e11000e11200e17ff8e51000e11200e11200e11000e11200e11400e11200e11000e11200e11400e101]⟩,0x100da080550842c,0x8057100d80842e,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b⟩,
  ⟨⟨2,2,0⟩,⟨1,2,2⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f081000040010c005044080040420c00000006000004110000082b00000c1b0000100d03f08100003081000040800403f08004005101080030020400000002000004230000080700000c1f00001015000014250000180f00001c03,[],[0x7ff8a57ff8a51018a01618a00e18a001,0x1200214f]⟩,0x240062401924412,0x2009b040f020463,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩,
  ⟨⟨2,2,0⟩,⟨1,2,3⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f081000040400c0050421003f08100000000120000042d0030400803f0c1000000000e0000000a00000006000004330000083100000c2f000010110000142500001c05000020090000242303f0800403f0c10803f0c10000304008004083040030810000000002000004130000081700000c070000102f0000140f0000182900001c03,[⟨-26,35,85⟩,⟨26,-89,-23⟩],[0x1200228e00228e00229600228e0022fff8a40e00228e002290002281,80,0x7ff80694384006,0x1849411400c4fff8657ff80612306121,0x7e480114408106]⟩,0x2c0362c0392c424,0x2811f300683043d,0x304072c3b72838f24387203a71c37b183ff143d7103f30c3e3083c30436b0434e,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010⟩,
  ⟨⟨2,2,0⟩,⟨1,2,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f081000040400c005042100040420c003081000000000a0000000600000002000004330000083100000c150000102f000014090000180500001c0d03f081000030800400308100004083040060c4040050440800308004000004190000081300000c230000100b000014290000180f00001c03,[⟨-1,10,95⟩,⟨35,-26,-85⟩],[16,0x7ff8051211007ff845fff80516510014110047,0x101083fe49027ff8e41810057ff804164883901003a1]⟩,0x1c07a081311c44a,0x40fb200a420459,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a⟩,
  ⟨⟨2,2,0⟩,⟨1,3,0⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f081000040400c0050421003f08100000000120000041d03f0810003f081000000000e0000042d03f081000000000a00000006000004310000082f00000c250000141f0000181500002005000024230000281303f0800403f0c10803f0c1000030400803f0800403f0810003f1010c000000020000040b0000082f00000c29000010070000141f0000180f00001c1900002003,[⟨-53,74,29⟩],[0x1429009600221000227ff8841800221000221000221000221a00227e402201,0x104529f,0x7ff80890,0x7e50011600e11400e17e700122,0x7e40011200811000817e600102]⟩,0x1407e1c1351444b,0x1407f1c1341444a,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010⟩,
  ⟨⟨2,2,0⟩,⟨1,3,2⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f081000040400c005042100030010803f080040040c100000000120000000e0000041b0000081700000c2d03f080040000000a00000006000004150000082f00000c2100001c2b00002009000024050000280d03f0810003f0800403f08004005101000060800400708304003081000061030400000002000004190000081700000c1d000010130000140b0000182f00001c250000200f00002403,[],[3,0x1e11801210801610801a11607e504494108014100481,0x1408c11408c11608c102,0x1820e01620e01a20e01820e01620e01620e01820e001,0x1a10219810219c1021fe68a19810219810219a102181]⟩,0x41522c0c92c464,0x241270c0600c438,0x304062c3b62838e24386203a61c37a183fe143d6103f20c3e2083c20436a0434e,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b⟩,
  ⟨⟨2,2,0⟩,⟨1,3,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f081000040400c005042100040430803f081000000000a0000041903f08100000000060000041b00000815000010090000142b0000180500001c0d03f0810000308100004083040040c108004040080050440c000000020000041d0000081900000c2300001013000014250000180f00001c03,[],[0xe2021fe500092202192206382,80,0x7e584007]⟩,0x200d6100491042d,0x808b2810808453,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩,
  ⟨⟨2,2,0⟩,⟨1,4,0⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f081000030420000308100006040140040c108000000120000000e0000000a000004350000083300000c1f000010050000142f0000181500001c0d03f08100003080040040800403f0810003f10100003081000070c204004080040000000600000002000004310000081300000c230000100b000014270000181700001c19000020290000240f00002803,[⟨-34,67,59⟩,⟨41,-20,31⟩,⟨41,-20,-31⟩],[0x1410c01c10c01410c07ff8251a60c01408c01610c01408c001,0x1408e31c08e61408e31400237ff8081400231608e314002321,0x104909f,0x7ff824fff80724,0x7ff8067ff80684]⟩,0x18112240952445d,0x18113240942445c,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a⟩,
  ⟨⟨2,2,0⟩,⟨1,4,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3040080040430803f0c100003040080000000a00000006000004150000080d00000c2b000010090000142d03f081000030810003f08100005101000060c204004043080040420c00508304000000020000041d0000081700000c19000010130000140b0000182f00001c250000200f00002403,[],[0x1401219409219e59217e6801fe5801920041960121140041960041a1,0x1200c11400c11200441000c10e00c11400448e00c11200c10e00c121,0x12084192084192084190084192084412084181]⟩,0x240aa1810d24457,0xc0773012c0c447,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩,
  ⟨⟨2,2,0⟩,⟨1,4,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨0x3f081000040400c005042100030010800404008005084000000041103f0800403f080040000000e0000041d03f080040000000a00000006000004310000081f00000c110000142f000018210000202b000024090000280500002c0d03f0810003f08004003080040040c204003080040040010800510108000000020000040b0000081f00000c2f00001017000014190000182500001c0f00002003,[⟨-182,209,73⟩],[0x101800901800901800901800fe4800fe480081,0x1c20206f,0x160040960080960080fff8067ff80622,0x161002fe704003]⟩,0x1c05e201151c436,0x14053280dc14432,0x304072c3b72838f24387203a71c37b183ff143d7103f30c3e3083c30436b0434e,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b⟩,
  ⟨⟨2,2,0⟩,⟨1,5,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3f0810000300204005044080060420c03f100040000000e0000000a000004310000081f00000c1b00001009000014110000180d03f081000030810000308004004083040040c2040040420000000006000000020000042d0000080b00000c1700001029000014270000180700001c0f00002003,[⟨-26,35,85⟩],[0x1220012051e11a204410200110200168,0x16484094284096284083,112,0x1200a11200a11000a11200a47ff8041000a121]⟩,0x140261400d14419,0x240432402c2441c,0x2032b203222031f2032e2031a20327203262031b2032f2031e203232032a042d8,0x304072c3b72838f24387203a71c37b183ff143d7103f30c3e3083c30436b0434e⟩,
  ⟨⟨2,2,0⟩,⟨1,5,2⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,12,4⟩,⟨4,-3,12⟩,⟨-12,-4,3⟩⟩,⟨0x3040080040430803f0c1000030400800704414000000120000000e0000000a000004350000083300000c1b0000100d0000142b0000180900001c2d03f081000030810003f081000051010003f081000070c2040000000600000002000004310000082300000c070000100b0000142f0000182500001c0f00002003,[⟨67,-34,-59⟩,⟨1,-4,55⟩,⟨10,-1,95⟩],[0x1000a09000a09020a09020a09601409240a086,0x7ff8661028201028207ff807fe40a090282010282018406092282021,49,0x1428817ff844fff8058a,0x141001fff804a8]⟩,0xc0ae080ed0c453,0x2c0671c1202c43f,0x2032b203222031f2032e2031a20327203262031b2032f2031e203232032a042d8,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩,
  ⟨⟨2,2,0⟩,⟨1,5,3⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f0810000300204005044080060420c0030400803f14004000000120000041f0000082100000c1b00001009000014110000180d03f081000030810003f0810003f0800403f080040040020403f0c1080000000e0000000a000004330000081b00000006000000020000043100000817000014130000182f00001c250000200b000024070000280f00002c03,[⟨2,-5,-5⟩,⟨-1,4,1⟩],[0x1838059c48256b,0x7ff80584,0x1a48401648401648401848402048406a,0x184000984000984000964000984000fff8059640009a40009a400081,0x1208a01008a01008a002]⟩,0x40821013904447,0x1400b1402814417,0x2032b203222031f2032e2031a20327203262031b2032f2031e203232032a042d8,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b⟩,
  ⟨⟨2,2,0⟩,⟨1,5,4⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨0x3f0810000300204005044080040420c007043100000000a0000041b0000082f00000c09000010110000140d03f081000030800400308100004083040060840403f14100003080040000000600000002000004310000081700000c2700001013000014230000180b00001c290000200f00002403,[⟨-34,67,-59⟩],[0x16204516488504,0x120081940021920081920081fff80792008196206512002194008181,17]⟩,0x300d21804d18431,0x80ff0c0900c458,0x2032b203222031f2032e2031a20327203262031b2032f2031e203232032a042d8,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a⟩,
  ⟨⟨2,2,0⟩,⟨1,5,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨0x3f0810000300204005044080060420c03f10004003040080040420c0000000a000004290000082700000c1f0000101b000014090000181100001c0d03f081000030810003f08100005083040040c10800308100004001080000000600000002000004290000081b00000c270000102d000014230000180b00001c070000200f00002403,[],[0x1a18461851601218021618021218021418021210021618027ff80492180216180221,0x1608e29408e29608e29408e29608e29608e29408e29608e29a08e29408e281,0x1808c103]⟩,0x280b62013d28466,0x1012b0407004440,0x2032b203222031f2032e2031a20327203262031b2032f2031e203232032a042d8,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c⟩,
  ⟨⟨2,2,0⟩,⟨1,5,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,12,0⟩,⟨-12,5,0⟩,⟨0,0,-13⟩⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨0x3f0810000300204005044080060420c03f1000403f08004000000160000042703f08004000000120000000e000004330000082500000c2f0000141f0000181b00001c23000020110000240d03f081000030810003f0800403f0810003f1010c03f0c2040000000a000004130000000600000002000004310000081f0000100b0000142f0000182900001c070000200f00002403,[⟨4,-1,-1⟩,⟨1,-4,1⟩],[0x1200609838609a00649240e084,0x7e48647ff8051010019010019a1180121001901001924001941001fe5064fff8649840401a106490100181,0x1608029a09229a0802920802940802a2,48,0x1428017e50e01628011628017ff806a2,0x141001941001961001961001fe504022]⟩,0x20142280c12846c,0x18047300e01842b,0x2032b203222031f2032e2031a20327203262031b2032f2031e203232032a042d8,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010⟩,
  ⟨⟨2,2,0⟩,⟨1,6,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-4,-12⟩,⟨-12,-3,4⟩,⟨4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f081000040400c0050421000404308003002040000000e0000000a000004130000081d00000c090000102b000014050000180d03f0810003f0800403f08004005102040061410803f081000000000600000002000004310000082f00000c25000010230000141f0000181500001c0f00002003,[⟨-15,8,-7⟩],[0x1010a01210a01210a01410a01010a002,0x7e40207ff8069008a1fe48a422,0x12008090008090286090008092008082,0x14086212086214086212086212086212086218088594482216188512086216086501]⟩,0x1811a0806d08438,0x280a32c0e42845e,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩,
  ⟨⟨2,2,0⟩,⟨1,6,4⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨13,0,0⟩,⟨0,5,12⟩,⟨0,12,-5⟩⟩,⟨⟨-3,-12,-4⟩,⟨-4,-3,12⟩,⟨12,-4,3⟩⟩,⟨0x3f081000040400c0050421003f08100005042100000000e000004150000082d03f0810003f080040000000a0000041903f08004000000060000041b000008150000102f0000142500002005000024090000282303f0800403f0c10800300204004043080040800400000002000004130000082f00000c1b0000100f0000142900001803,[],[0xe00610c00610e00610c00611619410c006121,80,0x1410027ff885fe604023,0x1408601208601208607ff805944860140864940860140921a260601408601208601408602008669208601208601208601208607ff8051448601208601608651208607ff80492086042]⟩,0x20012200212041b,0xc0bb141480c46b,0x304062c3b62838e24386203a61c37a183fe143d6103f20c3e2083c20436a0434e,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010⟩,
  ⟨⟨2,2,0⟩,⟨1,6,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨-3,4,-12⟩,⟨12,-3,-4⟩,⟨-4,-12,-3⟩⟩,⟨0x3f08100003042000050401003f0c10003f081000000000e0000041703f081000000000a0000000600000002000004330000083100000c150000101b0000182f00001c05000020250000240d03f081000030800403f081000030020403f141080060400800510004000004090000082100000c1300001027000014290000180f00001c03,[⟨-49,22,-79⟩,⟨-7,0,17⟩],[80,80,0x1200647ff8067e5804a4,0x7ff844fe58017e500112180103]⟩,0x2c1062809d28460,0x1414f0c0bc0c46c,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a⟩,
  ⟨⟨2,2,0⟩,⟨1,12,1⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,-12,4⟩,⟨-4,-3,-12⟩,⟨12,-4,-3⟩⟩,⟨⟨-3,-4,12⟩,⟨-12,-3,-4⟩,⟨4,-12,-3⟩⟩,⟨0x3f081000040400c0050421003f081000000000a0000041d03f0810003f08004000000060000042d03f08004000000020000042f000008210000101f0000141500001c2b000020130000240d03f081000030810003f0800403f0800403f0810003f0c008000004090000082700000c19000010070000140f00001803,[],[2,2,2]⟩,0x301660416504474,0xc1572815428470,0x41540414404114040f0040d8040c80408c0407c0406c04044040340402804010,0x301572c0cb2807f2406f2008f1c04718147140f30c117080db04037040130402b⟩,
  ⟨⟨2,2,0⟩,⟨1,12,5⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨5,0,12⟩,⟨0,13,0⟩,⟨12,0,-5⟩⟩,⟨⟨13,0,0⟩,⟨0,5,-12⟩,⟨0,-12,-5⟩⟩,⟨0x3f081000040400c0050421003f081000000000e0000041903f081000000000a00000006000000020000042d0000082300000c1b000010150000180900001c050000200d03f08100003081000030800400308004006040080050c004000004090000081100000c27000010070000140f00001803,[],[0x14080416500421,0x161080981080a1,0x16506096194021,0x1410a01210a021]⟩,0x1016a2416924470,0x2c1630816008479,0x4404043fc043f0043e0043d4043c0043b4043a40438c0438404378043680434c,0x304072c3b72838f24387203a71c37b183ff143d7103f30c3e3083c30436b0434e⟩,
  ⟨⟨2,2,0⟩,⟨1,12,6⟩,⟨1,-1,-1⟩,⟨1,-1,1⟩,⟨⟨-3,4,12⟩,⟨12,-3,4⟩,⟨-4,-12,3⟩⟩,⟨⟨-3,12,-4⟩,⟨4,-3,-12⟩,⟨-12,-4,-3⟩⟩,⟨0x3f081000040400c00504210003040080050440c0040400c000004090000081d00000c2b000010050000140d03f08100003080040040020400504308005040080040c008000004090000081100000c23000010190000140f00001803,[],[]⟩,0x815a2c1592c475,0x2c003080000840c,0x302ce2c22a281de202121c1be182be142761029a0c28a0823a041ae0417e0418a,0x42cc042bc042980428804274042380422804210041dc041bc041ac041880417c⟩],0x447104475044790447804474044702c4662c46f2c46b2c46a2c46e2c467284462844a2844b28447284422443b2443f2443e2443a244362045f2045620453204622044e2045b2045a2044f2046320452204572045e1c42b1c4321c42e1c42f1c4331c42a04465044690446d0446c04468044640444d0445104455044590445d04461044600445c0445804454044500444c0444504449044480444404440044390443d0443c0443804434044290442d04431044300442c044280441d044210442504424044200441c044170441b0441a044160441204415044190441804414044100440c30402304063040a3040b30407304032c3ae2c3b72c3b32c3b22c3b62c3af2838e28392283932838f2838a243832438724386243822437e203a72039e2039b203aa20396203a3203a220397203ab2039a2039f203a61c3731c37a1c3761c3771c37b1c372183f6183ff183fb183fa183fe183f7143d6143cf143ca143db143c7143d2143d3143c6143da143cb143ce143d7103ee103f2103f3103ef103ea0c3e30c3e70c3e60c3e20c3de083bb083c2083be083bf083c3083ba043670436b0436f0436e0436a04366043530435704356043520434e0435f04363043620435e0435a0434a302d7302d3302cf302cb302c7302c32c2372c22b2c2272c2332c22f2c223281ef281eb281e7281e3281df241cf241d3241d7241db241cb2020320217201f72020b2021f201ff20213201f3202072021b201fb2020f1c1b31c1bf1c1c31c1b71c1bb1c1c7182bf182b3182af182bb182b7182ab1426f1425b1427b1426714253142731425f1427f1426b142571427714263102a7102a31029f1029b102970c2870c28b0c28f0c2930c2830823b082470824b0823f082430824f0419b0419f041a3041a7041ab041af041770417b0417f04183041730418b0418f0419304197041873016f302c2302c6302ca302ce302d2302d62c2222c22e2c2322c2262c22a2c236281e2281e6281ea281ee281de241da241d6241d2241ce241ca2020e201fa2021a20206201f220212201fe2021e2020a201f620216202021c1c61c1ba1c1b61c1c21c1be1c1b2182aa182b6182ba182ae182b2182be1426214276142561426a1427e1425e1427214252142661427a1425a1426e1029a1029e102a2102a6102960c2920c28e0c28a0c2860c2820824e082420823e0824a082460823a041ae041aa041a6041a20419e0419a041820417e0417a041760417204196041920418e0418a041860416e044010440504409044080440404400043f5043f9043fd043fc043f8043f4043ed043f1043f0043ec043e8043e1043e5043e4043e0043dc043c5043c9043cd043d1043d5043d9043d8043d4043d0043cc043c8043c4043b9043bd043c1043c0043bc043b8043ad043b1043b5043b4043b0043ac04395043990439d043a1043a5043a9043a8043a4043a00439c04398043940438d04391043900438c04388043810438504384043800437c04371043750437904378043740437004365043690436d0436c04368043640435d04361043600435c04358043510435504354043500434c043480433d043410434504344043400433c2c3322c33b2c3372c3362c33a2c333283122831628317283132830e243072430b2430a24306243022032b203222031f2032e2031a20327203262031b2032f2031e203232032a1c2f71c2fe1c2fa1c2fb1c2ff1c2f6043310433504339043380433404330043190431d0432104325043290432d0432c0432804324043200431c04318043110431504314043100430c0430504309043080430404300042f5042f9042fd042fc042f8042f4042e9042ed042f1042f0042ec042e8042e3042e7042e6042e2042de042e1042e5042e4042e0042dc042d83016b30167301633015f3015b301572c0cb2c0bf2c0bb2c0c72c0c32c0b7280832807f2807b280772807324063240672406b2406f2405f20097200ab2008b2009f200b320093200a7200872009b200af2008f200a31c0471c0531c0571c04b1c04f1c05b1815318147181431814f1814b1813f14103140ef1410f140fb140e714107140f314113140ff140eb1410b140f71013b10137101331012f1012b0c11b0c11f0c1230c1270c117080cf080db080df080d3080d7080e30402f04033040370403b0403f040430400b0400f0401304017040070401f04023040270402b0401b30003301563015a3015e30162301663016a2c0b62c0c22c0c62c0ba2c0be2c0ca280762807a2807e28082280722406e2406a24066240622405e200a22008e200ae2009a20086200a620092200b22009e2008a200aa200961c05a1c04e1c04a1c0561c0521c0461813e1814a1814e181421814618152140f61410a140ea140fe14112140f214106140e6140fa1410e140ee141021012e10132101361013a1012a0c1260c1220c11e0c11a0c116080e2080d6080d2080de080da080ce040420403e0403a04036040320402e04016040120400e0400a040060402a04026040220401e0401a04002042c1042c5042c9042cd042d1042d5042a9042ad042b1042b5042b9042bd042990429d042a1042a50429504285042890428d04291042810425104255042590425d0426104265042690426d0427104275042790427d042390423d0424104245042490424d0422104225042290422d0423104235041f1041f5041f9041fd0420104205042090420d0421104215042190421d041e1041e5041e9041ed041dd041cd041d1041d5041d9041c9041b1041b5041b9041bd041c1041c5041990419d041a1041a5041a9041ad041890418d04191041950418504175041790417d04181041713016d042d4042d0042cc042c8042c4042c0042bc042b8042b4042b0042ac042a8042a4042a00429c0429804294042900428c0428804284042800427c0427804274042700426c0426804264042600425c0425804254042500424c0424804244042400423c0423804234042300422c0422804224042200421c0421804214042100420c042080420404200041fc041f8041f4041f0041ec041e8041e4041e0041dc041d8041d4041d0041cc041c8041c4041c0041bc041b8041b4041b0041ac041a8041a4041a00419c0419804194041900418c0418804184041800417c0417804174041700416c04155041590415d0416104165041690413d0414104145041490414d041510412d04131041350413904129041190411d041210412504115040e5040e9040ed040f1040f5040f9040fd0410104105041090410d04111040cd040d1040d5040d9040dd040e1040b5040b9040bd040c1040c5040c904085040890408d0409104095040990409d040a1040a5040a9040ad040b104075040790407d04081040710406104065040690406d0405d04045040490404d0405104055040590402d0403104035040390403d040410401d04021040250402904019040090400d040110401504005300010416804164041600415c0415804154041500414c0414804144041400413c0413804134041300412c0412804124041200411c0411804114041100410c041080410404100040fc040f8040f4040f0040ec040e8040e4040e0040dc040d8040d4040d0040cc040c8040c4040c0040bc040b8040b4040b0040ac040a8040a4040a00409c0409804094040900408c0408804084040800407c0407804074040700406c0406804064040600405c0405804054040500404c0404804044040400403c0403804034040300402c0402804024040200401c0401804014040100400c040080400404000⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem ready13 : ready book13 = true := by decide +kernel

theorem splitPaths {B : Book} {L : List State} {i : ℕ}
    (h : (L.take i).all (valid B)) (k : (L.drop i).all (valid B)) :
    L.all (valid B) := by
  rw [←List.take_append_drop i L,List.all_append,h,k]
  rfl


set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_0 : (((((book13.states).take 143).take 71).take 35).take 17).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_17 : (((((book13.states).take 143).take 71).take 35).drop 17).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_35 : (((((book13.states).take 143).take 71).drop 35).take 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_53 : (((((book13.states).take 143).take 71).drop 35).drop 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_71 : (((((book13.states).take 143).drop 71).take 36).take 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_89 : (((((book13.states).take 143).drop 71).take 36).drop 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_107 : (((((book13.states).take 143).drop 71).drop 36).take 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_125 : (((((book13.states).take 143).drop 71).drop 36).drop 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_143 : (((((book13.states).drop 143).take 72).take 36).take 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_161 : (((((book13.states).drop 143).take 72).take 36).drop 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_179 : (((((book13.states).drop 143).take 72).drop 36).take 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_197 : (((((book13.states).drop 143).take 72).drop 36).drop 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_215 : (((((book13.states).drop 143).drop 72).take 36).take 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_233 : (((((book13.states).drop 143).drop 72).take 36).drop 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_251 : (((((book13.states).drop 143).drop 72).drop 36).take 18).all (valid book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem path13_269 : (((((book13.states).drop 143).drop 72).drop 36).drop 18).all (valid book13) = true := by
  decide +kernel

private theorem paths13 : book13.states.all (valid book13) = true :=
  (splitPaths (i:=143) (splitPaths (i:=71) (splitPaths (i:=35) (splitPaths (i:=17) path13_0 path13_17) (splitPaths (i:=18) path13_35 path13_53)) (splitPaths (i:=36) (splitPaths (i:=18) path13_71 path13_89) (splitPaths (i:=18) path13_107 path13_125))) (splitPaths (i:=72) (splitPaths (i:=36) (splitPaths (i:=18) path13_143 path13_161) (splitPaths (i:=18) path13_179 path13_197)) (splitPaths (i:=36) (splitPaths (i:=18) path13_215 path13_233) (splitPaths (i:=18) path13_251 path13_269))))
set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_0 : ((((((book13.states).take 143).take 71).take 35).take 17).take 8).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_8 : ((((((book13.states).take 143).take 71).take 35).take 17).drop 8).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_17 : ((((((book13.states).take 143).take 71).take 35).drop 17).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_26 : ((((((book13.states).take 143).take 71).take 35).drop 17).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_35 : ((((((book13.states).take 143).take 71).drop 35).take 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_44 : ((((((book13.states).take 143).take 71).drop 35).take 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_53 : ((((((book13.states).take 143).take 71).drop 35).drop 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_62 : ((((((book13.states).take 143).take 71).drop 35).drop 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_71 : ((((((book13.states).take 143).drop 71).take 36).take 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_80 : ((((((book13.states).take 143).drop 71).take 36).take 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_89 : ((((((book13.states).take 143).drop 71).take 36).drop 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_98 : ((((((book13.states).take 143).drop 71).take 36).drop 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_107 : ((((((book13.states).take 143).drop 71).drop 36).take 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_116 : ((((((book13.states).take 143).drop 71).drop 36).take 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_125 : ((((((book13.states).take 143).drop 71).drop 36).drop 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_134 : ((((((book13.states).take 143).drop 71).drop 36).drop 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_143 : ((((((book13.states).drop 143).take 72).take 36).take 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_152 : ((((((book13.states).drop 143).take 72).take 36).take 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_161 : ((((((book13.states).drop 143).take 72).take 36).drop 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_170 : ((((((book13.states).drop 143).take 72).take 36).drop 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_179 : ((((((book13.states).drop 143).take 72).drop 36).take 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_188 : ((((((book13.states).drop 143).take 72).drop 36).take 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_197 : ((((((book13.states).drop 143).take 72).drop 36).drop 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_206 : ((((((book13.states).drop 143).take 72).drop 36).drop 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_215 : ((((((book13.states).drop 143).drop 72).take 36).take 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_224 : ((((((book13.states).drop 143).drop 72).take 36).take 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_233 : ((((((book13.states).drop 143).drop 72).take 36).drop 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_242 : ((((((book13.states).drop 143).drop 72).take 36).drop 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_251 : ((((((book13.states).drop 143).drop 72).drop 36).take 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_260 : ((((((book13.states).drop 143).drop 72).drop 36).take 18).drop 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_269 : ((((((book13.states).drop 143).drop 72).drop 36).drop 18).take 9).all (checkState book13) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 150000000 in
private theorem chunk13_278 : ((((((book13.states).drop 143).drop 72).drop 36).drop 18).drop 9).all (checkState book13) = true := by
  decide +kernel

private theorem table13 : checked book13 :=
  (splitStates (i:=143) (splitStates (i:=71) (splitStates (i:=35) (splitStates (i:=17) (splitStates (i:=8) chunk13_0 chunk13_8) (splitStates (i:=9) chunk13_17 chunk13_26)) (splitStates (i:=18) (splitStates (i:=9) chunk13_35 chunk13_44) (splitStates (i:=9) chunk13_53 chunk13_62))) (splitStates (i:=36) (splitStates (i:=18) (splitStates (i:=9) chunk13_71 chunk13_80) (splitStates (i:=9) chunk13_89 chunk13_98)) (splitStates (i:=18) (splitStates (i:=9) chunk13_107 chunk13_116) (splitStates (i:=9) chunk13_125 chunk13_134)))) (splitStates (i:=72) (splitStates (i:=36) (splitStates (i:=18) (splitStates (i:=9) chunk13_143 chunk13_152) (splitStates (i:=9) chunk13_161 chunk13_170)) (splitStates (i:=18) (splitStates (i:=9) chunk13_179 chunk13_188) (splitStates (i:=9) chunk13_197 chunk13_206))) (splitStates (i:=36) (splitStates (i:=18) (splitStates (i:=9) chunk13_215 chunk13_224) (splitStates (i:=9) chunk13_233 chunk13_242)) (splitStates (i:=18) (splitStates (i:=9) chunk13_251 chunk13_260) (splitStates (i:=9) chunk13_269 chunk13_278)))))

/-- All ordinary square, pentagonal and hexagonal sums in the six new classes.
    There is no restriction here on the residue modulo 35 or on the size of n. -/
theorem of_mod13 (n : ℕ) (h : (6*n+1)%13∈([2,5,6,7,8,11] : List ℕ)) :
    ∃ x y z : ℕ, x^2 + OeisA160324.pentagonal y + OeisA160324.hexagonal z = n := by
  by_cases big : 26 < n
  · have q : (12*(n:ℤ)+2)%13∈([1,3,4,9,10,12] : List ℤ) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h ⊢
      omega
    exact fromBook ready13 paths13 table13 q big
  exact OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.billion n (by omega)

end Cover13

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/266b4ed76028c78a3642b4857d8cef4649afe3ec/reductions/OeisA160324.conjecture2.R1.H1.R1.H1.R2.lean#L2506-L2527 (via LTS Wiki)
-- Credit: @jmillertasirio for the 23 classes modulo 35.
/- For ordinary, nonnegative polygonal indices, a missed value would force
    6n+1 to be a square modulo 5 · 7 · 13. There are 84 such classes out of 455. -/
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem positive_of_nonsquare_mod455 (n : ℕ)
    (h : ∀ a : ℕ, a^2%455 ≠ (6*n+1)%455) : 0 < OeisA160324.a n := by
  have cover : ∀ r : Fin 455,
      r.val%35 ∈ ([1,2,3,5,6,7,9,10,11,12,16,17,19,21,22,23,24,26,27,30,31,32,33] : List ℕ) ∨
      (6*r.val+1)%13 ∈ ([2,5,6,7,8,11] : List ℕ) ∨
      ∃ a : Fin 228, a.val^2%455=(6*r.val+1)%455 := by
    decide +kernel
  have step := cover ⟨n%455,by omega⟩
  dsimp only at step
  rw [show (n%455)%35 = n%35 by omega,
      show (6*(n%455)+1)%13 = (6*n+1)%13 by omega,
      show (6*(n%455)+1)%455 = (6*n+1)%455 by omega] at step
  apply OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.counted
  rcases step with a|b|⟨t,e⟩
  · exact OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.classes a
  · exact Cover13.of_mod13 n b
  exact (h t.val e).elim

/- The remaining cases separate divisibility by 13 from the nonzero square classes.
   Each hypothesis has precisely the integral sector conditions of the parent. -/

/-- The ramified case at 13. -/
def H1 : Prop :=
  ∀ n : ℕ, 2000000600 < n → (6*n+1)%35∈[0,14,15,21,25,30] → (6*n+1)%13=0 →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

/-- The six nonzero square classes at 13. -/
def H2 : Prop :=
  ∀ n : ℕ, 2000000600 < n → (6*n+1)%35∈[0,14,15,21,25,30] →
    (6*n+1)%13∈[1,3,4,9,10,12] →
    ∃ x a b : ℤ, 6*(n:ℤ)+1=6*x^2+a^2+3*b^2 ∧ a%3=2 ∧ -1≤a+3*b ∧
      (|a-b|=1 ∨ |a-b|%4=3)

theorem main : H1 → H2 → OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn h
  by_cases z : (6*n+1)%13=0
  · exact h₁ n hn h z
  by_cases s : (6*n+1)%13∈([1,3,4,9,10,12] : List ℕ)
  · exact h₂ n hn h s
  have r : (6*n+1)%13∈([2,5,6,7,8,11] : List ℕ) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at s ⊢
    omega
  exact OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2.Ordinary456.sector_of (n:=n) (Cover13.of_mod13 n r)

end OMA.R_OeisA160324_conjecture2_R1_H1_R1_H1_R2_H1_R1_H2_R1_H2_R1
