import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

-- Credit: @KoukiHama
/-!
Factor the pullbacks of the degree-seven equation along the 31 non-axis
lines in the sign masks. The coordinates live in ZMod p and p > 7.
The only discarded scalar factors are units supported at 2,3,5,7.
Repeated factors and coincidences between different lines are allowed.
The field proof does not call a factorization or an external arithmetic oracle.
-/


namespace FourPlaces

def F {p : ℕ} (x : ZMod p) := x*(x^2-1)*(x^2-4)*(x^2-9)
def Catalog {p : ℕ} (x y : ZMod p) : Prop :=
  ((F x=0 ∧ F y=0) ∨ (0,0)∈[(3*x-16,3*y-19),(3*x+16,3*y+19),(5*x+8,5*y-13),(5*x-8,5*y+13),(3*x^2-29*x+4,y-x-2),(3*x^2+29*x+4,y-x+2),(5*x^2+11*x+44,y+x-2),(5*x^2-11*x+44,y+x+2),(11*x^2-9,y+2*x),(x^2-2,y+2*x),(13*x^2-7,y-4*x),(3*x^2-1,y-4*x)]) ∨
  (0,0)∈[(33*x^3-46*x^2-17*x-6,y+2*x-1),(33*x^3+46*x^2-17*x+6,y+2*x+1),(73*x^3-x^2-289*x+25,2*y-x-1),(73*x^3+x^2-289*x-25,2*y-x+1),(31*x^3+50*x^2+x-30,y-2*x-1),(31*x^3-50*x^2+x+30,y-2*x+1),(5*x^3+9*x^2+118*x-96,y+x-3),(5*x^3-9*x^2+118*x+96,y+x+3),(x^3-13*x^2-10*x-48,y-x-3),(11*x^3-46*x^2+65*x-18,y+2*x-3)] ∨
  (0,0)∈[(11*x^3+46*x^2+65*x+18,y+2*x+3),(73*x^3-3*x^2-313*x-45,2*y-x-3),(73*x^3+3*x^2-313*x+45,2*y-x+3),(31*x^3+150*x^2+173*x+66,y-2*x-3),(39*x^3+240*x^2+491*x+330,y-4*x-9),(39*x^3-240*x^2+491*x-330,y-4*x+9),(73*x^4-724*x^2+576,2*y-x),(31*x^4+131*x^3+119*x^2-59*x-12,y-2*x-2),(31*x^4-131*x^3+119*x^2+59*x-12,y-2*x+2)]

variable {p : ℕ} [Fact p.Prime]

theorem unitNat (hp : 7 < p) (k : ℕ) (a : 0 < k) (h : k ≤ 7) :
    (k : ZMod p) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt a (by omega)

theorem away (x : ZMod p) (h : F x ≠ 0) :
    x ≠ 0 ∧ x-1 ≠ 0 ∧ x+1 ≠ 0 ∧ x-2 ≠ 0 ∧ x+2 ≠ 0 ∧ x-3 ≠ 0 ∧ x+3 ≠ 0 := by
  have e : x*(x-1)*(x+1)*(x-2)*(x+2)*(x-3)*(x+3) = F x := by unfold F;ring
  rw [←e] at h
  simpa only [mul_ne_zero_iff,and_assoc] using h

theorem scale (x y : ZMod p) (e : F y=4*F x) (d t : ZMod p) (a : d*y=t) :
    t*(t^2-d^2)*(t^2-4*d^2)*(t^2-9*d^2)-4*d^7*F x=0 := by
  rw [←a]
  unfold F at *
  linear_combination d^7*e

theorem row49 (x y : ZMod p) (h : 3*x-16=0) (a : 3*y-19=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨0,by change 0 < 12;decide,Prod.ext h a⟩

theorem row50 (x y : ZMod p) (h : 3*x+16=0) (a : 3*y+19=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨1,by change 1 < 12;decide,Prod.ext h a⟩

theorem row51 (x y : ZMod p) (h : 5*x+8=0) (a : 5*y-13=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨2,by change 2 < 12;decide,Prod.ext h a⟩

theorem row52 (x y : ZMod p) (h : 5*x-8=0) (a : 5*y+13=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨3,by change 3 < 12;decide,Prod.ext h a⟩

theorem row53 (x y : ZMod p) (h : 3*x^2-29*x+4=0) (a : y-x-2=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨4,by change 4 < 12;decide,Prod.ext h a⟩

theorem row54 (x y : ZMod p) (h : 3*x^2+29*x+4=0) (a : y-x+2=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨5,by change 5 < 12;decide,Prod.ext h a⟩

theorem row55 (x y : ZMod p) (h : 5*x^2+11*x+44=0) (a : y+x-2=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨6,by change 6 < 12;decide,Prod.ext h a⟩

theorem row56 (x y : ZMod p) (h : 5*x^2-11*x+44=0) (a : y+x+2=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨7,by change 7 < 12;decide,Prod.ext h a⟩

theorem row57 (x y : ZMod p) (h : 11*x^2-9=0) (a : y+2*x=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨8,by change 8 < 12;decide,Prod.ext h a⟩

theorem row58 (x y : ZMod p) (h : x^2-2=0) (a : y+2*x=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨9,by change 9 < 12;decide,Prod.ext h a⟩

theorem row59 (x y : ZMod p) (h : 13*x^2-7=0) (a : y-4*x=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨10,by change 10 < 12;decide,Prod.ext h a⟩

theorem row60 (x y : ZMod p) (h : 3*x^2-1=0) (a : y-4*x=0) :
    Catalog x y := by
  refine Or.inl (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨11,by change 11 < 12;decide,Prod.ext h a⟩

theorem row61 (x y : ZMod p) (h : 33*x^3-46*x^2-17*x-6=0) (a : y+2*x-1=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨0,by change 0 < 10;decide,Prod.ext h a⟩

theorem row62 (x y : ZMod p) (h : 33*x^3+46*x^2-17*x+6=0) (a : y+2*x+1=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨1,by change 1 < 10;decide,Prod.ext h a⟩

theorem row63 (x y : ZMod p) (h : 73*x^3-x^2-289*x+25=0) (a : 2*y-x-1=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨2,by change 2 < 10;decide,Prod.ext h a⟩

theorem row64 (x y : ZMod p) (h : 73*x^3+x^2-289*x-25=0) (a : 2*y-x+1=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨3,by change 3 < 10;decide,Prod.ext h a⟩

theorem row65 (x y : ZMod p) (h : 31*x^3+50*x^2+x-30=0) (a : y-2*x-1=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨4,by change 4 < 10;decide,Prod.ext h a⟩

theorem row66 (x y : ZMod p) (h : 31*x^3-50*x^2+x+30=0) (a : y-2*x+1=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨5,by change 5 < 10;decide,Prod.ext h a⟩

theorem row67 (x y : ZMod p) (h : 5*x^3+9*x^2+118*x-96=0) (a : y+x-3=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨6,by change 6 < 10;decide,Prod.ext h a⟩

theorem row68 (x y : ZMod p) (h : 5*x^3-9*x^2+118*x+96=0) (a : y+x+3=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨7,by change 7 < 10;decide,Prod.ext h a⟩

theorem row69 (x y : ZMod p) (h : x^3-13*x^2-10*x-48=0) (a : y-x-3=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨8,by change 8 < 10;decide,Prod.ext h a⟩

theorem row70 (x y : ZMod p) (h : 11*x^3-46*x^2+65*x-18=0) (a : y+2*x-3=0) :
    Catalog x y := by
  refine Or.inr (Or.inl ?_)
  exact List.mem_iff_getElem.mpr ⟨9,by change 9 < 10;decide,Prod.ext h a⟩

theorem row71 (x y : ZMod p) (h : 11*x^3+46*x^2+65*x+18=0) (a : y+2*x+3=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨0,by change 0 < 9;decide,Prod.ext h a⟩

theorem row72 (x y : ZMod p) (h : 73*x^3-3*x^2-313*x-45=0) (a : 2*y-x-3=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨1,by change 1 < 9;decide,Prod.ext h a⟩

theorem row73 (x y : ZMod p) (h : 73*x^3+3*x^2-313*x+45=0) (a : 2*y-x+3=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨2,by change 2 < 9;decide,Prod.ext h a⟩

theorem row74 (x y : ZMod p) (h : 31*x^3+150*x^2+173*x+66=0) (a : y-2*x-3=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨3,by change 3 < 9;decide,Prod.ext h a⟩

theorem row75 (x y : ZMod p) (h : 39*x^3+240*x^2+491*x+330=0) (a : y-4*x-9=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨4,by change 4 < 9;decide,Prod.ext h a⟩

theorem row76 (x y : ZMod p) (h : 39*x^3-240*x^2+491*x-330=0) (a : y-4*x+9=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨5,by change 5 < 9;decide,Prod.ext h a⟩

theorem row77 (x y : ZMod p) (h : 73*x^4-724*x^2+576=0) (a : 2*y-x=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨6,by change 6 < 9;decide,Prod.ext h a⟩

theorem row78 (x y : ZMod p) (h : 31*x^4+131*x^3+119*x^2-59*x-12=0) (a : y-2*x-2=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨7,by change 7 < 9;decide,Prod.ext h a⟩

theorem row79 (x y : ZMod p) (h : 31*x^4-131*x^3+119*x^2+59*x-12=0) (a : y-2*x+2=0) :
    Catalog x y := by
  refine Or.inr (Or.inr ?_)
  exact List.mem_iff_getElem.mpr ⟨8,by change 8 < 9;decide,Prod.ext h a⟩

theorem cut16 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : y-x=0) : Catalog x y := by
  have l : (1:ZMod p)*y=x := by linear_combination a
  have g : -(3)*((x)*(x-1)*(x+1)*(x-3)*(x+3)*(x-2)*(x+2)) = 0 := by
    have b := scale x y e (1) (x) l
    convert b using 1
    unfold F
    ring
  have nz : (-(3):ZMod p) ≠ 0 := by
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    exact (neg_ne_zero.mpr h3)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((((r|r)|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xm3 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xm2 r)
  · exact False.elim (xp2 r)

theorem cut21 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : x+y=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-x := by linear_combination a
  have g : -(5)*((x)*(x-1)*(x+1)*(x-3)*(x+3)*(x-2)*(x+2)) = 0 := by
    have b := scale x y e (1) (-x) l
    convert b using 1
    unfold F
    ring
  have nz : (-(5):ZMod p) ≠ 0 := by
    have h5 : (5:ZMod p) ≠ 0 := by simpa using unitNat hp 5 (by decide) (by decide)
    exact (neg_ne_zero.mpr h5)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((((r|r)|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xm3 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xm2 r)
  · exact False.elim (xp2 r)

theorem cut15 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : y-x-1=0) : Catalog x y := by
  have l : (1:ZMod p)*y=x+1 := by linear_combination a
  have g : -(1)*((x)*(x-2)*(x+2)*(x+1)*(3*x-16)*(x-1)*(x+3)) = 0 := by
    have b := scale x y e (1) (x+1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((((r|r)|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm2 r)
  · exact False.elim (xp2 r)
  · exact False.elim (xp r)
  · exact row49 x y r (by linear_combination (3)*l + (1)*r)
  · exact False.elim (xm r)
  · exact False.elim (xp3 r)

theorem cut17 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : y-x+1=0) : Catalog x y := by
  have l : (1:ZMod p)*y=x-1 := by linear_combination a
  have g : -(1)*((x)*(3*x+16)*(x-2)*(x+2)*(x+1)*(x-1)*(x-3)) = 0 := by
    have b := scale x y e (1) (x-1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((((r|r)|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact row50 x y r (by linear_combination (3)*l + (1)*r)
  · exact False.elim (xm2 r)
  · exact False.elim (xp2 r)
  · exact False.elim (xp r)
  · exact False.elim (xm r)
  · exact False.elim (xm3 r)

theorem cut20 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : x+y-1=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-x+1 := by linear_combination a
  have g : -(1)*((x)*(5*x+8)*(x-3)*(x-1)*(x+1)*(x-2)*(x+2)) = 0 := by
    have b := scale x y e (1) (-x+1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((((r|r)|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact row51 x y r (by linear_combination (5)*l + (-1)*r)
  · exact False.elim (xm3 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xm2 r)
  · exact False.elim (xp2 r)

theorem cut22 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : x+y+1=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-x-1 := by linear_combination a
  have g : -(1)*((x)*(x-1)*(x+1)*(x+3)*(x+2)*(5*x-8)*(x-2)) = 0 := by
    have b := scale x y e (1) (-x-1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((((r|r)|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xp3 r)
  · exact False.elim (xp2 r)
  · exact row52 x y r (by linear_combination (5)*l + (-1)*r)
  · exact False.elim (xm2 r)

theorem cut14 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : y-x-2=0) : Catalog x y := by
  have l : (1:ZMod p)*y=x+2 := by linear_combination a
  have g : -(1)*((x)*(x+3)*(x+2)*(x-1)*(x+1)*(3*x^2-29*x+4)) = 0 := by
    have b := scale x y e (1) (x+2) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with (((((r|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xp2 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact row53 x y r (by linear_combination (1)*l)

theorem cut18 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : y-x+2=0) : Catalog x y := by
  have l : (1:ZMod p)*y=x-2 := by linear_combination a
  have g : -(1)*((x)*(x-3)*(x-1)*(x+1)*(x-2)*(3*x^2+29*x+4)) = 0 := by
    have b := scale x y e (1) (x-2) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with (((((r|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm3 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xm2 r)
  · exact row54 x y r (by linear_combination (1)*l)

theorem cut19 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : x+y-2=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-x+2 := by linear_combination a
  have g : -(1)*((x)*(x-3)*(x-1)*(x+1)*(x-2)*(5*x^2+11*x+44)) = 0 := by
    have b := scale x y e (1) (-x+2) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with (((((r|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm3 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xm2 r)
  · exact row55 x y r (by linear_combination (1)*l)

theorem cut23 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : x+y+2=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-x-2 := by linear_combination a
  have g : -(1)*((x)*(x+3)*(x+2)*(x-1)*(x+1)*(5*x^2-11*x+44)) = 0 := by
    have b := scale x y e (1) (-x-2) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with (((((r|r)|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xp2 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact row56 x y r (by linear_combination (1)*l)

theorem cut24 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x+y=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-2*x := by linear_combination a
  have g : -(2*2*3)*((x)*(x-1)*(x+1)*(11*x^2-9)*(x^2-2)) = 0 := by
    have b := scale x y e (1) (-2*x) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2*3):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 h2) h3))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact row57 x y r (by linear_combination (1)*l)
  · exact row58 x y r (by linear_combination (1)*l)

theorem cut25 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 4*x-y=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-4*x := by linear_combination a
  have g : -(2*2*3*5*7)*((x)*(x)*(x)*(13*x^2-7)*(3*x^2-1)) = 0 := by
    have b := scale x y e (-1) (-4*x) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2*3*5*7):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    have h5 : (5:ZMod p) ≠ 0 := by simpa using unitNat hp 5 (by decide) (by decide)
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h5) h7))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (x0 r)
  · exact False.elim (x0 r)
  · exact row59 x y r (by linear_combination (-1)*l)
  · exact row60 x y r (by linear_combination (-1)*l)

theorem cut27 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x+y-1=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-2*x+1 := by linear_combination a
  have g : -(2*2)*((x)*(x-1)*(x+1)*(x-2)*(33*x^3-46*x^2-17*x-6)) = 0 := by
    have b := scale x y e (1) (-2*x+1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero h2 h2))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xm2 r)
  · exact row61 x y r (by linear_combination (1)*l)

theorem cut28 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x+y+1=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-2*x-1 := by linear_combination a
  have g : -(2*2)*((x)*(x-1)*(x+1)*(x+2)*(33*x^3+46*x^2-17*x+6)) = 0 := by
    have b := scale x y e (1) (-2*x-1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero h2 h2))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact False.elim (xp2 r)
  · exact row62 x y r (by linear_combination (1)*l)

theorem cut39 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*y-x-1=0) : Catalog x y := by
  have l : (2:ZMod p)*y=x+1 := by linear_combination a
  have g : -(7)*((x-3)*(x+3)*(x-1)*(x+1)*(73*x^3-x^2-289*x+25)) = 0 := by
    have b := scale x y e (2) (x+1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(7):ZMod p) ≠ 0 := by
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr h7)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (xm3 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact row63 x y r (by linear_combination (1)*l)

theorem cut40 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*y-x+1=0) : Catalog x y := by
  have l : (2:ZMod p)*y=x-1 := by linear_combination a
  have g : -(7)*((x-3)*(x+3)*(x-1)*(x+1)*(73*x^3+x^2-289*x-25)) = 0 := by
    have b := scale x y e (2) (x-1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(7):ZMod p) ≠ 0 := by
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr h7)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (xm3 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact row64 x y r (by linear_combination (1)*l)

theorem cut43 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x-y+1=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-2*x-1 := by linear_combination a
  have g : -(2*2)*((x)*(x+2)*(x-1)*(x+1)*(31*x^3+50*x^2+x-30)) = 0 := by
    have b := scale x y e (-1) (-2*x-1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero h2 h2))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp2 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact row65 x y r (by linear_combination (-1)*l)

theorem cut44 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x-y-1=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-2*x+1 := by linear_combination a
  have g : -(2*2)*((x)*(x-2)*(x-1)*(x+1)*(31*x^3-50*x^2+x+30)) = 0 := by
    have b := scale x y e (-1) (-2*x+1) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero h2 h2))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm2 r)
  · exact False.elim (xm r)
  · exact False.elim (xp r)
  · exact row66 x y r (by linear_combination (-1)*l)

theorem cut30 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : x+y-3=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-x+3 := by linear_combination a
  have g : -(1)*((x)*(x-2)*(x-3)*(x-1)*(5*x^3+9*x^2+118*x-96)) = 0 := by
    have b := scale x y e (1) (-x+3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm2 r)
  · exact False.elim (xm3 r)
  · exact False.elim (xm r)
  · exact row67 x y r (by linear_combination (1)*l)

theorem cut31 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : x+y+3=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-x-3 := by linear_combination a
  have g : -(1)*((x)*(x+2)*(x+1)*(x+3)*(5*x^3-9*x^2+118*x+96)) = 0 := by
    have b := scale x y e (1) (-x-3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(1):ZMod p) ≠ 0 := by
    exact (neg_ne_zero.mpr one_ne_zero)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp2 r)
  · exact False.elim (xp r)
  · exact False.elim (xp3 r)
  · exact row68 x y r (by linear_combination (1)*l)

theorem cut36 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : y-x-3=0) : Catalog x y := by
  have l : (1:ZMod p)*y=x+3 := by linear_combination a
  have g : -(3)*((x)*(x+3)*(x+1)*(x+2)*(x^3-13*x^2-10*x-48)) = 0 := by
    have b := scale x y e (1) (x+3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(3):ZMod p) ≠ 0 := by
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    exact (neg_ne_zero.mpr h3)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xp r)
  · exact False.elim (xp2 r)
  · exact row69 x y r (by linear_combination (1)*l)

theorem cut26 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x+y-3=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-2*x+3 := by linear_combination a
  have g : -(2*2*3)*((x)*(x-1)*(x-3)*(x-2)*(11*x^3-46*x^2+65*x-18)) = 0 := by
    have b := scale x y e (1) (-2*x+3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2*3):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 h2) h3))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xm3 r)
  · exact False.elim (xm2 r)
  · exact row70 x y r (by linear_combination (1)*l)

theorem cut29 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x+y+3=0) : Catalog x y := by
  have l : (1:ZMod p)*y=-2*x-3 := by linear_combination a
  have g : -(2*2*3)*((x)*(x+3)*(x+1)*(x+2)*(11*x^3+46*x^2+65*x+18)) = 0 := by
    have b := scale x y e (1) (-2*x-3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2*3):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h2 h2) h3))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xp r)
  · exact False.elim (xp2 r)
  · exact row71 x y r (by linear_combination (1)*l)

theorem cut38 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*y-x-3=0) : Catalog x y := by
  have l : (2:ZMod p)*y=x+3 := by linear_combination a
  have g : -(7)*((x-1)*(x-3)*(x+1)*(x+3)*(73*x^3-3*x^2-313*x-45)) = 0 := by
    have b := scale x y e (2) (x+3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(7):ZMod p) ≠ 0 := by
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr h7)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (xm r)
  · exact False.elim (xm3 r)
  · exact False.elim (xp r)
  · exact False.elim (xp3 r)
  · exact row72 x y r (by linear_combination (1)*l)

theorem cut41 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*y-x+3=0) : Catalog x y := by
  have l : (2:ZMod p)*y=x-3 := by linear_combination a
  have g : -(7)*((x-1)*(x-3)*(x+1)*(x+3)*(73*x^3+3*x^2-313*x+45)) = 0 := by
    have b := scale x y e (2) (x-3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(7):ZMod p) ≠ 0 := by
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr h7)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (xm r)
  · exact False.elim (xm3 r)
  · exact False.elim (xp r)
  · exact False.elim (xp3 r)
  · exact row73 x y r (by linear_combination (1)*l)

theorem cut42 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x-y+3=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-2*x-3 := by linear_combination a
  have g : -(2*2)*((x)*(x+3)*(x+1)*(x+2)*(31*x^3+150*x^2+173*x+66)) = 0 := by
    have b := scale x y e (-1) (-2*x-3) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero h2 h2))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp3 r)
  · exact False.elim (xp r)
  · exact False.elim (xp2 r)
  · exact row74 x y r (by linear_combination (-1)*l)

theorem cut46 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 4*x-y+9=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-4*x-9 := by linear_combination a
  have g : -(2*2*3*7)*((5*x+8)*(x+2)*(39*x^3+240*x^2+491*x+330)*(x+3)*(x+3)) = 0 := by
    have b := scale x y e (-1) (-4*x-9) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2*3*7):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h7))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact row51 x y r (by linear_combination (-5)*l + (4)*r)
  · exact False.elim (xp2 r)
  · exact row75 x y r (by linear_combination (-1)*l)
  · exact False.elim (xp3 r)
  · exact False.elim (xp3 r)

theorem cut47 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 4*x-y-9=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-4*x+9 := by linear_combination a
  have g : -(2*2*3*7)*((5*x-8)*(x-2)*(39*x^3-240*x^2+491*x-330)*(x-3)*(x-3)) = 0 := by
    have b := scale x y e (-1) (-4*x+9) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2*3*7):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    have h3 : (3:ZMod p) ≠ 0 := by simpa using unitNat hp 3 (by decide) (by decide)
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 h2) h3) h7))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with ((((r|r)|r)|r)|r)
  · exact row52 x y r (by linear_combination (-5)*l + (4)*r)
  · exact False.elim (xm2 r)
  · exact row76 x y r (by linear_combination (-1)*l)
  · exact False.elim (xm3 r)
  · exact False.elim (xm3 r)

theorem cut88 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*y-x=0) : Catalog x y := by
  have l : (2:ZMod p)*y=x := by linear_combination a
  have g : -(7)*((x)*(x+2)*(x-2)*(73*x^4-724*x^2+576)) = 0 := by
    have b := scale x y e (2) (x) l
    convert b using 1
    unfold F
    ring
  have nz : (-(7):ZMod p) ≠ 0 := by
    have h7 : (7:ZMod p) ≠ 0 := by simpa using unitNat hp 7 (by decide) (by decide)
    exact (neg_ne_zero.mpr h7)
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with (((r|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp2 r)
  · exact False.elim (xm2 r)
  · exact row77 x y r (by linear_combination (1)*l)

theorem cut99 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x-y+2=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-2*x-2 := by linear_combination a
  have g : -(2*2)*((x)*(x+1)*(x+2)*(31*x^4+131*x^3+119*x^2-59*x-12)) = 0 := by
    have b := scale x y e (-1) (-2*x-2) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero h2 h2))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with (((r|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xp r)
  · exact False.elim (xp2 r)
  · exact row78 x y r (by linear_combination (-1)*l)

theorem cut101 (x y : ZMod p) (hp : 7 < p) (e : F y=4*F x)
    (hx : F x ≠ 0) (a : 2*x-y-2=0) : Catalog x y := by
  have l : (-1:ZMod p)*y=-2*x+2 := by linear_combination a
  have g : -(2*2)*((x)*(x-1)*(x-2)*(31*x^4-131*x^3+119*x^2+59*x-12)) = 0 := by
    have b := scale x y e (-1) (-2*x+2) l
    convert b using 1
    unfold F
    ring
  have nz : (-(2*2):ZMod p) ≠ 0 := by
    have h2 : (2:ZMod p) ≠ 0 := by simpa using unitNat hp 2 (by decide) (by decide)
    exact (neg_ne_zero.mpr (mul_ne_zero h2 h2))
  have z := (mul_eq_zero.mp g).resolve_left nz
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away x hx
  simp only [mul_eq_zero] at z
  rcases z with (((r|r)|r)|r)
  · exact False.elim (x0 r)
  · exact False.elim (xm r)
  · exact False.elim (xm2 r)
  · exact row79 x y r (by linear_combination (-1)*l)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 12000000 in

theorem field {X Y : ℕ} (hp : 7<p) (gap : X+7≤Y) (bound : Y+4≤2*X)
    (e : F (Y:ZMod p)=4*F (X:ZMod p))
    (hit : ∃ i<48, p∣([2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2] : List ℕ).getD i 1) :
    Catalog (X:ZMod p) (Y:ZMod p) := by
  by_cases hx : F (X:ZMod p)=0
  · exact Or.inl (Or.inl ⟨hx,by rw [e,hx,mul_zero]⟩)
  have hy : F (Y:ZMod p) ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by simpa using unitNat hp 4 (by decide) (by decide)) hx
  obtain ⟨x0,xm,xp,xm2,xp2,xm3,xp3⟩ := away _ hx
  obtain ⟨y0,ym,yp,ym2,yp2,ym3,yp3⟩ := away _ hy
  have mem {w : List ℕ} (h : ∃ i< w.length, p ∣ w.getD i 1) :
      ∃ z ∈ w, (z:ZMod p)=0 := by
    obtain ⟨i,hi,d⟩ := h
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at d
    exact ⟨w[i],List.getElem_mem hi,(ZMod.natCast_eq_zero_iff _ _).mpr d⟩
  obtain ⟨z,h,a⟩ := mem (w:=[2,3,5,7,X,Y,X-1,X+1,Y-1,Y+1,Y-X,X+Y,
    X-2,X+2,Y-2,Y+2,Y-X-1,Y-X+1,X+Y-1,X+Y+1,X-3,X+3,Y-3,Y-X-2,
    Y-X+2,X+Y-2,X+Y+2,2*X+Y,4*X-Y,2*X+Y-1,2*X+Y+1,2*Y-X-1,2*Y-X+1,2*X-Y+1,2*X-Y-1,X+Y-3,
    X+Y+3,Y-X-3,2*X+Y-3,2*X+Y+3,2*Y-X-3,2*Y-X+3,2*X-Y+3,4*X-Y+9,4*X-Y-9,2*Y-X,2*X-Y+2,2*X-Y-2]) hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact False.elim (unitNat hp 2 (by decide) (by decide) a)
  · exact False.elim (unitNat hp 3 (by decide) (by decide) a)
  · exact False.elim (unitNat hp 5 (by decide) (by decide) a)
  · exact False.elim (unitNat hp 7 (by decide) (by decide) a)
  · exact False.elim (x0 a)
  · exact False.elim (y0 a)
  · push_cast [Nat.cast_sub (show 1 ≤ X by omega)] at a
    exact False.elim (xm a)
  · push_cast at a
    exact False.elim (xp a)
  · push_cast [Nat.cast_sub (show 1 ≤ Y by omega)] at a
    exact False.elim (ym a)
  · push_cast at a
    exact False.elim (yp a)
  · push_cast [Nat.cast_sub (show X ≤ Y by omega)] at a
    exact cut16 _ _ hp e hx a
  · push_cast at a
    exact cut21 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show 2 ≤ X by omega)] at a
    exact False.elim (xm2 a)
  · push_cast at a
    exact False.elim (xp2 a)
  · push_cast [Nat.cast_sub (show 2 ≤ Y by omega)] at a
    exact False.elim (ym2 a)
  · push_cast at a
    exact False.elim (yp2 a)
  · push_cast [Nat.cast_sub (show X ≤ Y by omega),Nat.cast_sub (show 1 ≤ Y-X by omega)] at a
    exact cut15 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ Y by omega)] at a
    exact cut17 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show 1 ≤ X+Y by omega)] at a
    exact cut20 _ _ hp e hx a
  · push_cast at a
    exact cut22 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show 3 ≤ X by omega)] at a
    exact False.elim (xm3 a)
  · push_cast at a
    exact False.elim (xp3 a)
  · push_cast [Nat.cast_sub (show 3 ≤ Y by omega)] at a
    exact False.elim (ym3 a)
  · push_cast [Nat.cast_sub (show X ≤ Y by omega),Nat.cast_sub (show 2 ≤ Y-X by omega)] at a
    exact cut14 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ Y by omega)] at a
    exact cut18 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show 2 ≤ X+Y by omega)] at a
    exact cut19 _ _ hp e hx a
  · push_cast at a
    exact cut23 _ _ hp e hx a
  · push_cast at a
    exact cut24 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 4*X by omega)] at a
    exact cut25 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show 1 ≤ 2*X+Y by omega)] at a
    exact cut27 _ _ hp e hx a
  · push_cast at a
    exact cut28 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ 2*Y by omega),Nat.cast_sub (show 1 ≤ 2*Y-X by omega)] at a
    exact cut39 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ 2*Y by omega)] at a
    exact cut40 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 2*X by omega)] at a
    exact cut43 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 2*X by omega),Nat.cast_sub (show 1 ≤ 2*X-Y by omega)] at a
    exact cut44 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show 3 ≤ X+Y by omega)] at a
    exact cut30 _ _ hp e hx a
  · push_cast at a
    exact cut31 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ Y by omega),Nat.cast_sub (show 3 ≤ Y-X by omega)] at a
    exact cut36 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show 3 ≤ 2*X+Y by omega)] at a
    exact cut26 _ _ hp e hx a
  · push_cast at a
    exact cut29 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ 2*Y by omega),Nat.cast_sub (show 3 ≤ 2*Y-X by omega)] at a
    exact cut38 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ 2*Y by omega)] at a
    exact cut41 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 2*X by omega)] at a
    exact cut42 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 4*X by omega)] at a
    exact cut46 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 4*X by omega),Nat.cast_sub (show 9 ≤ 4*X-Y by omega)] at a
    exact cut47 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show X ≤ 2*Y by omega)] at a
    exact cut88 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 2*X by omega)] at a
    exact cut99 _ _ hp e hx a
  · push_cast [Nat.cast_sub (show Y ≤ 2*X by omega),Nat.cast_sub (show 2 ≤ 2*X-Y by omega)] at a
    exact cut101 _ _ hp e hx a

theorem castF (X : ℕ) (h : 4≤X) :
    ((X*(X^2-1)*(X^2-4)*(X^2-9) : ℕ):ZMod p)=F (X:ZMod p) := by
  have b := Nat.pow_le_pow_left h 2
  unfold F
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (show 1≤X^2 by omega),Nat.cast_sub (show 4≤X^2 by omega),
    Nat.cast_sub (show 9≤X^2 by omega)]
  push_cast
  rfl

end FourPlaces

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R3_H2_R2_H4_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n m gap bound p pp hp eq X Y L hit
  letI : Fact p.Prime := ⟨pp⟩
  refine FourPlaces.field (X:=n+4) (Y:=m+4) hp (by omega) (by omega) ?_ hit
  have h := (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  rw [FourPlaces.castF (m+4) (by omega),Nat.cast_mul,
    FourPlaces.castF (n+4) (by omega)] at h
  simpa only [Nat.cast_ofNat] using h
