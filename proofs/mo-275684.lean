import OMAStatements.S_mo_275684
import Mathlib

-- Credit: @Cameron-Lyons, @para1lel
-- uses note #1585524
-- uses note #2397472
-- uses note #2397530
-- uses note #3287106
-- uses note #3287108
-- uses note #3287109
-- uses note #3287110
-- uses note #3287112
-- uses note #3287115
-- uses note #3287117
-- uses note #3287118
-- uses note #3287119
-- uses note #3287123
-- uses note #3289481

/-!
# Common specification for `mo-275684` (double cover of `Sp₆(𝔽₂)` as a Galois group over `ℚ`)

Defines the shared Roberts degree-28 polynomials, monodromy permutations `permA`/`permB`,
subgroup `M = ⟨permA, permB⟩ ≤ S₂₈`, and the three independent module contracts
`Mod1Out`, `Mod2Out`, `Mod3Out` plus `MainGoal` for parallel 4-module Lean 4 construction.
-/

namespace Mo275684

open Polynomial
open scoped Polynomial

/-- Exact proposition of `mo-275684` (defeq to `type_of% @OMA.S_mo_275684.main`). -/
abbrev MainGoal : Prop :=
  ∃ (L : Type) (field : Field L),
    letI := field
    ∃ algebra : Algebra ℚ L,
      letI := algebra
      FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
        ∃ π : (L ≃ₐ[ℚ] L) →* OMA.S_mo_275684.Sp6F2,
          Function.Surjective π ∧
            Nat.card π.ker = 2 ∧
            π.ker ≤ Subgroup.center (L ≃ₐ[ℚ] L) ∧
            (¬ ∃ s : OMA.S_mo_275684.Sp6F2 →* (L ≃ₐ[ℚ] L),
              π.comp s = MonoidHom.id OMA.S_mo_275684.Sp6F2)

/-! ### Shared Roberts polynomials -/

noncomputable def polyC (R : Type*) [CommRing R] : R[X] :=
  X ^ 2 + C 6 * X + C 6

noncomputable def polyH (R : Type*) [CommRing R] : R[X] :=
  X ^ 3 + C 3 * X ^ 2 - C 3

noncomputable def polyR (R : Type*) [CommRing R] : R[X] :=
  X ^ 6 - C 36 * X ^ 5 - C 234 * X ^ 4 - C 600 * X ^ 3 - C 756 * X ^ 2 - C 432 * X - C 72

noncomputable def polyD (R : Type*) [CommRing R] : R[X] :=
  X * polyC R ^ 6 * polyH R ^ 4 * polyR R

noncomputable def polyA (R : Type*) [CommRing R] : R[X] :=
  C (3 ^ 6) * polyC R ^ 12 * X ^ 3 * (C 3 * X + C 4)

noncomputable def polyB (R : Type*) [CommRing R] : R[X] :=
  C (2 ^ 18) * polyH R ^ 9

noncomputable def polyFt {R : Type*} [CommRing R] (t : R) : R[X] :=
  polyA R - C t * polyB R

noncomputable def polyF2 : ℚ[X] :=
  polyFt (2 : ℚ)

noncomputable def polyF2Monic : ℚ[X] :=
  C ((3 ^ 7 : ℚ)⁻¹) * polyF2

/-! ### Shared monodromy permutations `permA`, `permB` and subgroup `M` -/

def permASwaps : List (Fin 28 × Fin 28) :=
  [(0, 1), (1, 3), (3, 5), (5, 11), (11, 9), (9, 7), (7, 6), (6, 8), (8, 10), (10, 4), (4, 2),
   (12, 24), (24, 13),
   (14, 16), (16, 18), (18, 20), (20, 22), (22, 26), (26, 23), (23, 21), (21, 19), (19, 17),
   (17, 15), (15, 25)]

def permBSwaps : List (Fin 28 × Fin 28) :=
  [(0, 1), (4, 14), (5, 15), (16, 17), (24, 25), (26, 27)]

def permA : Equiv.Perm (Fin 28) :=
  (permASwaps.map fun p => Equiv.swap p.1 p.2).prod

def permB : Equiv.Perm (Fin 28) :=
  (permBSwaps.map fun p => Equiv.swap p.1 p.2).prod

theorem permA_table :
    (List.finRange 28).map (fun i => (permA i).val) =
      [1, 3, 0, 5, 2, 11, 8, 6, 10, 7, 4, 9, 24, 12, 16, 25, 18, 15, 20, 17, 22, 19, 26, 21,
       13, 14, 23, 27] := by
  decide +kernel

theorem permB_table :
    (List.finRange 28).map (fun i => (permB i).val) =
      [1, 0, 2, 3, 14, 15, 6, 7, 8, 9, 10, 11, 12, 13, 4, 5, 17, 16, 18, 19, 20, 21, 22, 23,
       25, 24, 27, 26] := by
  decide +kernel

def M : Subgroup (Equiv.Perm (Fin 28)) :=
  Subgroup.closure ({permA, permB} : Set (Equiv.Perm (Fin 28)))

theorem permA_mem_M : permA ∈ M :=
  Subgroup.subset_closure (by simp)

theorem permB_mem_M : permB ∈ M :=
  Subgroup.subset_closure (by simp)

def diagJ (i : Fin 28) : ℚ :=
  if i.val < 16 then 1 else -1

/-! ### Independent module contracts (`Mod1Out`, `Mod2Out`, `Mod3Out`) -/

/-- Output contract of Module 1 (`Mod1_SympGroup`). -/
structure Mod1Out where
  equivSp6F2 : M ≃* OMA.S_mo_275684.Sp6F2
  sp6f2_eq_top_of_orders :
    ∀ H : Subgroup OMA.S_mo_275684.Sp6F2,
      (∃ g ∈ H, orderOf g = 9) →
      (∃ g ∈ H, orderOf g = 10) →
      (∃ g ∈ H, orderOf g = 7) →
      H = ⊤
  normalizer_M_eq_M :
    ∀ τ : Equiv.Perm (Fin 28), (∀ g ∈ M, τ * g * τ⁻¹ ∈ M) → τ ∈ M
  permA_even_swaps :
    ∃ l : List (Fin 28 × Fin 28),
      Even l.length ∧ (∀ p ∈ l, p.1 ≠ p.2) ∧ (l.map fun p => Equiv.swap p.1 p.2).prod = permA

/-- Output contract of Module 2 (`Mod2_RoucheMono`). -/
structure Mod2Out where
  rootsAt2 : Fin 28 → ℂ
  rootsAt2_injective : Function.Injective rootsAt2
  rootsAt2_eval : ∀ i : Fin 28, Polynomial.aeval (rootsAt2 i) polyF2 = 0
  gal_perm_mem_M :
    (∀ τ : Equiv.Perm (Fin 28), (∀ g ∈ M, τ * g * τ⁻¹ ∈ M) → τ ∈ M) →
    ∀ τ : Equiv.Perm (Fin 28),
      (∀ I : MvPolynomial (Fin 28) ℚ,
        (∀ g ∈ M, MvPolynomial.rename g I = I) →
        MvPolynomial.aeval (rootsAt2 ∘ τ) I = MvPolynomial.aeval rootsAt2 I) →
      τ ∈ M
  mvPoly_invariant_at2_mem_rat :
    (∀ τ : Equiv.Perm (Fin 28), (∀ g ∈ M, τ * g * τ⁻¹ ∈ M) → τ ∈ M) →
    ∀ I : MvPolynomial (Fin 28) ℚ,
      (∀ g ∈ M, MvPolynomial.rename g I = I) →
      ∃ q : ℚ, MvPolynomial.aeval rootsAt2 I = (q : ℂ)

/-- Output contract of Module 3 (`Mod3_TraceFrob`). -/
structure Mod3Out where
  polyF2_separable : polyF2.Separable
  polyF2_natDegree : polyF2.natDegree = 28
  polyF2_leadingCoeff : polyF2.leadingCoeff = 3 ^ 7
  exists_order_9 : ∃ σ : polyF2.Gal, orderOf σ = 9
  exists_order_10 : ∃ σ : polyF2.Gal, orderOf σ = 10
  exists_order_7 : ∃ σ : polyF2.Gal, orderOf σ = 7
  basisPoly : Fin 28 → ℚ[X]
  polyD_eval_ne_zero :
    ∀ {F : Type*} [Field F] [Algebra ℚ F] (α : F),
      Polynomial.aeval α polyF2 = 0 → Polynomial.aeval α (polyD ℚ) ≠ 0
  trace_orthogonality :
    ∀ {F : Type*} [Field F] [Algebra ℚ F] (α : Fin 28 → F),
      Function.Injective α →
      (∀ k, Polynomial.aeval (α k) polyF2 = 0) →
      ∀ i j : Fin 28,
        (∑ k : Fin 28,
          (Polynomial.aeval (α k) (basisPoly i) / Polynomial.aeval (α k) (polyD ℚ)) *
          (Polynomial.aeval (α k) (basisPoly j) / Polynomial.aeval (α k) (polyD ℚ))) =
        if i = j then (diagJ i : F) else 0

end Mo275684

/-! ===== MOD2 ===== -/

namespace Mo275684.Mod2
open Polynomial Complex Metric Filter Topology
open scoped Polynomial
abbrev RR:=ℝ
abbrev CC:=ℂ
abbrev I01:=Set.Icc (0:RR) 1
abbrev MvQ:=MvPolynomial (Fin 28) ℚ
noncomputable abbrev rpi:=Real.pi
alias cOc:=continuousOn_const
alias c_c:=continuous_const
alias cSv:=continuous_subtype_val
alias cOi:=continuousOn_id
alias bSb:=ball_subset_ball
alias mLl:=mul_le_mul_of_nonneg_left
alias mLr:=mul_le_mul_of_nonneg_right
alias dEn:=dist_eq_norm
alias lLn:=lt_of_le_of_ne
alias nNn:=norm_nonneg
def B13:Nat:=
 let b1:=65536;let b2:=b1*b1;let b3:=b2*b2;let b4:=b3*b3;let b5:=b4*b4;let b6:=b5*b5;let b7:=b6*b6
 b7*b5*b3
def Q38:Nat:=274877906944
def T16:Nat:=65536
def mS:Nat:=100
def ZMx:Nat:=52501680226304
def TMx:Nat:=131072
structure KPoly where
 rp:Nat
 rn:Nat
 ip:Nat
 in_:Nat
def kMl (u v:KPoly):KPoly:=
 ⟨u.rp*v.rp+u.rn*v.rn+u.ip*v.in_+u.in_*v.ip,
  u.rp*v.rn+u.rn*v.rp+u.ip*v.ip+u.in_*v.in_,
  u.rp*v.ip+u.rn*v.in_+u.ip*v.rp+u.in_*v.rn,
  u.rp*v.in_+u.rn*v.ip+u.ip*v.rn+u.in_*v.rp⟩
def kSc (c:Nat) (u:KPoly):KPoly:=⟨c*u.rp,c*u.rn,c*u.ip,c*u.in_⟩
def spI (x:Int):Nat×Nat:=
 match x with
 | Int.ofNat n => (n,0)
 | Int.negSucc n => (0,n+1)
def kSq (u:KPoly):KPoly:=kMl u u
def kP3 (u:KPoly):KPoly:=kMl u (kSq u)
def kP12From4 (u4:KPoly):KPoly:=kMl (kSq u4) u4
def kP12 (u:KPoly):KPoly:=kP12From4 (kSq (kSq u))
def kP9 (u:KPoly):KPoly:=kMl (kSq (kSq (kSq u))) u
def aSkC (b q Y1 Y2 Y3 Y4:Nat):KPoly:=
 let Z1:=Y1*Y1+Y2*Y2+Y3*Y4+Y4*Y3;let Z2:=Y1*Y2+Y2*Y1+Y3*Y3+Y4*Y4
 let Z3:=Y1*Y3+Y2*Y4+Y3*Y1+Y4*Y2;let Z4:=Y1*Y4+Y2*Y3+Y3*Y2+Y4*Y1
 let E1:=Z1+6*q*Y1+6*q*q;let E2:=Z2+6*q*Y2;let E3:=Z3+6*q*Y3;let E4:=Z4+6*q*Y4
 let D1:=2*Y1+6*q;let D2:=2*Y2;let D3:=2*Y3;let D4:=2*Y4
 ⟨(E1 - E2)+(D1 - D2)*b+b*b,(E2 - E1)+(D2 - D1)*b,(E3 - E4)+(D3 - D4)*b,(E4 - E3)+(D4 - D3)*b⟩
def aSk (b q:Nat) (Y1 Y2 Y3 Y4:Nat):KPoly:=
 kSc 729 (kMl (kMl (kP12 (aSkC b q Y1 Y2 Y3 Y4)) (kP3 ⟨Y1+b,Y2,Y3,Y4⟩)) ⟨3*Y1+4*q+3*b,3*Y2,3*Y3,3*Y4⟩)
def bSkZ2 (Y1 Y2 Y3 Y4:Nat):KPoly:=
 let Z1:=Y1*Y1+Y2*Y2+Y3*Y4+Y4*Y3;let Z2:=Y1*Y2+Y2*Y1+Y3*Y3+Y4*Y4
 let Z3:=Y1*Y3+Y2*Y4+Y3*Y1+Y4*Y2;let Z4:=Y1*Y4+Y2*Y3+Y3*Y2+Y4*Y1
 ⟨Z1 - Z2,Z2 - Z1,Z3 - Z4,Z4 - Z3⟩
def bSkQ5 (b q Y1 Y2 Y3 Y4:Nat) (z2p z3:KPoly):KPoly:=
 let N1:=z3.rp+3*q*z2p.rp;let N2:=z3.rn+3*q*z2p.rn+3*q*q*q;let N3:=z3.ip+3*q*z2p.ip;let N4:=z3.in_+3*q*z2p.in_
 let J1:=3*z2p.rp+6*q*Y1;let J2:=3*z2p.rn+6*q*Y2;let J3:=3*z2p.ip+6*q*Y3;let J4:=3*z2p.in_+6*q*Y4
 let K1:=3*Y1+3*q;let K2:=3*Y2;let K3:=3*Y3;let K4:=3*Y4
 ⟨(N1 - N2)+(J1 - J2)*b+(K1 - K2)*(b*b)+b*b*b,(N2 - N1)+(J2 - J1)*b+(K2 - K1)*(b*b),
  (N3 - N4)+(J3 - J4)*b+(K3 - K4)*(b*b),(N4 - N3)+(J4 - J3)*b+(K4 - K3)*(b*b)⟩
def bSkFromZ2 (b q Y1 Y2 Y3 Y4:Nat) (z2p:KPoly):KPoly:=
 kSc (262144*q) (kP9 (bSkQ5 b q Y1 Y2 Y3 Y4 z2p (kMl z2p ⟨Y1,Y2,Y3,Y4⟩)))
def bSk (b q:Nat) (Y1 Y2 Y3 Y4:Nat):KPoly:=
 bSkFromZ2 b q Y1 Y2 Y3 Y4 (bSkZ2 Y1 Y2 Y3 Y4)
def uBn (x y:Nat):Nat:=if x>=y then (12*x+5*y+11) / 12 else (12*y+5*x+11) / 12
def coeffK (t_:Nat) (ta tb:KPoly) (T1 T2 T3 T4:Nat):KPoly:=
 let prod:=kMl ⟨T2,T1,T4,T3⟩ tb
 ⟨t_*ta.rp+prod.rp,t_*ta.rn+prod.rn,t_*ta.ip+prod.ip,t_*ta.in_+prod.in_⟩
def chkErr (b r:Nat):Nat->Nat->Nat->KPoly->KPoly->Nat
 | 0,_,_,_,_ => 0
 | fuel+1,idx,rP,f,g =>
  let fN:KPoly:=⟨f.rp / b,f.rn / b,f.ip / b,f.in_ / b⟩;let gN:KPoly:=⟨g.rp / b,g.rn / b,g.ip / b,g.in_ / b⟩;let rest:=chkErr b r fuel (idx+1) (rP*r) fN gN
  if idx==1 then rest
  else
   let U1:=f.rp % b;let U2:=f.rn % b;let U3:=f.ip % b;let U4:=f.in_ % b;let V1:=g.rp % b;let V2:=g.rn % b;let V3:=g.ip % b;let V4:=g.in_ % b;let fx:=(U1 - U2)+(U2 - U1);let fy:=(U3 - U4)+(U4 - U3);let gx:=(V1 - V2)+(V2 - V1);let gy:=(V3 - V4)+(V4 - V3);let uf:=uBn fx fy;let ug:=uBn gx gy;let m:=if uf>=ug then uf else ug
   m*rP+rest
def chkIT (r F1 F2 F3 F4 G1 G2 G3 G4 err:Nat):Bool:=
 let px:=(F1+G1 - (F2+G2))+((F2+G2) - (F1+G1));let py:=(F3+G3 - (F4+G4))+((F4+G4) - (F3+G3));let mx:=(F1+G2 - (F2+G1))+((F2+G1) - (F1+G2));let my:=(F3+G4 - (F4+G3))+((F4+G3) - (F3+G4));let P:=px*px+py*py;let M:=mx*mx+my*my;let E:=2*err;let r2:=r*r;let e2:=E*E;let rhs:=M*r2+e2;let pr2:=P*r2
 if pr2<=rhs then false else decide ((pr2 - rhs)*(pr2 - rhs) > 4*r2*e2*M)
def chkIB (b r:Nat) (f g:KPoly):Bool:=
 chkIT r ((f.rp / b) % b) ((f.rn / b) % b) ((f.ip / b) % b) ((f.in_ / b) % b)
  ((g.rp / b) % b) ((g.rn / b) % b) ((g.ip / b) % b) ((g.in_ / b) % b)
  (chkErr b r 29 0 1 f g)
def chkIsoFG (b t_ r:Nat) (A1 A2 A3 A4 B1 B2 B3 B4:Nat) (ta tb:KPoly):Bool:=
 chkIB b r (coeffK t_ ta tb A1 A2 A3 A4) (coeffK t_ ta tb B1 B2 B3 B4)
def chkIso (b q t_ r:Nat) (Y1 Y2 Y3 Y4 A1 A2 A3 A4 B1 B2 B3 B4:Nat):Bool:=
 chkIsoFG b t_ r A1 A2 A3 A4 B1 B2 B3 B4 (aSk b q Y1 Y2 Y3 Y4) (bSk b q Y1 Y2 Y3 Y4)
structure JetN where
 v0:KPoly
 v1:KPoly
 q2:Nat
def kNm (u:KPoly):KPoly:=⟨u.rp - u.rn,u.rn - u.rp,u.ip - u.in_,u.in_ - u.ip⟩
def kSm (u:KPoly):Nat:=u.rp+u.rn+u.ip+u.in_
def jMn (rad:Nat) (u v:JetN):JetN:=
 let w0:=kNm (kMl u.v0 v.v0);let p1:=kMl u.v0 v.v1;let p2:=kMl u.v1 v.v0;let w1:=kNm ⟨p1.rp+p2.rp,p1.rn+p2.rn,p1.ip+p2.ip,p1.in_+p2.in_⟩;let nu0:=kSm u.v0;let nu1:=kSm u.v1;let nv0:=kSm v.v0;let nv1:=kSm v.v1;let q:=nu0*v.q2+nu1*nv1+u.q2*nv0
  +(nu1*v.q2+u.q2*nv1)*rad+u.q2*v.q2*rad*rad
 ⟨w0,w1,q⟩
def jSq (rad:Nat) (u:JetN):JetN:=jMn rad u u
def jP3 (rad:Nat) (u:JetN):JetN:=jMn rad u (jSq rad u)
def jP12From4 (rad:Nat) (u4:JetN):JetN:=jMn rad (jSq rad u4) u4
def jP12 (rad:Nat) (u:JetN):JetN:=jP12From4 rad (jSq rad (jSq rad u))
def jP9 (rad:Nat) (u:JetN):JetN:=jMn rad (jSq rad (jSq rad (jSq rad u))) u
def cpAJ2 (q rad Y1 Y2 Y3 Y4:Nat) (zp z2:KPoly):JetN:=
 let c0:=kNm ⟨z2.rp+6*q*Y1+6*q*q,z2.rn+6*q*Y2,z2.ip+6*q*Y3,z2.in_+6*q*Y4⟩
 let c1:=kNm ⟨2*Y1+6*q,2*Y2,2*Y3,2*Y4⟩
 jMn rad (jMn rad (jP12 rad ⟨c0,c1,1⟩) (jP3 rad ⟨zp,⟨1,0,0,0⟩,0⟩)) ⟨⟨3*Y1+4*q,3*Y2,3*Y3,3*Y4⟩,⟨3,0,0,0⟩,0⟩
def cpAJ (q rad Y1 Y2 Y3 Y4:Nat):JetN:=
 let zp:KPoly:=⟨Y1,Y2,Y3,Y4⟩;cpAJ2 q rad Y1 Y2 Y3 Y4 zp (kNm (kSq zp))
def cpBJ2 (q rad Y1 Y2 Y3 Y4:Nat) (z2 z3:KPoly):JetN:=
 let h0:=kNm ⟨z3.rp+3*q*z2.rp,z3.rn+3*q*z2.rn+3*q*q*q,z3.ip+3*q*z2.ip,z3.in_+3*q*z2.in_⟩
 let h1:=kNm ⟨3*z2.rp+6*q*Y1,3*z2.rn+6*q*Y2,3*z2.ip+6*q*Y3,3*z2.in_+6*q*Y4⟩
 jP9 rad ⟨h0,h1,kSm (kNm ⟨3*Y1+3*q,3*Y2,3*Y3,3*Y4⟩)+rad⟩
def cpBJ (q rad Y1 Y2 Y3 Y4:Nat):JetN:=
 let zp:KPoly:=⟨Y1,Y2,Y3,Y4⟩;let z2:=kNm (kSq zp);cpBJ2 q rad Y1 Y2 Y3 Y4 z2 (kNm (kMl z2 zp))
def cpFin2 (t_ rad A1 A2 A3 A4 a0q b0q q:Nat) (a0v0 a0v1 tb0 tb1:KPoly):Bool:=
 let f0:=kNm ⟨t_*729*a0v0.rp+tb0.rp,t_*729*a0v0.rn+tb0.rn,t_*729*a0v0.ip+tb0.ip,t_*729*a0v0.in_+tb0.in_⟩
 let f1:=kNm ⟨t_*729*a0v1.rp+tb1.rp,t_*729*a0v1.rn+tb1.rn,t_*729*a0v1.ip+tb1.ip,t_*729*a0v1.in_+tb1.in_⟩
 let f2:=t_*(729*a0q)+(A1+A2+A3+A4)*(262144*q*b0q)
 let f1x:=f1.rp+f1.rn;let f1y:=f1.ip+f1.in_;let f1l:=if f1x>=f1y then f1x else f1y
 decide (f1l*rad > kSm f0+f2*rad*rad)
def cpFin (q t_ rad A1 A2 A3 A4:Nat) (a0 b0:JetN):Bool:=
 let nT:KPoly:=⟨A2,A1,A4,A3⟩
 cpFin2 t_ rad A1 A2 A3 A4 a0.q2 b0.q2 q a0.v0 a0.v1 (kMl nT (kSc (262144*q) b0.v0)) (kMl nT (kSc (262144*q) b0.v1))
def cpN (q t_ rad:Nat) (Y1 Y2 Y3 Y4 A1 A2 A3 A4:Nat):Bool:=
 cpFin q t_ rad A1 A2 A3 A4 (cpAJ q rad Y1 Y2 Y3 Y4) (cpBJ q rad Y1 Y2 Y3 Y4)
structure StR where
 br:Int
 bi:Int
 ur:Int
 ui:Int
 r:Nat
def uZ (n:Nat):Int:=if n%2==0 then (n/2:Int) else -((n/2+1:Nat):Int)
def dV:Nat->Nat->Nat×Nat
 | 0,x => (0,x)
 | f+1,x => let r:=x%32;let q:=x/32;if r%2==0 then (r/2,q) else let (w,y):=dV f q;(r/2+16*w,y)
def dD (x:Nat):Int×Nat:=
 let t:=x%4;let x:=x/4;let (w,y):=if t==0 then (0,x) else if t==1 then (x%268435456,x/268435456) else if t==2 then (x%4294967296,x/4294967296) else (x%1099511627776,x/1099511627776)
 (uZ w,y)
def dSt (mode:Nat) (R5:Int) (ar ai zr zi pdr pdi:Int) (pmh:Int):Nat->Nat->List StR
 | 0,_ => []
 | n+1,x =>
 let (zk,x):=dV 8 x;let (ddr,x):=dD x;let (ddi,x):=dD x;let (zdm,x):=dV 8 x;let db:=uZ zk*256;let (br,bi):=if mode==0 then (ar,ai+db) else if mode==1 then (ar+db,ai) else if ar != R5 then (ar+db,ai) else (ar,ai+db);let dr:=pdr+ddr;let di:=pdi+ddi;let ur:=zr+dr;let ui:=zi+di;let mh:=pmh+uZ zdm
 ⟨br,bi,ur,ui,2*(mh.toNat*33554432)+200⟩::dSt mode R5 br bi ur ui dr di mh n x
def csF (b q t_ rad zM tM:Nat) (ar ai zr zi:Int) (s:StR):Bool:=
 let mr:=(zr+s.ur) / 2;let mi:=(zi+s.ui) / 2;let (Y1,Y2):=spI mr;let (Y3,Y4):=spI mi;let (W1,W2):=spI s.ur;let (W3,W4):=spI s.ui;let (A1,A2):=spI ar;let (A3,A4):=spI ai;let (B1,B2):=spI s.br;let (B3,B4):=spI s.bi;let dzr:=zr - mr;let dzi:=zi - mi;let dur:=s.ur - mr;let dui:=s.ui - mi
 Nat.ble (Y1+Y2+Y3+Y4) zM&&
 Nat.ble (A1+A2+A3+A4) tM&&
 Nat.ble (B1+B2+B3+B4) tM&&
 Nat.blt rad s.r&&
 decide (dzr*dzr+dzi*dzi < ((s.r - rad:Nat):Int)*((s.r - rad:Nat):Int))&&
 decide (dur*dur+dui*dui < ((s.r - rad:Nat):Int)*((s.r - rad:Nat):Int))&&
 chkIso b q t_ s.r Y1 Y2 Y3 Y4 A1 A2 A3 A4 B1 B2 B3 B4&&
 cpN q t_ rad W1 W2 W3 W4 B1 B2 B3 B4
def ccF (b q t_ rad zM tM:Nat) (ar ai zr zi:Int):List StR->Int->Int->Int->Int->Bool
 | [],er,ei,ezr,ezi => ar==er&&ai==ei&&zr==ezr&&zi==ezi
 | s :: ss,er,ei,ezr,ezi =>
  csF b q t_ rad zM tM ar ai zr zi s&&
  ccF b q t_ rad zM tM s.br s.bi s.ur s.ui ss er ei ezr ezi
def cclF (b q t_ rad zM tM:Nat) (ar ai er ei:Int):List (Int×Int×Int×Int×List StR)-> Bool
 | [] => true
 | (zr,zi,ezr,ezi,ss) :: rest =>
  ccF b q t_ rad zM tM ar ai zr zi ss er ei ezr ezi&&
  cclF b q t_ rad zM tM ar ai er ei rest
def dLs (mode:Nat) (R5 ar ai:Int) (xs:List (Int×Int×Int×Int×Nat×Nat)):List (Int×Int×Int×Int×List StR):=xs.map fun (zr,zi,ezr,ezi,n,x) => (zr,zi,ezr,ezi,dSt mode R5 ar ai zr zi 0 0 0 n x)
def cfPts (q t_ rad zM:Nat) (ar ai:Int):List (Int×Int)-> Bool
 | [] => true
 | (zr,zi) :: rest =>
  let (Y1,Y2):=spI zr;let (Y3,Y4):=spI zi;let (A1,A2):=spI ar;let (A3,A4):=spI ai
  Nat.ble (Y1+Y2+Y3+Y4) zM&&
  cpN q t_ rad Y1 Y2 Y3 Y4 A1 A2 A3 A4&&
  cfPts q t_ rad zM ar ai rest
def checkSep (mD:Int):List (Int×Int)-> Bool
 | [] => true
 | (xr,xi) :: rest =>
  rest.all (fun (yr,yi) => (xr - yr)*(xr - yr)+(xi - yi)*(xi - yi) > mD)&&
  checkSep mD rest
def cCj (pts:List (Int×Int)) (perm:List Nat):Bool:=
 pts.length==28&&perm.length==28&&
 (List.range 28).all fun i =>
  let j:=perm.getD i 28;let p:=pts.getD i (0,0);let q:=pts.getD j (1,1)
  j < 28&&perm.getD j 28==i&&q.1==p.1&&q.2== -p.2
def oHS (y x1 x2:Int) (s:StR):Bool:=s.bi==y&&decide (x1<=s.br)&&decide (s.br<=x2)
def oVS (x y1 y2:Int) (s:StR):Bool:=s.br==x&&decide (y1<=s.bi)&&decide (s.bi<=y2)
def cLS (cr ci:Int) (p1 p2:StR->Bool):List StR->Bool
 | [] => false
 | s :: rest =>
  if s.br==cr&&s.bi==ci then
   p1 s&&rest.all p2&& !rest.isEmpty
  else
   p1 s&&cLS cr ci p1 p2 rest
abbrev CL:=List (Int×Int×Int×Int×List StR)
def ccl:=cclF B13 Q38 T16 mS ZMx TMx
lemma cfCat {q t_ rad zM:Nat} {ar ai:Int} {xs ys:List (Int×Int)} (hx:cfPts q t_ rad zM ar ai xs=true) (hy:cfPts q t_ rad zM ar ai ys=true):cfPts q t_ rad zM ar ai (xs++ys)=true:=by induction xs with | nil => exact hy | cons x rest ih => rcases x with ⟨zr,zi⟩;simp only [List.cons_append,cfPts,Bool.and_eq_true] at hx ⊢;exact ⟨hx.1,ih hx.2⟩
lemma ccCat {b q t_ rad zM tM:Nat} {a1 a2 z1 z2 b1 b2 u1 u2 c1 c2 w1 w2:Int} {l1 l2:List StR} (h1:ccF b q t_ rad zM tM a1 a2 z1 z2 l1 b1 b2 u1 u2=true) (h2:ccF b q t_ rad zM tM b1 b2 u1 u2 l2 c1 c2 w1 w2=true):ccF b q t_ rad zM tM a1 a2 z1 z2 (l1++l2) c1 c2 w1 w2=true:=by induction l1 generalizing a1 a2 z1 z2 with | nil => simp only [ccF,Bool.and_eq_true,beq_iff_eq] at h1;rcases h1 with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩;exact h2 | cons s rest ih => simp only [List.cons_append,ccF,Bool.and_eq_true] at h1 ⊢;exact ⟨h1.1,ih h1.2⟩
lemma cclCat {b q t_ rad zM tM:Nat} {ar ai er ei:Int} {xs ys:CL} (hx:cclF b q t_ rad zM tM ar ai er ei xs=true) (hy:cclF b q t_ rad zM tM ar ai er ei ys=true):cclF b q t_ rad zM tM ar ai er ei (xs++ys)=true:=by induction xs with | nil => exact hy | cons _ _ ih => simp only [List.cons_append,cclF,Bool.and_eq_true] at hx ⊢;exact ⟨hx.1,ih hx.2⟩
lemma cclOne {b q t_ rad zM tM:Nat} {ar ai er ei zr zi ezr ezi:Int} {ss:List StR} (h:ccF b q t_ rad zM tM ar ai zr zi ss er ei ezr ezi=true):cclF b q t_ rad zM tM ar ai er ei [(zr,zi,ezr,ezi,ss)]=true:=by simp [cclF,h]
def bP0:List (Int×Int):=[((Int.ofNat 3506411516654),(Int.ofNat 8752122221167)),((Int.ofNat 3506411516654),(Int.negSucc 8752122221166)),((Int.negSucc 118051234521),(Int.ofNat 1291746525599)),((Int.negSucc 118051234521),(Int.negSucc 1291746525598)),((Int.negSucc 487992185857),(Int.ofNat 426654780972)),((Int.negSucc 487992185857),(Int.negSucc 426654780971)),((Int.negSucc 857245982759),(Int.ofNat 39626615132)),((Int.negSucc 857245982759),(Int.negSucc 39626615131)),((Int.negSucc 833536084664),(Int.ofNat 124462620849)),((Int.negSucc 833536084664),(Int.negSucc 124462620848)),((Int.negSucc 764042455170),(Int.ofNat 229526657012)),((Int.negSucc 764042455170),(Int.negSucc 229526657011)),((Int.ofNat 11367804331),(Int.ofNat 12771009279)),((Int.ofNat 11367804331),(Int.negSucc 12771009278))]
def bP1:List (Int×Int):=[((Int.negSucc 341256121061),(Int.ofNat 191806302814)),((Int.negSucc 341256121061),(Int.negSucc 191806302813)),((Int.negSucc 401205864749),(Int.ofNat 22833304758)),((Int.negSucc 401205864749),(Int.negSucc 22833304757)),((Int.negSucc 371950069015),(Int.ofNat 11219957715)),((Int.negSucc 371950069015),(Int.negSucc 11219957714)),((Int.negSucc 367172010933),(Int.ofNat 6595709069)),((Int.negSucc 367172010933),(Int.negSucc 6595709068)),((Int.negSucc 365619563390),(Int.ofNat 3188556831)),((Int.negSucc 365619563390),(Int.negSucc 3188556830)),((Int.negSucc 33472996941),(Int.ofNat 0)),((Int.negSucc 137647688058),(Int.ofNat 0)),((Int.negSucc 365511238915),(Int.ofNat 0)),((Int.negSucc 366424038683),(Int.ofNat 0))]
def bP:List (Int×Int):=bP0++bP1
private def okF_bP0:PLift (cfPts Q38 T16 mS ZMx (Int.ofNat 32768) (Int.ofNat 0) bP0=true):=⟨by decide +kernel⟩
private def okF_bP1:PLift (cfPts Q38 T16 mS ZMx (Int.ofNat 32768) (Int.ofNat 0) bP1=true):=⟨by decide +kernel⟩
def nP0:List (Int×Int):=[((Int.negSucc 26800298655103),(Int.ofNat 0)),((Int.ofNat 440575103563),(Int.negSucc 2283744918632)),((Int.ofNat 440575103563),(Int.ofNat 2283744918633)),((Int.negSucc 320056083402),(Int.negSucc 796678435120)),((Int.negSucc 320056083402),(Int.ofNat 796678435121)),((Int.negSucc 683934714559),(Int.negSucc 298627237100)),((Int.negSucc 848974431673),(Int.ofNat 80603016795)),((Int.negSucc 859856504165),(Int.ofNat 0)),((Int.negSucc 807631088894),(Int.ofNat 173165221453)),((Int.negSucc 848974431673),(Int.negSucc 80603016794)),((Int.negSucc 683934714559),(Int.ofNat 298627237101)),((Int.negSucc 807631088894),(Int.negSucc 173165221452)),((Int.negSucc 4258704311),(Int.ofNat 21521054255)),((Int.ofNat 15847897921),(Int.ofNat 0))]
def nP1:List (Int×Int):=[((Int.negSucc 414669125886),(Int.ofNat 86072475201)),((Int.negSucc 192639118806),(Int.negSucc 123549389578)),((Int.negSucc 378413309037),(Int.ofNat 14435404544)),((Int.negSucc 414669125886),(Int.negSucc 86072475200)),((Int.negSucc 368879545660),(Int.ofNat 8684227922)),((Int.negSucc 378413309037),(Int.negSucc 14435404543)),((Int.negSucc 366174208000),(Int.ofNat 4799869884)),((Int.negSucc 368879545660),(Int.negSucc 8684227921)),((Int.negSucc 365405431582),(Int.ofNat 1669026044)),((Int.negSucc 366174208000),(Int.negSucc 4799869883)),((Int.negSucc 4258704311),(Int.negSucc 21521054254)),((Int.negSucc 192639118806),(Int.ofNat 123549389579)),((Int.negSucc 365405431582),(Int.negSucc 1669026043)),((Int.negSucc 366557309031),(Int.ofNat 0))]
def nP:List (Int×Int):=nP0++nP1
private def okF_nP0:PLift (cfPts Q38 T16 mS ZMx (Int.negSucc 32767) (Int.ofNat 0) nP0=true):=⟨by decide +kernel⟩
private def okF_nP1:PLift (cfPts Q38 T16 mS ZMx (Int.negSucc 32767) (Int.ofNat 0) nP1=true):=⟨by decide +kernel⟩
def qP0:List (Int×Int):=[((Int.ofNat 34324457239306),(Int.ofNat 0)),((Int.ofNat 4967655040897),(Int.ofNat 0)),((Int.ofNat 84408799716),(Int.ofNat 1166767776031)),((Int.ofNat 84408799716),(Int.negSucc 1166767776030)),((Int.negSucc 285333574409),(Int.ofNat 346910493438)),((Int.negSucc 469873874807),(Int.negSucc 244901258452)),((Int.negSucc 843584617947),(Int.ofNat 37700873772)),((Int.negSucc 843584617947),(Int.negSucc 37700873771)),((Int.negSucc 818120325790),(Int.ofNat 117241699870)),((Int.negSucc 818120325790),(Int.negSucc 117241699869)),((Int.negSucc 744605128998),(Int.ofNat 209092735610)),((Int.negSucc 744605128998),(Int.negSucc 209092735609)),((Int.ofNat 16180843025),(Int.ofNat 16181370536)),((Int.ofNat 16180843025),(Int.negSucc 16181370535))]
def qP1:List (Int×Int):=[((Int.negSucc 469873874807),(Int.ofNat 244901258453)),((Int.negSucc 285333574409),(Int.negSucc 346910493437)),((Int.negSucc 393957160068),(Int.ofNat 0)),((Int.negSucc 432613145651),(Int.ofNat 0)),((Int.negSucc 372756882433),(Int.ofNat 9734107942)),((Int.negSucc 372756882433),(Int.negSucc 9734107941)),((Int.negSucc 367801407026),(Int.ofNat 6130159848)),((Int.negSucc 367801407026),(Int.negSucc 6130159847)),((Int.negSucc 366140412986),(Int.ofNat 3051118942)),((Int.negSucc 366140412986),(Int.negSucc 3051118941)),((Int.negSucc 66633849794),(Int.negSucc 39685146128)),((Int.negSucc 66633849794),(Int.ofNat 39685146129)),((Int.negSucc 366258077224),(Int.negSucc 314759650)),((Int.negSucc 366258077224),(Int.ofNat 314759651))]
def qP:List (Int×Int):=qP0++qP1
private def okF_qP0:PLift (cfPts Q38 T16 mS ZMx (Int.ofNat 98304) (Int.ofNat 0) qP0=true):=⟨by decide +kernel⟩
private def okF_qP1:PLift (cfPts Q38 T16 mS ZMx (Int.ofNat 98304) (Int.ofNat 0) qP1=true):=⟨by decide +kernel⟩
def tP:List (Int×Int):=[((Int.ofNat 3686376847436),(Int.ofNat 20142557779106)),((Int.ofNat 3078621061529),(Int.negSucc 4163829081374)),((Int.ofNat 46859666629),(Int.ofNat 1420282554652)),((Int.negSucc 124586393109),(Int.negSucc 1116250730052)),((Int.negSucc 386408510356),(Int.ofNat 493518518605)),((Int.negSucc 544505193294),(Int.negSucc 343959495338)),((Int.negSucc 851320251526),(Int.ofNat 48938032009)),((Int.negSucc 854041672084),(Int.negSucc 29209194926)),((Int.negSucc 823095710838),(Int.ofNat 133569077062)),((Int.negSucc 833321931068),(Int.negSucc 111175930144)),((Int.negSucc 741809748677),(Int.ofNat 237924720702)),((Int.negSucc 770973338977),(Int.negSucc 209014929886)),((Int.ofNat 9968887426),(Int.ofNat 16968160059)),((Int.ofNat 14803119272),(Int.negSucc 10486049159)),((Int.negSucc 399027068672),(Int.ofNat 173216178099)),((Int.negSucc 277347960813),(Int.negSucc 214863471567)),((Int.negSucc 392010453940),(Int.ofNat 14568333892)),((Int.negSucc 417455544310),(Int.negSucc 31754905838)),((Int.negSucc 371268144331),(Int.ofNat 10140570238)),((Int.negSucc 373407771408),(Int.negSucc 11388243565)),((Int.negSucc 367071054749),(Int.ofNat 5998120692)),((Int.negSucc 367731994267),(Int.negSucc 6921175786)),((Int.negSucc 365702098647),(Int.ofNat 2771020902)),((Int.negSucc 365896035683),(Int.negSucc 3527392632)),((Int.negSucc 31849350709),(Int.negSucc 18601111777)),((Int.negSucc 129318575892),(Int.ofNat 45017643426)),((Int.negSucc 365668532461),(Int.negSucc 506699540)),((Int.negSucc 366452711346),(Int.ofNat 90413159))]
def cH:List Nat:=[1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22,24,25,26,27]
def cN:List Nat:=[0,2,1,4,3,10,9,7,11,6,5,8,24,13,17,25,19,14,21,16,23,18,26,20,12,15,22,27]
def cQ:List Nat:=[0,1,3,2,15,14,7,6,9,8,11,10,13,12,5,4,16,17,19,18,21,20,23,22,25,24,27,26]
private def okF_rest:PLift (checkSep (4*mS*mS) bP=true/\checkSep (4*mS*mS) nP=true/\checkSep (4*mS*mS) qP=true/\cCj bP cH=true/\cCj nP cN=true/\cCj qP cQ=true):=⟨by decide +kernel⟩
theorem okF:cfPts Q38 T16 mS ZMx (32768) 0 bP=true /\ cfPts Q38 T16 mS ZMx (-32768) 0 nP=true /\ cfPts Q38 T16 mS ZMx (98304) 0 qP=true /\ checkSep (4*mS*mS) bP=true/\checkSep (4*mS*mS) nP=true/\checkSep (4*mS*mS) qP=true /\ cCj bP cH=true/\cCj nP cN=true/\cCj qP cQ=true:=⟨cfCat okF_bP0.down okF_bP1.down,cfCat okF_nP0.down okF_nP1.down,cfCat okF_qP0.down okF_qP1.down,okF_rest.down⟩
def ss_top_0_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 3506411516654) (Int.ofNat 8752122221167) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x70ee5a21b22c4869748209dd4a68a458571b2938777299b5160549fa4104ef1a0dd22be577f49c3bd0ed488aef0ded208277b10eb115c768aa4e1deea7a9456ba88a90413bdf438c8ac9e47d270ef798c322aedbc548209ded56bd4555f8de93877a846611536db7a471f239c9739e75809efc346964
private def ok_ss_top_0_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 3506411516654) (Int.ofNat 8752122221167) ss_top_0_0 (Int.ofNat 32768) (Int.ofNat 3072) (Int.ofNat 3536925720916) (Int.ofNat 9529826322159)=true):=⟨by decide +kernel⟩
def ss_top_0_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 3072) (Int.ofNat 3536925720916) (Int.ofNat 9529826322159) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x3873cd354516369a9a4104e861d3322c7ef8d49c3a47ea8a8b2348a5270e9d3c3e22c97a1949c3a9f7db48b2799bd2082758f0d851650b1da4e1d76815b45941156938761fd13d164de79a4104ecc0c0322c9325349c3b4dd1288b21a09d208276d18945163aee7a4777a3f63db67fd808ea7321c64
private def ok_ss_top_0_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 3072) (Int.ofNat 3536925720916) (Int.ofNat 9529826322159) ss_top_0_1 (Int.ofNat 32768) (Int.ofNat 6144) (Int.ofNat 3564103617993) (Int.ofNat 10379256005813)=true):=⟨by decide +kernel⟩
def ss_top_0_2:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 6144) (Int.ofNat 3564103617993) (Int.ofNat 10379256005813) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x60db9d03122a999bb49c3731faee8ab4304d270ddebb81a2b053db49c37c20b888acdbec5270e01d14a22b65e3149c384a8cc28ae477dd270e22f51b22bbadb349c38cb0e7c8af83045208272105b191601be1a4e1ca1924445845f1a93872f7cd31161f918a484fa44e34d77c5fdf38dff44
private def ok_ss_top_0_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 6144) (Int.ofNat 3564103617993) (Int.ofNat 10379256005813) ss_top_0_2 (Int.ofNat 32768) (Int.ofNat 9216) (Int.ofNat 3587945844015) (Int.ofNat 11298252124128)=true):=⟨by decide +kernel⟩
def ss_top_0_3:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 9216) (Int.ofNat 3587945844015) (Int.ofNat 11298252124128) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x3865e20c0513aa897a4c19a644f244f4a41a938674df43113f9ccea4c1a0023d745080cde93868b0c7851445b8aa4c1a579fa8451a944e9386a09968d148df17a4e1aac7c4a452c237e9306b57705d14d21b1a4e1afe7d7b453ca34a9386c9963ed1511d8aa4925a4a260f59a1edab927344
private def ok_ss_top_0_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 9216) (Int.ofNat 3587945844015) (Int.ofNat 11298252124128) ss_top_0_3 (Int.ofNat 32768) (Int.ofNat 12288) (Int.ofNat 3608597608272) (Int.ofNat 12283115136933)=true):=⟨by decide +kernel⟩
def ss_top_0_4:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 12288) (Int.ofNat 3608597608272) (Int.ofNat 12283115136933) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x305cce8e85119bcbda4a1765b125447285669305e5e209511f8103a4c17c9223e44896cae9305fe9e3bd1252f38a4c182b8593449ff23a930617105cd12ac28ea4e188ca5b644b6026693062f2adb1130360da4c18ec4b8f44cb88ea930646dfc091358482a497524f11b78f51de6db3f744
private def ok_ss_top_0_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 12288) (Int.ofNat 3608597608272) (Int.ofNat 12283115136933) ss_top_0_4 (Int.ofNat 32768) (Int.ofNat 15360) (Int.ofNat 3626308901657) (Int.ofNat 13329022558801)=true):=⟨by decide +kernel⟩
def ss_top_0_5:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 15360) (Int.ofNat 3626308901657) (Int.ofNat 13329022558801) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x28534b33d50f64326a4c1505a55b43e4ecb692854e2267d0fc3411a4a156b750043fcb5ae93056798a6910226d0a4a15d14d5a44147f4e9305810c05d1081801a4a16370578442c3b8e93059a7201110e0401a4a169c72204443db729305b3bf829113e6f5a4a3d25394f29219d0a09a3044
private def ok_ss_top_0_5:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 15360) (Int.ofNat 3626308901657) (Int.ofNat 13329022558801) ss_top_0_5 (Int.ofNat 32768) (Int.ofNat 18432) (Int.ofNat 3641390560367) (Int.ofNat 14430490559090)=true):=⟨by decide +kernel⟩
def ss_top_0_6:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 18432) (Int.ofNat 3641390560367) (Int.ofNat 14430490559090) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2849e913790d3639da4a12ab50204358dd9a9204b7254ad0d90fbaa4a130e10f2436fb16e9284cff01090decd0ea4a13719fc74386c63e9284e8eb01d0e49997a4a13d5e165439e138a9285020f0a50ea731fa4a143ab86343b5900692851b548590f05732a4a7da57a764e0c1c4751e9f44
private def ok_ss_top_0_6:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 18432) (Int.ofNat 3641390560367) (Int.ofNat 14430490559090) ss_top_0_6 (Int.ofNat 32768) (Int.ofNat 21504) (Int.ofNat 3654175488134) (Int.ofNat 15581795984551)=true):=⟨by decide +kernel⟩
def ss_top_0_7:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 21504) (Int.ofNat 3654175488134) (Int.ofNat 15581795984551) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x20410c15790b31c3ba4810709a6342d6af1e920427a10fd0b841bba4810ccc14f42eb780a92043ed3f710bd8082a4a112a2e0a4300a45a920456567a90c2d7a3a481188d16c4316300a92846e249810c84610a4811e89a79432c167692848639d3d0cdca87a4b36a5b483876d9b9f1277e44
private def ok_ss_top_0_7:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 21504) (Int.ofNat 3654175488134) (Int.ofNat 15581795984551) ss_top_0_7 (Int.ofNat 32768) (Int.ofNat 24576) (Int.ofNat 3664989847576) (Int.ofNat 16777308870681)=true):=⟨by decide +kernel⟩
def ss_top_0_8:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 24576) (Int.ofNat 3664989847576) (Int.ofNat 16777308870681) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2038eeb0510967024a460e64eb5e4262b6ca9203a3a2ec509af246a480eb88c7c4274f7769183b8bb46d09f906fa480f0dacda4287a7ea9203ce32bb90a44a71a480f644676429ac7429203e4079f90a92006a480fbc51fd42ae54269203fa37f250ae10cba4b6c25e7c121c69b0fd890a44
private def ok_ss_top_0_8:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 24576) (Int.ofNat 3664989847576) (Int.ofNat 16777308870681) ss_top_0_8 (Int.ofNat 32768) (Int.ofNat 27648) (Int.ofNat 3674134954393) (Int.ofNat 18011720325100)=true):=⟨by decide +kernel⟩
def ss_top_0_9:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 27648) (Int.ofNat 3674134954393) (Int.ofNat 18011720325100) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1831aadeed07daf35a460c8f565041fe64e691832d15f310818a10a460cd9bc53420e070e91833fe0ff50858059a480d25aed3421e17769183530f34d0899254a460d732df0422e971a920366a083108dc033a460dc238f8423f869a92037a949fd0920a1ea4c16a614b08029da972c4e544
private def ok_ss_top_0_9:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 27648) (Int.ofNat 3674134954393) (Int.ofNat 18011720325100) ss_top_0_9 (Int.ofNat 32768) (Int.ofNat 30720) (Int.ofNat 3681878155320) (Int.ofNat 19280175012484)=true):=⟨by decide +kernel⟩
def ss_top_0_10:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 30720) (Int.ofNat 3681878155320) (Int.ofNat 19280175012484) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 8 0x182d4e369906f4f50a460b751ec841c411a69182e5c4139072bfeea460bb962a641d207ce9182f7058e90764a83a460bff2b6741e066ae918308a8a19079ef79a4c3e263bef12719a322ba5944
private def ok_ss_top_0_10:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 30720) (Int.ofNat 3681878155320) (Int.ofNat 19280175012484) ss_top_0_10 (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3686376847436) (Int.ofNat 20142557779106)=true):=⟨by decide +kernel⟩
def ch_top_r0:CL:=[((Int.ofNat 3506411516654),(Int.ofNat 8752122221167),(Int.ofNat 3686376847436),(Int.ofNat 20142557779106),ss_top_0_0++ss_top_0_1++ss_top_0_2++ss_top_0_3++ss_top_0_4++ss_top_0_5++ss_top_0_6++ss_top_0_7++ss_top_0_8++ss_top_0_9++ss_top_0_10)]
theorem ok_ch_top_r0:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r0=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ok_ss_top_0_0.down) ok_ss_top_0_1.down) ok_ss_top_0_2.down) ok_ss_top_0_3.down) ok_ss_top_0_4.down) ok_ss_top_0_5.down) ok_ss_top_0_6.down) ok_ss_top_0_7.down) ok_ss_top_0_8.down) ok_ss_top_0_9.down) ok_ss_top_0_10.down)
def ss_top_1_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 3506411516654) (Int.negSucc 8752122221166) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x3c7559ba4b1311108a4d1d6a2ab2c4d2480a93475f25fd7137f6e3a4f1d8db25ec4ecfc6a9347675d8ef13e6a13a4d1dabe021c505dd1e93c76e3b3e7144663da4d1dc499f4c51cd9f293c773b9273149e798a4d1dd7cac4c531e4d6934777d2a6714eeaf5a471723951de140980a04d70f3e4
private def ok_ss_top_1_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 3506411516654) (Int.negSucc 8752122221166) ss_top_1_0 (Int.ofNat 32768) (Int.ofNat 3072) (Int.ofNat 3472728914586) (Int.negSucc 8046486614008)=true):=⟨by decide +kernel⟩
def ss_top_1_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 3072) (Int.ofNat 3472728914586) (Int.negSucc 8046486614008) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x34702a9c770ff7612a4d1c2c8143c4103e5693c71353e8b1089633a4d1c6d0b83c434244e934722eb973111674ca4d1ca931d2c456c03a93473163ebf119e283a4d1ce0c202c477f75693473eb0c0b1220144a4f1d138d27c497b01693474ac6c83129bd61a463f233c47988f980af448876e4
private def ok_ss_top_1_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 3072) (Int.ofNat 3472728914586) (Int.negSucc 8046486614008) ss_top_1_1 (Int.ofNat 32768) (Int.ofNat 6144) (Int.ofNat 3436213136597) (Int.negSucc 7411387217264)=true):=⟨by decide +kernel⟩
def ss_top_1_2:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 6144) (Int.ofNat 3436213136597) (Int.negSucc 7411387217264) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2c68b43b1b0c3d1e2a4d1a593f07c324176a92c6a12f23b0ce3222a4d1aaf7f97c34d57169346b6601970d86fd1a4b1b02b747c375fd669346cac72530e28366a4d1b52a8b2c39dec1a9346de550770ec654da4d1b9f175cc3c505169346f0fac670f60e00a456ca2e68c1e5dd80bc291a5fe4
private def ok_ss_top_1_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 6144) (Int.ofNat 3436213136597) (Int.negSucc 7411387217264) ss_top_1_2 (Int.ofNat 32768) (Int.ofNat 9216) (Int.ofNat 3397338076023) (Int.negSucc 6843593726183)=true):=⟨by decide +kernel⟩
def ss_top_1_3:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 9216) (Int.ofNat 3397338076023) (Int.negSucc 6843593726183) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2c5fbd33ff0845345a4b1821876dc226775692c614da8c308eeb23a4b1884edfdc250e9b292c62d82e270998adda4d18e6bb63c27b6e8e92c645bd84f0a42be9a4b1946b404c2a5eb3692c65d7b68b0aec77aa4d19a49b38c2d0440692c674ad46f0b9568aa451c2295cfda1a980c669b355e4
private def ok_ss_top_1_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 9216) (Int.ofNat 3397338076023) (Int.negSucc 6843593726183) ss_top_1_3 (Int.ofNat 32768) (Int.ofNat 12288) (Int.ofNat 3356666963449) (Int.negSucc 6338544316989)=true):=⟨by decide +kernel⟩
def ss_top_1_4:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 12288) (Int.ofNat 3356666963449) (Int.negSucc 6338544316989) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x24560e3a0b046b04ea4915b7d932c12e8de692c57b06803050a144a4916204b2fc156a4a292c59519b6f05aba97a49168866f8c17f53ea92c5af11577064f7bca4b16effbb9c1a888e292c5c8e0e6f06f53cca491756d66dc1d22f2692c5e27b603079c984a444f224b6c72b3d80cdbc1285e4
private def ok_ss_top_1_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 12288) (Int.ofNat 3356666963449) (Int.negSucc 6338544316989) ss_top_1_4 (Int.ofNat 32768) (Int.ofNat 15360) (Int.ofNat 3314795035742) (Int.negSucc 5890809876748)=true):=⟨by decide +kernel⟩
def ss_top_1_5:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 15360) (Int.ofNat 3314795035742) (Int.negSucc 5890809876748) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x838a9067eb829d0e09410f1b446353035594e2821e42f4856e02c0dca5043c9f0410fc02946dea08b970b8d11815d5c8d41a7d0e60962896c069e79e11f4489bd8458602fbbf7486e8c3dc54aa6b701a64fa0c8c847d058e7a1c255f316a08fa3f2472585d4895541274e6ad4e70e07ad2a8814a40afff783181a4788338e8
private def ok_ss_top_1_5:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 15360) (Int.ofNat 3314795035742) (Int.negSucc 5890809876748) ss_top_1_5 (Int.ofNat 32768) (Int.ofNat 20992) (Int.ofNat 3236779036851) (Int.negSucc 5199450972366)=true):=⟨by decide +kernel⟩
def ss_top_1_6:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 20992) (Int.ofNat 3236779036851) (Int.negSucc 5199450972366) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x29b498a865c5b698bca0536bb426998add8fc140aedc883b43148c8772815dc38487c6269c974502bb9c58b1ac48008b0a05b7641d3118850e56940b6f20a4ca70f3309d2816def53490e1b675ce502fbf58466ac308e47ca05f8197fefb85414c0140bf0915878308d0b0928645233b21eede981a68e737fe8
private def ok_ss_top_1_6:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 20992) (Int.ofNat 3236779036851) (Int.negSucc 5199450972366) ss_top_1_6 (Int.ofNat 32768) (Int.ofNat 27136) (Int.ofNat 3152674298374) (Int.negSucc 4601488752570)=true):=⟨by decide +kernel⟩
def ss_top_1_7:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 27136) (Int.ofNat 3152674298374) (Int.negSucc 4601488752570) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 11 0x4750ee148d8fd36749408ea5c68c171f179ab2812d5392fcfe3cfa9885023ab795580c775dee8a04b590d30f78e92e049409eb668ea771c67b392812d75a25efe3739d945027afd4da06c6b14168a04f61f7e08d8cefcca940a6c8a65c3f18ec44728516228b59dcdf98199d8cbb3e8
private def ok_ss_top_1_7:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 27136) (Int.ofNat 3152674298374) (Int.negSucc 4601488752570) ss_top_1_7 (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3078621061529) (Int.negSucc 4163829081374)=true):=⟨by decide +kernel⟩
def ch_top_r1:CL:=[((Int.ofNat 3506411516654),(Int.negSucc 8752122221166),(Int.ofNat 3078621061529),(Int.negSucc 4163829081374),ss_top_1_0++ss_top_1_1++ss_top_1_2++ss_top_1_3++ss_top_1_4++ss_top_1_5++ss_top_1_6++ss_top_1_7)]
theorem ok_ch_top_r1:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r1=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ok_ss_top_1_0.down) ok_ss_top_1_1.down) ok_ss_top_1_2.down) ok_ss_top_1_3.down) ok_ss_top_1_4.down) ok_ss_top_1_5.down) ok_ss_top_1_6.down) ok_ss_top_1_7.down)
def ss_top_2_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 118051234521) (Int.ofNat 1291746525599) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1cade8d8bb437a4ec220a9670c302611736fa884172db0cfdbc36eb2c05082a5b82fc1b8992b670a104cb3bcc97f18d7d0464209958e0f1463d46a88c84112835f640c9136fd9d08204875853594ca4eb3210487cf203532e32ce7a42090cb13f6f663cf8d4c841412e7996ecd1fd7c350822aa417689bd99b02f09d36c4c41
private def ok_ss_top_2_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 118051234521) (Int.ofNat 1291746525599) ss_top_2_0 (Int.ofNat 32768) (Int.ofNat 24576) (Int.ofNat 98163505) (Int.ofNat 1404791572625)=true):=⟨by decide +kernel⟩
def ss_top_2_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 24576) (Int.ofNat 98163505) (Int.ofNat 1404791572625) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 4 0x1c8a83643b087993abc20b928c594a6c25abbb441927760083ccb5da4e88227f408fd13c0a30580adc65cc41
private def ok_ss_top_2_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 24576) (Int.ofNat 98163505) (Int.ofNat 1404791572625) ss_top_2_1 (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 46859666629) (Int.ofNat 1420282554652)=true):=⟨by decide +kernel⟩
def ch_top_r2:CL:=[((Int.negSucc 118051234521),(Int.ofNat 1291746525599),(Int.ofNat 46859666629),(Int.ofNat 1420282554652),ss_top_2_0++ss_top_2_1)]
theorem ok_ch_top_r2:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r2=true:=cclOne (ccCat (ok_ss_top_2_0.down) ok_ss_top_2_1.down)
def ss_top_3_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 118051234521) (Int.negSucc 1291746525598) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2469f3bf7313528831420d8d44549b62dc7d34e841b1a155fd0c6b1f2841083a320a147f8f76e5952106c5ce91bbb233bb5b4420c8a4dd7cde4f18dcf0841b11180419caec076f908321955691b97b7096e21065d7ff606b288ba59420c8abc4d856987216e841553b6e6e2d7a9965d08229f417c9454ed30284ebd7cfc41
private def ok_ss_top_3_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 118051234521) (Int.negSucc 1291746525598) ss_top_3_0 (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 133589233464) (Int.negSucc 1150935311199)=true):=⟨by decide +kernel⟩
def ss_top_3_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 133589233464) (Int.negSucc 1150935311199) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 4 0x245d7649770896eb1d420d8c35a02fe1584044684191956d114c350768c108221e4114f2a76f3e95df998841
private def ok_ss_top_3_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 133589233464) (Int.negSucc 1150935311199) ss_top_3_1 (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 124586393109) (Int.negSucc 1116250730052)=true):=⟨by decide +kernel⟩
def ch_top_r3:CL:=[((Int.negSucc 118051234521),(Int.negSucc 1291746525598),(Int.negSucc 124586393109),(Int.negSucc 1116250730052),ss_top_3_0++ss_top_3_1)]
theorem ok_ch_top_r3:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r3=true:=cclOne (ccCat (ok_ss_top_3_0.down) ok_ss_top_3_1.down)
def ss_top_4_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 487992185857) (Int.ofNat 426654780972) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x795a64946ea2b59801d5f46152505f6860270d2a1b4ba313c1801ad6a36d3824e6a60065181c5506dc4c18017849f754b28d366005654f115517dc2180137baded5d402de60444f2e49596c4241800eddff6d6d9979460031977735d38ca3183b202b9725d6d80ac92a11270
private def ok_ss_top_4_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 487992185857) (Int.ofNat 426654780972) ss_top_4_0 (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 450166380798) (Int.ofNat 459041231252)=true):=⟨by decide +kernel⟩
def ss_top_4_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 450166380798) (Int.ofNat 459041231252) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x76686dd4d4f1b8d809e414a05312c14d6027b60ac94b2818bd809f5b98fd27955736007f20f554882087d80a01a9c1d1bf7699602813c84b4558e36d80a062309d0e4eed16008140f1b41af893580a015dbcd0147b6a6007ebf9bf426e3af183aa022d55e9fd80c697515870
private def ok_ss_top_4_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 450166380798) (Int.ofNat 459041231252) ss_top_4_1 (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 410702122361) (Int.ofNat 482678185837)=true):=⟨by decide +kernel⟩
def ss_top_4_2:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 410702122361) (Int.ofNat 482678185837) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 5 0x28605f57be11807ff984150cdfb508c2180667b082c2ceb2eb8b402d0ee164d882270995554effe7c5832b718678c500bc10300f70
private def ok_ss_top_4_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 410702122361) (Int.ofNat 482678185837) ss_top_4_2 (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 386408510356) (Int.ofNat 493518518605)=true):=⟨by decide +kernel⟩
def ch_top_r4:CL:=[((Int.negSucc 487992185857),(Int.ofNat 426654780972),(Int.negSucc 386408510356),(Int.ofNat 493518518605),ss_top_4_0++ss_top_4_1++ss_top_4_2)]
theorem ok_ch_top_r4:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r4=true:=cclOne (ccCat (ccCat (ok_ss_top_4_0.down) ok_ss_top_4_1.down) ok_ss_top_4_2.down)
def ss_top_5_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 487992185857) (Int.negSucc 426654780971) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x23cbaaf563c0e681808d84dad590ea0da6022ec3317648e39f98089b462fd92df9f26021e499d964b3c46180854e8b8d91fa1606020bb5969641583e980807461358ddb75a600085969662a191618084ac0ab986566166001d15f786053f17983aa02be5ffed980a8b6cc21f0
private def ok_ss_top_5_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 487992185857) (Int.negSucc 426654780971) ss_top_5_0 (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 517121392800) (Int.negSucc 391438245715)=true):=⟨by decide +kernel⟩
def ss_top_5_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 517121392800) (Int.negSucc 391438245715) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x70b0cfeb2c26bd0485082e16afd41b855106ff2105c2e1ef8a30ba431a3420b85c9cc8861964397484170b7183f5c37190e75082a4809217b20d7505ed567082256ac5295ebe8cc98094fbe0957f0427c60250990a360b6ecf18093283edd8671a706024801057626d7021831a029bdf9c69f380aa6bd0
private def ok_ss_top_5_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 517121392800) (Int.negSucc 391438245715) ss_top_5_1 (Int.ofNat 32768) (Int.ofNat 30720) (Int.negSucc 542626887876) (Int.negSucc 347867572530)=true):=⟨by decide +kernel⟩
def ss_top_5_2:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 30720) (Int.negSucc 542626887876) (Int.negSucc 347867572530) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 1 0x8140747843443dfe95513841
private def ok_ss_top_5_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 30720) (Int.negSucc 542626887876) (Int.negSucc 347867572530) ss_top_5_2 (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 544505193294) (Int.negSucc 343959495338)=true):=⟨by decide +kernel⟩
def ch_top_r5:CL:=[((Int.negSucc 487992185857),(Int.negSucc 426654780971),(Int.negSucc 544505193294),(Int.negSucc 343959495338),ss_top_5_0++ss_top_5_1++ss_top_5_2)]
theorem ok_ch_top_r5:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r5=true:=cclOne (ccCat (ccCat (ok_ss_top_5_0.down) ok_ss_top_5_1.down) ok_ss_top_5_2.down)
def ch_top_b0:CL:=dLs 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) [((Int.negSucc 857245982759),(Int.ofNat 39626615132),(Int.negSucc 851320251526),(Int.ofNat 48938032009),4,0xe3ef09127a864cd91405c8870767b13e73117480a8d016d0b64bb291d690160405b974088b61665280901),((Int.negSucc 857245982759),(Int.negSucc 39626615131),(Int.negSucc 854041672084),(Int.negSucc 29209194926),4,0xe398be2d5860defb0a406470640fdb1aeaf851480a8836c320e55030b0090160405e65b879b13c3cf7501),((Int.negSucc 833536084664),(Int.ofNat 124462620849),(Int.negSucc 823095710838),(Int.ofNat 133569077062),4,0x1650f1c17b9eb62a6d4064c0614a330dccca17480995a082d064c6d4f6490173406526c2aa3f1f25826901)]
private def ok_ch_top_b0:PLift (ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_b0=true):=⟨by decide +kernel⟩
def ch_top_b1:CL:=dLs 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) [((Int.negSucc 833536084664),(Int.negSucc 124462620848),(Int.negSucc 833321931068),(Int.negSucc 111175930144),4,0x163c8987498b6f17492406c656c1b67285026bc480bb8491e256f9a485c90173406fc1218738111178b901),((Int.negSucc 764042455170),(Int.ofNat 229526657012),(Int.negSucc 741809748677),(Int.ofNat 237924720702),7,0x22a4e569bcb0094db8a59680989e7c2afe90073614813165610ddc1f2b84e90262f61049da61c9f5120405cc05c570ac5978c44080a37608862140011e8816240449395b0b0121bf1938c81)]
private def ok_ch_top_b1:PLift (ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_b1=true):=⟨by decide +kernel⟩
def ch_top_b2:CL:=dLs 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) [((Int.negSucc 764042455170),(Int.negSucc 229526657011),(Int.negSucc 770973338977),(Int.negSucc 209014929886),6,0x25a4e852e0cc73d58a120286808fd322f761a570eea0263e0e4e54b02460fa204cd6c3a7097d33aad440984c4872da2f643e5488162404c618003bf74f8f25881),((Int.ofNat 11367804331),(Int.ofNat 12771009279),(Int.ofNat 9968887426),(Int.ofNat 16968160059),1,0x10480fa2b703c74d871ca30821),((Int.ofNat 11367804331),(Int.negSucc 12771009278),(Int.ofNat 14803119272),(Int.negSucc 10486049159),1,0xec808831b977603330afbf58821)]
private def ok_ch_top_b2:PLift (ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_b2=true):=⟨by decide +kernel⟩
def ss_top_14_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 341256121061) (Int.ofNat 191806302814) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x32c1b4e53dc3c4608826ea4e5d16cdcedc54170822155a2ce4d26f8c98005392da13198a3260214510044b9027d98004e788812a974c260012cba6449a86a918084766681226641c60010c8964477b44398003e671d9193f69e6000e4eee64519f049821ab0727ee3008395cec8f0
private def ok_ss_top_14_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 341256121061) (Int.ofNat 191806302814) ss_top_14_0 (Int.ofNat 32768) (Int.ofNat 14336) (Int.negSucc 370386327171) (Int.ofNat 182313313931)=true):=⟨by decide +kernel⟩
def ss_top_14_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 14336) (Int.negSucc 370386327171) (Int.ofNat 182313313931) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 9 0x320466143c073fec88264436c0c7a7685f1104c8fd6d18f956f7b220992e57b31fa49c384413278d149220059c0508265253830440f0b67a104caa284a488233cd0420a95c941891016f3328417363292f2ae01bada3997c41
private def ok_ss_top_14_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 14336) (Int.negSucc 370386327171) (Int.ofNat 182313313931) ss_top_14_1 (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 399027068672) (Int.ofNat 173216178099)=true):=⟨by decide +kernel⟩
def ch_top_r14:CL:=[((Int.negSucc 341256121061),(Int.ofNat 191806302814),(Int.negSucc 399027068672),(Int.ofNat 173216178099),ss_top_14_0++ss_top_14_1)]
theorem ok_ch_top_r14:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r14=true:=cclOne (ccCat (ok_ss_top_14_0.down) ok_ss_top_14_1.down)
def ss_top_15_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 341256121061) (Int.negSucc 191806302813) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2050c7b2488e4ed58000dfba011ec27e960001e245c46c075ad80000e6c9116fb45b600017754344ad0ebd8000cb40050e3392160204e346b426060dd8001a57e8504a78696000840e1d4013f5f1810277f60505592fc6000b6ee55429a1fa9821ab20fca5f0084115a6970
private def ok_ss_top_15_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 341256121061) (Int.negSucc 191806302813) ss_top_15_0 (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 314866811009) (Int.negSucc 200974739310)=true):=⟨by decide +kernel⟩
def ss_top_15_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 314866811009) (Int.negSucc 200974739310) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 11 0x649b243073d427bd104c9252fbce9c4c33a20991f08701d63cf93441122a9a1a3adf1532882641b4286754f1645104c797e570e83ef42a2088d958001c83079d441317335d93779e69a88280ac4053e5de3fc7e31082007f01dc4a0ff2558212b59f7bef7e567db850
private def ok_ss_top_15_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 12288) (Int.negSucc 314866811009) (Int.negSucc 200974739310) ss_top_15_1 (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 277347960813) (Int.negSucc 214863471567)=true):=⟨by decide +kernel⟩
def ch_top_r15:CL:=[((Int.negSucc 341256121061),(Int.negSucc 191806302813),(Int.negSucc 277347960813),(Int.negSucc 214863471567),ss_top_15_0++ss_top_15_1)]
theorem ok_ch_top_r15:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r15=true:=cclOne (ccCat (ok_ss_top_15_0.down) ok_ss_top_15_1.down)
def ss_top_16_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 401205864749) (Int.ofNat 22833304758) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2deedc44e796f5510445e417709f23513a2088bf0bef942a2a5b441017d644528da891688222eb36b052ab1f0d10445961490a6f9bfea2080a614b61506b5974411128fcf12a3a85fa88221f81994547c9c0510403187914a84b16ba2088445c9094da290d4412153b97790e67275056841
private def ok_ss_top_16_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 401205864749) (Int.ofNat 22833304758) ss_top_16_0 (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 393507326556) (Int.ofNat 16087941548)=true):=⟨by decide +kernel⟩
def ss_top_16_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 393507326556) (Int.ofNat 16087941548) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 4 0x262f3044a7c9285104450b528096cc114a2080a9b7371317df6d441114c4899ae63102ad24841
private def ok_ss_top_16_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 393507326556) (Int.ofNat 16087941548) ss_top_16_1 (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 392010453940) (Int.ofNat 14568333892)=true):=⟨by decide +kernel⟩
def ch_top_r16:CL:=[((Int.negSucc 401205864749),(Int.ofNat 22833304758),(Int.negSucc 392010453940),(Int.ofNat 14568333892),ss_top_16_0++ss_top_16_1)]
theorem ok_ch_top_r16:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r16=true:=cclOne (ccCat (ok_ss_top_16_0.down) ok_ss_top_16_1.down)
def ss_top_17_0:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 401205864749) (Int.negSucc 22833304757) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2ef9062439b955910405d54248843feb822080b62ea6101ac630441015bd60a20c0210e88222859bfe439b8fdd1040482a5588bb7dfea20907aa28d120c828144100c11abb25454032882010aacee4ccf14f5104010f5ed89dd0f4fa20900074f3543026b54412153dc821de6bb88df1841
private def ok_ss_top_17_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 0) (Int.negSucc 401205864749) (Int.negSucc 22833304757) ss_top_17_0 (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 413392462139) (Int.negSucc 30038674489)=true):=⟨by decide +kernel⟩
def ss_top_17_1:List StR:=dSt 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 413392462139) (Int.negSucc 30038674489) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 4 0x22ada0984770e179104058deb6c8d88e5922080b6e741917aa2a0441214dd659c7e7b8271c5841
private def ok_ss_top_17_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 24576) (Int.negSucc 413392462139) (Int.negSucc 30038674489) ss_top_17_1 (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 417455544310) (Int.negSucc 31754905838)=true):=⟨by decide +kernel⟩
def ch_top_r17:CL:=[((Int.negSucc 401205864749),(Int.negSucc 22833304757),(Int.negSucc 417455544310),(Int.negSucc 31754905838),ss_top_17_0++ss_top_17_1)]
theorem ok_ch_top_r17:ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_r17=true:=cclOne (ccCat (ok_ss_top_17_0.down) ok_ss_top_17_1.down)
def ch_top_b3:CL:=dLs 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) [((Int.negSucc 371950069015),(Int.ofNat 11219957715),(Int.negSucc 371268144331),(Int.ofNat 10140570238),4,0x1195af232d31bd72a0220e718bc657091b5404077576eed64d806a80e07a75a7fe22be3a16901),((Int.negSucc 371950069015),(Int.negSucc 11219957714),(Int.negSucc 373407771408),(Int.negSucc 11388243565),4,0x3dbdc0c2a3b5504a020ae82222489a9a594045811871499bfb77a80f055b1f42e2b6227b3901),((Int.negSucc 367172010933),(Int.ofNat 6595709069),(Int.negSucc 367071054749),(Int.ofNat 5998120692),3,0x8d6c33f958caac4d8040047645aa9b10b7a80b04cb723ce98d4a0c501)]
private def ok_ch_top_b3:PLift (ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_b3=true):=⟨by decide +kernel⟩
def ch_top_b4:CL:=dLs 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) [((Int.negSucc 367172010933),(Int.negSucc 6595709068),(Int.negSucc 367731994267),(Int.negSucc 6921175786),4,0x1dee0de21f9ea38a0204b403ee4246a07d4040926f2189760c1fa80b041aca976e75ac79501),((Int.negSucc 365619563390),(Int.ofNat 3188556831),(Int.negSucc 365702098647),(Int.ofNat 2771020902),2,0x4e93d12cca67aa4b00c07220300e044e8b3601),((Int.negSucc 365619563390),(Int.negSucc 3188556830),(Int.negSucc 365896035683),(Int.negSucc 3527392632),2,0x157bd8a8ad07514b00c06644be0edaa2ccf601),((Int.negSucc 33472996941),(Int.ofNat 0),(Int.negSucc 31849350709),(Int.negSucc 18601111777),2,0x67f2dc82c449e50313940223a4131e4bce973932d3caa01)]
private def ok_ch_top_b4:PLift (ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_b4=true):=⟨by decide +kernel⟩
def ch_top_b5:CL:=dLs 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) [((Int.negSucc 137647688058),(Int.ofNat 0),(Int.negSucc 129318575892),(Int.ofNat 45017643426),8,0x122daeb72b96d3e081206c603399b7524a9ea240c8c3070dce100803e488191752602ec2d8302a9103228c69cd587794149220543d3455d712391e0a4409841fb848629230d14881c440c641b24d3156cd8ca881),((Int.negSucc 365511238915),(Int.ofNat 0),(Int.negSucc 365668532461),(Int.negSucc 506699540),4,0x162bf0e21168bdaa0222cf7646465acd0540403ca1004963df86a80b04a7ac0d61ac138d501)]
private def ok_ch_top_b5:PLift (ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_b5=true):=⟨by decide +kernel⟩
def ch_top_b6:CL:=dLs 0 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 0) [((Int.negSucc 366424038683),(Int.ofNat 0),(Int.negSucc 366452711346),(Int.ofNat 90413159),1,0x4563986726d60a5a8821)]
private def ok_ch_top_b6:PLift (ccl (Int.ofNat 32768) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 32768) ch_top_b6=true):=⟨by decide +kernel⟩
def aT:CL:=ch_top_r0++ch_top_r1++ch_top_r2++ch_top_r3++ch_top_r4++ch_top_r5++ch_top_b0++ch_top_b1++ch_top_b2++ch_top_r14++ch_top_r15++ch_top_r16++ch_top_r17++ch_top_b3++ch_top_b4++ch_top_b5++ch_top_b6
theorem oaT:cclF B13 Q38 T16 mS ZMx TMx 32768 0 32768 32768 aT=true:=cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (ok_ch_top_r0) ok_ch_top_r1) ok_ch_top_r2) ok_ch_top_r3) ok_ch_top_r4) ok_ch_top_r5) ok_ch_top_b0.down) ok_ch_top_b1.down) ok_ch_top_b2.down) ok_ch_top_r14) ok_ch_top_r15) ok_ch_top_r16) ok_ch_top_r17) ok_ch_top_b3.down) ok_ch_top_b4.down) ok_ch_top_b5.down) ok_ch_top_b6.down
def ss_neg_0_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3686376847436) (Int.ofNat 20142557779106) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x82cad5df311fa35da200b2e001ec3f9eeba8b153b455d3564651e7287358b154d5ebf84ec652744b9bb9882cd3540b079e77da200b35984cc1631f768802cd7ed3b037ab7fa200b35fe42c05a4b8e8802cd6853f00a816a2200b34e4a1c0ae43c48802ccf215b04c9b2722c55268892ff1194740ac35e2
private def ok_ss_neg_0_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3686376847436) (Int.ofNat 20142557779106) ss_neg_0_0 (Int.ofNat 29440) (Int.ofNat 32768) (Int.ofNat 2274743524154) (Int.ofNat 20133594882942)=true):=⟨by decide +kernel⟩
def ss_neg_0_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 29440) (Int.ofNat 32768) (Int.ofNat 2274743524154) (Int.ofNat 20133594882942) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x82bb449a72acba54a220af471d0ca2f03768882beda70326abf54a200b01fad2c926da6a8882c209667228a781a200b0dea9ec81e4b4e8882c4d29cb1e67959a220b184594c7156f368802c73720b1a43ae9a200b210fbbc60c5d768882c937ebf161f1d4a2c563dda8ca3f194d726318e2
private def ok_ss_neg_0_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 29440) (Int.ofNat 32768) (Int.ofNat 2274743524154) (Int.ofNat 20133594882942) ss_neg_0_1 (Int.ofNat 26368) (Int.ofNat 32768) (Int.ofNat 968652774173) (Int.ofNat 20097281391127)=true):=⟨by decide +kernel⟩
def ss_neg_0_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 26368) (Int.ofNat 32768) (Int.ofNat 968652774173) (Int.ofNat 20097281391127) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1029d0adfb4348c96a220a8096d2d051119e8882a324b233f3e6d9a220a982009cf4dd5368882a8cfd273b2f104a220aadf136ce496d2e8882ae0da0b371b54da220ac20fd8cd4400e68882b2df7933303d2fa220ad48153cc3db4fe8882b746b332ee9178a2c5da03ef4b4a0799669252ace2
private def ok_ss_neg_0_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 26368) (Int.ofNat 32768) (Int.ofNat 968652774173) (Int.ofNat 20097281391127) ss_neg_0_2 (Int.ofNat 23296) (Int.ofNat 32768) (Int.negSucc 344206319457) (Int.ofNat 20034690844954)=true):=⟨by decide +kernel⟩
def ss_neg_0_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 23296) (Int.ofNat 32768) (Int.negSucc 344206319457) (Int.ofNat 20034690844954) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1026f10ac35af3ed5a2409ce194dd641c916888277de44f5717c36a2409f06286d5497a8a888280358c35331b74a240a10d4a2d44ed21e888288179d74f42baea220a2f7443d3520aa289028f85abb4b4bb27a220a4c4659d2535b4e88829680fbb474d746a2c6c205ee70a27f99922d7b9ce2
private def ok_ss_neg_0_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 23296) (Int.ofNat 32768) (Int.negSucc 344206319457) (Int.ofNat 20034690844954) ss_neg_0_3 (Int.ofNat 20224) (Int.ofNat 32768) (Int.negSucc 1667518087575) (Int.ofNat 19947015642596)=true):=⟨by decide +kernel⟩
def ss_neg_0_4:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 20224) (Int.ofNat 32768) (Int.negSucc 1667518087575) (Int.ofNat 19947015642596) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x102305d04b71116f6a2408d8f716dbd3a96e89023c0010b6d8784da2409068f8cdaef0daa888247293ef69ece47a24093240a4da066d96890251d8aab6642d3ba24095c0b3fd91a18da88825c0ea8f628a8afa240983f11ed82a5bda890265cbc235ec5349a2c7ca07cf98cdfb99cfcccf07e2
private def ok_ss_neg_0_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 20224) (Int.ofNat 32768) (Int.negSucc 1667518087575) (Int.ofNat 19947015642596) ss_neg_0_4 (Int.ofNat 17152) (Int.ofNat 32768) (Int.negSucc 3004832176744) (Int.ofNat 19836045805790)=true):=⟨by decide +kernel⟩
def ss_neg_0_5:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 17152) (Int.ofNat 32768) (Int.negSucc 3004832176744) (Int.ofNat 19836045805790) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x19e0a845e884a10c4c2479fbc3ba20c8050f091ef18ffa881989b9c247d89757a2002b4c3091fd15566fe76eb5a26080f9d30df37451689020a9b86f7b3d7e1a240844c77bde6615ea890217aa2df77edcf8a240878115cdd8f84fe890224404037489525a2d0fa09867950879a1e7eb79ee2
private def ok_ss_neg_0_5:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 17152) (Int.ofNat 32768) (Int.negSucc 3004832176744) (Int.ofNat 19836045805790) ss_neg_0_5 (Int.ofNat 14080) (Int.ofNat 32768) (Int.negSucc 4359449246006) (Int.ofNat 19704202589352)=true):=⟨by decide +kernel⟩
def ss_neg_0_6:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 14080) (Int.ofNat 32768) (Int.negSucc 4359449246006) (Int.ofNat 19704202589352) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x11810e0868946b0a7c266264538a24d1cc1b09191fce9a8921a858c266694113a24394e7f091a28ad0288fa77e9c266aab00aa2398610b091b2b35da88d137c3c246ea819ca22ef6603099c272ad288a6009cc24728a71ba223ec0ab091d1c54fa8878eb51c2d2ca0b06568ecf9a7ca4a66fe2
private def ok_ss_neg_0_6:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 14080) (Int.ofNat 32768) (Int.negSucc 4359449246006) (Int.ofNat 19704202589352) ss_neg_0_6 (Int.ofNat 11008) (Int.ofNat 32768) (Int.negSucc 5734267315192) (Int.ofNat 19554543497605)=true):=⟨by decide +kernel⟩
def ss_neg_0_7:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 11008) (Int.ofNat 32768) (Int.negSucc 5734267315192) (Int.ofNat 19554543497605) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1914b075e89f29199c264785b6fa279f25eb091276efa289dc546bc264c2df82a2740d28f09139f0a5689c36c7fc2650c6199a26d7f9870914c2e49689a7ecd7c26554c5e2a2664e9af0915e2129a8989e9cec2659bf25ba25e7f6cf0916fc3026896978eac2d4720c42db586b9ae7c461e7e2
private def ok_ss_neg_0_7:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 11008) (Int.ofNat 32768) (Int.negSucc 5734267315192) (Int.ofNat 19554543497605) ss_neg_0_7 (Int.ofNat 7936) (Int.ofNat 32768) (Int.negSucc 7131598136504) (Int.ofNat 19390712922673)=true):=⟨by decide +kernel⟩
def ss_neg_0_8:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 7936) (Int.ofNat 32768) (Int.negSucc 7131598136504) (Int.ofNat 19390712922673) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x18a100b4a8a3cab16c242ab0263a28ea0cbf098b47f4068a379cc7c242f8edeba28cfe247098c7f41c68a2f9764c263469feea28a9e927090db55f568a24a25dc26393f3a6a287843cb090ee9bbd68a16c772c263e0c56fa283b1da709901bcb528a06128ac2d6620d3172a0439b5c6fe342e2
private def ok_ss_neg_0_8:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 7936) (Int.ofNat 32768) (Int.negSucc 7131598136504) (Int.ofNat 19390712922673) ss_neg_0_8 (Int.ofNat 4864) (Int.ofNat 32768) (Int.negSucc 8552979110394) (Int.ofNat 19216815933697)=true):=⟨by decide +kernel⟩
def ss_neg_0_9:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 4864) (Int.ofNat 32768) (Int.negSucc 8552979110394) (Int.ofNat 19216815933697) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x102d5d9d28a1c5921c260db339ca288c6d4f0984049afe8a292353c241274af8a28b9bf6b0985366d7a8a32ffc3c2417412fba28db488309866ab37e8a39e626c241c16415a28f0ecef0987a0ce9a8a3dd0efc2620f16a1a28fa9bf30908d8204e8a3ebd4cc2e0620dcaf5f9b39bd6592134e2
private def ok_ss_neg_0_9:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 4864) (Int.ofNat 32768) (Int.negSucc 8552979110394) (Int.ofNat 19216815933697) ss_neg_0_9 (Int.ofNat 1792) (Int.ofNat 32768) (Int.negSucc 9999021339348) (Int.ofNat 19037207198832)=true):=⟨by decide +kernel⟩
def ss_neg_0_10:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 1792) (Int.ofNat 32768) (Int.negSucc 9999021339348) (Int.ofNat 19037207198832) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x103e11c9889953e7ec240d67b0a2269067770982d10c5c89b25746c24091a34e226ffce2b0981ba7f1889cceba0c2404b3cbb22764f27b09809df9d489e4e3c8c240036961227bf79eb090083f80e89fa2a4cc26045b32da280f13a30901aac5c68a0cac35c2e25a0e0d4680139c50a02f93e2
private def ok_ss_neg_0_10:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 1792) (Int.ofNat 32768) (Int.negSucc 9999021339348) (Int.ofNat 19037207198832) ss_neg_0_10 (Int.negSucc 1279) (Int.ofNat 32768) (Int.negSucc 11469339606103) (Int.ofNat 18856212090256)=true):=⟨by decide +kernel⟩
def ss_neg_0_11:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 1279) (Int.ofNat 32768) (Int.negSucc 11469339606103) (Int.ofNat 18856212090256) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1099ff78888b7ffbdc2424c47e4223347f830908c0028088e1d0e9c262132a5a223d839d30907d71e308909d436c241d7dad12247477b70906e59bb8892fe771c2419a6ecf22508b2bb0985ebd61c8953e9a4c2415afe492259469c30904ea31dc8975bb49c2e4420dfc3fc8cb9cc6572131e2
private def ok_ss_neg_0_11:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 1279) (Int.ofNat 32768) (Int.negSucc 11469339606103) (Int.ofNat 18856212090256) ss_neg_0_11 (Int.negSucc 4351) (Int.ofNat 32768) (Int.negSucc 12962597508195) (Int.ofNat 18677824394096)=true):=⟨by decide +kernel⟩
def ss_neg_0_12:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 4351) (Int.ofNat 32768) (Int.negSucc 12962597508195) (Int.ofNat 18677824394096) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x10e176f74f9f122fa243716d103ee01572888d71788cfd0c036a24346af733fa4f8b2890cc185ec88017aa4c2431974ed22065c413090c07aa4c88311cadc242e9c37122121e3ff090b4402a4885f815fc242b7a38f221d8c4d3090a76b664888c83e7c2e5d20da18da2879d331e5ac1e2
private def ok_ss_neg_0_12:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 4351) (Int.ofNat 32768) (Int.negSucc 12962597508195) (Int.ofNat 18677824394096) ss_neg_0_12 (Int.negSucc 7423) (Int.ofNat 32768) (Int.negSucc 14476671085377) (Int.ofNat 18505440707494)=true):=⟨by decide +kernel⟩
def ss_neg_0_13:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 7423) (Int.ofNat 32768) (Int.negSucc 14476671085377) (Int.ofNat 18505440707494) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1112a3e94e68cea0a2243d88353a0c40f28910bf9e80e9d4cbba22421ac9b3ade00f289104b57eced1a6c1a2440362b43baef0ee888fcd4760f05bc89a243e2a2973c7e8dda890f455120f396cc2a223bf66633d4c504a890eb361f4f6c950ea2e74a0d0b4e461f9d93ac13c8e2
private def ok_ss_neg_0_13:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 7423) (Int.ofNat 32768) (Int.negSucc 14476671085377) (Int.ofNat 18505440707494) ss_neg_0_13 (Int.negSucc 10495) (Int.ofNat 32768) (Int.negSucc 16008899076318) (Int.ofNat 18341684809253)=true):=⟨by decide +kernel⟩
def ss_neg_0_14:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 10495) (Int.ofNat 32768) (Int.negSucc 16008899076318) (Int.ofNat 18341684809253) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x11301e70cd17f2d3a224ba994f34c4f7068892d0e258d4aadb5a224ad553f35910052889297b424d7df21da2449dfdb7365f03da8892561494db1a9b5a2f06e0c26ef85e59df299b76562f0d20bf0ce84079e044afd5ee6246e1d85386843b689118b6304e344b4aa2f0620c49e4975f9de6172442e2
private def ok_ss_neg_0_14:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 10495) (Int.ofNat 32768) (Int.negSucc 16008899076318) (Int.ofNat 18341684809253) ss_neg_0_14 (Int.negSucc 13823) (Int.ofNat 32768) (Int.negSucc 17685915648734) (Int.ofNat 18176076711121)=true):=⟨by decide +kernel⟩
def ss_neg_0_15:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 13823) (Int.ofNat 32768) (Int.negSucc 17685915648734) (Int.ofNat 18176076711121) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xf24a0a4a6117ef9e6b0c0c3ee624e369102fdba0f288938b28f4c0dcf4ba224e1c9673093cb9e8893818fc8c3c51a8a224de9747314fa8328bc5f82c83c9962678f5b273198bc7682b9afce95e792be0543b98934ca2e4cb46a79a224cf314f3334241e88932b0d48ce5d618a2f16a0b5a9008179e2ed5111ae2
private def ok_ss_neg_0_15:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 13823) (Int.ofNat 32768) (Int.negSucc 17685915648734) (Int.ofNat 18176076711121) ss_neg_0_15 (Int.negSucc 17407) (Int.ofNat 32768) (Int.negSucc 19507700819381) (Int.ofNat 18012795337087)=true):=⟨by decide +kernel⟩
def ss_neg_0_16:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 17407) (Int.ofNat 32768) (Int.negSucc 19507700819381) (Int.ofNat 18012795337087) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x209672bdf213acf3778c825e7bf9885330268e3796d049e086ccdcf4b2a74bdf31264bfcd95a2bc0945e4ec13842a3b933d05335422c48269e32a08617c447e3796104d764fe43cf42d34aa7f3126de69496917dd94409bbc3585aeccd151126fd45516e571ef45e48c14bbcfd5a33cceaeb83ac42ec6a14813dc847bcd95cb328e6
private def ok_ss_neg_0_16:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 17407) (Int.ofNat 32768) (Int.negSucc 19507700819381) (Int.ofNat 18012795337087) ss_neg_0_16 (Int.negSucc 22015) (Int.ofNat 32768) (Int.negSucc 21867436481624) (Int.ofNat 17826321779476)=true):=⟨by decide +kernel⟩
def ss_neg_0_17:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 22015) (Int.ofNat 32768) (Int.negSucc 21867436481624) (Int.ofNat 17826321779476) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1082e1b6c28db7f434c4213077b8a655726d310869b61caa56ddbf4c4221b400cac80c2cd3108a3566c2bf1819d4c822fccb5eb32bea3d3108da4d7dadacc2ff4c423d23504ba5bfdfd32090dd7acaf89d1314c8249843d28421555de32093d1bf4a1189a5558c2edda11cfb4246bbd42090cf4e6
private def ok_ss_neg_0_17:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 22015) (Int.ofNat 32768) (Int.negSucc 21867436481624) (Int.ofNat 17826321779476) ss_neg_0_17 (Int.negSucc 28159) (Int.ofNat 32768) (Int.negSucc 25032620000359) (Int.ofNat 17616554461344)=true):=⟨by decide +kernel⟩
def ss_neg_0_18:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 28159) (Int.ofNat 32768) (Int.negSucc 25032620000359) (Int.ofNat 17616554461344) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x407335a1b621078784d01c5953358a4fd029321d3fbf35d9781906cbf6ecc01c5fdd8a8e2b59cd300736f0152408a39b4c01d5800ba92314cf53107751d35251617ab4c01e50ef3a96988e7d3107b34fafa63ca9eb4c41f492e629b6775cd3007f12141277df0c94c2eeda0e8eccd927bd8d5e1291e6
private def ok_ss_neg_0_18:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 28159) (Int.ofNat 32768) (Int.negSucc 25032620000359) (Int.ofNat 17616554461344) ss_neg_0_18 (Int.negSucc 32767) (Int.ofNat 31232) (Int.negSucc 27373157413143) (Int.ofNat 16689826727003)=true):=⟨by decide +kernel⟩
def ss_neg_0_19:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 31232) (Int.negSucc 27373157413143) (Int.ofNat 16689826727003) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x508688a0de5f889254d0214c7d5794a5c93d34083ca435646108794d02094bebb8e7d116d34080cd7e162e41af54d01fcec81788bdf72d3407d9d270e1815b514d01efd323783667c653307a432e2603832514d01e225c4d818c10b134076c89e260f81f624c2efdaf7586cef53832835e10e66
private def ok_ss_neg_0_19:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 31232) (Int.negSucc 27373157413143) (Int.ofNat 16689826727003) ss_neg_0_19 (Int.negSucc 32767) (Int.ofNat 25088) (Int.negSucc 27211082975885) (Int.ofNat 13485591331107)=true):=⟨by decide +kernel⟩
def ss_neg_0_20:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 25088) (Int.negSucc 27211082975885) (Int.ofNat 13485591331107) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x408f1a45ee11a5f60f8d023c4514d8422fe3d63508ee29126f774c874d023a40207b9a0d4ed3408e1b86b6d5eef134d42361b987b16eb79d3408cd3fa7eb5e9df14d023012439a99f90053508b1a6e069779e0d4d02285d34da2378ddd34088fcdec67aac5994c2fadafa56d72387831817c3e966
private def ok_ss_neg_0_20:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 25088) (Int.negSucc 27211082975885) (Int.ofNat 13485591331107) ss_neg_0_20 (Int.negSucc 32767) (Int.ofNat 18944) (Int.negSucc 27057600494730) (Int.ofNat 10240631015035)=true):=⟨by decide +kernel⟩
def ss_neg_0_21:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 18944) (Int.negSucc 27057600494730) (Int.ofNat 10240631015035) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x909ac246bc2b779a2f7f67fd142838d813a6fc24ce2810f40d62c38822c771841084ffc4606237026dcf1a6ecc489f73535a6dba5d17bbf3fb4c0da3cc0a703eda6f1408bd1a816189e10518d023344c3d85daf34f63508da03ece163c7dc18d0239020a1854427c063408eb3bbc613e8a4258c2fdfafda578d9fb82ca13dd3166
private def ok_ss_neg_0_21:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 18944) (Int.negSucc 27057600494730) (Int.ofNat 10240631015035) ss_neg_0_21 (Int.negSucc 32767) (Int.ofNat 13824) (Int.negSucc 26946500084987) (Int.ofNat 7503850991300)=true):=⟨by decide +kernel⟩
def ss_neg_0_22:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 13824) (Int.negSucc 26946500084987) (Int.ofNat 7503850991300) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x411ed01d86aa6eb01de95b71dc4209528115334e6780e077b1aa6623889668b3350daa888e5b77b2cbb092ba203a4af5db2a28516884119d01283a963b02160f9d05c501e5a028588e0e6086308236a028d0d81fe041a5f4a09988fb79686c3736d4a210433401aa49db8c0920ce7db714081867a5e1fe95c378c408cb00599da9eb824bcfd5fa66
private def ok_ss_neg_0_22:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 13824) (Int.negSucc 26946500084987) (Int.ofNat 7503850991300) ss_neg_0_22 (Int.negSucc 32767) (Int.ofNat 9472) (Int.negSucc 26871899138077) (Int.ofNat 5155939989339)=true):=⟨by decide +kernel⟩
def ss_neg_0_23:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 9472) (Int.negSucc 26871899138077) (Int.ofNat 5155939989339) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x4cfdd3b6e698a4d1113e8a12db7f732b440523b0db6d8edaad111531c925b4733c344457468356ca7c4fd10166e3a1db0bf6174445c1e16b6bb524f5108257a04f00b92960344145d6f88412e502c092483f018200e62ccc4652a7d769b0ce651119d2a785a4a799b442095a8121e3750780db4024f162
private def ok_ss_neg_0_23:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 9472) (Int.negSucc 26871899138077) (Int.ofNat 5155939989339) ss_neg_0_23 (Int.negSucc 32767) (Int.ofNat 6144) (Int.negSucc 26831115130504) (Int.ofNat 3349542066383)=true):=⟨by decide +kernel⟩
def ss_neg_0_24:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 6144) (Int.negSucc 26831115130504) (Int.ofNat 3349542066383) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x4148d0404c6ba43a0c548478420a4a820fcddce3bd58043746215089c4b92cc0d28805a56996e43702ca20181ef6eb8ec9f9288413dd03ba1bcb9beb5ac4dd8420a4281f168e99fe332ccdd4601e1a620b8538a168807e36bbee0a14b3a2220fbf34b7fb36de88413ad035501874b01330a0601c440bc3036f262cfb81213d052d66
private def ok_ss_neg_0_24:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 6144) (Int.negSucc 26831115130504) (Int.ofNat 3349542066383) ss_neg_0_24 (Int.negSucc 32767) (Int.ofNat 2304) (Int.negSucc 26804695677500) (Int.ofNat 1257334342898)=true):=⟨by decide +kernel⟩
def ss_neg_0_25:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 2304) (Int.negSucc 26804695677500) (Int.ofNat 1257334342898) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 9 0x34be6b73e22ac51001a5cf6dcf6c33344409e175f73cf324510034a8005cefa7ab44010704dd73a956751004ecf49dce3d7e944016f40157370c17d10068c13f5cd361134420a528212b0430fb6e6893642
private def ok_ss_neg_0_25:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 2304) (Int.negSucc 26804695677500) (Int.ofNat 1257334342898) ss_neg_0_25 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 26800298655103) (Int.ofNat 0)=true):=⟨by decide +kernel⟩
def ch_neg_r0:CL:=[((Int.ofNat 3686376847436),(Int.ofNat 20142557779106),(Int.negSucc 26800298655103),(Int.ofNat 0),ss_neg_0_0++ss_neg_0_1++ss_neg_0_2++ss_neg_0_3++ss_neg_0_4++ss_neg_0_5++ss_neg_0_6++ss_neg_0_7++ss_neg_0_8++ss_neg_0_9++ss_neg_0_10++ss_neg_0_11++ss_neg_0_12++ss_neg_0_13++ss_neg_0_14++ss_neg_0_15++ss_neg_0_16++ss_neg_0_17++ss_neg_0_18++ss_neg_0_19++ss_neg_0_20++ss_neg_0_21++ss_neg_0_22++ss_neg_0_23++ss_neg_0_24++ss_neg_0_25)]
theorem ok_ch_neg_r0:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r0=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ok_ss_neg_0_0.down) ok_ss_neg_0_1.down) ok_ss_neg_0_2.down) ok_ss_neg_0_3.down) ok_ss_neg_0_4.down) ok_ss_neg_0_5.down) ok_ss_neg_0_6.down) ok_ss_neg_0_7.down) ok_ss_neg_0_8.down) ok_ss_neg_0_9.down) ok_ss_neg_0_10.down) ok_ss_neg_0_11.down) ok_ss_neg_0_12.down) ok_ss_neg_0_13.down) ok_ss_neg_0_14.down) ok_ss_neg_0_15.down) ok_ss_neg_0_16.down) ok_ss_neg_0_17.down) ok_ss_neg_0_18.down) ok_ss_neg_0_19.down) ok_ss_neg_0_20.down) ok_ss_neg_0_21.down) ok_ss_neg_0_22.down) ok_ss_neg_0_23.down) ok_ss_neg_0_24.down) ok_ss_neg_0_25.down)
def ss_neg_1_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3078621061529) (Int.negSucc 4163829081374) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x49713386d0821226a463260aa65d5cefafc498c992a722d65504102632684b1b955b226809849ae39a3d4829a3426326e73b354e5d491898c9c3ebca52aacd532612732413746f497d89849d3bbd590ce76222632765b6a14084a33a9849dda4cfd1119de6a641f205ccf1c1978856b335f5e6
private def ok_ss_neg_1_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3078621061529) (Int.negSucc 4163829081374) ss_neg_1_0 (Int.ofNat 26624) (Int.ofNat 32768) (Int.ofNat 2651100252889) (Int.negSucc 4195305822887)=true):=⟨by decide +kernel⟩
def ss_neg_1_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 26624) (Int.ofNat 32768) (Int.ofNat 2651100252889) (Int.negSucc 4195305822887) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xc82ca9f4512276730465213f2de844588c76518c87177f05109956b74652246b60243f34271d18c8b06ace90efd7d1c4632336bb8d438ab838518c8e97920d0d55634d465240f24d1431f4c2a918c91c9f0790ba2735746324cfeace42b154f5918c949dc73d09e5f8d64640db73a2c0690826728375e6
private def ok_ss_neg_1_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 26624) (Int.ofNat 32768) (Int.ofNat 2651100252889) (Int.negSucc 4195305822887) ss_neg_1_1 (Int.ofNat 20480) (Int.ofNat 32768) (Int.ofNat 2245142925390) (Int.negSucc 4136913751543)=true):=⟨by decide +kernel⟩
def ss_neg_1_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 20480) (Int.ofNat 32768) (Int.ofNat 2245142925390) (Int.negSucc 4136913751543) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1c61b8b1ed19f70c65465193a7b04465be49891946808d68918e19b244651ac52c544613598551946e0cce9517b3330a4651c3c247145c4d07c919473bf6f29166dd27e4631d9e3abb4570c8f55194791c9851151374644651eea863f4517c062518c7e211ba913a607714636fa07fc7aed41877851170de6
private def ok_ss_neg_1_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 20480) (Int.ofNat 32768) (Int.ofNat 2245142925390) (Int.negSucc 4136913751543) ss_neg_1_2 (Int.ofNat 14336) (Int.ofNat 32768) (Int.ofNat 1884407118400) (Int.negSucc 4001547991817)=true):=⟨by decide +kernel⟩
def ss_neg_1_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 14336) (Int.ofNat 32768) (Int.ofNat 1884407118400) (Int.negSucc 4001547991817) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1c374acfad1e0577534670ec0ab6247771beb91943eb6dcd51daaa7b04671099724f475c0e47d19c460dec3d1d2d433e465126b738947387aa0119c4d4407911c8e580a4651433d08e470cae4f9194544e39bd1bcf3f5a46715efef1446d907b8d1945b22ab2d1af18f524634e20d30ce94f5866133c3dbe6
private def ok_ss_neg_1_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 14336) (Int.ofNat 32768) (Int.ofNat 1884407118400) (Int.negSucc 4001547991817) ss_neg_1_3 (Int.ofNat 8192) (Int.ofNat 32768) (Int.ofNat 1586834724645) (Int.negSucc 3809586685198)=true):=⟨by decide +kernel⟩
def ss_neg_1_4:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 8192) (Int.ofNat 32768) (Int.ofNat 1586834724645) (Int.negSucc 3809586685198) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1cbf4caa49d45a21e4673d521802760fe20d19d2c4d92c9dba6de64675910bd9277a31f6519d9d0e6a09e0ed2f346775a5473278b18c4d19c210bbb891e41536f467092d9a2d479361af519c28679ad91e50e7234670b0764bd4792d98c519c2fd693951e3cfcc446324a108cc9411185071c2499e6
private def ok_ss_neg_1_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 8192) (Int.ofNat 32768) (Int.ofNat 1586834724645) (Int.negSucc 3809586685198) ss_neg_1_4 (Int.ofNat 2048) (Int.ofNat 32768) (Int.ofNat 1361109943770) (Int.negSucc 3586487419841)=true):=⟨by decide +kernel⟩
def ss_neg_1_5:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 2048) (Int.ofNat 32768) (Int.ofNat 1361109943770) (Int.negSucc 3586487419841) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1d5a6cfba98653e254674dacf0da63a1a46d1a511304269967fd094673a7a3a2a678e3aa519cc0e60869a5ab379467258c75ba6b3409a91a469d866e9b3a14804670ef9e76a6e8615fd19c0c6f24e9c02f484467091fe932717812911a456d1c589cb25d8746274a11db1ae42983a00c4e04e6
private def ok_ss_neg_1_5:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 2048) (Int.ofNat 32768) (Int.ofNat 1361109943770) (Int.negSucc 3586487419841) ss_neg_1_5 (Int.negSucc 4095) (Int.ofNat 32768) (Int.ofNat 1204629878498) (Int.negSucc 3357622231120)=true):=⟨by decide +kernel⟩
def ss_neg_1_6:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 4095) (Int.ofNat 32768) (Int.ofNat 1204629878498) (Int.negSucc 3357622231120) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2da88908e4d12bbfdd13883883f26970f9605b8e6f3dfb9c25cad83f12d9c5ad467092ae397c4dab202119c23717dbf13fc0f554670887036ec52351c1d19c20aab8cf151e16614677c74395a56b882cd19dd72b42a963d05d34696eada1ea5b29898919d9c702ce9755d0624623f21161b275d982627d8ceae6
private def ok_ss_neg_1_6:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 4095) (Int.ofNat 32768) (Int.ofNat 1204629878498) (Int.negSucc 3357622231120) ss_neg_1_6 (Int.negSucc 11263) (Int.ofNat 32768) (Int.ofNat 1093460765712) (Int.negSucc 3108594944646)=true):=⟨by decide +kernel⟩
def ss_neg_1_7:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 11263) (Int.ofNat 32768) (Int.ofNat 1093460765712) (Int.negSucc 3108594944646) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x25a89a1f0dc6b9cebc9384b52f634df8eb01fbea709ea91b4f3f2007dd214e13d57c2cbfe45bef3d49c29ab8a372dc97a05291385357ecf1319491158b270a6b0dac2732c8d9e784e15d62202b7e60532d069c2bac1742e1ccfd190d938575751e6039bf5b2b9270b6abc5f77f3c0aeaa94e407a1ebeddfc91828dc2d61fee
private def ok_ss_neg_1_7:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 11263) (Int.ofNat 32768) (Int.ofNat 1093460765712) (Int.negSucc 3108594944646) ss_neg_1_7 (Int.negSucc 23551) (Int.ofNat 32768) (Int.ofNat 1014555303996) (Int.negSucc 2760644948513)=true):=⟨by decide +kernel⟩
def ss_neg_1_8:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 23551) (Int.ofNat 32768) (Int.ofNat 1014555303996) (Int.negSucc 2760644948513) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x4203b1519420c73f833907ce5e5f9095d20cdce304a3887f08e11a96af483bbc7ceb69f30b8c77084ef2048be42c32f9d3a1384342b3f8758706062ba708689b4fe430f77597d4e10d1c076d4e220515f49c21a4931db6c4abf731d38474b431f8f8a40c8bfa708e9aa68fdb1679e9b94e26f216b836b49180a64cc233ee
private def ok_ss_neg_1_8:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 23551) (Int.ofNat 32768) (Int.ofNat 1014555303996) (Int.negSucc 2760644948513) ss_neg_1_8 (Int.negSucc 32767) (Int.ofNat 29696) (Int.ofNat 941497889473) (Int.negSucc 2562028155711)=true):=⟨by decide +kernel⟩
def ss_neg_1_9:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 29696) (Int.ofNat 941497889473) (Int.negSucc 2562028155711) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x8997d52590d29f3384e02688d2f742bd5a5293889a22f32d08cd81cf4e22661fc7d5ad5ad2cb90985e9cf54afd4872e225acea214afbc360b909493e5b10e47edf2e42483027c4378bd16b908f287ff52882a9eae422fd5087506375c2b90887dbd515900117ae22d34e0b5f7504a4a7cf3fee
private def ok_ss_neg_1_9:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 29696) (Int.ofNat 941497889473) (Int.negSucc 2562028155711) ss_neg_1_9 (Int.negSucc 32767) (Int.ofNat 17408) (Int.ofNat 702233414585) (Int.negSucc 2504940666232)=true):=⟨by decide +kernel⟩
def ss_neg_1_10:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 17408) (Int.ofNat 702233414585) (Int.negSucc 2504940666232) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xc57f874a924b4e5944e3184b7e5548db0f19938c69def07121f209fd4e31c7dcba94812bfc293847965c7e51e7c5add4e3200751e54722f0b653808613c6851a7f19b24e122d0b86f4617160c13808fa795891629694a4e124d0807d44fb028a138896151da911a9af704e23d20846caf44584725a0a27ee
private def ok_ss_neg_1_10:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 17408) (Int.ofNat 702233414585) (Int.negSucc 2504940666232) ss_neg_1_10 (Int.negSucc 32767) (Int.ofNat 5120) (Int.ofNat 500493646359) (Int.negSucc 2360966985956)=true):=⟨by decide +kernel⟩
def ss_neg_1_11:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 5120) (Int.ofNat 500493646359) (Int.negSucc 2360966985956) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 5 0x70965c4bb49f34f9913942fe2a01927a5c11e4e70e8bab5549d089685394445e6cbd26a285164e22da0dedf560c983189122baee
private def ok_ss_neg_1_11:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 5120) (Int.ofNat 500493646359) (Int.negSucc 2360966985956) ss_neg_1_11 (Int.negSucc 32767) (Int.ofNat 0) (Int.ofNat 440575103563) (Int.negSucc 2283744918632)=true):=⟨by decide +kernel⟩
def ch_neg_r1:CL:=[((Int.ofNat 3078621061529),(Int.negSucc 4163829081374),(Int.ofNat 440575103563),(Int.negSucc 2283744918632),ss_neg_1_0++ss_neg_1_1++ss_neg_1_2++ss_neg_1_3++ss_neg_1_4++ss_neg_1_5++ss_neg_1_6++ss_neg_1_7++ss_neg_1_8++ss_neg_1_9++ss_neg_1_10++ss_neg_1_11)]
theorem ok_ch_neg_r1:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r1=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ok_ss_neg_1_0.down) ok_ss_neg_1_1.down) ok_ss_neg_1_2.down) ok_ss_neg_1_3.down) ok_ss_neg_1_4.down) ok_ss_neg_1_5.down) ok_ss_neg_1_6.down) ok_ss_neg_1_7.down) ok_ss_neg_1_8.down) ok_ss_neg_1_9.down) ok_ss_neg_1_10.down) ok_ss_neg_1_11.down)
def ss_neg_2_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 46859666629) (Int.ofNat 1420282554652) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x102128ee290e0fa7a34e408b55fdc434e62a1d39824325a4d0c6529c34ee3c0e8a380707b3a01ea5c22a69271314a047dfa178494e1aaeb2911f67522f08a9b4a93011cf157e75e1153069be4a3064ffeabc20a4e292ca450099f65784146e4581c882d90972f0828755ef550d32f3f15e135a0ae82c1d71809a4e295afe
private def ok_ss_neg_2_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 46859666629) (Int.ofNat 1420282554652) ss_neg_2_0 (Int.ofNat 12288) (Int.ofNat 32768) (Int.ofNat 39130732144) (Int.ofNat 1565073388099)=true):=⟨by decide +kernel⟩
def ss_neg_2_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 12288) (Int.ofNat 32768) (Int.ofNat 39130732144) (Int.ofNat 1565073388099) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x8cb6c8b294feb1c84e41db5ee1a5380cd9d390249f41694a3f91a4e40a9ad392512fa905390758f8f493da587a4e42f0c72324d47a525398fdd51ac92b57e4e4e44e871a224820742d39170c9f54914cd7b24e6686f7e72421adf6d391ccf44c88fb8abda4e1072083d1076f9d2e7c6524e
private def ok_ss_neg_2_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 12288) (Int.ofNat 32768) (Int.ofNat 39130732144) (Int.ofNat 1565073388099) ss_neg_2_1 (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 75789255664) (Int.ofNat 1675995100597)=true):=⟨by decide +kernel⟩
def ss_neg_2_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 75789255664) (Int.ofNat 1675995100597) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x42e6e6170d8e13ac4e010066d64c3a9559213803ce1009f0fb0375e4e20e5033a2c42ad5a51380353f3bb3119368d44e20c391d49c499542253882c3a9ffb131e365c4e009d36ad8c4eee82e5390222b0de3143b892e4e27385c3ca5271b9193897804cf294dd60934e11fa089bc468b581382ab1d66e
private def ok_ss_neg_2_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 0) (Int.ofNat 32768) (Int.ofNat 75789255664) (Int.ofNat 1675995100597) ss_neg_2_2 (Int.negSucc 12287) (Int.ofNat 32768) (Int.ofNat 159847289839) (Int.ofNat 1775819544093)=true):=⟨by decide +kernel⟩
def ss_neg_2_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 12287) (Int.ofNat 32768) (Int.ofNat 159847289839) (Int.ofNat 1775819544093) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xc46c25ecf0bfa8a72e11203d063c67ba880b84492815eb28b6bdd2e11281604fce123904b844aa008f348970722e112bc0dafd663ab3cb844aeec2ab6b18a6e2e112a53107df46387cb8049dbe84708f6e5844e1122fab32c287cca2938047389d6b0b47cdca4e126a064d22a49d8209af60566e
private def ok_ss_neg_2_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 12287) (Int.ofNat 32768) (Int.ofNat 159847289839) (Int.ofNat 1775819544093) ss_neg_2_3 (Int.negSucc 24575) (Int.ofNat 32768) (Int.ofNat 273220526397) (Int.ofNat 1836669015037)=true):=⟨by decide +kernel⟩
def ss_neg_2_4:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 24575) (Int.ofNat 32768) (Int.ofNat 273220526397) (Int.ofNat 1836669015037) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x810533ad442a0418753984026c3a109957b3c4e80fb8a9af422e776b13a03d86ac517ed96022e80f060f005cbfe9d0b983a9c17e968054b82e10de08b171b4a3c84c01604e603ddb1e544613c093feffface86b778b0f69b17edeb3e1db0f8c2cb6473b7ad07899983620ed99be2352057e3f3e1d849148eb887e
private def ok_ss_neg_2_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 24575) (Int.ofNat 32768) (Int.ofNat 273220526397) (Int.ofNat 1836669015037) ss_neg_2_4 (Int.negSucc 32767) (Int.ofNat 23552) (Int.ofNat 344841396295) (Int.ofNat 1948960003151)=true):=⟨by decide +kernel⟩
def ss_neg_2_5:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 23552) (Int.ofNat 344841396295) (Int.ofNat 1948960003151) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2839ab4ba51a48b32c4ea0f2ca525462e478153a83f26cc7d172df8ba4ea1044839a456a9a6013a0427f2eb5143113854ea10de591544b106f313a8440bfe29116530ea4e81110891d44056536d3a84426a6610ed627f64e810f0f4da4369dd2713a043235f190c89bafc4e13520b1208ed91ea2fcd92e
private def ok_ss_neg_2_5:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 23552) (Int.ofNat 344841396295) (Int.ofNat 1948960003151) ss_neg_2_5 (Int.negSucc 32767) (Int.ofNat 11264) (Int.ofNat 364698172936) (Int.ofNat 2110132307170)=true):=⟨by decide +kernel⟩
def ss_neg_2_6:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 11264) (Int.ofNat 364698172936) (Int.ofNat 2110132307170) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 11 0x845c80e1a9db320cd3a07cd3aa6a6e9c93d4ea05bbafd298d194453a8a2e66a8a5511c2c4e84981f3b29113ed8d3a99f7ff98a315715a4ea083ad72b487208d913a8273490112062c4394ea0b343d7747babb9053a831c104091d66028d4e16d20e17fc27a580f3cd8aab6e
private def ok_ss_neg_2_6:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 11264) (Int.ofNat 364698172936) (Int.ofNat 2110132307170) ss_neg_2_6 (Int.negSucc 32767) (Int.ofNat 0) (Int.ofNat 440575103563) (Int.ofNat 2283744918633)=true):=⟨by decide +kernel⟩
def ch_neg_r2:CL:=[((Int.ofNat 46859666629),(Int.ofNat 1420282554652),(Int.ofNat 440575103563),(Int.ofNat 2283744918633),ss_neg_2_0++ss_neg_2_1++ss_neg_2_2++ss_neg_2_3++ss_neg_2_4++ss_neg_2_5++ss_neg_2_6)]
theorem ok_ch_neg_r2:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r2=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ok_ss_neg_2_0.down) ok_ss_neg_2_1.down) ok_ss_neg_2_2.down) ok_ss_neg_2_3.down) ok_ss_neg_2_4.down) ok_ss_neg_2_5.down) ok_ss_neg_2_6.down)
def ss_neg_3_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 124586393109) (Int.negSucc 1116250730052) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x839511e788ce329dbaf10f4800c3a2b67f830bcc3f69508a88cac3e32f210132f6721b25c8a4bcc3ff8c15684e5959c2f30fa8ddca2ca834367cc3c849bfe99d586b1f30e744731210908ae7d036b841c88e750535f30cd88fc6a78636cb7cc2fefd402aaffe7ddf7b202916007c181d89bc926fe
private def ok_ss_neg_3_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 124586393109) (Int.negSucc 1116250730052) ss_neg_3_0 (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 216767111371) (Int.negSucc 1051769831754)=true):=⟨by decide +kernel⟩
def ss_neg_3_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 216767111371) (Int.negSucc 1051769831754) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1c44e812171a5b48515e70f2dd2f7c75e65dfd79c31ed2653206d72f15e50921fd8bc8c349b617954b84142a52c6ee95e50b9b5d1a9a83dfc178d04cc1dca747a84c5e10905c51049c26e84d784379404c525e0859f5e11277e25f48f5c20157805a2ef6e92108b57a5e11ea08038cc00581636e73fdfe
private def ok_ss_neg_3_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 216767111371) (Int.negSucc 1051769831754) ss_neg_3_1 (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 248221233489) (Int.negSucc 940012097014)=true):=⟨by decide +kernel⟩
def ss_neg_3_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 248221233489) (Int.negSucc 940012097014) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xc2a2b3a008b13a6ddf309e29c5425ac55a97cc24da7612a03918b5f0806b69ee15f03eaf36cf1fca23d07661b3a1b6a1f38954afcf6103a1532bce269bfd738502256caf389e450ca6185a6a64bce28123933874c54542f489fe5e5e622880390bce271dbde78a13e7782f7ba07d9372acdb3f6912c5e
private def ok_ss_neg_3_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 248221233489) (Int.negSucc 940012097014) ss_neg_3_2 (Int.negSucc 32767) (Int.ofNat 24576) (Int.negSucc 258745091503) (Int.negSucc 869648424332)=true):=⟨by decide +kernel⟩
def ss_neg_3_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 24576) (Int.negSucc 258745091503) (Int.negSucc 869648424332) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x17c3b8288eebf6732f007afa3b72381c0a4ebc424dfa93c8cd956bcaf10a7bf3bca2dce7810bc42dcf3ad489e8f045af20c1d797ba213287d0bc831f09ede86b0660daf20c97040b2148c092cbcc31deffb8bafa8081f30c29369ea9777c2a7c82ed93e92931da621f6b203a75dc8498170a19844fe
private def ok_ss_neg_3_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 24576) (Int.negSucc 258745091503) (Int.negSucc 869648424332) ss_neg_3_3 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 320056083402) (Int.negSucc 796678435120)=true):=⟨by decide +kernel⟩
def ch_neg_r3:CL:=[((Int.negSucc 124586393109),(Int.negSucc 1116250730052),(Int.negSucc 320056083402),(Int.negSucc 796678435120),ss_neg_3_0++ss_neg_3_1++ss_neg_3_2++ss_neg_3_3)]
theorem ok_ch_neg_r3:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r3=true:=cclOne (ccCat (ccCat (ccCat (ok_ss_neg_3_0.down) ok_ss_neg_3_1.down) ok_ss_neg_3_2.down) ok_ss_neg_3_3.down)
def ss_neg_4_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 386408510356) (Int.ofNat 493518518605) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x19b01bf8c99b5e2ed2cf5712fdb70792de53090bc8f5c53ec4aaba8962f20481c267a274d5b50bc814053a3688fa1cc3af2055ae03e2209e5b8ebc81651a8b48761390d2f205b40b5ea1aaa1196bc816fe7fa6860558962f205bc7d1da15c930f2bc816bd3f9c84f0ffa2af5b20579df55ad8084417b37fe
private def ok_ss_neg_4_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 386408510356) (Int.ofNat 493518518605) ss_neg_4_0 (Int.ofNat 9216) (Int.ofNat 32768) (Int.negSucc 397805209223) (Int.ofNat 572033340946)=true):=⟨by decide +kernel⟩
def ss_neg_4_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 9216) (Int.ofNat 32768) (Int.negSucc 397805209223) (Int.ofNat 572033340946) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xc48713563145961d35e00fdf533dc5a41e72178434fc972f185ec3f05e00a5709a2c66b8041d79cd01b5945774ebfdc72e2f00b7805e5d52cdc05c02199eb1755bab11700564042dd4a075e5c409e0ac374b452017000565d41d01401e5c00c075ac731fa3b97392038ebde5999cbeea234e
private def ok_ss_neg_4_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 9216) (Int.ofNat 32768) (Int.negSucc 397805209223) (Int.ofNat 572033340946) ss_neg_4_1 (Int.negSucc 8191) (Int.ofNat 32768) (Int.negSucc 374978184559) (Int.ofNat 633700592890)=true):=⟨by decide +kernel⟩
def ss_neg_4_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 8191) (Int.ofNat 32768) (Int.negSucc 374978184559) (Int.ofNat 633700592890) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xa1f163d73a0b4088df1885d209be6639daf7ca23d08da990b71dd5f2898611aee17ffcad7ca2834a70786bb6c19f18a826882e563b0ba7ca2b76a169a674f449f18b15f44bee51c8687ca2c886f0584db479e2f18af98b7ee18cf26bebc62a55844d8792ed022f71205b7e14a6d810afc23167e
private def ok_ss_neg_4_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 8191) (Int.ofNat 32768) (Int.negSucc 374978184559) (Int.ofNat 633700592890) ss_neg_4_2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.negSucc 313347624348) (Int.ofNat 684097295998)=true):=⟨by decide +kernel⟩
def ss_neg_4_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 32768) (Int.negSucc 313347624348) (Int.ofNat 684097295998) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x8126d65688d60796d2f305c25b45a31130062bcc1aa494728b131ffa2f307527cc2227680ff4bcc1f0ff9d288a531f42f40804f15ba1df61ef8bcc20751fea86691a972f30814df98a15ae4dccbcc1fcc01dc8486a73f2f307be1629aeea4a7c7cc1dee4b1eb068a439f53204ea83427580885a7293fe
private def ok_ss_neg_4_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 32768) (Int.negSucc 313347624348) (Int.ofNat 684097295998) ss_neg_4_3 (Int.negSucc 32767) (Int.ofNat 8192) (Int.negSucc 327436059907) (Int.ofNat 764387691826)=true):=⟨by decide +kernel⟩
def ss_neg_4_4:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 8192) (Int.negSucc 327436059907) (Int.ofNat 764387691826) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 4 0x487749fb4fb1464c2f1035535753e3170fabc865a72a24f147f34af792078036ea69bff4a21b5e
private def ok_ss_neg_4_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 8192) (Int.negSucc 327436059907) (Int.ofNat 764387691826) ss_neg_4_4 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 320056083402) (Int.ofNat 796678435121)=true):=⟨by decide +kernel⟩
def ch_neg_r4:CL:=[((Int.negSucc 386408510356),(Int.ofNat 493518518605),(Int.negSucc 320056083402),(Int.ofNat 796678435121),ss_neg_4_0++ss_neg_4_1++ss_neg_4_2++ss_neg_4_3++ss_neg_4_4)]
theorem ok_ch_neg_r4:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r4=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ok_ss_neg_4_0.down) ok_ss_neg_4_1.down) ok_ss_neg_4_2.down) ok_ss_neg_4_3.down) ok_ss_neg_4_4.down)
def ss_neg_5_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 544505193294) (Int.negSucc 343959495338) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2151f306a4c90711f08867330aa58521b27c0215b43308811b6d1f10828fedb21395b9b7c01f8ff0f290984ccdf0078df6d2a6bb32cd7c41cb24866a3e1ffb5f006c49d812ae2772f7c41967ce04b202fc65f005ef76eeaddcccd77c4161c8f0cbc0336a5f4039a44da6700e7a724a9fe
private def ok_ss_neg_5_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 544505193294) (Int.negSucc 343959495338) ss_neg_5_0 (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 596224874397) (Int.negSucc 349534327407)=true):=⟨by decide +kernel⟩
def ss_neg_5_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 596224874397) (Int.negSucc 349534327407) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x60f38037464f3a77af1867ab1691abcf5d8bc64993e6646fa3ad9af19fbdcdd91ca36918bc6b8b027a47344af12f1bd31d3e91c5ca7b8bc2130d12aa86ce64672f185a89543219678f06bc219e26a8c85bcd5322f0872a3ce8213f5c894bc21edb015c84244e7eaf41b2a07bc5900fd7c9299fe
private def ok_ss_neg_5_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 596224874397) (Int.negSucc 349534327407) ss_neg_5_1 (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 634059330354) (Int.negSucc 323035433202)=true):=⟨by decide +kernel⟩
def ss_neg_5_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 634059330354) (Int.negSucc 323035433202) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x229fcbaee435654c290be4542d700897f9442917d09c5dd5dd5f1340aa2fb111477ada195d146785f81c6cdac244477171b0bec2d7010ae89c7e0c3617c40555fed86b80aa54e148e2fe88996ec7e3418253a85fd0fb03a34c81cc6f750bea080905438e96fcba057f0be64d4f989456bd118af2ba027217b36de6d23554de
private def ok_ss_neg_5_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 634059330354) (Int.negSucc 323035433202) ss_neg_5_2 (Int.negSucc 32767) (Int.ofNat 4096) (Int.negSucc 679197821199) (Int.negSucc 301489570954)=true):=⟨by decide +kernel⟩
def ss_neg_5_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 4096) (Int.negSucc 679197821199) (Int.negSucc 301489570954) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 1 0xa340554ddfcf30234ae835fc5f
private def ok_ss_neg_5_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 4096) (Int.negSucc 679197821199) (Int.negSucc 301489570954) ss_neg_5_3 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 683934714559) (Int.negSucc 298627237100)=true):=⟨by decide +kernel⟩
def ch_neg_r5:CL:=[((Int.negSucc 544505193294),(Int.negSucc 343959495338),(Int.negSucc 683934714559),(Int.negSucc 298627237100),ss_neg_5_0++ss_neg_5_1++ss_neg_5_2++ss_neg_5_3)]
theorem ok_ch_neg_r5:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r5=true:=cclOne (ccCat (ccCat (ccCat (ok_ss_neg_5_0.down) ok_ss_neg_5_1.down) ok_ss_neg_5_2.down) ok_ss_neg_5_3.down)
def ch_neg_b0:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 851320251526),(Int.ofNat 48938032009),(Int.negSucc 848974431673),(Int.ofNat 80603016795),12,0xc184bece297cef97aa37e86a0489f52052873046fd0e8100ee22136e8388df02f2b6a2e402fa8c5cef9bf241e8a1a799ed277137dc923ca24b127c89fd46f98e9aa24be4b0dc69a8df008b74e48cc5099cb51bec1ca7174c96611578a37e06ce3c1291d6142a846fd0e621dcca1c6903588df457df7e453a9569de678df)]
private def ok_ch_neg_b0:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b0=true):=⟨by decide +kernel⟩
def ch_neg_b1:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 854041672084),(Int.negSucc 29209194926),(Int.negSucc 859856504165),(Int.ofNat 0),12,0xc2997aff093b6e171237e079faee251700e4c546fd0ec64a83210ee0a068df0636f43ba02d795913f9bf23a0f839b851c7210a37dc74b14f1b18d281de46fa8946e246651825ee88df02bfdd6a2bd9547711bec2e7ef274933c969da37e08078c2311562e81346fc0f2cf2c22d876c404df44704d14262cccf87598df)]
private def ok_ch_neg_b1:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b1=true):=⟨by decide +kernel⟩
def ch_neg_b2:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 823095710838),(Int.ofNat 133569077062),(Int.negSucc 807631088894),(Int.ofNat 173165221453),12,0x2822110fac53bd54a46f882609516e1350badc446ff105d9ace2413148a28df2008b9a5b0b6038ba389939bf65907aae3bac59b2d37ecd8aa50770baa7a0f46f99939dd03e4ded47288df21b5bc834cf1ff07111bf076dafb25ed29102237f863374e612de02acf46fe0faa4716a364479268df5740598d5f01b5af516a18df)]
private def ok_ch_neg_b2:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b2=true):=⟨by decide +kernel⟩
def ch_neg_b3:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 833321931068),(Int.negSucc 111175930144),(Int.negSucc 848974431673),(Int.negSucc 80603016794),12,0xc41fd195892be81a5237e09e56fa71110ffe5546fd116ffdbf227db8704df0401b0e3ac0312eba7bf9bf63b01b98389b82e31237e46799123b23e58e3146fa84e2c2d4e6674cd888df110489c8f4d554069d1bec4b283b1292dc2a20237e0ad6812b50f8a672746fd12aa82bea21dbaf94df53665ba107a012c694465cdf)]
private def ok_ch_neg_b3:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b3=true):=⟨by decide +kernel⟩
def ss_neg_10_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 741809748677) (Int.ofNat 237924720702) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xc7136f4832bf4678a2f98f30d066e7a1895c45f11e286e2fc2db995110be436303af3897c642da17c8557ef04f190bc2ea42fa06fd85646391abd4485f6652ba98a749797510bec0b4405c4da5e2cfa17d956da81c97e8f56e42fc044b6f41227d51f4885f43c04946568c741995d845fa240a2583892b50c267a48df
private def ok_ss_neg_10_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 741809748677) (Int.ofNat 237924720702) ss_neg_10_0 (Int.negSucc 20479) (Int.ofNat 32768) (Int.negSucc 712357840710) (Int.ofNat 269771514924)=true):=⟨by decide +kernel⟩
def ss_neg_10_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 20479) (Int.ofNat 32768) (Int.negSucc 712357840710) (Int.ofNat 269771514924) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 11 0x1853c4e70b24e8b28242fd056b2988e4c17326885f81f498e7a8fc93a2d0bf49969c684fe5321da17e8250946151ac6c92142fc05e2bc1f22b916b4c85f80cd7372e445397ba50be401bf761ff2c04d50244c717d442c9a5f30cb59004c2fa8a5dd8dce15d5e95985f7045023ad3201b82e09fac5f
private def ok_ss_neg_10_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 20479) (Int.ofNat 32768) (Int.negSucc 712357840710) (Int.ofNat 269771514924) ss_neg_10_1 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 683934714559) (Int.ofNat 298627237101)=true):=⟨by decide +kernel⟩
def ch_neg_r10:CL:=[((Int.negSucc 741809748677),(Int.ofNat 237924720702),(Int.negSucc 683934714559),(Int.ofNat 298627237101),ss_neg_10_0++ss_neg_10_1)]
theorem ok_ch_neg_r10:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r10=true:=cclOne (ccCat (ok_ss_neg_10_0.down) ok_ss_neg_10_1.down)
def ss_neg_11_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 770973338977) (Int.negSucc 209014929886) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x147c3bc900846f7e60237f8c73be6590bf8979fc6f8805a208ff2f01e39b300dcdff228b23c2c9f5010491be21973ac52fcfa423cd51bf6c7b822e67abf936a37d1d013925c4e4da6ee2cb637c8400909550f18ef6c42fa36d80152f30097ed8dac62fe246ff6b8a9f8062a4df105c797633224b9fabf8df835159467520210a4ec99cdf
private def ok_ss_neg_11_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 770973338977) (Int.negSucc 209014929886) ss_neg_11_0 (Int.negSucc 32767) (Int.ofNat 8192) (Int.negSucc 804498128310) (Int.negSucc 176907932017)=true):=⟨by decide +kernel⟩
def ss_neg_11_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 8192) (Int.negSucc 804498128310) (Int.negSucc 176907932017) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 1 0x91406f8a9d92b01757a5e8fcdf
private def ok_ss_neg_11_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 8192) (Int.negSucc 804498128310) (Int.negSucc 176907932017) ss_neg_11_1 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 807631088894) (Int.negSucc 173165221452)=true):=⟨by decide +kernel⟩
def ch_neg_r11:CL:=[((Int.negSucc 770973338977),(Int.negSucc 209014929886),(Int.negSucc 807631088894),(Int.negSucc 173165221452),ss_neg_11_0++ss_neg_11_1)]
theorem ok_ch_neg_r11:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r11=true:=cclOne (ccCat (ok_ss_neg_11_0.down) ok_ss_neg_11_1.down)
def ch_neg_b4:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.ofNat 9968887426),(Int.ofNat 16968160059),(Int.negSucc 4258704311),(Int.ofNat 21521054255),5,0x92a6dc04412e05fa50cefa3604a3c640e3aa04d1a74efa8a0306c587a5b673f687deff170e5403a22311dc19df4145cd4cd9a0105b88b3dddf),((Int.ofNat 14803119272),(Int.negSucc 10486049159),(Int.ofNat 15847897921),(Int.ofNat 0),3,0x47d06c8f900d3d7f9f8fef99b5f8607e011a527330fdf7340753577e7357847137df)]
private def ok_ch_neg_b4:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b4=true):=⟨by decide +kernel⟩
def ss_neg_14_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 399027068672) (Int.ofNat 173216178099) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x265fd3b8791d69d5f0148aee11ea4f76d7c03ee19d67b628ccdf08b21f731ee8cc8b7c01b60fd47b72802df002e2ea29ebb4c017c002f80817a2dca75f0041082a5e52cd077c01c7bd117857e125f009f695bddd861fd7c0329921b767124b5f28a02739a1127aecd05d85e
private def ok_ss_neg_14_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 399027068672) (Int.ofNat 173216178099) ss_neg_14_0 (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 397505060508) (Int.ofNat 141353719066)=true):=⟨by decide +kernel⟩
def ss_neg_14_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 397505060508) (Int.ofNat 141353719066) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2b9c811c430f81e5f0b07fbc991cb72037c2c84803a4bd19a8df0b305c991439fd477c2cceed665652ecedf0b29c0b816faa2b97c2c469db8617f589df0aeb8aeb19b79fcd7c0ae1d35e6bd6e2f5f0a7a48301c0f94817c28ce311073f5c3adf23a024c564727a767be4ede
private def ok_ss_neg_14_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 397505060508) (Int.ofNat 141353719066) ss_neg_14_1 (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 410458127634) (Int.ofNat 117929782791)=true):=⟨by decide +kernel⟩
def ss_neg_14_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 410458127634) (Int.ofNat 117929782791) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x210f631b07927baf80969d92abca3d80be25e7e4ac81a5076d379bc416e0349b858866bde17d02f97288308866116c2f89627d133601ce9ff6c0c5f50e1f3d6b56fbbd1c8be4cb2e7c3e2d1e90541f0be28fd5cea47f937f1f0a6b42d6117f05467c2a5b7e7043822bd1f1a33643ca7f4d8b52d8de
private def ok_ss_neg_14_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 410458127634) (Int.ofNat 117929782791) ss_neg_14_2 (Int.negSucc 32767) (Int.ofNat 14336) (Int.negSucc 415047860302) (Int.ofNat 97261874579)=true):=⟨by decide +kernel⟩
def ss_neg_14_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 14336) (Int.negSucc 415047860302) (Int.ofNat 97261874579) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 7 0xa3aa4f99cff2cd7c217be90468465e05f00190c5d1a2465ed7c00adfce568260d1df006c513459c4cf7d7c429e25756570ea3df1837757375f11e7d8df5e
private def ok_ss_neg_14_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 14336) (Int.negSucc 415047860302) (Int.ofNat 97261874579) ss_neg_14_3 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 414669125886) (Int.ofNat 86072475201)=true):=⟨by decide +kernel⟩
def ch_neg_r14:CL:=[((Int.negSucc 399027068672),(Int.ofNat 173216178099),(Int.negSucc 414669125886),(Int.ofNat 86072475201),ss_neg_14_0++ss_neg_14_1++ss_neg_14_2++ss_neg_14_3)]
theorem ok_ch_neg_r14:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r14=true:=cclOne (ccCat (ccCat (ccCat (ok_ss_neg_14_0.down) ok_ss_neg_14_1.down) ok_ss_neg_14_2.down) ok_ss_neg_14_3.down)
def ss_neg_15_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 277347960813) (Int.negSucc 214863471567) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xd4336556cc547f1f0b06fb275bd999c27c0afa33db714168f1f0279c9395c9c64a07c08e927c173174171f0201036d5cd51f467c07396145734a56c1f01a233b45cc5c9767c05f0903b72d587c9f015b73495ca6fc767c04fce8e7727ca381f32202f79df459cb509e825e
private def ok_ss_neg_15_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 277347960813) (Int.negSucc 214863471567) ss_neg_15_0 (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 255182136868) (Int.negSucc 180557663794)=true):=⟨by decide +kernel⟩
def ss_neg_15_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 255182136868) (Int.negSucc 180557663794) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2e671bef55deabf5f0bda9e25d46a9aa77c21050208b8cb032e5f08443004de1c070b17c21192d23d80bf7e3df08476da20617a0dea7c211dffcb38cbbe0b1f00467c7f1e4def8087c2111c218f99e8de51f08417b24967f29b7c7c0f72690964f4ab09f31a02203ea33d80950d58d47e
private def ok_ss_neg_15_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 255182136868) (Int.negSucc 180557663794) ss_neg_15_1 (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 222843990677) (Int.negSucc 162485313412)=true):=⟨by decide +kernel⟩
def ss_neg_15_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 222843990677) (Int.negSucc 162485313412) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x4133c52f662db03e204f6af9bcda4128f90f011756fc67cb0c3907ef32ad1aae931f1eb4285f608405b834573ab97d0be814320c1689507523217c403c851b531810459511fe2fb872ac3a4620231e8385f712072465c3fb0723b0be868fabf69d40230877c318be2c34e1cd5bef09a5f282978a6181009afdf0827e
private def ok_ss_neg_15_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 222843990677) (Int.negSucc 162485313412) ss_neg_15_2 (Int.negSucc 32767) (Int.ofNat 10240) (Int.negSucc 199275979308) (Int.negSucc 134560617465)=true):=⟨by decide +kernel⟩
def ss_neg_15_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 10240) (Int.negSucc 199275979308) (Int.negSucc 134560617465) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 4 0x4feb4edba14047cf9170117718341e09728a86f2320205e21ba5d6dff5ff42fa3a022858a465c0b38cf75e
private def ok_ss_neg_15_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 10240) (Int.negSucc 199275979308) (Int.negSucc 134560617465) ss_neg_15_3 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 192639118806) (Int.negSucc 123549389578)=true):=⟨by decide +kernel⟩
def ch_neg_r15:CL:=[((Int.negSucc 277347960813),(Int.negSucc 214863471567),(Int.negSucc 192639118806),(Int.negSucc 123549389578),ss_neg_15_0++ss_neg_15_1++ss_neg_15_2++ss_neg_15_3)]
theorem ok_ch_neg_r15:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r15=true:=cclOne (ccCat (ccCat (ccCat (ok_ss_neg_15_0.down) ok_ss_neg_15_1.down) ok_ss_neg_15_2.down) ok_ss_neg_15_3.down)
def ss_neg_16_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 392010453940) (Int.ofNat 14568333892) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x715eb6287d58cebe01d2bec7a12e1a2ef80760c5228198f52be01d670c3a05c26f0f807399a6a84517583e11c12394a1bf29f8f806bf003a896ae343e019b4363a2e66c00fb447f6c1a71622aac6dee0db9562a463ee32910be027384cb490b4549f0824c18e89d14cdba555e
private def ok_ss_neg_16_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 392010453940) (Int.ofNat 14568333892) ss_neg_16_0 (Int.ofNat 6144) (Int.ofNat 32768) (Int.negSucc 386548512996) (Int.ofNat 16709331518)=true):=⟨by decide +kernel⟩
def ss_neg_16_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 6144) (Int.ofNat 32768) (Int.negSucc 386548512996) (Int.ofNat 16709331518) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x10ceca32d41d05be45f01fb973f753ea6f848be221f01bc548f9f2517c4372089cb210906a2f883d8edf177ff45145f00251b2db18165128be2220a50b673e08a517c49153d5ed30c550a2f89d628665a2783a345f1515a17eb1dd77fe8bf8dbef1654b50c3b4217f8925ff3a9954863c5e
private def ok_ss_neg_16_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 6144) (Int.ofNat 32768) (Int.negSucc 386548512996) (Int.ofNat 16709331518) ss_neg_16_1 (Int.negSucc 32767) (Int.ofNat 24576) (Int.negSucc 380953905838) (Int.ofNat 14317447844)=true):=⟨by decide +kernel⟩
def ss_neg_16_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 24576) (Int.negSucc 380953905838) (Int.ofNat 14317447844) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 6 0xd59b17695de2b2a2f81c80002d1023eaf45f037aadc4a160be2c8be064c4b07487ba26917c0aadb2ea995102b22ff047d565122edf9fa885f
private def ok_ss_neg_16_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 24576) (Int.negSucc 380953905838) (Int.ofNat 14317447844) ss_neg_16_2 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 378413309037) (Int.ofNat 14435404544)=true):=⟨by decide +kernel⟩
def ch_neg_r16:CL:=[((Int.negSucc 392010453940),(Int.ofNat 14568333892),(Int.negSucc 378413309037),(Int.ofNat 14435404544),ss_neg_16_0++ss_neg_16_1++ss_neg_16_2)]
theorem ok_ch_neg_r16:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r16=true:=cclOne (ccCat (ccCat (ok_ss_neg_16_0.down) ok_ss_neg_16_1.down) ok_ss_neg_16_2.down)
def ss_neg_17_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 417455544310) (Int.negSucc 31754905838) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x25b7a0f56bcf87df00ab5b9ad534fd1d7c42e70fdf52e886adf00c2b515544350297c031bdfd94f501d2df00c767d9d36ea7e77c43137b114c525c15f00c0287052c66c8f7c02e7ec214a1091edf00b2f44ed24d4b217c42ae679b488487e5f102ed9c03e3165badea5e
private def ok_ss_neg_17_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 417455544310) (Int.negSucc 31754905838) ss_neg_17_0 (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 414631297924) (Int.negSucc 45324704457)=true):=⟨by decide +kernel⟩
def ss_neg_17_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 414631297924) (Int.negSucc 45324704457) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x4e13f2c5337413df09212c98956223297c040d954057b00e8df00df552e166511777c02d745aa5b1c7dadf0088277c170ce2557c016024485cca76ddf002766529736aaeb7c001f10555c66ed6df0033a20fd6dec3d17c016ad83d5a2a556df12330d0dc530aee81dbe
private def ok_ss_neg_17_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 8192) (Int.ofNat 32768) (Int.negSucc 414631297924) (Int.negSucc 45324704457) ss_neg_17_1 (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 418524935578) (Int.negSucc 60190064760)=true):=⟨by decide +kernel⟩
def ss_neg_17_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 418524935578) (Int.negSucc 60190064760) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x236cae5ba6302dc6f80d65d63e933c9e9be20db5aaaa8a57b71817bc817b47e1d8cfbdf8d17d02a77ee0702c17afa2f8274992950164305e26c5f10a1b0b684910ca2a8be40aee841a2cb6fe5f770be0560db6e49fbdcd5f095820d09309f5ed7c054d14da4e74194df11afb6dc23f266a2107de
private def ok_ss_neg_17_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 418524935578) (Int.negSucc 60190064760) ss_neg_17_2 (Int.negSucc 32767) (Int.ofNat 14336) (Int.negSucc 417911519950) (Int.negSucc 76204266321)=true):=⟨by decide +kernel⟩
def ss_neg_17_3:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 14336) (Int.negSucc 417911519950) (Int.negSucc 76204266321) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 7 0x11ee5fc58cae97f7c45444507604fae55f0179a91f574588317c46606d2559a5e9adf01ac85dc558921237c46de651b52b2d385f12b2a2211af24c2f0af5e
private def ok_ss_neg_17_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 14336) (Int.negSucc 417911519950) (Int.negSucc 76204266321) ss_neg_17_3 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 414669125886) (Int.negSucc 86072475200)=true):=⟨by decide +kernel⟩
def ch_neg_r17:CL:=[((Int.negSucc 417455544310),(Int.negSucc 31754905838),(Int.negSucc 414669125886),(Int.negSucc 86072475200),ss_neg_17_0++ss_neg_17_1++ss_neg_17_2++ss_neg_17_3)]
theorem ok_ch_neg_r17:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r17=true:=cclOne (ccCat (ccCat (ccCat (ok_ss_neg_17_0.down) ok_ss_neg_17_1.down) ok_ss_neg_17_2.down) ok_ss_neg_17_3.down)
def ch_neg_b5:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 371268144331),(Int.ofNat 10140570238),(Int.negSucc 368879545660),(Int.ofNat 8684227922),12,0x37a1c39a627e11a9be06afa63340ebd4a137c0a0f4b6691da8d426f8062633f5a14c3202a8df017498f929e81baa9be2149ad985ce561fd37c0475ea2ec47562ea6f81a203d5d7297baf4df047974f5a64fed169be0857b28343d4854937c8c2e2ea29aa8f9226fc0d51d6211e6cbaee8df)]
private def ok_ch_neg_b5:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b5=true):=⟨by decide +kernel⟩
def ss_neg_19_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 373407771408) (Int.negSucc 11388243565) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x11a46611238179b88be03e1d4724481387917c089c8bfc81f7ba022f811b208410d17b0b45f0212cc5223d53dc28be037b74624b6afe7517c8519aa449bc0e46a2f8062597713b220d145f004ec4b92728dab68bea14a394a69ef17eb117c870994e6ca05188a6fe09a5d2c9ef7680e34df
private def ok_ss_neg_19_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 373407771408) (Int.negSucc 11388243565) ss_neg_19_0 (Int.negSucc 24575) (Int.ofNat 32768) (Int.negSucc 376102881537) (Int.negSucc 12868293973)=true):=⟨by decide +kernel⟩
def ss_neg_19_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 24575) (Int.ofNat 32768) (Int.negSucc 376102881537) (Int.negSucc 12868293973) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 8 0x443477fa5491ff5517c0552c69cac08e91a2f8050e07c955a3fd745f20149b8c29b72cda8be009c4b3b50cc239517d43074a0d14fa302922f812319de6e1802ce988df104532ae77235d2f1e18df
private def ok_ss_neg_19_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 24575) (Int.ofNat 32768) (Int.negSucc 376102881537) (Int.negSucc 12868293973) ss_neg_19_1 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 378413309037) (Int.negSucc 14435404543)=true):=⟨by decide +kernel⟩
def ch_neg_r19:CL:=[((Int.negSucc 373407771408),(Int.negSucc 11388243565),(Int.negSucc 378413309037),(Int.negSucc 14435404543),ss_neg_19_0++ss_neg_19_1)]
theorem ok_ch_neg_r19:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r19=true:=cclOne (ccCat (ok_ss_neg_19_0.down) ok_ss_neg_19_1.down)
def ch_neg_b6:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 367071054749),(Int.ofNat 5998120692),(Int.negSucc 366174208000),(Int.ofNat 4799869884),8,0x26b5fd89a908a3eebbe0fe0e7d247700a59277c96ff68bab4ce169aef800e2b62949cb5df4df010dd46da9008d2e9be03d27fb94b74b2bd37c408144ecfaa21a6a6fc2fee254d1da57f549df)]
private def ok_ch_neg_b6:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b6=true):=⟨by decide +kernel⟩
def ch_neg_b7:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 367731994267),(Int.negSucc 6921175786),(Int.negSucc 368879545660),(Int.negSucc 8684227921),11,0x144b54c5c3f6e4537c8305cd16ae55af4a6f80ad317e53da29fd4df0093de888c2668cbc91be0449604246017cb937c4b137d1481f0349a6f8164d99e12fefce34df01cf85392ae328369be409cc99457fe870d37cdfb77fa4ad4179ca6fd09639fbd614ee7535df)]
private def ok_ch_neg_b7:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b7=true):=⟨by decide +kernel⟩
def ch_neg_b8:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 365702098647),(Int.ofNat 2771020902),(Int.negSucc 365405431582),(Int.ofNat 1669026044),6,0x922da9b6b7e23e2aef8098dab511a071fdc9df13eaa20530c3f8babbe01b73e55767bf82d77c939347e2b1db6d2aefb3f2b39c510d91c2c9df),((Int.negSucc 365896035683),(Int.negSucc 3527392632),(Int.negSucc 366174208000),(Int.negSucc 4799869883),6,0x8d084ff6de9a9a9aef82fa52e4d1c532f569df05f7b6812a28924abbe045483087a12e6bd77c0dbfacced37cf75aefc05d678afe7eaf20a5df)]
private def ok_ch_neg_b8:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b8=true):=⟨by decide +kernel⟩
def ch_neg_b9:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 31849350709),(Int.negSucc 18601111777),(Int.negSucc 4258704311),(Int.negSucc 21521054254),6,0x10f93af4c327ccc5444efd8093a5f5fbb112238259df20eab3e6c5b236df859df17e11e89e4eba460b5b9df12f5def7a9666d132199dfd249c7768620347979036ddf)]
private def ok_ch_neg_b9:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b9=true):=⟨by decide +kernel⟩
def ss_neg_25_0:List StR:=dSt 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 129318575892) (Int.ofNat 45017643426) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xae2c05714e3048b1217cc62bbe669f32a7d742f9a89ea959407c8eb685f10bedb84c47c43738d0be023fd8d728ddfa800a17c859e3e43516e8235942f90c8517de222df84f885f419de0fb64309c711d0be832d69e78bc9b05c917d060e1fc293e68a3a22fa0b5af18ea22b96e445f8473be3a04201eea0f5b5c5f
private def ok_ss_neg_25_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 129318575892) (Int.ofNat 45017643426) ss_neg_25_0 (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 163568047177) (Int.ofNat 89014775364)=true):=⟨by decide +kernel⟩
def ss_neg_25_1:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 163568047177) (Int.ofNat 89014775364) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x87da7af6fadd3468aad790726dcd110b8254f342fb0e38b7af2a90bbc645f61aac0433400fb7de8bf02fddcf20a0892d8517d85332f6996e05549a2fb08d6856321142786b85f000a5ab4262e04110a57078bea1e3186158657231b217d43b538d9310422bc042fb86cf232e628977eaa85f8340843c4c9e3e3c951145f
private def ok_ss_neg_25_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 16383) (Int.ofNat 32768) (Int.negSucc 163568047177) (Int.ofNat 89014775364) ss_neg_25_1 (Int.negSucc 32767) (Int.ofNat 2048) (Int.negSucc 190980541961) (Int.ofNat 121583736889)=true):=⟨by decide +kernel⟩
def ss_neg_25_2:List StR:=dSt 2 (Int.negSucc 32767) (Int.negSucc 32767) (Int.ofNat 2048) (Int.negSucc 190980541961) (Int.ofNat 121583736889) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 1 0x23bd4a5eb4962dbdfccde
private def ok_ss_neg_25_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.negSucc 32767) (Int.ofNat 2048) (Int.negSucc 190980541961) (Int.ofNat 121583736889) ss_neg_25_2 (Int.negSucc 32767) (Int.ofNat 0) (Int.negSucc 192639118806) (Int.ofNat 123549389579)=true):=⟨by decide +kernel⟩
def ch_neg_r25:CL:=[((Int.negSucc 129318575892),(Int.ofNat 45017643426),(Int.negSucc 192639118806),(Int.ofNat 123549389579),ss_neg_25_0++ss_neg_25_1++ss_neg_25_2)]
theorem ok_ch_neg_r25:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_r25=true:=cclOne (ccCat (ccCat (ok_ss_neg_25_0.down) ok_ss_neg_25_1.down) ok_ss_neg_25_2.down)
def ch_neg_b10:CL:=dLs 2 (Int.negSucc 32767) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 365668532461),(Int.negSucc 506699540),(Int.negSucc 365405431582),(Int.negSucc 1669026043),9,0x122975a557c57aa15df00980a64234de14453be45f92c0d629cbf9577c03563e309a894c9a6f8002202e53fc64eb4df00e286c2a6ce52029be02a36a01485db11537c055004be872e3bea6fa1f59b9659bd8c804df),((Int.negSucc 366452711346),(Int.ofNat 90413159),(Int.negSucc 366557309031),(Int.ofNat 0),2,0x80546b29dd8e0ae7df42b712e5ba50f2168bff)]
private def ok_ch_neg_b10:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 32767) (Int.ofNat 0) ch_neg_b10=true):=⟨by decide +kernel⟩
def aN:CL:=ch_neg_r0++ch_neg_r1++ch_neg_r2++ch_neg_r3++ch_neg_r4++ch_neg_r5++ch_neg_b0++ch_neg_b1++ch_neg_b2++ch_neg_b3++ch_neg_r10++ch_neg_r11++ch_neg_b4++ch_neg_r14++ch_neg_r15++ch_neg_r16++ch_neg_r17++ch_neg_b5++ch_neg_r19++ch_neg_b6++ch_neg_b7++ch_neg_b8++ch_neg_b9++ch_neg_r25++ch_neg_b10
theorem oaN:cclF B13 Q38 T16 mS ZMx TMx 32768 32768 (-32768) 0 aN=true:=cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (ok_ch_neg_r0) ok_ch_neg_r1) ok_ch_neg_r2) ok_ch_neg_r3) ok_ch_neg_r4) ok_ch_neg_r5) ok_ch_neg_b0.down) ok_ch_neg_b1.down) ok_ch_neg_b2.down) ok_ch_neg_b3.down) ok_ch_neg_r10) ok_ch_neg_r11) ok_ch_neg_b4.down) ok_ch_neg_r14) ok_ch_neg_r15) ok_ch_neg_r16) ok_ch_neg_r17) ok_ch_neg_b5.down) ok_ch_neg_r19) ok_ch_neg_b6.down) ok_ch_neg_b7.down) ok_ch_neg_b8.down) ok_ch_neg_b9.down) ok_ch_neg_r25) ok_ch_neg_b10.down
def ss_p32_0_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3686376847436) (Int.ofNat 20142557779106) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2c25742b1d6bc772420b0ef462c6d869f49002c50ae671956cd02420b1902e0c5d2d0089002c75e967153f0a82400b21922ec4cc8d489082c9529cb1124c8a2400b28a33fc3c5b36c9002cae728f0d084cc2400b2e36a7c2be53889082cc1c52708e9da124c552955262131947ae4bc364
private def ok_ss_p32_0_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3686376847436) (Int.ofNat 20142557779106) ss_p32_0_0 (Int.ofNat 35840) (Int.ofNat 32768) (Int.ofNat 4990389425430) (Int.ofNat 20122696606656)=true):=⟨by decide +kernel⟩
def ss_p32_0_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 35840) (Int.ofNat 32768) (Int.ofNat 4990389425430) (Int.ofNat 20122696606656) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x18bec090fcf556b32e91b1881c98ca40a0d95f61732feb2dc06d04155139fb9ace97f921055965afe673e52648015792bd598cfede1262e301c2e13b18ccb128ab347262f10203ba7c41ccb56f69beb41056ff0c4e532deae48015cf7d3993c907812105779d06e4b185e0498adc04fdf343f332a93b88a9c829af205819a1993b2afc40f8868
private def ok_ss_p32_0_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 35840) (Int.ofNat 32768) (Int.ofNat 4990389425430) (Int.ofNat 20122696606656) ss_p32_0_1 (Int.ofNat 39680) (Int.ofNat 32768) (Int.ofNat 6627505629702) (Int.ofNat 20060614265220)=true):=⟨by decide +kernel⟩
def ss_p32_0_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 39680) (Int.ofNat 32768) (Int.ofNat 6627505629702) (Int.ofNat 20060614265220) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1026f8d77b56790f024209cf48b0d526cef8931b9819e40a05b66699699b7f931d481bc10bcc4e66d60b0461a08283d9d834d0b4b22420a1e65f7d2c8671491028b3ed874935d3224c66e05841a3015998b423757e4c6ca05ff83a6ff999842a6796820a633e68d05cd08c91029bf331f3f7e24b24c65a0530617f1b99837136a864
private def ok_ss_p32_0_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 39680) (Int.ofNat 32768) (Int.ofNat 6627505629702) (Int.ofNat 20060614265220) ss_p32_0_2 (Int.ofNat 43264) (Int.ofNat 32768) (Int.ofNat 8168415449760) (Int.ofNat 19967003514431)=true):=⟨by decide +kernel⟩
def ss_p32_0_3:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 43264) (Int.ofNat 32768) (Int.ofNat 8168415449760) (Int.ofNat 19967003514431) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xd14a098491aa039a25f54a7a68408b9956bdb689ac89102340ced36bf006324208e66402da8e62c8931fd8211da54bb667a50b815b9341a822d0e569fe67f21b39e9a1024eb668b6339686242094ee4a7d85c1d70910258a08ff5fa431124c76e07653ff84999c5bb48d6e4c7da07d7a3cefb99d6fb810168c7720764ab8f2b99c5f5ca5a64
private def ok_ss_p32_0_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 43264) (Int.ofNat 32768) (Int.ofNat 8168415449760) (Int.ofNat 19967003514431) ss_p32_0_3 (Int.ofNat 47104) (Int.ofNat 32768) (Int.ofNat 9839631705752) (Int.ofNat 19831592308392)=true):=⟨by decide +kernel⟩
def ss_p32_0_4:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 47104) (Int.ofNat 32768) (Int.ofNat 9839631705752) (Int.ofNat 19831592308392) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x46da5e44a22328115111be1ca968877afc7446716240ea218943a91349782a8c106c8669ab9433df90453b660205903f405b246939056058859bcd39819bbfb423dff663dfb340da49a2ec13cf7a2e8b347823f64bc822a03ca829c790389e5234708281fcdb20e690e83e0bda10216b48af744055724d14a0983d422c79a262a3c1e64
private def ok_ss_p32_0_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 47104) (Int.ofNat 32768) (Int.ofNat 9839631705752) (Int.ofNat 19831592308392) ss_p32_0_4 (Int.ofNat 51200) (Int.ofNat 32768) (Int.ofNat 11652115690456) (Int.ofNat 19652265013303)=true):=⟨by decide +kernel⟩
def ss_p32_0_5:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 51200) (Int.ofNat 32768) (Int.ofNat 11652115690456) (Int.ofNat 19652265013303) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x6aab064cf2e10acd8e1fa80cf20924ed4807f262ed5f748d5720cad9713b39b25c8cc5968455597fea2589c32513517830610551166b906c6b8390492dd97e9192679c04a46a39061794abedcd76a6735db4330f0cb3d12013be2888c7cbeb744773e3d22332f2604d11b7b8d489a68c169cfa0f033539e6d999c82aeca16eb5d448bb5542d85e468
private def ok_ss_p32_0_5:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 51200) (Int.ofNat 32768) (Int.ofNat 11652115690456) (Int.ofNat 19652265013303) ss_p32_0_5 (Int.ofNat 55552) (Int.ofNat 32768) (Int.ofNat 13618423961248) (Int.ofNat 19430381301427)=true):=⟨by decide +kernel⟩
def ss_p32_0_6:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 55552) (Int.ofNat 32768) (Int.ofNat 13618423961248) (Int.ofNat 19430381301427) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x38328370146217e6faf7edab9a109f77f468a0bb22a44d76e0d7a8d3c499ba5920316e41245dc828c65017a8d091af941b0c8acb27375f24cb4ad0c6bc4ccf44fa31e5a26b3b0693fddad6cdb4f3da20f20923cd0d563277dbd8848d6d20d372daccf9b73c4aea568443aaf31a2713a67111917b67ae89babd1844d5ea0ce44dc4139b42d0c6ee64
private def ok_ss_p32_0_6:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 55552) (Int.ofNat 32768) (Int.ofNat 13618423961248) (Int.ofNat 19430381301427) ss_p32_0_6 (Int.ofNat 59904) (Int.ofNat 32768) (Int.ofNat 15631422063231) (Int.ofNat 19186722819421)=true):=⟨by decide +kernel⟩
def ss_p32_0_7:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 59904) (Int.ofNat 32768) (Int.ofNat 15631422063231) (Int.ofNat 19186722819421) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x8abf7c610a5fe526a48124f90af094ccc92cc90228e09d9329b11ad2d204906bec7f538c35cfa40925447f52a76206f248125382ad8d4f4206929024b930b6aa9f54c0c523878837b423af3e70f026fd21a1854c51fa8a03e3ac44e0d60dc7ef87e59bf5f2b0ffe4127854a7cd505f11a4902c9621b85eb5603b7e1ce806f68
private def ok_ss_p32_0_7:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 59904) (Int.ofNat 32768) (Int.ofNat 15631422063231) (Int.ofNat 19186722819421) ss_p32_0_7 (Int.ofNat 65536) (Int.ofNat 32768) (Int.ofNat 18308187903839) (Int.ofNat 18858309997555)=true):=⟨by decide +kernel⟩
def ss_p32_0_8:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 65536) (Int.ofNat 32768) (Int.ofNat 18308187903839) (Int.ofNat 18858309997555) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xe0d42bae447ad05d01238325e62dd1f70b818481045f1884da40521c2690208b2541c4483723ead204114bca9e290c55a1e240822639f2352232f4c24810445afa42245a999829022fd5022b28dbeec052045dd7e7ec5201a1392408b7ec84c4a48eeaf0481168174c614a2483f2902cffa1bc353d61bb990bf83d468
private def ok_ss_p32_0_8:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 65536) (Int.ofNat 32768) (Int.ofNat 18308187903839) (Int.ofNat 18858309997555) ss_p32_0_8 (Int.ofNat 71680) (Int.ofNat 32768) (Int.ofNat 21313997013440) (Int.ofNat 18509457142877)=true):=⟨by decide +kernel⟩
def ss_p32_0_9:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 71680) (Int.ofNat 32768) (Int.ofNat 21313997013440) (Int.ofNat 18509457142877) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x5093744e0a2a92584a91424628c7a8b0907dba4508f5d99922db8bd8e918233b29f28bd3dc48a4508a35a5f230e76cfe91821cdc2608c9ff62e246083ef775a3417d162918201772588d6b9a8ba4707c8111ca3742ad5091c1e1627e48e34e744a46073e401fa3a6034ca902de4a19eeb09ca7bb2584461868
private def ok_ss_p32_0_9:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 71680) (Int.ofNat 32768) (Int.ofNat 21313997013440) (Int.ofNat 18509457142877) ss_p32_0_9 (Int.ofNat 77824) (Int.ofNat 32768) (Int.ofNat 24391802647767) (Int.ofNat 18193113055463)=true):=⟨by decide +kernel⟩
def ss_p32_0_10:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 77824) (Int.ofNat 32768) (Int.ofNat 24391802647767) (Int.ofNat 18193113055463) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x309955ea02196c2d7c90c267616ee86ac95a924309a34664a1c00b4d490c2699e7b48755c51ca4309a6f93721eb537ae9102692737e8806b57e244099f3d69a21879ba4910265acdd088beca61a44098ad7ee22475147891025ee113e897d3952244096892d92277a1858902ea7216c441738fbc4fb7a84b68
private def ok_ss_p32_0_10:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 77824) (Int.ofNat 32768) (Int.ofNat 24391802647767) (Int.ofNat 18193113055463) ss_p32_0_10 (Int.ofNat 83968) (Int.ofNat 32768) (Int.ofNat 27519378173496) (Int.ofNat 17920930495845)=true):=⟨by decide +kernel⟩
def ss_p32_0_11:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 83968) (Int.ofNat 32768) (Int.ofNat 27519378173496) (Int.ofNat 17920930495845) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x108aaf2ad2cbe361450423156486b67791294208dee07fae85d5d850423ddbaa4bdd8a23142090ee8352106ef62c9082494c1de845c150ba42093a2982a127a53089082536d0ba84e33f75242095fb01fa14a859b890c25bfef5085731959a42097e74b7216f91884902ed42132c80e48fbd0d25730e68
private def ok_ss_p32_0_11:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 83968) (Int.ofNat 32768) (Int.ofNat 27519378173496) (Int.ofNat 17920930495845) ss_p32_0_11 (Int.ofNat 90112) (Int.ofNat 32768) (Int.ofNat 30676632614788) (Int.ofNat 17694380558354)=true):=⟨by decide +kernel⟩
def ss_p32_0_12:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 90112) (Int.ofNat 32768) (Int.ofNat 30676632614788) (Int.ofNat 17694380558354) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x748b94fa48e05365001d9d7242945c8b19410785fca925a674d05001e9234d498f0b1c14107c300dfa6d87aa65041f8525449dee40994007ff572aa8259d04504207467d8a35b425941083a8027298f592a504215ddc0ca93d8ec1410873eaa9ab171b7e502ee720fc57d24a7bd73ef0dd368
private def ok_ss_p32_0_12:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 90112) (Int.ofNat 32768) (Int.ofNat 30676632614788) (Int.ofNat 17694380558354) ss_p32_0_12 (Int.ofNat 96256) (Int.ofNat 32768) (Int.ofNat 33848709542074) (Int.ofNat 17509040433758)=true):=⟨by decide +kernel⟩
def ss_p32_0_13:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 96256) (Int.ofNat 32768) (Int.ofNat 33848709542074) (Int.ofNat 17509040433758) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x40762e223e1944f384cc1d2af82183e4976134073211e8e063a7244cc1c63b56980b10a253406ff5f3060b6ae934cc1b95d5f984eed7153406cb3da4e1bb72494c8753f2c6779e055409f5ff3006cee52022a3c9865001bb4aba08c57f5f140070b964da38da346502eef20cd7224ab3bd9fdb905268
private def ok_ss_p32_0_13:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 96256) (Int.ofNat 32768) (Int.ofNat 33848709542074) (Int.ofNat 17509040433758) ss_p32_0_13 (Int.ofNat 98304) (Int.ofNat 28672) (Int.ofNat 34803527064617) (Int.ofNat 15329717608918)=true):=⟨by decide +kernel⟩
def ss_p32_0_14:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 28672) (Int.ofNat 34803527064617) (Int.ofNat 15329717608918) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x40840e6296aa5ba2c4d020d3db21a70ef22934082789b8e8e78a124d02062dd0fa044dae134080897166740d12a4d01fdd00ef99d98ce93407e4c919e5b1f2444d01f451d6b93cdfd893407bccff0643b07e44d01e9ddc458e2215f93307915027e2dbeeae4c2f8eaf87856e42f83055bdc4ce6
private def ok_ss_p32_0_14:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 28672) (Int.ofNat 34803527064617) (Int.ofNat 15329717608918) ss_p32_0_14 (Int.ofNat 98304) (Int.ofNat 22528) (Int.ofNat 34650753073274) (Int.ofNat 12110867524311)=true):=⟨by decide +kernel⟩
def ss_p32_0_15:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 22528) (Int.ofNat 34650753073274) (Int.ofNat 12110867524311) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x4083770b5616c3bbfa8d02114dd4f856add7ea3408504d2661495ff3a8d02163297f84e0f0a7234085ec7ece127522708d021897d23845a9e272350863aa5ce106416b88d0218b0d45bd89199934085fc46fee65496c4d0216b2015b5b56849340853e83dec7aab684c2fbe2fb75bdc3c382db65fab4e6
private def ok_ss_p32_0_15:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 22528) (Int.ofNat 34650753073274) (Int.ofNat 12110867524311) ss_p32_0_15 (Int.ofNat 98304) (Int.ofNat 16384) (Int.ofNat 34512240835720) (Int.ofNat 8852323339371)=true):=⟨by decide +kernel⟩
def ss_p32_0_16:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 16384) (Int.ofNat 34512240835720) (Int.ofNat 8852323339371) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x306a4ff66e23fd27708cc1b617db588bbe4c4a3307086bbb621dd54c48d01cd491d58831cc2ba34075e8cde61fade65e8cc1e12ac7f87a48beca3407a7881e61d74c0728d01f1cbcff8715916023307e3ae40e1b37646e8d01ff453c986862ec2a3408137510618fadf028c2feeafe94d31d27826f38ae6ae6
private def ok_ss_p32_0_16:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 16384) (Int.ofNat 34512240835720) (Int.ofNat 8852323339371) ss_p32_0_16 (Int.ofNat 98304) (Int.ofNat 10240) (Int.ofNat 34402657571596) (Int.ofNat 5555030339475)=true):=⟨by decide +kernel⟩
def ss_p32_0_17:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 10240) (Int.ofNat 34402657571596) (Int.ofNat 5555030339475) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x234b84fe52e1596e28c4e873cc14b5f3923a323f5dcfad2cd66f2a8c8111e0b0f8b08b6cb2330496986c62b62d6ea8c8138be5db8aa5c64f232052c851f629c0602a8cc15cc79af8a37dbdba3305b6ac3c627f50f3c8cc17dc650d89c082b5a3306345403e26072f2c8c4097b01584e486781b4c25c4be6
private def ok_ss_p32_0_17:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 10240) (Int.ofNat 34402657571596) (Int.ofNat 5555030339475) ss_p32_0_17 (Int.ofNat 98304) (Int.ofNat 4096) (Int.ofNat 34337441299976) (Int.ofNat 2227389835633)=true):=⟨by decide +kernel⟩
def ss_p32_0_18:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 4096) (Int.ofNat 34337441299976) (Int.ofNat 2227389835633) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 8 0x60f430530af1ac88c0306a3694c255e17231121dedd5306adda88c06055f994c0bde1ba311dfd6d4d2fe3882a8c48f4805d4be1d75f232298fa0952f1b59768c40b53031917c9a780b4607e81e6
private def ok_ss_p32_0_18:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 4096) (Int.ofNat 34337441299976) (Int.ofNat 2227389835633) ss_p32_0_18 (Int.ofNat 98304) (Int.ofNat 0) (Int.ofNat 34324457239306) (Int.ofNat 0)=true):=⟨by decide +kernel⟩
def ch_p32_r0:CL:=[((Int.ofNat 3686376847436),(Int.ofNat 20142557779106),(Int.ofNat 34324457239306),(Int.ofNat 0),ss_p32_0_0++ss_p32_0_1++ss_p32_0_2++ss_p32_0_3++ss_p32_0_4++ss_p32_0_5++ss_p32_0_6++ss_p32_0_7++ss_p32_0_8++ss_p32_0_9++ss_p32_0_10++ss_p32_0_11++ss_p32_0_12++ss_p32_0_13++ss_p32_0_14++ss_p32_0_15++ss_p32_0_16++ss_p32_0_17++ss_p32_0_18)]
theorem ok_ch_p32_r0:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r0=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ok_ss_p32_0_0.down) ok_ss_p32_0_1.down) ok_ss_p32_0_2.down) ok_ss_p32_0_3.down) ok_ss_p32_0_4.down) ok_ss_p32_0_5.down) ok_ss_p32_0_6.down) ok_ss_p32_0_7.down) ok_ss_p32_0_8.down) ok_ss_p32_0_9.down) ok_ss_p32_0_10.down) ok_ss_p32_0_11.down) ok_ss_p32_0_12.down) ok_ss_p32_0_13.down) ok_ss_p32_0_14.down) ok_ss_p32_0_15.down) ok_ss_p32_0_16.down) ok_ss_p32_0_17.down) ok_ss_p32_0_18.down)
def ss_p32_1_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3078621061529) (Int.negSucc 4163829081374) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x899a23a4d0c744333c8026a14c6c42e06a47f2089b4e90610a8e9e0fc8226ffa4ae4266d0b732089c95728908a7b6c7c822744d9a65ed05ecea089d78a25d6c08245a82277155695734482ea089df9ac754d9e1b3a82278573b24f9c2c8ea109e19e0912f4a7bca841fa066af7c3098854b0658b68
private def ok_ss_p32_1_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 3078621061529) (Int.negSucc 4163829081374) ss_p32_1_0 (Int.ofNat 38912) (Int.ofNat 32768) (Int.ofNat 3501211243712) (Int.negSucc 4037581509279)=true):=⟨by decide +kernel⟩
def ss_p32_1_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 38912) (Int.ofNat 32768) (Int.ofNat 3501211243712) (Int.negSucc 4037581509279) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x86d7c12d17779ba5c8022403ad645a5d19372008b0dbaa115b44ac1c80233f95af4533b9a0f2008ed2ee1913e75437c802422ed3544bf72ebb2009228e395121281f9c8224eaada244496a5e720095116c8d103771efc822597519543d20227f200978e85690e57985dc842da0dbe21eaa587f28b572568
private def ok_ss_p32_1_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 38912) (Int.ofNat 32768) (Int.ofNat 3501211243712) (Int.negSucc 4037581509279) ss_p32_1_1 (Int.ofNat 45056) (Int.ofNat 32768) (Int.ofNat 3891514056530) (Int.negSucc 3819872797422)=true):=⟨by decide +kernel⟩
def ss_p32_1_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 45056) (Int.ofNat 32768) (Int.ofNat 3891514056530) (Int.negSucc 3819872797422) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x46446385120c6fe6bc8119efe96848073ed872006b1eaaa91f6ca92cc811b98af2c47ad98183204718b67291dfa7885c801d261273474e51edf204778918011c732266c801e9765cb46ea16c2f2047d159da11ad941efc801fec44464681893f3200822fe5b1192f4f95c842ea1472c83a058709afdb2768
private def ok_ss_p32_1_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 45056) (Int.ofNat 32768) (Int.ofNat 3891514056530) (Int.negSucc 3819872797422) ss_p32_1_2 (Int.ofNat 51200) (Int.ofNat 32768) (Int.ofNat 4223393591816) (Int.negSucc 3522891917900)=true):=⟨by decide +kernel⟩
def ss_p32_1_3:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 51200) (Int.ofNat 32768) (Int.ofNat 4223393591816) (Int.negSucc 3522891917900) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x433d116052656d202c830e0e7be84984a8ec320c3c96872525c454c1c831039483d495b0922320c452419c1250a579cc81125479ea4927cdd1320c4d6d1ae9242b10dbc81145d178748eb8d4b7204556676952328f7dac831650911b48a6ebb372045d06c2052206b199c8427219d00377d585a7e08a9368
private def ok_ss_p32_1_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 51200) (Int.ofNat 32768) (Int.ofNat 4223393591816) (Int.negSucc 3522891917900) ss_p32_1_3 (Int.ofNat 57344) (Int.ofNat 32768) (Int.ofNat 4475331770781) (Int.negSucc 3168198495440)=true):=⟨by decide +kernel⟩
def ss_p32_1_4:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 57344) (Int.ofNat 32768) (Int.ofNat 4475331770781) (Int.negSucc 3168198495440) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x141f8ba22a63ed1f4c85098acb0299f416372146cb6bb4a6b07bc1c852cfccb829b643bfb20cfbbc564a6f6a390c8550fb7ab29c249e5720d8c63baca71092e8c85753e78a29c339bab20c21d8cfb126fe2e3ec830997e91549b91f1f320c2ae1fdc526bfedc7c841521d21eeea2983f067c80d68
private def ok_ss_p32_1_4:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 57344) (Int.ofNat 32768) (Int.ofNat 4475331770781) (Int.negSucc 3168198495440) ss_p32_1_4 (Int.ofNat 63488) (Int.ofNat 32768) (Int.ofNat 4635272101413) (Int.negSucc 2785126469221)=true):=⟨by decide +kernel⟩
def ss_p32_1_5:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 63488) (Int.ofNat 32768) (Int.ofNat 4635272101413) (Int.negSucc 2785126469221) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1c2f5726cf2075150ac870b0c761ec846fe73721428ea563f21bc7e42c8709606e1dc8958874b21421f93c1b22e86813c877949061a8dcb661f215a8e4ab2a3f50471c875abbe60a91b9f5cb2152b60d4ea4dee050c853a9581ca951741ef214a7ee5cea5a2f9afc8375a1dfb49cb85821f6c77f868
private def ok_ss_p32_1_5:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 63488) (Int.ofNat 32768) (Int.ofNat 4635272101413) (Int.negSucc 2785126469221) ss_p32_1_5 (Int.ofNat 69632) (Int.ofNat 32768) (Int.ofNat 4704644293758) (Int.negSucc 2405351163191)=true):=⟨by decide +kernel⟩
def ss_p32_1_6:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 69632) (Int.ofNat 32768) (Int.ofNat 4704644293758) (Int.negSucc 2405351163191) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x314a18d7c2ebf980f444b942f0712797b2cc5dc0a70b20cbb86b70e06f0f40c8ef5d20c948681e61a016026d04718fc14435fe3131a977cb8c87105873f4c6d79a7f721c3f3e1b071c232f7ac870f3d2c31c739521d721c3a85a07b1da42e04c870dfc4782c797d5f3b21c353782d71f163cc0c834d21c819859a5fb7a072a48
private def ok_ss_p32_1_6:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 69632) (Int.ofNat 32768) (Int.ofNat 4704644293758) (Int.negSucc 2405351163191) ss_p32_1_6 (Int.ofNat 76800) (Int.ofNat 32768) (Int.ofNat 4690759404406) (Int.negSucc 2000693862642)=true):=⟨by decide +kernel⟩
def ss_p32_1_7:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 76800) (Int.ofNat 32768) (Int.ofNat 4690759404406) (Int.negSucc 2000693862642) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2bcaf4fb5dc6e12963f405798f7e59b8fb62eeee80b73767a5472398ec7fd016e7837d77e5015a429a02dcffab262cb30701c3405fa15833dd98de3be2e80bf44474d8736f8a3bed016e8911be7e78e57385a02fd0d37f61d08976877405fa037e2efa405daef680bf3bc873134e1c7b7ed06242315cfe8b9581f9b0aa43f0
private def ok_ss_p32_1_7:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 76800) (Int.ofNat 32768) (Int.ofNat 4690759404406) (Int.negSucc 2000693862642) ss_p32_1_7 (Int.ofNat 89088) (Int.ofNat 32768) (Int.ofNat 4523134809027) (Int.negSucc 1453153012278)=true):=⟨by decide +kernel⟩
def ss_p32_1_8:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 89088) (Int.ofNat 32768) (Int.ofNat 4523134809027) (Int.negSucc 1453153012278) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x115d8d2298a581ac955c20b98ad77142433d46b8407a09d36338b1fdb790c6e13dcf34fc5665e14036025bbe055c3d4369eaec04f7bba0a19b8d58f4580a6ff67c6330959381bd014e0e9f53b617989575a029c3c73fc8c39dbbcf740538b5f708188ae08d3680af1e2221ab147e731ad046d2229b94814d84425da345f0
private def ok_ss_p32_1_8:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 89088) (Int.ofNat 32768) (Int.ofNat 4523134809027) (Int.negSucc 1453153012278) ss_p32_1_8 (Int.ofNat 98304) (Int.ofNat 29696) (Int.ofNat 4433974574685) (Int.negSucc 1095479803899)=true):=⟨by decide +kernel⟩
def ss_p32_1_9:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 29696) (Int.ofNat 4433974574685) (Int.negSucc 1095479803899) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x20c455ac884ab4fdb333841896b77e6934a821fe708b132f0acd2277b006ce10624f238723d00bb999c22c433d10046aca053f384587259ca28b8858e3e70830b05ef7d139cbefdce1160e2e9ffa20af8ea79c22c0a5812b43509369738417ecba9a0852e275a6708af82f05957a5556dae41ea15a6b5c039867c4147ea6e
private def ok_ss_p32_1_9:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 29696) (Int.ofNat 4433974574685) (Int.negSucc 1095479803899) ss_p32_1_9 (Int.ofNat 98304) (Int.ofNat 17408) (Int.ofNat 4748223772747) (Int.negSucc 743947263651)=true):=⟨by decide +kernel⟩
def ss_p32_1_10:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 17408) (Int.ofNat 4748223772747) (Int.negSucc 743947263651) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x411635a202b8e62d619d04f72ac36acaba91be751628a765aabc619f19d4610fa7f2a9114f72e761a2c01cfa9c45865f9d86f7db25ca4f8234ce761d5d8a6228b2f7ae39dc7a9a2e38a092a18a6771fbb5a9f2794889579dc82760d3a9c0fabb2670830a78c21133a01a67ce505a2228b468358545b570256e
private def ok_ss_p32_1_10:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 17408) (Int.ofNat 4748223772747) (Int.negSucc 743947263651) ss_p32_1_10 (Int.ofNat 98304) (Int.ofNat 5120) (Int.ofNat 4946558461851) (Int.negSucc 238459707109)=true):=⟨by decide +kernel⟩
def ss_p32_1_11:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 5120) (Int.ofNat 4946558461851) (Int.negSucc 238459707109) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 5 0x6246f8e3958e522b39030e43a756496a0acce2122e727758d134a8f3985fd7dc416173b319ce547a2bd9dd4b9581c186ded36e
private def ok_ss_p32_1_11:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 5120) (Int.ofNat 4946558461851) (Int.negSucc 238459707109) ss_p32_1_11 (Int.ofNat 98304) (Int.ofNat 0) (Int.ofNat 4967655040897) (Int.ofNat 0)=true):=⟨by decide +kernel⟩
def ch_p32_r1:CL:=[((Int.ofNat 3078621061529),(Int.negSucc 4163829081374),(Int.ofNat 4967655040897),(Int.ofNat 0),ss_p32_1_0++ss_p32_1_1++ss_p32_1_2++ss_p32_1_3++ss_p32_1_4++ss_p32_1_5++ss_p32_1_6++ss_p32_1_7++ss_p32_1_8++ss_p32_1_9++ss_p32_1_10++ss_p32_1_11)]
theorem ok_ch_p32_r1:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r1=true:=cclOne (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ccCat (ok_ss_p32_1_0.down) ok_ss_p32_1_1.down) ok_ss_p32_1_2.down) ok_ss_p32_1_3.down) ok_ss_p32_1_4.down) ok_ss_p32_1_5.down) ok_ss_p32_1_6.down) ok_ss_p32_1_7.down) ok_ss_p32_1_8.down) ok_ss_p32_1_9.down) ok_ss_p32_1_10.down) ok_ss_p32_1_11.down)
def ss_p32_2_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 46859666629) (Int.ofNat 1420282554652) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1440c527051ac6447a20b889f85b3a2a33687441912611aaf43860e86882e2730deea82c0aa0d10645397123504f6dde220c8b24baea22352786441b17c352dd483f5408883632a4c63299b56d41106c6bd26151497b10d220d8e5335f22c792716441d1e6263a3420c089e508225c414cf5456970149989296c41
private def ok_ss_p32_2_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 46859666629) (Int.ofNat 1420282554652) ss_p32_2_0 (Int.ofNat 57344) (Int.ofNat 32768) (Int.ofNat 83959614935) (Int.ofNat 1313976460817)=true):=⟨by decide +kernel⟩
def ss_p32_2_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 57344) (Int.ofNat 32768) (Int.ofNat 83959614935) (Int.ofNat 1313976460817) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x10a557bd86167ec9fc85f500b8e9fd1f60b3eb032338bf62e6ae37884e61d02e207465d40f490a2e494fc40e8e027de8a150e67a5881f1ef3672642b41fad710221a2510ede42c03e05710223a631f20f42c2e72e310225aaadc0ac42b78201f10227afe03f7542978f77310229b5e967a14259e2c7b1022ba4189e082d5702dcf2eec2c81
private def ok_ss_p32_2_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 57344) (Int.ofNat 32768) (Int.ofNat 83959614935) (Int.ofNat 1313976460817) ss_p32_2_1 (Int.ofNat 98304) (Int.ofNat 24576) (Int.ofNat 122742294513) (Int.ofNat 1203163679778)=true):=⟨by decide +kernel⟩
def ss_p32_2_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 24576) (Int.ofNat 122742294513) (Int.ofNat 1203163679778) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 6 0x10cea7ac2c515c475d0be01d598ea1899f6e50217c44120bf7f11f0684a42f808da4ce4620e665c485f012ebb60fc3b405c590be20d409f66fd0b7034dc9fda7c5f
private def ok_ss_p32_2_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 24576) (Int.ofNat 122742294513) (Int.ofNat 1203163679778) ss_p32_2_2 (Int.ofNat 98304) (Int.ofNat 0) (Int.ofNat 84408799716) (Int.ofNat 1166767776031)=true):=⟨by decide +kernel⟩
def ch_p32_r2:CL:=[((Int.ofNat 46859666629),(Int.ofNat 1420282554652),(Int.ofNat 84408799716),(Int.ofNat 1166767776031),ss_p32_2_0++ss_p32_2_1++ss_p32_2_2)]
theorem ok_ch_p32_r2:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r2=true:=cclOne (ccCat (ccCat (ok_ss_p32_2_0.down) ok_ss_p32_2_1.down) ok_ss_p32_2_2.down)
def ss_p32_3_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 124586393109) (Int.negSucc 1116250730052) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x21987239c548f713f57102219dc7ed58496ab127b10223a43299aa49c730f631036aa271368205cdb6e34d902a181239628501c8e8e105434dfcb2909f3d274c20a873fb605a1396824384150fdfbcf6426116b57082a22b0b954848c62d5610544b9ef4a108814c03c20a8a4579ca2f6bcc67441f240470d58c2703a3dbdd54c41
private def ok_ss_p32_3_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 124586393109) (Int.negSucc 1116250730052) ss_p32_3_0 (Int.ofNat 65536) (Int.ofNat 32768) (Int.negSucc 18183275853) (Int.negSucc 1125728933977)=true):=⟨by decide +kernel⟩
def ss_p32_3_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 65536) (Int.ofNat 32768) (Int.negSucc 18183275853) (Int.negSucc 1125728933977) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x10598463c95cc675942fa028e5b1d2a8131a685f61e693a4a52274c610be2048e644c3dc08cec6ffff17e516f96d8951ba2fec40cac7b8b412d3f68278819700673e26105a85b1036117781448d006022e206c2b455fe11bdc4406c40e86aa406e23ba08ea7881d105cae6147f56ccef10223e69754039204e4810cb6c81
private def ok_ss_p32_3_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 65536) (Int.ofNat 32768) (Int.negSucc 18183275853) (Int.negSucc 1125728933977) ss_p32_3_1 (Int.ofNat 98304) (Int.ofNat 16384) (Int.ofNat 65625581534) (Int.negSucc 1138446995562)=true):=⟨by decide +kernel⟩
def ss_p32_3_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 16384) (Int.ofNat 65625581534) (Int.negSucc 1138446995562) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 4 0x8123099748ae80126a17c9c773698962bc2c442fa29309f712c8eecce85ff540d7da5e90701ed499f7ec5f
private def ok_ss_p32_3_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 16384) (Int.ofNat 65625581534) (Int.negSucc 1138446995562) ss_p32_3_2 (Int.ofNat 98304) (Int.ofNat 0) (Int.ofNat 84408799716) (Int.negSucc 1166767776030)=true):=⟨by decide +kernel⟩
def ch_p32_r3:CL:=[((Int.negSucc 124586393109),(Int.negSucc 1116250730052),(Int.ofNat 84408799716),(Int.negSucc 1166767776030),ss_p32_3_0++ss_p32_3_1++ss_p32_3_2)]
theorem ok_ch_p32_r3:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r3=true:=cclOne (ccCat (ccCat (ok_ss_p32_3_0.down) ok_ss_p32_3_1.down) ok_ss_p32_3_2.down)
def ss_p32_4_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 386408510356) (Int.ofNat 493518518605) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x215786aba9c70cb79104c2a88513d4082ab12208854555cfa8efe38444130a796d6f5380de10882214e1d57aaa2456a1104429cafded5a900382209853fc7792c23f79644110a9708155a101eec8826156fd3e4b81dae51104c2b800ce179587c22208858614a12107bb2f2841b440a99fd7947011a8481bcc41
private def ok_ss_p32_4_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 386408510356) (Int.ofNat 493518518605) ss_p32_4_0 (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 350770685259) (Int.ofNat 437052781910)=true):=⟨by decide +kernel⟩
def ss_p32_4_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 350770685259) (Int.ofNat 437052781910) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2104592289b49159d104c22ace6c530841e6a20984964fcda528c357441109a31451483a0fbe88261415bc248bc66a85104c29835bc50d67f85a208855169ef2057932f44130acff803420a4684882615d1c364897da18110442bbe96011d7297422098573cb4d24eabe52441934069b506a7f019f26a4c4c41
private def ok_ss_p32_4_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 350770685259) (Int.ofNat 437052781910) ss_p32_4_1 (Int.ofNat 81920) (Int.ofNat 32768) (Int.negSucc 308624871127) (Int.ofNat 406107311147)=true):=⟨by decide +kernel⟩
def ss_p32_4_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 81920) (Int.ofNat 32768) (Int.negSucc 308624871127) (Int.ofNat 406107311147) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x4471168d76c29479f2ae02c86ed091a49ccabb5e60cd40cbfc5aef33dd0be81cd4d01589d031f0a17cc037e58655781b296c508e2fa9ac841bda700a29b4eea6409a853e98989b3c214411580a217312521068826bfc7e6861d034fd1045a094424c1ddadfa209b85a5aa97e595d7441676ecb5756e0188976fa4c41
private def ok_ss_p32_4_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 81920) (Int.ofNat 32768) (Int.negSucc 308624871127) (Int.ofNat 406107311147) ss_p32_4_2 (Int.ofNat 98304) (Int.ofNat 16384) (Int.negSucc 288526264141) (Int.ofNat 372423504978)=true):=⟨by decide +kernel⟩
def ss_p32_4_3:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 16384) (Int.negSucc 288526264141) (Int.ofNat 372423504978) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 8 0x5af85947dee0159f011045f19fe5b2b07c02cca85444063315af00575755110166abcbc0002f12f7f8b3119f1053160e5f8421107c027926477c0703f9f30202f911e8b3b8e4d7cbe
private def ok_ss_p32_4_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 16384) (Int.negSucc 288526264141) (Int.ofNat 372423504978) ss_p32_4_3 (Int.ofNat 98304) (Int.ofNat 0) (Int.negSucc 285333574409) (Int.ofNat 346910493438)=true):=⟨by decide +kernel⟩
def ch_p32_r4:CL:=[((Int.negSucc 386408510356),(Int.ofNat 493518518605),(Int.negSucc 285333574409),(Int.ofNat 346910493438),ss_p32_4_0++ss_p32_4_1++ss_p32_4_2++ss_p32_4_3)]
theorem ok_ch_p32_r4:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r4=true:=cclOne (ccCat (ccCat (ccCat (ok_ss_p32_4_0.down) ok_ss_p32_4_1.down) ok_ss_p32_4_2.down) ok_ss_p32_4_3.down)
def ss_p32_5_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 544505193294) (Int.negSucc 343959495338) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x24f210c2454f7f89e1044cf5e7708a8b214bc2089fd5fbe914d4b94384114b11a0e228feb91f0822ac365ee4506c31fe1041839773489d59462c208b5cab61113315693841176503f92255ad20f0822102777f08487583661040231e436908bebd88c20884c10ef6210c849a584177786ac5b5201bf5773dec41
private def ok_ss_p32_5_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 544505193294) (Int.negSucc 343959495338) ss_p32_5_0 (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 509815347652) (Int.negSucc 313287080147)=true):=⟨by decide +kernel⟩
def ss_p32_5_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 509815347652) (Int.negSucc 313287080147) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2c4ebb30c314e9c558c40a2a025274c471caacd1d2408a297816de43082144113f017f2bf139e2288266e9d647443087c5e1044b8a17ce88f12cf1c20891daaa1d12e18d338411182f34aa2770b61f082617bac4f45186f7fe104403c92f08a6dc068c20886f9df791526518d84165405a690109bd46194f6841
private def ok_ss_p32_5_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 509815347652) (Int.negSucc 313287080147) ss_p32_5_1 (Int.ofNat 86016) (Int.ofNat 32768) (Int.negSucc 498786042619) (Int.negSucc 273695058345)=true):=⟨by decide +kernel⟩
def ss_p32_5_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 86016) (Int.ofNat 32768) (Int.negSucc 498786042619) (Int.negSucc 273695058345) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 11 0x517b277d12a84b92c2f90b87a93c21c21cd0185f2183f3693424c6e4930be8302e64e6a4c7b13517d05bb519bd0a1e785a2fa0a9042cb251b91d645f41301fafa53de83e08be2017dd57ab7c081e247bf317dc4888ad6f094e7be3c40b899e572a618f52c09881844087de57bf31244320b881
private def ok_ss_p32_5_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 86016) (Int.ofNat 32768) (Int.negSucc 498786042619) (Int.negSucc 273695058345) ss_p32_5_2 (Int.ofNat 98304) (Int.ofNat 0) (Int.negSucc 469873874807) (Int.negSucc 244901258452)=true):=⟨by decide +kernel⟩
def ch_p32_r5:CL:=[((Int.negSucc 544505193294),(Int.negSucc 343959495338),(Int.negSucc 469873874807),(Int.negSucc 244901258452),ss_p32_5_0++ss_p32_5_1++ss_p32_5_2)]
theorem ok_ch_p32_r5:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r5=true:=cclOne (ccCat (ccCat (ok_ss_p32_5_0.down) ok_ss_p32_5_1.down) ok_ss_p32_5_2.down)
def ch_p32_b0:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 851320251526),(Int.ofNat 48938032009),(Int.negSucc 843584617947),(Int.ofNat 37700873772),5,0x1a20290b7199b80b8425e37fefd8ac34366220ab8503a0110d1a3517322436a9dda0114de2855572197b5f1ba017440599320cbf01395135f8e01),((Int.negSucc 854041672084),(Int.negSucc 29209194926),(Int.negSucc 843584617947),(Int.negSucc 37700873771),5,0xd101a402bd05ff33b0a46f7ec413e2bf9151d04a7d00f8e844ea4a342cb043a0114db1390752358541f3a01737f3f47f260186e39440e01)]
private def ok_ch_p32_b0:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b0=true):=⟨by decide +kernel⟩
def ch_p32_b1:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 823095710838),(Int.ofNat 133569077062),(Int.negSucc 818120325790),(Int.ofNat 117241699870),7,0x2116fb7ddc4a5ddf413bead8e74d0406532728bf77fc7efdb37d0c361d94d00896c49c6e5109ea4ffad0093b1e3694533f7103eb500c8c26b8a32a196af050151404af19016f75956948901)]
private def ok_ch_p32_b1:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b1=true):=⟨by decide +kernel⟩
def ch_p32_b2:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 833321931068),(Int.negSucc 111175930144),(Int.negSucc 818120325790),(Int.negSucc 117241699869),6,0x10d02472038c5e0c3bc49ef7fc3060d9e51e473b0dd0088e667688bd2819545dd0093b8e13b14dc5bb7b6500c89bbc63ea189626bb90146586fb52260119802c22d01)]
private def ok_ch_p32_b2:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b2=true):=⟨by decide +kernel⟩
def ch_p32_b3:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 741809748677),(Int.ofNat 237924720702),(Int.negSucc 744605128998),(Int.ofNat 209092735610),9,0x89b83fb4b1349c5c24efc804a3364fab025fb4695dddf3473fb3589e50dc5994a01911a481dd42f92d68a0322b082cea9581db89406c698391e161480da280e901e0d98217f1fd8e90111d341f3c822c3548fc90187408cd1af0df2e53729501)]
private def ok_ch_p32_b3:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b3=true):=⟨by decide +kernel⟩
def ch_p32_b4:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 770973338977),(Int.negSucc 209014929886),(Int.negSucc 744605128998),(Int.negSucc 209092735609),8,0x308d0ef8c24b9d02709df5012ed386faf424c731b3be27a46a5bd2d63f3c2b4026cbda105825ab2a292d402e1083e5828b22989ee406c3a0c8d9d19d53043c80e8c24468da38e41707901745fb1811901d97fd63cd01),((Int.ofNat 9968887426),(Int.ofNat 16968160059),(Int.ofNat 16180843025),(Int.ofNat 16181370536),3,0xe011dd072fbe86787096f7c57151d43469da12e1be1042c098f72b37402f77398198821)]
private def ok_ch_p32_b4:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b4=true):=⟨by decide +kernel⟩
def ch_p32_b5:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.ofNat 14803119272),(Int.negSucc 10486049159),(Int.ofNat 16180843025),(Int.negSucc 16181370535),3,0xa14e9b032804c74d719ff7c4b6d8d42268cde27c91042a68099289a74f35160ce50821)]
private def ok_ch_p32_b5:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b5=true):=⟨by decide +kernel⟩
def ss_p32_14_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 399027068672) (Int.ofNat 173216178099) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xc1ad0656510424d104168d3afed056ce0a20829b04b25ab08ba944114c8d03ab670aa1a88208bc21136e9a22a51040fdd8ea6e0007dba2081cacce15c49f11d4410338d063b911e87288205c11cfb730578451040a2f840ae7b623aa20911cbab45d2bf08d44151404d7f6964b6afcd635841
private def ok_ss_p32_14_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 399027068672) (Int.ofNat 173216178099) ss_p32_14_0 (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 416609864761) (Int.ofNat 200655595039)=true):=⟨by decide +kernel⟩
def ss_p32_14_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 416609864761) (Int.ofNat 200655595039) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x1448e249d30bca400c440b8ad4c36ee13fdc406881518f4c062dc6f34e490282a12d4b054020d7bc7e39020e59d36d419155711045d5b4a4e8717399a208bb4ab58d238288b441076350bca72295268822e8a2455538f53951041c417b9ab12ff1da208b641b4a574f981f44151740a84252f3eceb8d841
private def ok_ss_p32_14_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 416609864761) (Int.ofNat 200655595039) ss_p32_14_1 (Int.ofNat 90112) (Int.ofNat 32768) (Int.negSucc 451046834187) (Int.ofNat 214810754704)=true):=⟨by decide +kernel⟩
def ss_p32_14_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 90112) (Int.ofNat 32768) (Int.negSucc 451046834187) (Int.ofNat 214810754704) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 10 0x105b2e02e63135788985f263ec11fa6517a3a30bec2fa79d34c4049ffe17d09d6f8e896aeb4fec2fb2b9375492887231385f478370d2246848d4f0bec119c929687858b7a617c0035a1d555580c253236462fb86069c1ee19be4850881717843526101c02ac2b3c81
private def ok_ss_p32_14_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 90112) (Int.ofNat 32768) (Int.negSucc 451046834187) (Int.ofNat 214810754704) ss_p32_14_2 (Int.ofNat 98304) (Int.ofNat 0) (Int.negSucc 469873874807) (Int.ofNat 244901258453)=true):=⟨by decide +kernel⟩
def ch_p32_r14:CL:=[((Int.negSucc 399027068672),(Int.ofNat 173216178099),(Int.negSucc 469873874807),(Int.ofNat 244901258453),ss_p32_14_0++ss_p32_14_1++ss_p32_14_2)]
theorem ok_ch_p32_r14:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r14=true:=cclOne (ccCat (ccCat (ok_ss_p32_14_0.down) ok_ss_p32_14_1.down) ok_ss_p32_14_2.down)
def ss_p32_15_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 277347960813) (Int.negSucc 214863471567) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x15f47a87db1e49910440d2a1bcf985b73220801c2d605ee229f04410097290abd1171b088201d0ed6d78ae4a8910404b6cb12ee86bf022080b46858dd7d7054441019c18b8ba6a0400882039403eb73e7f59910407d45abae66d999220810ff092dcb06a904416440601a2dcaf89ffcacb841
private def ok_ss_p32_15_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 277347960813) (Int.negSucc 214863471567) ss_p32_15_0 (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 283800166124) (Int.negSucc 255158652041)=true):=⟨by decide +kernel⟩
def ss_p32_15_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 283800166124) (Int.negSucc 255158652041) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x2befe3465df53811104577495d8c512ead2208ad6dbdd99ca11f24411568a3d535d823d48820a1c027a6ffc84b9104527cce50e7cedb82208a0f7b0b9dd398a4441039138b23d0ab1a088225f59d9e7c2a31f91040983eb8cfb0c8c722080e475871f8bcc4c441634064f130f571ebc9afa841
private def ok_ss_p32_15_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 283800166124) (Int.negSucc 255158652041) ss_p32_15_1 (Int.ofNat 81920) (Int.ofNat 32768) (Int.negSucc 273082574741) (Int.negSucc 291827206368)=true):=⟨by decide +kernel⟩
def ss_p32_15_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 81920) (Int.ofNat 32768) (Int.negSucc 273082574741) (Int.negSucc 291827206368) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x14b011454668ef2301ab62f2aa02714ed6ffd9b93d3cc2f9305c525d4d870507c8df254efc95abc02fc979859d6194f45115e822fc0a69868d633881c445f0154e00e44065c9468ff8bee298bfc18951b0931205c594f409155bef99240a3bf3e83a475f61146244082fbcbed95556f8e44153404a3a701d7ad3e2164841
private def ok_ss_p32_15_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 81920) (Int.ofNat 32768) (Int.negSucc 273082574741) (Int.negSucc 291827206368) ss_p32_15_2 (Int.ofNat 98304) (Int.ofNat 10240) (Int.negSucc 279305234949) (Int.negSucc 332459611470)=true):=⟨by decide +kernel⟩
def ss_p32_15_3:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 10240) (Int.negSucc 279305234949) (Int.negSucc 332459611470) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 5 0x2132fe0de0abab87c49675199744047d1f02954ef7dbf515967c4b12837d6b1132c9f2b202881d1c6bd3c62a04de
private def ok_ss_p32_15_3:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 10240) (Int.negSucc 279305234949) (Int.negSucc 332459611470) ss_p32_15_3 (Int.ofNat 98304) (Int.ofNat 0) (Int.negSucc 285333574409) (Int.negSucc 346910493437)=true):=⟨by decide +kernel⟩
def ch_p32_r15:CL:=[((Int.negSucc 277347960813),(Int.negSucc 214863471567),(Int.negSucc 285333574409),(Int.negSucc 346910493437),ss_p32_15_0++ss_p32_15_1++ss_p32_15_2++ss_p32_15_3)]
theorem ok_ch_p32_r15:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r15=true:=cclOne (ccCat (ccCat (ccCat (ok_ss_p32_15_0.down) ok_ss_p32_15_1.down) ok_ss_p32_15_2.down) ok_ss_p32_15_3.down)
def ss_p32_16_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 392010453940) (Int.ofNat 14568333892) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x7a7e2d6584563112044df47bb0bf8aff5240816fa29399aad21648112064274361278789020211e1e46fb30a612044000eb60e28ed5b2408080ae29dc4afc0448101f3517ab7e5460c90205ab78576d7a2f6120705f4dc6870e4d4e70c408082e0b5528976aa441104a130b70e27332ca9841
private def ok_ss_p32_16_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 392010453940) (Int.ofNat 14568333892) ss_p32_16_0 (Int.ofNat 77824) (Int.ofNat 32768) (Int.negSucc 393821829502) (Int.ofNat 6066519649)=true):=⟨by decide +kernel⟩
def ss_p32_16_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 77824) (Int.ofNat 32768) (Int.negSucc 393821829502) (Int.ofNat 6066519649) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x339ed515cd117b117c08b2fd56b0cb0bf22f914308b354d9441245f02add134a739f5748be055d8d9349fcc71117c8a53b0768c64a5522f8041d72094bab48a785f12c649db208ed1e29022647a2ca41ab0f692040df1a76c8b1bd7424089e18d6512abd3404811250d1b38be218f0e3a881
private def ok_ss_p32_16_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 77824) (Int.ofNat 32768) (Int.negSucc 393821829502) (Int.ofNat 6066519649) ss_p32_16_1 (Int.ofNat 98304) (Int.ofNat 4096) (Int.negSucc 393922546190) (Int.ofNat 588531877)=true):=⟨by decide +kernel⟩
def ss_p32_16_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 4096) (Int.negSucc 393922546190) (Int.ofNat 588531877) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 1 0x11518a2452642054eb45f
private def ok_ss_p32_16_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 4096) (Int.negSucc 393922546190) (Int.ofNat 588531877) ss_p32_16_2 (Int.ofNat 98304) (Int.ofNat 0) (Int.negSucc 393957160068) (Int.ofNat 0)=true):=⟨by decide +kernel⟩
def ch_p32_r16:CL:=[((Int.negSucc 392010453940),(Int.ofNat 14568333892),(Int.negSucc 393957160068),(Int.ofNat 0),ss_p32_16_0++ss_p32_16_1++ss_p32_16_2)]
theorem ok_ch_p32_r16:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r16=true:=cclOne (ccCat (ccCat (ok_ss_p32_16_0.down) ok_ss_p32_16_1.down) ok_ss_p32_16_2.down)
def ss_p32_17_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 417455544310) (Int.negSucc 31754905838) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x274e5eb46d021ed10404b85c968de4149a208091ff66d1c05e71441011c9e1ca381feba8820230794746ff85ed104045be5328df4279a20808c680551be60cb441111d9f5ba381b7b2882024a59db471d2c9510404bca0928e9798fa20809d955851e50a3d441205d0f251222eb61699841
private def ok_ss_p32_17_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 417455544310) (Int.negSucc 31754905838) ss_p32_17_0 (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 423147340207) (Int.negSucc 21325263608)=true):=⟨by decide +kernel⟩
def ss_p32_17_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 423147340207) (Int.negSucc 21325263608) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0x8691d04568e90efd42f8a0d9ed4d3d0277248114a094b1a6a3dfc49022a4e33b94a3f4a29204568bdb568c02a062408b02170a5024bdd64811639a122a2dfea229022c6e27814c5a15f520457f04902a4d4bd5a408b29a813eb924cb3c67c4080aba3bcd190cac144116561bc687a43caab35841
private def ok_ss_p32_17_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 57344) (Int.ofNat 32768) (Int.negSucc 423147340207) (Int.negSucc 21325263608) ss_p32_17_1 (Int.ofNat 98304) (Int.ofNat 28672) (Int.negSucc 434864359285) (Int.negSucc 9889696117)=true):=⟨by decide +kernel⟩
def ss_p32_17_2:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 28672) (Int.negSucc 434864359285) (Int.negSucc 9889696117) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 7 0x42d27fce3e18bfa2f80fc6e441ba644cb45f22b464f034e07cea8be066de22a642d661d17c8e12f620bd0df9ba2f81d406fb964f693f45f25656d57b3a3ff3aa1a85f
private def ok_ss_p32_17_2:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 28672) (Int.negSucc 434864359285) (Int.negSucc 9889696117) ss_p32_17_2 (Int.ofNat 98304) (Int.ofNat 0) (Int.negSucc 432613145651) (Int.ofNat 0)=true):=⟨by decide +kernel⟩
def ch_p32_r17:CL:=[((Int.negSucc 417455544310),(Int.negSucc 31754905838),(Int.negSucc 432613145651),(Int.ofNat 0),ss_p32_17_0++ss_p32_17_1++ss_p32_17_2)]
theorem ok_ch_p32_r17:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r17=true:=cclOne (ccCat (ccCat (ok_ss_p32_17_0.down) ok_ss_p32_17_1.down) ok_ss_p32_17_2.down)
def ch_p32_b6:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 371268144331),(Int.ofNat 10140570238),(Int.negSucc 372756882433),(Int.ofNat 9734107942),7,0x32b193b4f9d510d77c0491ee5b509c9f33aef884e016c1643f69c60110195b00b280c2d0c028bb857cf7444d415804043df65e9ece4c7280c1c8a17fd1a626c6d901)]
private def ok_ch_p32_b6:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b6=true):=⟨by decide +kernel⟩
def ch_p32_b7:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 373407771408),(Int.negSucc 11388243565),(Int.negSucc 372756882433),(Int.negSucc 9734107941),8,0x29bb6ee223d23fabbe01c3e30ed877072aa277c4e6091868d39849b00a3fc3e3a90bed27f601118a0612a2fc5226a0203abafd7497c6425404487519829e5cb03a80d088a32b2a96cbc8c501),((Int.negSucc 367071054749),(Int.ofNat 5998120692),(Int.negSucc 367801407026),(Int.ofNat 6130159848),4,0x1eabf76a84033465af7c8ba59622c82270ea20844875f372a9761d6300c09680fd119284561a01)]
private def ok_ch_p32_b7:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b7=true):=⟨by decide +kernel⟩
def ch_p32_b8:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 367731994267),(Int.negSucc 6921175786),(Int.negSucc 367801407026),(Int.negSucc 6130159847),4,0x2ab0763748d929e0af7d0fc7f8e8b89450ba20844e7d316a8dd8593b00c06ef02b7a6153041601),((Int.negSucc 365702098647),(Int.ofNat 2771020902),(Int.negSucc 366140412986),(Int.ofNat 3051118942),4,0xf2b745844b65e0c2f7c824d076eb9f04eaa2084481fbeee93d7169300b20b51b71100395efa01),((Int.negSucc 365896035683),(Int.negSucc 3527392632),(Int.negSucc 366140412986),(Int.negSucc 3051118941),4,0x2de5fae463084d4af7c85f4d824b55e4bda208449ddd99683e4bbc300b3ec046c9a80851b601)]
private def ok_ch_p32_b8:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b8=true):=⟨by decide +kernel⟩
def ch_p32_b9:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 31849350709),(Int.negSucc 18601111777),(Int.negSucc 66633849794),(Int.negSucc 39685146128),6,0x48fdabd908d11dec00f3be403378e113ac08f887329f77c573764e8140456619d3b806586c9fa837f9d071f500e0045c6163e75bcc16a0a01e24047bd3a8df035e5a42f5e01)]
private def ok_ch_p32_b9:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b9=true):=⟨by decide +kernel⟩
def ss_p32_25_0:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 129318575892) (Int.ofNat 45017643426) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 12 0xe780dfb9141c7d146a7e71beec81fe14f397fbce937553be21845ba56aa18afdfb202238a16aaf84c1b67a2b2022599d1466e4d1c6603320221ab78c17a4c368fc2b20221b99866f449addd7ab202ca96fd8d7240351ffb879a026234d2e8cab053745204c4a9615c5413545ea40989e84209a5614add4818169264595e01ec8c6108c81
private def ok_ss_p32_25_0:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 32768) (Int.ofNat 32768) (Int.negSucc 129318575892) (Int.ofNat 45017643426) ss_p32_25_0 (Int.ofNat 98304) (Int.ofNat 8192) (Int.negSucc 70573809801) (Int.ofNat 41591715656)=true):=⟨by decide +kernel⟩
def ss_p32_25_1:List StR:=dSt 2 (Int.ofNat 98304) (Int.ofNat 98304) (Int.ofNat 8192) (Int.negSucc 70573809801) (Int.ofNat 41591715656) (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) 1 0x8278d1f89b601d5ae098ecdf
private def ok_ss_p32_25_1:PLift (ccF B13 Q38 T16 mS ZMx TMx (Int.ofNat 98304) (Int.ofNat 8192) (Int.negSucc 70573809801) (Int.ofNat 41591715656) ss_p32_25_1 (Int.ofNat 98304) (Int.ofNat 0) (Int.negSucc 66633849794) (Int.ofNat 39685146129)=true):=⟨by decide +kernel⟩
def ch_p32_r25:CL:=[((Int.negSucc 129318575892),(Int.ofNat 45017643426),(Int.negSucc 66633849794),(Int.ofNat 39685146129),ss_p32_25_0++ss_p32_25_1)]
theorem ok_ch_p32_r25:ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_r25=true:=cclOne (ccCat (ok_ss_p32_25_0.down) ok_ss_p32_25_1.down)
def ch_p32_b10:CL:=dLs 2 (Int.ofNat 98304) (Int.ofNat 32768) (Int.ofNat 32768) [((Int.negSucc 365668532461),(Int.negSucc 506699540),(Int.negSucc 366258077224),(Int.negSucc 314759650),6,0x8229647c902cceeabef8054eefe539a9f5260111f01967a7714328c0240ebda8d5e8a6b9d80403d9edf68261270280a161f22b19dfe21f501),((Int.negSucc 366452711346),(Int.ofNat 90413159),(Int.negSucc 366258077224),(Int.ofNat 314759651),3,0x1d6daed5be3ab3e7df0205e4712c820ce688214455ba272fe16dd48821)]
private def ok_ch_p32_b10:PLift (ccl (Int.ofNat 32768) (Int.ofNat 32768) (Int.ofNat 98304) (Int.ofNat 0) ch_p32_b10=true):=⟨by decide +kernel⟩
def aQ:CL:=ch_p32_r0++ch_p32_r1++ch_p32_r2++ch_p32_r3++ch_p32_r4++ch_p32_r5++ch_p32_b0++ch_p32_b1++ch_p32_b2++ch_p32_b3++ch_p32_b4++ch_p32_b5++ch_p32_r14++ch_p32_r15++ch_p32_r16++ch_p32_r17++ch_p32_b6++ch_p32_b7++ch_p32_b8++ch_p32_b9++ch_p32_r25++ch_p32_b10
theorem oaQ:cclF B13 Q38 T16 mS ZMx TMx 32768 32768 98304 0 aQ=true:=cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (cclCat (ok_ch_p32_r0) ok_ch_p32_r1) ok_ch_p32_r2) ok_ch_p32_r3) ok_ch_p32_r4) ok_ch_p32_r5) ok_ch_p32_b0.down) ok_ch_p32_b1.down) ok_ch_p32_b2.down) ok_ch_p32_b3.down) ok_ch_p32_b4.down) ok_ch_p32_b5.down) ok_ch_p32_r14) ok_ch_p32_r15) ok_ch_p32_r16) ok_ch_p32_r17) ok_ch_p32_b6.down) ok_ch_p32_b7.down) ok_ch_p32_b8.down) ok_ch_p32_b9.down) ok_ch_p32_r25) ok_ch_p32_b10.down
theorem okG:aT.length==28&&aN.length==28&&aQ.length==28&& aT.all (fun x => !x.2.2.2.2.isEmpty&&x.2.2.2.2.all (oVS 32768 0 32768))&& aN.all (fun x => cLS (-32768) 32768 (oHS 32768 (-32768) 32768) (oVS (-32768) 0 32768) x.2.2.2.2)&& aQ.all (fun x => cLS 98304 32768 (oHS 32768 32768 98304) (oVS 98304 0 32768) x.2.2.2.2)=true:=by decide +kernel
theorem okE:(List.range 28).all (fun i =>
  let bp:=bP.getD i (0,0);let tp:=tP.getD i (0,0);let np:=nP.getD i (0,0);let qp:=qP.getD i (0,0);let ct:=aT.getD i (0,0,0,0,[]);let cn:=aN.getD i (0,0,0,0,[]);let cq:=aQ.getD i (0,0,0,0,[])
  ct.1==bp.1&&ct.2.1==bp.2&&ct.2.2.1==tp.1&&ct.2.2.2.1==tp.2&&
  cn.1==tp.1&&cn.2.1==tp.2&&cn.2.2.1==np.1&&cn.2.2.2.1==np.2&&
  cq.1==tp.1&&cq.2.1==tp.2&&cq.2.2.1==qp.1&&cq.2.2.2.1==qp.2)=true:=by decide +kernel
lemma cnLar (z:CC):‖z‖ <= |z.re| + |z.im|:=by
 have h:‖z‖ ^ 2=z.re ^ 2+z.im ^ 2:=by
  simpa [Complex.normSq_apply,sq] using (Complex.sq_norm z)
 have hpos:0 <= |z.re| + |z.im|:=by positivity
 nlinarith [sq_abs z.re,sq_abs z.im,abs_nonneg z.re,abs_nonneg z.im,nNn z]
lemma uBnG (x y:Nat):‖(x:CC)+(y:CC)*I‖ <=(uBn x y:RR):=by
 have hsq:‖(x:CC)+(y:CC)*I‖ ^ 2=(x:RR) ^ 2+(y:RR) ^ 2:=by
  rw [Complex.sq_norm,Complex.normSq_apply];simp [sq]
 suffices h:(x:RR) ^ 2+(y:RR) ^ 2 <=(uBn x y:RR) ^ 2 by
  nlinarith [nNn ((x:CC)+(y:CC)*I),(Nat.cast_nonneg (uBn x y):(0:RR)<= _)]
 have core:∀ M m:Nat,m<=M -> 
  (M:RR) ^ 2+(m:RR) ^ 2 <=(((12*M+5*m+11) / 12:Nat):RR) ^ 2:=by
  intro M m hle;have hdiv:12*M+5*m<=12*((12*M+5*m+11) / 12):=by omega
  have hdivR:(12*(M:RR)+5*(m:RR))<= 
   12*(((12*M+5*m+11) / 12:Nat):RR):=by exact_mod_cast hdiv
  have hleR:(m:RR)<=(M:RR):=by exact_mod_cast hle
  have hm0:(0:RR)<=(m:RR):=Nat.cast_nonneg m;have hM0:(0:RR)<=(M:RR):=Nat.cast_nonneg M;nlinarith
 by_cases hxy:x>=y
 · simpa [uBn,hxy] using core x y hxy
 · have h1:(y:RR) ^ 2+(x:RR) ^ 2 <=(((12*y+5*x+11) / 12:Nat):RR) ^ 2:=
    core y x (by omega)
   simpa [uBn,hxy,add_comm] using h1
lemma anSe (a b:Nat):(((a - b)+(b - a):Nat):RR)= |(a:RR) - (b:RR)|:=by
 by_cases h:a<=b
 · have h1:a - b=0:=Nat.sub_eq_zero_of_le h
   rw [h1,zero_add,Nat.cast_sub h,abs_of_nonpos (by
    have:(a:RR)<=(b:RR):=by exact_mod_cast h
    linarith)]
   ring
 · have hle:b<=a:=by omega
   have h1:b - a=0:=Nat.sub_eq_zero_of_le hle;rw [h1,add_zero,Nat.cast_sub hle,abs_of_nonneg (by
    have:(b:RR)<=(a:RR):=by exact_mod_cast hle
    linarith)]
lemma nqLu (U1 U2 U3 U4:Nat):‖((U1:CC) - (U2:CC))+I*((U3:CC) - (U4:CC))‖ <=  (uBn ((U1 - U2)+(U2 - U1)) ((U3 - U4)+(U4 - U3)):RR):=by
 set fx:=(U1 - U2)+(U2 - U1);set fy:=(U3 - U4)+(U4 - U3);have h1:‖((U1:CC) - (U2:CC))+I*((U3:CC) - (U4:CC))‖=
  ‖(fx:CC)+(fy:CC)*I‖:=by
  have hs1:‖((U1:CC) - (U2:CC))+I*((U3:CC) - (U4:CC))‖ ^ 2=
   ((U1:RR) - (U2:RR)) ^ 2+((U3:RR) - (U4:RR)) ^ 2:=by
   rw [Complex.sq_norm,Complex.normSq_apply];simp [sq]
  have hs2:‖(fx:CC)+(fy:CC)*I‖ ^ 2=(fx:RR) ^ 2+(fy:RR) ^ 2:=by
   rw [Complex.sq_norm,Complex.normSq_apply];simp [sq]
  have hx:(fx:RR) ^ 2=((U1:RR) - (U2:RR)) ^ 2:=by
   rw [anSe,sq_abs]
  have hy:(fy:RR) ^ 2=((U3:RR) - (U4:RR)) ^ 2:=by
   rw [anSe,sq_abs]
  nlinarith [nNn (((U1:CC) - (U2:CC))+I*((U3:CC) - (U4:CC))),
   nNn ((fx:CC)+(fy:CC)*I)]
 rw [h1];exact uBnG fx fy
lemma nqEs (U1 U2 U3 U4:Nat):‖((U1:CC) - (U2:CC))+I*((U3:CC) - (U4:CC))‖ ^ 2= ((((U1 - U2)+(U2 - U1)) ^ 2+((U3 - U4)+(U4 - U3)) ^ 2:Nat):RR):=by
 rw [Complex.sq_norm,Complex.normSq_apply];have hx:((((U1 - U2)+(U2 - U1)):Nat):RR) ^ 2=((U1:RR) - (U2:RR)) ^ 2:=by
  rw [anSe,sq_abs]
 have hy:((((U3 - U4)+(U4 - U3)):Nat):RR) ^ 2=((U3:RR) - (U4:RR)) ^ 2:=by
  rw [anSe,sq_abs]
 simp only [add_re,sub_re,natCast_re,mul_re,I_re,zero_mul,I_im,sub_im,natCast_im,
  mul_im,one_mul,add_im,zero_add,sub_self,mul_zero,Nat.cast_add,Nat.cast_pow]
 rw [show ((((U1 - U2)+(U2 - U1)):Nat):RR)=((U1 - U2:Nat):RR)+((U2 - U1:Nat):RR) by push_cast;rfl] at hx
 rw [show ((((U3 - U4)+(U4 - U3)):Nat):RR)=((U3 - U4:Nat):RR)+((U4 - U3:Nat):RR) by push_cast;rfl] at hy
 nlinarith [hx,hy]
lemma dsGt {P M E r:RR} (hP:0<=P) (hM:0<=M) (hE:0<=E) (hr:0 < r) (h1:M*r ^ 2+E ^ 2 < P*r ^ 2) (h2:4*r ^ 2*E ^ 2*M < (P*r ^ 2 - (M*r ^ 2+E ^ 2)) ^ 2):E < (Real.sqrt P - Real.sqrt M)*r:=by
 have hsP:Real.sqrt P ^ 2=P:=Real.sq_sqrt hP;have hsM:Real.sqrt M ^ 2=M:=Real.sq_sqrt hM;have hsM0:0<=Real.sqrt M:=Real.sqrt_nonneg M;have hsP0:0<=Real.sqrt P:=Real.sqrt_nonneg P;have hlt:2*r*E*Real.sqrt M < P*r ^ 2 - (M*r ^ 2+E ^ 2):=by
  have hsq2:(2*r*E*Real.sqrt M) ^ 2 < (P*r ^ 2 - (M*r ^ 2+E ^ 2)) ^ 2:=by
   have:(2*r*E*Real.sqrt M) ^ 2=4*r ^ 2*E ^ 2*M:=by
    rw [show (2*r*E*Real.sqrt M) ^ 2=4*r ^ 2*E ^ 2*Real.sqrt M ^ 2 by ring,hsM]
   linarith
  nlinarith [mul_nonneg (mul_nonneg hr.le hE) hsM0,sub_pos.mpr h1]
 have hsq:(E+Real.sqrt M*r) ^ 2 < (Real.sqrt P*r) ^ 2:=by
  have ha:(Real.sqrt P*r) ^ 2=P*r ^ 2:=by rw [mul_pow,hsP]
  have hb:(E+Real.sqrt M*r) ^ 2=E ^ 2+M*r ^ 2+2*r*E*Real.sqrt M:=by
   rw [show (E+Real.sqrt M*r) ^ 2=E ^ 2+Real.sqrt M ^ 2*r ^ 2+2*r*E*Real.sqrt M by ring,hsM]
  linarith
 have hadd:E+Real.sqrt M*r < Real.sqrt P*r:=by
  nlinarith [add_nonneg hE (mul_nonneg hsM0 hr.le),mul_nonneg hsP0 hr.le]
 linarith
noncomputable def cPc (q z:CC):CC[X]:=X ^ 2+C (2*z+6*q)*X+C (z ^ 2+6*q*z+6*q ^ 2)
noncomputable def aSc (q z:CC):CC[X]:=C 729*cPc q z ^ 12*(C z+X) ^ 3*(C (3*z+4*q)+C 3*X)
noncomputable def hPc (q z:CC):CC[X]:=
 X ^ 3+C (3*z+3*q)*X ^ 2+C (3*z ^ 2+6*q*z)*X+
  C (z ^ 3+3*q*z ^ 2 - 3*q ^ 3)
noncomputable def bSc (q z:CC):CC[X]:=C (262144*q)*hPc q z ^ 9
noncomputable def fSc (q t_:CC) (z t:CC):CC[X]:=C t_*aSc q z - C t*bSc q z
lemma fScE (q t_ z t w:CC) (hq:q ≠ 0) (ht:t_ ≠ 0):(fSc q t_ z t).eval w=t_*q ^ 28*(polyFt (t / t_)).eval ((z+w) / q):=by
 let u:CC:=(z+w) / q
 have hc:(cPc q z).eval w=q ^ 2*(polyC CC).eval u:=by dsimp only [u];simp only [cPc,polyC,eval_add,eval_mul,eval_pow,eval_C,eval_X];field_simp [hq];ring
 have hh:(hPc q z).eval w=q ^ 3*(polyH CC).eval u:=by dsimp only [u];simp only [hPc,polyH,eval_sub,eval_add,eval_mul,eval_pow,eval_C,eval_X];field_simp [hq];ring
 have hx:(C z+X).eval w=q*u:=by dsimp only [u];simp only [eval_add,eval_C,eval_X];field_simp [hq]
 have hl:(C (3*z+4*q)+C 3*X).eval w=q*(3*u+4):=by dsimp only [u];simp only [eval_add,eval_mul,eval_C,eval_X];field_simp [hq];ring
 have ha:(aSc q z).eval w=q ^ 28*(polyA CC).eval u:=by unfold aSc polyA;simp only [eval_mul,eval_pow,hc,hx,hl];simp only [eval_add,eval_mul,eval_C,eval_X];ring
 have hb:(bSc q z).eval w=q ^ 28*(polyB CC).eval u:=by unfold bSc polyB;simp only [eval_mul,eval_pow,hh,eval_C];ring
 change (C t_*aSc q z - C t*bSc q z).eval w=t_*q ^ 28*(polyA CC - C (t / t_)*polyB CC).eval u
 simp only [eval_sub,eval_mul,eval_C,ha,hb];field_simp [ht]
def kC (u:KPoly):CC:=((u.rp:CC) - (u.rn:CC))+I*((u.ip:CC) - (u.in_:CC))
def kRl (rad:Nat) (p:CC[X]) (j:JetN):Prop:=
 p.eval 0=kC j.v0 /\ 
 p.derivative.eval 0=kC j.v1 /\ 
 ∀ w:CC,‖w‖ <=(rad:RR)-> ‖p.eval w - kC j.v0 - kC j.v1*w‖ <=(j.q2:RR)*‖w‖ ^ 2
lemma kCnE (u:KPoly):kC (kNm u)=kC u:=by
 have hs:∀ a b:Nat,((a - b:Nat):CC) - ((b - a:Nat):CC)=(a:CC) - (b:CC):=fun a b => by
  by_cases h:b<=a
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h];simp
  · rw [Nat.sub_eq_zero_of_le (by omega:a<=b),Nat.cast_sub (by omega:a<=b)];simp
 simp only [kC,kNm,hs]
lemma kCml (u v:KPoly):kC (kMl u v)=kC u*kC v:=by simp only [kC,kMl,Nat.cast_add,Nat.cast_mul];ring_nf;simp [I_sq];ring
lemma kCsc (c:Nat) (u:KPoly):kC (kSc c u)=(c:CC)*kC u:=by simp only [kC,kSc,Nat.cast_mul];ring
lemma kCaR (u v:KPoly):kC ⟨u.rp+v.rp,u.rn+v.rn,u.ip+v.ip,u.in_+v.in_⟩=kC u+kC v:=by simp only [kC,Nat.cast_add];ring
lemma nkLk (u:KPoly):‖kC u‖ <=(kSm u:RR):=by
 have h1:=cnLar (kC u);have hre:(kC u).re=(u.rp:RR) - (u.rn:RR):=by simp [kC]
 have him:(kC u).im=(u.ip:RR) - (u.in_:RR):=by simp [kC]
 rw [hre,him] at h1;have hr:|(u.rp:RR) - (u.rn:RR)| <=(u.rp:RR)+(u.rn:RR):=
  abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=RR) u.rp],by linarith [Nat.cast_nonneg (α:=RR) u.rn]⟩
 have hi:|(u.ip:RR) - (u.in_:RR)| <=(u.ip:RR)+(u.in_:RR):=
  abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=RR) u.ip],by linarith [Nat.cast_nonneg (α:=RR) u.in_]⟩
 simp only [kSm,Nat.cast_add];linarith
lemma kNlo (u:KPoly):
 let v:=kNm u
 ((if v.rp+v.rn>=v.ip+v.in_ then v.rp+v.rn else v.ip+v.in_:Nat):RR)<= ‖kC v‖:=by
 intro v;have hr_eq:((v.rp+v.rn:Nat):RR)= |(v.rp:RR) - (v.rn:RR)|:=by
  have hd:v.rp=0\/v.rn=0:=by dsimp only [v,kNm];omega
  rcases hd with hz | hz
  · rw [hz];simp [abs_of_nonneg (Nat.cast_nonneg (α:=RR) v.rn)]
  · rw [hz];simp [abs_of_nonneg (Nat.cast_nonneg (α:=RR) v.rp)]
 have hi_eq:((v.ip+v.in_:Nat):RR)= |(v.ip:RR) - (v.in_:RR)|:=by
  have hd:v.ip=0\/v.in_=0:=by dsimp only [v,kNm];omega
  rcases hd with hz | hz
  · rw [hz];simp [abs_of_nonneg (Nat.cast_nonneg (α:=RR) v.in_)]
  · rw [hz];simp [abs_of_nonneg (Nat.cast_nonneg (α:=RR) v.ip)]
 split_ifs
 · rw [hr_eq]
   have hre:(kC v).re=(v.rp:RR) - (v.rn:RR):=by simp [kC]
   rw [<- hre];exact abs_re_le_norm (kC v)
 · rw [hi_eq]
   have him:(kC v).im=(v.ip:RR) - (v.in_:RR):=by simp [kC]
   rw [<- him];exact abs_im_le_norm (kC v)
lemma jMR {rad:Nat} {p q:CC[X]} {u v:JetN} (hu:kRl rad p u) (hv:kRl rad q v):kRl rad (p*q) (jMn rad u v):=by
 rcases hu with ⟨hu0,hu1,hur⟩
 rcases hv with ⟨hv0,hv1,hvr⟩
 refine ⟨by simp [jMn,kCnE,kCml,hu0,hv0],
  by simp [jMn,kCnE,kCaR,kCml,derivative_mul,hu0,hu1,hv0,hv1];ring,?_⟩
 intro w hw;set u0:=kC u.v0;set u1:=kC u.v1;set v0:=kC v.v0;set v1:=kC v.v1;set rp:=p.eval w - u0 - u1*w;set rq:=q.eval w - v0 - v1*w;have hrp:=hur w hw;have hrq:=hvr w hw;have hpe:p.eval w=u0+u1*w+rp:=by simp [rp]
 have hqe:q.eval w=v0+v1*w+rq:=by simp [rq]
 have hid:(p*q).eval w - kC (jMn rad u v).v0 - kC (jMn rad u v).v1*w=
  u0*rq+u1*v1*w ^ 2+rp*v0+(u1*rq+rp*v1)*w+rp*rq:=by
  simp only [eval_mul,hpe,hqe,jMn,kCnE,kCaR,kCml];ring
 rw [hid];have hn0:=nkLk u.v0;have hn1:=nkLk u.v1;have hm0:=nkLk v.v0;have hm1:=nkLk v.v1;have hnw:0 <= ‖w‖:=nNn w;have htri:‖u0*rq+u1*v1*w ^ 2+rp*v0+(u1*rq+rp*v1)*w+rp*rq‖ <= 
  ‖u0‖*‖rq‖+‖u1‖*‖v1‖*‖w‖ ^ 2+‖rp‖*‖v0‖+
   (‖u1‖*‖rq‖*‖w‖+‖rp‖*‖v1‖*‖w‖)+‖rp‖*‖rq‖:=by
  have t1:=norm_add_le (u0*rq+u1*v1*w ^ 2+rp*v0+(u1*rq+rp*v1)*w) (rp*rq);have t2:=norm_add_le (u0*rq+u1*v1*w ^ 2+rp*v0) ((u1*rq+rp*v1)*w);have t3:=norm_add_le (u0*rq+u1*v1*w ^ 2) (rp*v0);have t4:=norm_add_le (u0*rq) (u1*v1*w ^ 2);have t5:=norm_add_le (u1*rq) (rp*v1);rw [norm_mul (u1*rq+rp*v1) w] at t2;have t5':=mLr t5 hnw;simp only [norm_mul,norm_pow] at t1 t2 t3 t4 t5';linarith
 have hq_cast:((jMn rad u v).q2:RR)=
  (kSm u.v0:RR)*v.q2+(kSm u.v1:RR)*kSm v.v1+u.q2*kSm v.v0+
  ((kSm u.v1:RR)*v.q2+u.q2*kSm v.v1)*rad+u.q2*v.q2*rad*rad:=by
  simp [jMn,Nat.cast_add,Nat.cast_mul]
 rw [hq_cast];have h1:‖u0‖*‖rq‖ <=(kSm u.v0:RR)*v.q2*‖w‖ ^ 2:=by
  have:=mul_le_mul hn0 hrq (nNn rq) (Nat.cast_nonneg _);linarith
 have h2:‖u1‖*‖v1‖*‖w‖ ^ 2 <=(kSm u.v1:RR)*kSm v.v1*‖w‖ ^ 2:=
  mLr (mul_le_mul hn1 hm1 (nNn v1) (Nat.cast_nonneg _)) (sq_nonneg ‖w‖)
 have h3:‖rp‖*‖v0‖ <=(u.q2:RR)*kSm v.v0*‖w‖ ^ 2:=by
  have:=mul_le_mul hrp hm0 (nNn v0) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _));linarith
 have h4:‖u1‖*‖rq‖*‖w‖ <=(kSm u.v1:RR)*v.q2*rad*‖w‖ ^ 2:=by
  have ha:‖u1‖*‖rq‖ <=(kSm u.v1:RR)*v.q2*‖w‖ ^ 2:=by
   have:=mul_le_mul hn1 hrq (nNn rq) (Nat.cast_nonneg _);linarith
  have hb:‖u1‖*‖rq‖*‖w‖ <=(kSm u.v1:RR)*v.q2*‖w‖ ^ 2*(rad:RR):=
   mul_le_mul ha hw (nNn w) (by positivity)
  linarith
 have h5:‖rp‖*‖v1‖*‖w‖ <=(u.q2:RR)*kSm v.v1*rad*‖w‖ ^ 2:=by
  have ha:‖rp‖*‖v1‖ <=(u.q2:RR)*kSm v.v1*‖w‖ ^ 2:=by
   have:=mul_le_mul hrp hm1 (nNn v1) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _));linarith
  have hb:‖rp‖*‖v1‖*‖w‖ <=(u.q2:RR)*kSm v.v1*‖w‖ ^ 2*(rad:RR):=
   mul_le_mul ha hw (nNn w) (by positivity)
  linarith
 have h6:‖rp‖*‖rq‖ <=(u.q2:RR)*v.q2*rad*rad*‖w‖ ^ 2:=by
  have hmul:‖rp‖*‖rq‖ <=((u.q2:RR)*‖w‖ ^ 2)*((v.q2:RR)*‖w‖ ^ 2):=
   mul_le_mul hrp hrq (nNn rq) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hw2:‖w‖ ^ 2 <=(rad:RR)*(rad:RR):=by
   simpa [sq] using mul_le_mul hw hw (nNn w) (Nat.cast_nonneg _)
  have hstep:((u.q2:RR)*v.q2*‖w‖ ^ 2)*‖w‖ ^ 2 <=((u.q2:RR)*v.q2*‖w‖ ^ 2)*((rad:RR)*(rad:RR)):=
   mLl hw2 (by positivity)
  linarith
 linarith
lemma kCln (q Y1 Y2 Y3 Y4:Nat):kC ⟨3*Y1+4*q,3*Y2,3*Y3,3*Y4⟩=3*kC ⟨Y1,Y2,Y3,Y4⟩+4*(q:CC):=by simp only [kC,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
lemma kC1:kC ⟨1,0,0,0⟩=1:=by simp [kC]
lemma kC3:kC ⟨3,0,0,0⟩=3:=by simp [kC]
lemma kCsM (c:Nat) (u:KPoly):kC ⟨c*u.rp,c*u.rn,c*u.ip,c*u.in_⟩=(c:CC)*kC u:=kCsc c u
lemma aSjR (q rad Y1 Y2 Y3 Y4:Nat):
 let zp:KPoly:=⟨Y1,Y2,Y3,Y4⟩;let z:CC:=kC zp;let z2:=kNm (kMl zp zp);let c0:=kNm ⟨z2.rp+6*q*Y1+6*q*q,z2.rn+6*q*Y2,
  z2.ip+6*q*Y3,z2.in_+6*q*Y4⟩
 let c1:=kNm ⟨2*Y1+6*q,2*Y2,2*Y3,2*Y4⟩;let cJ:JetN:=⟨c0,c1,1⟩;let xJ:JetN:=⟨zp,⟨1,0,0,0⟩,0⟩;let lJ:JetN:=⟨⟨3*Y1+4*q,3*Y2,3*Y3,3*Y4⟩,⟨3,0,0,0⟩,0⟩;let c2:=jMn rad cJ cJ;let c4:=jMn rad c2 c2;let c8:=jMn rad c4 c4;let c12:=jMn rad c8 c4;let x3:=jMn rad xJ (jMn rad xJ xJ)
 kRl rad (cPc q z ^ 12*(C z+X) ^ 3*(C (3*z+4*q)+C 3*X)) (jMn rad (jMn rad c12 x3) lJ):=by
 intro zp z z2 c0 c1 cJ xJ lJ c2 c4 c8 c12 x3;have hz2:kC z2=z ^ 2:=by dsimp only [z2];rw [kCnE,kCml,sq]
 have hc0:kC c0=z ^ 2+6*(q:CC)*z+6*(q:CC) ^ 2:=by
  dsimp only [c0];rw [kCnE]
  have:kC ⟨z2.rp+6*q*Y1+6*q*q,z2.rn+6*q*Y2,
   z2.ip+6*q*Y3,z2.in_+6*q*Y4⟩=
   kC z2+6*(q:CC)*z+6*(q:CC) ^ 2:=by
   simp only [kC,z,zp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  rw [this,hz2]
 have hc1:kC c1=2*z+6*(q:CC):=by
  dsimp only [c1];rw [kCnE];simp only [kC,z,zp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
 have hcJ:kRl rad (cPc q z) cJ:=by
  refine ⟨?_,?_,?_⟩
  · simp only [cPc,eval_add,eval_mul,eval_pow,eval_X,eval_C,zero_pow (by norm_num:2 ≠ 0),
     mul_zero,zero_add];exact hc0.symm
  · simp only [cPc,derivative_add,derivative_mul,derivative_pow,derivative_X,derivative_C,
     eval_add,eval_mul,eval_X,eval_C,mul_zero,zero_mul,add_zero,pow_one,mul_one,
     Nat.add_one_sub_one,Nat.cast_ofNat,zero_add]
    exact hc1.symm
  · intro w _
    have heq:(cPc q z).eval w - kC c0 - kC c1*w=w ^ 2:=by
     rw [hc0,hc1];simp only [cPc,eval_add,eval_mul,eval_pow,eval_X,eval_C];ring
    show ‖(cPc q z).eval w - kC c0 - kC c1*w‖ <=((1:Nat):RR)*‖w‖ ^ 2
    rw [heq,norm_pow,Nat.cast_one,one_mul]
 have hxJ:kRl rad (C z+X) xJ:=
  ⟨by simp [xJ,z],
   by simp only [xJ,derivative_add,derivative_C,derivative_X,zero_add,eval_one,kC1],
   fun w _ => by
    simp only [xJ,eval_add,eval_C,eval_X,kC1,one_mul,z,Nat.cast_zero,zero_mul];simp⟩
 have hlJ:kRl rad (C (3*z+4*q)+C 3*X) lJ:=
  ⟨by simp only [lJ,eval_add,eval_mul,eval_C,eval_X,mul_zero,add_zero];exact (kCln q Y1 Y2 Y3 Y4).symm,
   by simp only [lJ,derivative_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
    mul_one,eval_C];exact kC3.symm,
   fun w _ => by
    simp only [lJ,eval_add,eval_mul,eval_C,eval_X,kCln,kC3,Nat.cast_zero,zero_mul];simp [z,zp]⟩
 have h2:=jMR hcJ hcJ;have h4:=jMR h2 h2;have h8:=jMR h4 h4;have h12:kRl rad (cPc q z ^ 12) c12:=by
  have hr:=jMR h8 h4
  rwa [show (cPc q z*cPc q z)*(cPc q z*cPc q z)*
   ((cPc q z*cPc q z)*(cPc q z*cPc q z))*
   ((cPc q z*cPc q z)*(cPc q z*cPc q z))=cPc q z ^ 12 by ring] at hr
 have hx3:kRl rad ((C z+X) ^ 3) x3:=by
  have hr:=jMR hxJ (jMR hxJ hxJ)
  rwa [show (C z+X)*((C z+X)*(C z+X))=(C z+X) ^ 3 by ring] at hr
 exact jMR (jMR h12 hx3) hlJ
lemma bSjR (q rad Y1 Y2 Y3 Y4:Nat):
 let zp:KPoly:=⟨Y1,Y2,Y3,Y4⟩;let z:CC:=kC zp;let z2:=kNm (kMl zp zp);let z3:=kNm (kMl z2 zp);let h0:=kNm ⟨z3.rp+3*q*z2.rp,z3.rn+3*q*z2.rn+3*q*q*q,
  z3.ip+3*q*z2.ip,z3.in_+3*q*z2.in_⟩
 let h1:=kNm ⟨3*z2.rp+6*q*Y1,3*z2.rn+6*q*Y2,
  3*z2.ip+6*q*Y3,3*z2.in_+6*q*Y4⟩
 let h2:=kSm (kNm ⟨3*Y1+3*q,3*Y2,3*Y3,3*Y4⟩)+rad;let hJ:JetN:=⟨h0,h1,h2⟩;let h2p:=jMn rad hJ hJ;let h4p:=jMn rad h2p h2p;let h8p:=jMn rad h4p h4p
 kRl rad (hPc q z ^ 9) (jMn rad h8p hJ):=by
 intro zp z z2 z3 h0 h1 h2 hJ h2p h4p h8p;have hz2:kC z2=z ^ 2:=by dsimp only [z2];rw [kCnE,kCml,sq]
 have hz3:kC z3=z ^ 3:=by dsimp only [z3];rw [kCnE,kCml,hz2];ring
 have hh0:kC h0=z ^ 3+3*(q:CC)*z ^ 2 - 3*(q:CC) ^ 3:=by
  dsimp only [h0];rw [kCnE]
  have:kC ⟨z3.rp+3*q*z2.rp,z3.rn+3*q*z2.rn+3*q*q*q,
   z3.ip+3*q*z2.ip,z3.in_+3*q*z2.in_⟩=
   kC z3+3*(q:CC)*kC z2 - 3*(q:CC) ^ 3:=by
   simp only [kC,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  rw [this,hz3,hz2]
 have hh1:kC h1=3*z ^ 2+6*(q:CC)*z:=by
  dsimp only [h1];rw [kCnE]
  have:kC ⟨3*z2.rp+6*q*Y1,3*z2.rn+6*q*Y2,
   3*z2.ip+6*q*Y3,3*z2.in_+6*q*Y4⟩=
   3*kC z2+6*(q:CC)*z:=by
   simp only [kC,z,zp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
  rw [this,hz2]
 have hhJ:kRl rad (hPc q z) hJ:=by
  refine ⟨?_,?_,?_⟩
  · simp only [hPc,eval_add,eval_mul,eval_pow,eval_X,eval_C,
     zero_pow (by norm_num:3 ≠ 0),zero_pow (by norm_num:2 ≠ 0),mul_zero,zero_add]
    exact hh0.symm
  · simp only [hPc,derivative_add,derivative_mul,derivative_pow,
     derivative_X,derivative_C,eval_add,eval_mul,eval_pow,eval_X,eval_C,
     mul_zero,zero_mul,add_zero,zero_pow (by norm_num:2 ≠ 0),pow_one,mul_one,
     Nat.add_one_sub_one,Nat.cast_ofNat,zero_add]
    show (3:CC)*z ^ 2+6*(q:CC)*z=kC h1
    exact hh1.symm
  · intro w hw
    have hmid_c:kC (kNm ⟨3*Y1+3*q,3*Y2,3*Y3,3*Y4⟩)=3*z+3*(q:CC):=by
     rw [kCnE];simp only [kC,z,zp,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
    have heq:(hPc q z).eval w - kC h0 - kC h1*w=(3*z+3*(q:CC)+w)*w ^ 2:=by
     rw [hh0,hh1];simp only [hPc,eval_add,eval_mul,eval_pow,eval_X,eval_C];ring
    change ‖(hPc q z).eval w - kC h0 - kC h1*w‖ <=(h2:RR)*‖w‖ ^ 2;rw [heq,norm_mul,norm_pow];have hb:‖3*z+3*(q:CC)+w‖ <=(h2:RR):=by
     have t1:=norm_add_le (3*z+3*(q:CC)) w;have t2:‖3*z+3*(q:CC)‖ <=(kSm (kNm ⟨3*Y1+3*q,3*Y2,3*Y3,3*Y4⟩):RR):=by
      rw [<- hmid_c];exact nkLk _
     simp only [h2,Nat.cast_add];linarith
    exact mLr hb (sq_nonneg _)
 have t2:=jMR hhJ hhJ;have t4:=jMR t2 t2;have t8:=jMR t4 t4;have hr:=jMR t8 hhJ
 rwa [show ((hPc q z*hPc q z)*(hPc q z*hPc q z))*
  ((hPc q z*hPc q z)*(hPc q z*hPc q z))*hPc q z=hPc q z ^ 9 by ring] at hr
lemma cpCor {q t_ rad Y1 Y2 Y3 Y4 A1 A2 A3 A4:Nat} {a0 b0:JetN} (ha0:kRl rad (cPc (q:CC) (kC ⟨Y1,Y2,Y3,Y4⟩) ^ 12*(C (kC ⟨Y1,Y2,Y3,Y4⟩)+X) ^ 3* (C (3*kC ⟨Y1,Y2,Y3,Y4⟩+4*q)+C 3*X)) a0) (hb0:kRl rad (hPc (q:CC) (kC ⟨Y1,Y2,Y3,Y4⟩) ^ 9) b0) (hineq:
  let nT:KPoly:=⟨A2,A1,A4,A3⟩;let tb0:=kMl nT (kSc (262144*q) b0.v0);let tb1:=kMl nT (kSc (262144*q) b0.v1);let f0:=kNm ⟨t_*729*a0.v0.rp+tb0.rp,t_*729*a0.v0.rn+tb0.rn,
   t_*729*a0.v0.ip+tb0.ip,t_*729*a0.v0.in_+tb0.in_⟩
  let f1:=kNm ⟨t_*729*a0.v1.rp+tb1.rp,t_*729*a0.v1.rn+tb1.rn,
   t_*729*a0.v1.ip+tb1.ip,t_*729*a0.v1.in_+tb1.in_⟩
  let f2:=t_*(729*a0.q2)+(A1+A2+A3+A4)*(262144*q*b0.q2)
  (if f1.rp+f1.rn>=f1.ip+f1.in_ then f1.rp+f1.rn else f1.ip+f1.in_)*rad >
   kSm f0+f2*rad*rad):
 let z:=kC ⟨Y1,Y2,Y3,Y4⟩;let t:=kC ⟨A1,A2,A3,A4⟩;let f:=fSc (q:CC) (t_:CC) z t;let c1:=f.derivative.eval 0
 ∀ w ∈ sphere (0:CC) (rad:RR),‖f.eval w - c1*w‖ < ‖c1*w‖:=by
 intro z t f c1 w hw;let nT:KPoly:=⟨A2,A1,A4,A3⟩;have hnT:kC nT= -t:=by simp only [kC,nT,t];ring
 let tb0:=kMl nT (kSc (262144*q) b0.v0);let tb1:=kMl nT (kSc (262144*q) b0.v1);let f0:=kNm ⟨t_*729*a0.v0.rp+tb0.rp,t_*729*a0.v0.rn+tb0.rn,
  t_*729*a0.v0.ip+tb0.ip,t_*729*a0.v0.in_+tb0.in_⟩
 let f1:=kNm ⟨t_*729*a0.v1.rp+tb1.rp,t_*729*a0.v1.rn+tb1.rn,
  t_*729*a0.v1.ip+tb1.ip,t_*729*a0.v1.in_+tb1.in_⟩
 let f2:=t_*(729*a0.q2)+(A1+A2+A3+A4)*(262144*q*b0.q2);have hcb0:kC f0=(t_:CC)*729*kC a0.v0 - t*(262144*(q:CC))*kC b0.v0:=by
  dsimp only [f0];rw [kCnE,kCaR ⟨t_*729*a0.v0.rp,t_*729*a0.v0.rn,t_*729*a0.v0.ip,t_*729*a0.v0.in_⟩ tb0,
   kCsM,show tb0=kMl nT (kSc (262144*q) b0.v0) from rfl,
   kCml,kCsc,hnT];push_cast;ring
 have hcb1:kC f1=(t_:CC)*729*kC a0.v1 - t*(262144*(q:CC))*kC b0.v1:=by
  dsimp only [f1];rw [kCnE,kCaR ⟨t_*729*a0.v1.rp,t_*729*a0.v1.rn,t_*729*a0.v1.ip,t_*729*a0.v1.in_⟩ tb1,
   kCsM,show tb1=kMl nT (kSc (262144*q) b0.v1) from rfl,
   kCml,kCsc,hnT];push_cast;ring
 have hf0:f.eval 0=kC f0:=by
  rw [hcb0];have ha':=ha0.1;have hb':=hb0.1;simp only [eval_mul] at ha';simp only [f,fSc,aSc,bSc,eval_sub,eval_mul,eval_C];rw [<- ha',<- hb'];ring
 have hf1:f.derivative.eval 0=kC f1:=by
  rw [hcb1];have hA_d:(C (t_:CC)*(C 729*cPc q z ^ 12*(C z+X) ^ 3*(C (3*z+4*q)+C 3*X))).derivative.eval 0=
   (t_:CC)*729*kC a0.v1:=by
   have heqA:C (t_:CC)*(C 729*cPc q z ^ 12*(C z+X) ^ 3*(C (3*z+4*q)+C 3*X))=
    C ((t_:CC)*729)*(cPc q z ^ 12*(C z+X) ^ 3*(C (3*z+4*q)+C 3*X)):=by
    rw [map_mul];ring
   rw [heqA,derivative_C_mul,eval_mul,eval_C,ha0.2.1]
  have hB_d:(C t*(C (262144*(q:CC))*hPc q z ^ 9)).derivative.eval 0=
   t*(262144*(q:CC))*kC b0.v1:=by
   rw [show C t*(C (262144*(q:CC))*hPc q z ^ 9)=
    C (t*(262144*(q:CC)))*hPc q z ^ 9 by rw [<- mul_assoc,<- map_mul],
    derivative_C_mul,eval_mul,eval_C,hb0.2.1]
  show (C (t_:CC)*aSc (q:CC) z - C t*bSc (q:CC) z).derivative.eval 0=_
  rw [derivative_sub,eval_sub];dsimp only [aSc,bSc];rw [hA_d,hB_d]
 have hnw:‖w‖=(rad:RR):=by simpa [mem_sphere,dist_zero_right] using hw
 have hfr:‖f.eval w - kC f0 - kC f1*w‖ <=(f2:RR)*‖w‖ ^ 2:=by
  have ha:=ha0.2.2 w (le_of_eq hnw);have hb:=hb0.2.2 w (le_of_eq hnw);have hsp:f.eval w - kC f0 - kC f1*w=
   (t_:CC)*729*((cPc q z ^ 12*(C z+X) ^ 3*(C (3*z+4*q)+C 3*X)).eval w -
    kC a0.v0 - kC a0.v1*w) -
   t*(262144*(q:CC))*((hPc q z ^ 9).eval w - kC b0.v0 - kC b0.v1*w):=by
   rw [hcb0,hcb1];simp only [f,fSc,aSc,bSc,eval_sub,eval_mul,eval_C];ring
  rw [hsp];have ht_bd:‖t‖ <=((A1+A2+A3+A4:Nat):RR):=nkLk ⟨A1,A2,A3,A4⟩;set rA:=(cPc q z ^ 12*(C z+X) ^ 3*(C (3*z+4*q)+C 3*X)).eval w - kC a0.v0 - kC a0.v1*w;set rB:=(hPc q z ^ 9).eval w - kC b0.v0 - kC b0.v1*w;have htri:=norm_sub_le ((t_:CC)*729*rA) (t*(262144*(q:CC))*rB);rw [norm_mul ((t_:CC)*729),norm_mul (t*(262144*(q:CC))),
   norm_mul (t_:CC) 729,norm_mul t (262144*(q:CC)),norm_mul (262144:CC) (q:CC),
   norm_natCast,norm_natCast,Complex.norm_ofNat,Complex.norm_ofNat] at htri
  have h1:(t_:RR)*729*‖rA‖ <=(t_:RR)*729*((a0.q2:RR)*‖w‖ ^ 2):=mLl ha (by positivity)
  have h2:‖t‖*(262144*(q:RR))*‖rB‖ <=((A1+A2+A3+A4:Nat):RR)*(262144*(q:RR))*((b0.q2:RR)*‖w‖ ^ 2):=
   mul_le_mul (mLr ht_bd (by positivity)) hb (nNn rB) (by positivity)
  have hf2R:(f2:RR)=(t_:RR)*(729*a0.q2)+((A1+A2+A3+A4:Nat):RR)*(262144*q*b0.q2):=by
   simp only [f2,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  rw [hf2R];linarith
 change ‖f.eval w - f.derivative.eval 0*w‖ < ‖f.derivative.eval 0*w‖;rw [hf1,norm_mul,hnw];have hf1_lo:((if f1.rp+f1.rn>=f1.ip+f1.in_ then f1.rp+f1.rn else f1.ip+f1.in_:Nat):RR)<= ‖kC f1‖:=kNlo _;have hf0_up:‖kC f0‖ <=(kSm f0:RR):=nkLk f0;have htri:‖f.eval w - kC f1*w‖ <= ‖kC f0‖+‖f.eval w - kC f0 - kC f1*w‖:=by
  rw [show f.eval w - kC f1*w=kC f0+(f.eval w - kC f0 - kC f1*w) by ring];exact norm_add_le _ _
 have hineqR:((kSm f0:RR)+(f2:RR)*(rad:RR)*(rad:RR)) <
  ((if f1.rp+f1.rn>=f1.ip+f1.in_ then f1.rp+f1.rn else f1.ip+f1.in_:Nat):RR)*(rad:RR):=by
  exact_mod_cast hineq
 rw [hnw] at hfr;nlinarith [Nat.cast_nonneg (α:=RR) rad]
lemma cpRou {q t_ rad Y1 Y2 Y3 Y4 A1 A2 A3 A4:Nat} (h:cpN q t_ rad Y1 Y2 Y3 Y4 A1 A2 A3 A4=true):
 let z:=kC ⟨Y1,Y2,Y3,Y4⟩;let t:=kC ⟨A1,A2,A3,A4⟩;let f:=fSc (q:CC) (t_:CC) z t;let c1:=f.derivative.eval 0
 ∀ w ∈ sphere (0:CC) (rad:RR),‖f.eval w - c1*w‖ < ‖c1*w‖:=
 cpCor (aSjR q rad Y1 Y2 Y3 Y4) (bSjR q rad Y1 Y2 Y3 Y4)
  (of_decide_eq_true (by unfold cpN cpFin cpFin2 cpAJ cpAJ2 jP12 jP12From4 jP3 jSq cpBJ cpBJ2 jP9 at h;exact h))
abbrev Q4:=Nat×Nat×Nat×Nat
abbrev UP:=List Q4
def qZr:Q4:=(0,0,0,0)
def qSm (t:Q4):Nat:=t.1+t.2.1+t.2.2.1+t.2.2.2
def qC (t:Q4):CC:=((t.1:CC) - (t.2.1:CC))+I*((t.2.2.1:CC) - (t.2.2.2:CC))
def qAd (a b:Q4):Q4:=(a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)
def qSc (c:Nat) (a:Q4):Q4:=(c*a.1,c*a.2.1,c*a.2.2.1,c*a.2.2.2)
def qMl (u v:Q4):Q4:=
 (u.1*v.1+u.2.1*v.2.1+u.2.2.1*v.2.2.2+u.2.2.2*v.2.2.1,
  u.1*v.2.1+u.2.1*v.1+u.2.2.1*v.2.2.1+u.2.2.2*v.2.2.2,
  u.1*v.2.2.1+u.2.1*v.2.2.2+u.2.2.1*v.1+u.2.2.2*v.2.1,
  u.1*v.2.2.2+u.2.1*v.2.2.1+u.2.2.1*v.2.1+u.2.2.2*v.1)
lemma qCz:qC qZr=0:=by simp [qC,qZr]
lemma qCa (a b:Q4):qC (qAd a b)=qC a+qC b:=by simp only [qC,qAd,Nat.cast_add];ring
lemma qCs (c:Nat) (a:Q4):qC (qSc c a)=(c:CC)*qC a:=by simp only [qC,qSc,Nat.cast_mul];ring
lemma qCm (a b:Q4):qC (qMl a b)=qC a*qC b:=by simp only [qC,qMl,Nat.cast_add,Nat.cast_mul];ring_nf;simp [I_sq];ring
lemma qSa (a b:Q4):qSm (qAd a b)=qSm a+qSm b:=by simp only [qSm,qAd];omega
lemma qSs (c:Nat) (a:Q4):qSm (qSc c a)=c*qSm a:=by simp only [qSm,qSc];ring
lemma qSm2 (a b:Q4):qSm (qMl a b)=qSm a*qSm b:=by simp only [qSm,qMl];ring
lemma qSd (a b c d:Nat):qSm (a - b,b - a,c - d,d - c)<= a+b+c+d:=by simp only [qSm];omega
lemma qCd (a b c d:Nat):qC (a - b,b - a,c - d,d - c)=((a:CC) - (b:CC))+I*((c:CC) - (d:CC)):=by
 have hs:∀ x y:Nat,((x - y:Nat):CC) - ((y - x:Nat):CC)=(x:CC) - (y:CC):=fun x y => by
  by_cases h:y<=x
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_sub h];simp
  · rw [Nat.sub_eq_zero_of_le (by omega:x<=y),Nat.cast_sub (by omega:x<=y)];simp
 simp only [qC,hs]
def kAd (u v:KPoly):KPoly:=⟨u.rp+v.rp,u.rn+v.rn,u.ip+v.ip,u.in_+v.in_⟩
def kZr:KPoly:=⟨0,0,0,0⟩
def kCn (t:Q4) (u:KPoly) (b:Nat):KPoly:=⟨t.1+b*u.rp,t.2.1+b*u.rn,t.2.2.1+b*u.ip,t.2.2.2+b*u.in_⟩
def uAd:UP->UP->UP
 | [],ys => ys
 | xs,[] => xs
 | x :: xs,y :: ys => qAd x y :: uAd xs ys
def uSc (c:Nat) (xs:UP):UP:=xs.map (qSc c)
def uMl:UP->UP->UP
 | [],_ => []
 | x :: xs,ys => uAd (ys.map (qMl x)) (qZr :: uMl xs ys)
def uPk (b:Nat):UP->KPoly
 | [] => kZr
 | x :: xs => kCn x (uPk b xs) b
noncomputable def uEv:UP->CC[X]
 | [] => 0
 | x :: xs => C (qC x)+X*uEv xs
noncomputable def uAb (R:RR):UP->RR
 | [] => 0
 | x :: xs => (qSm x:RR)+R*uAb R xs
lemma uPa (b:Nat):∀ xs ys:UP,uPk b (uAd xs ys)=kAd (uPk b xs) (uPk b ys)
 | [],ys => by cases ys <;> simp [uAd,uPk,kAd,kZr]
 | x :: xs,[] => by simp [uAd,uPk,kAd,kZr]
 | x :: xs,y :: ys => by
  have ih:=uPa b xs ys;simp only [uAd,uPk,ih,kCn,kAd,qAd,KPoly.mk.injEq];refine ⟨?_,?_,?_,?_⟩ <;> ring
lemma uPs (b c:Nat):∀ xs:UP,uPk b (uSc c xs)=kSc c (uPk b xs)
 | [] => by simp [uSc,uPk,kSc,kZr]
 | x :: xs => by
  have ih:=uPs b c xs;change kCn (qSc c x) (uPk b (uSc c xs)) b=kSc c (kCn x (uPk b xs) b);rw [ih];simp only [kCn,kSc,qSc,KPoly.mk.injEq];refine ⟨?_,?_,?_,?_⟩ <;> ring
lemma kMcl (b:Nat) (x:Q4) (u v:KPoly):kMl (kCn x u b) v=kAd (kMl ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ v) (kCn qZr (kMl u v) b):=by simp only [kMl,kCn,kAd,qZr,KPoly.mk.injEq];refine ⟨?_,?_,?_,?_⟩ <;> ring
lemma uPmm (b:Nat) (x:Q4):∀ ys:UP,uPk b (ys.map (qMl x))=kMl ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩ (uPk b ys)
 | [] => by simp [uPk,kMl,kZr]
 | y :: ys => by
  have ih:=uPmm b x ys;simp only [List.map_cons,uPk,ih,kCn,kMl,qMl,KPoly.mk.injEq];refine ⟨?_,?_,?_,?_⟩ <;> ring
lemma uPm (b:Nat):∀ xs ys:UP,uPk b (uMl xs ys)=kMl (uPk b xs) (uPk b ys)
 | [],ys => by simp [uMl,uPk,kMl,kZr]
 | x :: xs,ys => by
  simp only [uMl,uPa,uPmm,uPk,uPm b xs ys,kMcl]
lemma uEa:∀ xs ys:UP,uEv (uAd xs ys)=uEv xs+uEv ys
 | [],ys => by cases ys <;> simp [uAd,uEv]
 | _ :: _,[] => by simp [uAd,uEv]
 | x :: xs,y :: ys => by simp only [uAd,uEv,qCa,uEa xs ys,map_add];ring
lemma uEs (c:Nat):∀ xs:UP,uEv (uSc c xs)=C (c:CC)*uEv xs
 | [] => by simp [uSc,uEv]
 | x :: xs => by
  have ih:=uEs c xs;simp only [uSc,List.map_cons,uEv,qCs,map_mul] at ih ⊢
  rw [ih];ring
lemma uEmm (x:Q4):∀ ys:UP,uEv (ys.map (qMl x))=C (qC x)*uEv ys
 | [] => by simp [uEv]
 | y :: ys => by simp only [List.map_cons,uEv,qCm,uEmm x ys,map_mul];ring
lemma uEm:∀ xs ys:UP,uEv (uMl xs ys)=uEv xs*uEv ys
 | [],ys => by simp [uMl,uEv]
 | x :: xs,ys => by
  simp only [uMl,uEa,uEmm,uEv,qCz,map_zero,zero_add,uEm xs ys];ring
lemma uAn {R:RR} (hR:0<=R):∀ xs:UP,0<=uAb R xs
 | [] => le_rfl
 | x :: xs => by have:=uAn hR xs;simp only [uAb];positivity
lemma uAa (R:RR):∀ xs ys:UP,uAb R (uAd xs ys)=uAb R xs+uAb R ys
 | [],ys => by cases ys <;> simp [uAd,uAb]
 | _ :: _,[] => by simp [uAd,uAb]
 | x :: xs,y :: ys => by simp only [uAd,uAb,qSa,Nat.cast_add,uAa R xs ys];ring
lemma uAs (R:RR) (c:Nat):∀ xs:UP,uAb R (uSc c xs)=(c:RR)*uAb R xs
 | [] => by simp [uSc,uAb]
 | x :: xs => by
  have ih:=uAs R c xs;simp only [uSc,List.map_cons,uAb,qSs,Nat.cast_mul] at ih ⊢
  rw [ih];ring
lemma uAmm (R:RR) (x:Q4):∀ ys:UP,uAb R (ys.map (qMl x))=(qSm x:RR)*uAb R ys
 | [] => by simp [uAb]
 | y :: ys => by simp only [List.map_cons,uAb,qSm2,Nat.cast_mul,uAmm R x ys];ring
lemma uAm (R:RR):∀ xs ys:UP,uAb R (uMl xs ys)=uAb R xs*uAb R ys
 | [],ys => by simp [uMl,uAb]
 | x :: xs,ys => by
  simp only [uMl,uAa,uAmm,uAb,qSm,qZr,Nat.cast_zero,zero_add,uAm R xs ys];ring
lemma uEc:∀ (xs:UP) (k:Nat),(uEv xs).coeff k=qC (xs.getD k qZr)
 | [],_ => by simp [uEv,qCz]
 | _ :: _,0 => by simp [uEv]
 | _ :: xs,k+1 => by
  simp only [uEv,coeff_add,coeff_C_succ,zero_add,coeff_X_mul,List.getD_cons_succ];exact uEc xs k
lemma uEz (xs:UP) (k:Nat) (h:xs.length<=k):(uEv xs).coeff k=0:=by rw [uEc,show xs.getD k qZr=qZr by simp [List.getD,List.getElem?_eq_none h],qCz]
lemma cLtUa {R:RR} {b:Nat} (hR:1<=R):∀ (xs:UP),uAb R xs < (b:RR)-> ∀ x ∈ xs,qSm x < b
 | [],_,_,h => nomatch h
 | x :: xs,hlt,y,hy => by
  have h0:0<=uAb R xs:=uAn (by linarith) xs
  have hxR:(qSm x:RR) < (b:RR):=by simp only [uAb] at hlt;nlinarith
  have hxsR:uAb R xs < (b:RR):=by
   simp only [uAb] at hlt;nlinarith [Nat.cast_nonneg (α:=RR) (qSm x)]
  rcases List.mem_cons.mp hy with rfl | hmem
  · exact_mod_cast hxR
  · exact cLtUa hR xs hxsR y hmem
lemma pkUp (b:Nat):∀ (xs:UP),(∀ x ∈ xs,qSm x < b)->  ∀ k:Nat,
  let p:=uPk b xs
  ((p.rp / b ^ k) % b,(p.rn / b ^ k) % b,(p.ip / b ^ k) % b,(p.in_ / b ^ k) % b)=
   xs.getD k qZr
 | [],_,_ => by simp [uPk,kZr,qZr]
 | x :: xs,hb,0 => by
  have hx:qSm x < b:=hb x List.mem_cons_self;have h1:x.1 < b:=by simp only [qSm] at hx;omega
  have h2:x.2.1 < b:=by simp only [qSm] at hx;omega
  have h3:x.2.2.1 < b:=by simp only [qSm] at hx;omega
  have h4:x.2.2.2 < b:=by simp only [qSm] at hx;omega
  simp [uPk,kCn,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2,
   Nat.mod_eq_of_lt h3,Nat.mod_eq_of_lt h4]
 | x :: xs,hb,k+1 => by
  have hx:qSm x < b:=hb x List.mem_cons_self;have hdiv:∀ a m:Nat,a < b ->(a+b*m) / b ^ (k+1)=m / b ^ k:=fun a m ha => by
   rw [pow_succ',<- Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega:0 < b),
    Nat.div_eq_of_lt ha,zero_add]
  have h1:x.1 < b:=by simp only [qSm] at hx;omega
  have h2:x.2.1 < b:=by simp only [qSm] at hx;omega
  have h3:x.2.2.1 < b:=by simp only [qSm] at hx;omega
  have h4:x.2.2.2 < b:=by simp only [qSm] at hx;omega
  simp only [uPk,kCn,List.getD_cons_succ,hdiv _ _ h1,hdiv _ _ h2,hdiv _ _ h3,hdiv _ _ h4];exact pkUp b xs (fun y hy => hb y (List.mem_cons_of_mem _ hy)) k
lemma chkErrG (b r:Nat):∀ (fuel:Nat) (f g:KPoly) (idx rP:Nat),rP=r ^ idx ->  (∑ j ∈ Finset.range fuel,if idx+j=1 then (0:RR) else max (‖(((f.rp / b ^ j) % b:Nat):CC) - (((f.rn / b ^ j) % b:Nat):CC)+ I*((((f.ip / b ^ j) % b:Nat):CC) - (((f.in_ / b ^ j) % b:Nat):CC))‖) (‖(((g.rp / b ^ j) % b:Nat):CC) - (((g.rn / b ^ j) % b:Nat):CC)+ I*((((g.ip / b ^ j) % b:Nat):CC) - (((g.in_ / b ^ j) % b:Nat):CC))‖)*(r:RR) ^ (idx+j))  <=((chkErr b r fuel idx rP f g:Nat):RR)
 | 0,_,_,_,_,_ => by simp [chkErr]
 | fuel+1,f,g,idx,rP,hrp => by
  rw [Finset.sum_range_succ'];simp only [chkErr,Nat.div_one,pow_zero,add_zero];set fN:KPoly:=⟨f.rp / b,f.rn / b,f.ip / b,f.in_ / b⟩;set gN:KPoly:=⟨g.rp / b,g.rn / b,g.ip / b,g.in_ / b⟩;have ih:=chkErrG b r fuel fN gN (idx+1) (rP*r) (by rw [hrp,pow_succ])
  have hsum_eq:
   (∑ k ∈ Finset.range fuel,
    if idx+(k+1)=1 then (0:RR)
    else
     max (‖(((f.rp / b ^ (k+1)) % b:Nat):CC) - (((f.rn / b ^ (k+1)) % b:Nat):CC)+
      I*((((f.ip / b ^ (k+1)) % b:Nat):CC) - (((f.in_ / b ^ (k+1)) % b:Nat):CC))‖)
      (‖(((g.rp / b ^ (k+1)) % b:Nat):CC) - (((g.rn / b ^ (k+1)) % b:Nat):CC)+
       I*((((g.ip / b ^ (k+1)) % b:Nat):CC) - (((g.in_ / b ^ (k+1)) % b:Nat):CC))‖)*
      (r:RR) ^ (idx+(k+1)))=
   (∑ k ∈ Finset.range fuel,
    if idx+1+k=1 then (0:RR)
    else
     max (‖(((fN.rp / b ^ k) % b:Nat):CC) - (((fN.rn / b ^ k) % b:Nat):CC)+
      I*((((fN.ip / b ^ k) % b:Nat):CC) - (((fN.in_ / b ^ k) % b:Nat):CC))‖)
      (‖(((gN.rp / b ^ k) % b:Nat):CC) - (((gN.rn / b ^ k) % b:Nat):CC)+
       I*((((gN.ip / b ^ k) % b:Nat):CC) - (((gN.in_ / b ^ k) % b:Nat):CC))‖)*
      (r:RR) ^ (idx+1+k)):=
   Finset.sum_congr rfl fun k _ => by
    have hdiv:∀ n:Nat,n / b ^ (k+1)=(n / b) / b ^ k:=fun n => by
     rw [pow_succ',Nat.div_div_eq_div_mul]
    simp only [show idx+(k+1)=idx+1+k by omega,fN,gN,hdiv]
  rw [hsum_eq];by_cases h1:idx=1
  · subst h1;simpa using ih
  · have h1b:(idx==1)=false:=by simp [h1]
    simp only [h1,h1b,↓reduceIte,Bool.false_eq_true,Nat.cast_add,Nat.cast_mul];have hf:=nqLu (f.rp % b) (f.rn % b) (f.ip % b) (f.in_ % b);have hg:=nqLu (g.rp % b) (g.rn % b) (g.ip % b) (g.in_ % b);set uf:=uBn ((f.rp % b - f.rn % b)+(f.rn % b - f.rp % b))
     ((f.ip % b - f.in_ % b)+(f.in_ % b - f.ip % b))
    set ug:=uBn ((g.rp % b - g.rn % b)+(g.rn % b - g.rp % b))
     ((g.ip % b - g.in_ % b)+(g.in_ % b - g.ip % b))
    have hm:max (‖(((f.rp % b:Nat):CC) - ((f.rn % b:Nat):CC))+I*(((f.ip % b:Nat):CC) - ((f.in_ % b:Nat):CC))‖)
     (‖(((g.rp % b:Nat):CC) - ((g.rn % b:Nat):CC))+I*(((g.ip % b:Nat):CC) - ((g.in_ % b:Nat):CC))‖)<= 
     ((if uf>=ug then uf else ug:Nat):RR):=by
     split_ifs with hge
     · exact max_le hf (hg.trans (by exact_mod_cast hge))
     · exact max_le (hf.trans (by exact_mod_cast (show uf<=ug by omega))) hg
    rw [show (rP:RR)=(r:RR) ^ idx by rw [hrp,Nat.cast_pow]]
    linarith [mLr hm (pow_nonneg (Nat.cast_nonneg (α:=RR) r) idx)]
lemma uAl:∀ xs ys:UP,(uAd xs ys).length<=max xs.length ys.length
 | [],ys => by cases ys <;> simp [uAd]
 | _ :: _,[] => by simp [uAd]
 | _ :: xs,_ :: ys => by have:=uAl xs ys;simp only [uAd,List.length_cons];omega
lemma uMls:∀ xs ys:UP,ys ≠ []->(uMl xs ys).length<=xs.length+ys.length - 1
 | [],_,_ => by simp [uMl]
 | _,[],hy => absurd rfl hy
 | [x],y :: ys,_ => by
  show (uAd ((y :: ys).map (qMl x)) [qZr]).length<=_
  have h1:=uAl ((y :: ys).map (qMl x)) [qZr];simp only [List.length_map,List.length_cons,List.length_nil] at h1 ⊢;omega
 | x :: x' :: xs,y :: ys,hy => by
  have h1:=uAl ((y :: ys).map (qMl x)) (qZr :: uMl (x' :: xs) (y :: ys));have h2:=uMls (x' :: xs) (y :: ys) hy;simp only [uMl,List.length_map,List.length_cons] at h1 h2 ⊢
  omega
lemma uMnn:∀ xs ys:UP,xs ≠ []-> uMl xs ys ≠ []
 | [],_,h => absurd rfl h
 | x :: xs,ys,_ => by
  show uAd (ys.map (qMl x)) (qZr :: uMl xs ys) ≠ []
  cases ys <;> simp [uAd]
lemma aSkU (b q Y1 Y2 Y3 Y4:Nat) (hq:q=Q38) (hz:Y1+Y2+Y3+Y4<=ZMx):∃ ta:UP,uPk b ta=aSk b q Y1 Y2 Y3 Y4 /\  uEv ta=aSc (q:CC) (qC (Y1,Y2,Y3,Y4))/\  uAb (191*(2:RR) ^ 38) ta <=(2:RR) ^ 1323 /\  ta.length<=29:=by
 set R:RR:=191*(2:RR) ^ 38;have hR0:0<=R:=by positivity
 have hZ:(Y1:RR)+Y2+Y3+Y4<=R:=by
  have:ZMx=191*2 ^ 38:=by norm_num [ZMx]
  rw [this] at hz;have hR':((191*2 ^ 38:Nat):RR)=R:=by norm_num [R]
  rw [<- hR'];exact_mod_cast hz
 have hqR:(q:RR)=(2:RR) ^ 38:=by rw [hq];norm_num [Q38]
 set Z1:=Y1*Y1+Y2*Y2+Y3*Y4+Y4*Y3;set Z2:=Y1*Y2+Y2*Y1+Y3*Y3+Y4*Y4;set Z3:=Y1*Y3+Y2*Y4+Y3*Y1+Y4*Y2;set Z4:=Y1*Y4+Y2*Y3+Y3*Y2+Y4*Y1;have hz2sum:(Z1:RR)+Z2+Z3+Z4<=R ^ 2:=by
  have heq:(Z1:RR)+Z2+Z3+Z4=((Y1:RR)+Y2+Y3+Y4) ^ 2:=by
   simp only [Z1,Z2,Z3,Z4,Nat.cast_add,Nat.cast_mul];ring
  rw [heq];have h0:0 <=(Y1:RR)+Y2+Y3+Y4:=by positivity
  nlinarith
 set E1:=Z1+6*q*Y1+6*q*q;set E2:=Z2+6*q*Y2;set E3:=Z3+6*q*Y3;set E4:=Z4+6*q*Y4;set D1:=2*Y1+6*q;set D2:=2*Y2;set D3:=2*Y3;set D4:=2*Y4;let c0:Q4:=(E1 - E2,E2 - E1,E3 - E4,E4 - E3);let c1:Q4:=(D1 - D2,D2 - D1,D3 - D4,D4 - D3);let cU:UP:=[c0,c1,(1,0,0,0)];let c2U:=uMl cU cU;let c4U:=uMl c2U c2U;let c8U:=uMl c4U c4U;let c12U:=uMl c8U c4U;let xU:UP:=[(Y1,Y2,Y3,Y4),(1,0,0,0)];let x3U:=uMl xU (uMl xU xU);let lU:UP:=[(3*Y1+4*q,3*Y2,3*Y3,3*Y4),(3,0,0,0)];let ta:=uSc 729 (uMl (uMl c12U x3U) lU);refine ⟨ta,?_,?_,?_,?_⟩
 · have hcP:uPk b cU=
    ⟨(E1 - E2)+(D1 - D2)*b+b*b,(E2 - E1)+(D2 - D1)*b,
     (E3 - E4)+(D3 - D4)*b,(E4 - E3)+(D4 - D3)*b⟩:=by
    simp only [cU,uPk,kCn,kZr,c0,c1,KPoly.mk.injEq];exact ⟨by ring,by ring,by ring,by ring⟩
   have hxP:uPk b xU=⟨Y1+b,Y2,Y3,Y4⟩:=by
    simp only [xU,uPk,kCn,kZr,KPoly.mk.injEq];exact ⟨by ring,by ring,by ring,by ring⟩
   have hlP:uPk b lU=⟨3*Y1+4*q+3*b,3*Y2,3*Y3,3*Y4⟩:=by
    simp only [lU,uPk,kCn,kZr,KPoly.mk.injEq];exact ⟨by ring,by ring,by ring,by ring⟩
   change uPk b (uSc 729 (uMl (uMl (uMl (uMl (uMl (uMl cU cU) (uMl cU cU))
    (uMl (uMl cU cU) (uMl cU cU))) (uMl (uMl cU cU) (uMl cU cU)))
    (uMl xU (uMl xU xU))) lU))=_
   simp only [uPs,uPm,hcP,hxP,hlP];unfold aSk aSkC kP12 kP12From4 kP3 kSq;rfl
 · set z:=qC (Y1,Y2,Y3,Y4)
   have hc0E:qC c0=z ^ 2+6*(q:CC)*z+6*(q:CC) ^ 2:=by
    dsimp only [c0];rw [qCd];simp only [E1,E2,E3,E4,Z1,Z2,Z3,Z4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,z,qC];ring_nf;rw [I_sq];ring
   have hc1E:qC c1=2*z+6*(q:CC):=by
    dsimp only [c1];rw [qCd];simp only [D1,D2,D3,D4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,z,qC];ring
   have hcU:uEv cU=cPc (q:CC) z:=by
    change C (qC c0)+X*(C (qC c1)+X*(C (qC (1,0,0,0))+X*0))=_;rw [hc0E,hc1E,show qC (1,0,0,0)=1 by simp [qC]];simp only [cPc,map_one];ring
   have hxU:uEv xU=C z+X:=by
    change C z+X*(C (qC (1,0,0,0))+X*0)=_;rw [show qC (1,0,0,0)=1 by simp [qC]];simp
   have hlU:uEv lU=C (3*z+4*(q:CC))+C 3*X:=by
    change C (qC (3*Y1+4*q,3*Y2,3*Y3,3*Y4))+X*(C (qC (3,0,0,0))+X*0)=_;rw [show qC (3*Y1+4*q,3*Y2,3*Y3,3*Y4)=3*z+4*(q:CC) by
     simp only [qC,z,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring,
     show qC (3,0,0,0)=3 by simp [qC]]
    simp only [mul_zero,add_zero];ring
   show uEv (uSc 729 (uMl (uMl c12U x3U) lU))=_
   rw [uEs,uEm,uEm];simp only [c12U,c8U,c4U,c2U,x3U,uEm,hcU,hxU,hlU,aSc,Nat.cast_ofNat];ring
 · have hqle:6*(q:RR)<= R:=by rw [hqR];norm_num [R]
   have hq0:0 <=(q:RR):=by positivity
   have hz0:0 <=(Y1:RR)+Y2+Y3+Y4:=by positivity
   have hc0:(qSm c0:RR)<= 2*R ^ 2:=by
    have h1:(qSm c0:RR)<=(E1:RR)+E2+E3+E4:=by exact_mod_cast qSd E1 E2 E3 E4
    have h2:(E1:RR)+E2+E3+E4=
     ((Z1:RR)+Z2+Z3+Z4)+6*q*((Y1:RR)+Y2+Y3+Y4)+6*q*q:=by
     simp only [E1,E2,E3,E4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
    rw [h2] at h1;nlinarith [show 6*(q:RR)*(q:RR)<= R ^ 2 / 2 by rw [hqR];norm_num [R]]
   have hc1:(qSm c1:RR)<= 3*R:=by
    have h1:(qSm c1:RR)<=(D1:RR)+D2+D3+D4:=by exact_mod_cast qSd D1 D2 D3 D4
    have h2:(D1:RR)+D2+D3+D4=2*((Y1:RR)+Y2+Y3+Y4)+6*q:=by
     simp only [D1,D2,D3,D4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
    rw [h2] at h1;linarith
   have hcU:uAb R cU<=6*R ^ 2:=by
    change (qSm c0:RR)+R*((qSm c1:RR)+R*((qSm (1,0,0,0):RR)+R*0))<= _;rw [show (qSm (1,0,0,0):RR)=1 by simp [qSm]];nlinarith
   have hxU:uAb R xU<=2*R:=by
    simp only [xU,uAb,qSm,Nat.cast_add,Nat.cast_one,add_zero,mul_zero];linarith
   have hlU:uAb R lU<=7*R:=by
    change (qSm (3*Y1+4*q,3*Y2,3*Y3,3*Y4):RR)+R*((qSm (3,0,0,0):RR)+R*0)<= _;rw [show (qSm (3*Y1+4*q,3*Y2,3*Y3,3*Y4):RR)=3*((Y1:RR)+Y2+Y3+Y4)+4*q by
     simp only [qSm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring,
     show (qSm (3,0,0,0):RR)=3 by simp [qSm]]
    linarith
   have hc12:uAb R c12U <=(6*R ^ 2) ^ 12:=by
    show uAb R (uMl c8U c4U)<= _
    simp only [c8U,c4U,c2U,uAm]
    calc (uAb R cU*uAb R cU*(uAb R cU*uAb R cU))*
     (uAb R cU*uAb R cU*(uAb R cU*uAb R cU))*
     (uAb R cU*uAb R cU*(uAb R cU*uAb R cU))
     =(uAb R cU) ^ 12:=by ring
     _ <=(6*R ^ 2) ^ 12:=pow_le_pow_left₀ (uAn hR0 cU) hcU 12
   have hx3:uAb R x3U <=(2*R) ^ 3:=by
    show uAb R (uMl xU (uMl xU xU))<= _
    simp only [uAm];rw [show uAb R xU*(uAb R xU*uAb R xU)=(uAb R xU) ^ 3 by ring]
    exact pow_le_pow_left₀ (uAn hR0 xU) hxU 3
   show uAb R (uSc 729 (uMl (uMl c12U x3U) lU))<= _
   rw [uAs,uAm,uAm];have hmul:uAb R c12U*uAb R x3U*uAb R lU <=(6*R ^ 2) ^ 12*(2*R) ^ 3*(7*R):=
    mul_le_mul (mul_le_mul hc12 hx3 (uAn hR0 x3U) (by positivity)) hlU (uAn hR0 lU) (by positivity)
   have hnum:(729:RR)*((6*R ^ 2) ^ 12*(2*R) ^ 3*(7*R))<=(2:RR) ^ 1323:=by
    set t:RR:=(2:RR) ^ 38;have hfac:(729:RR)*((6*(191*t) ^ 2) ^ 12*(2*(191*t)) ^ 3*(7*(191*t)))=
     ((729:RR)*(6*191 ^ 2) ^ 12*(2*191) ^ 3*(7*191))*t ^ 28:=by ring
    have ht28:t ^ 28=(2:RR) ^ 1064:=by dsimp only [t];rw [<- pow_mul]
    have hnat:(729:RR)*(6*191 ^ 2) ^ 12*(2*191) ^ 3*(7*191)<=(2:RR) ^ 259:=by
     have h':729*(6*191 ^ 2) ^ 12*(2*191) ^ 3*(7*191)<=(2:Nat) ^ 259:=by
      rw [show (2:Nat) ^ 259=(2:Nat) ^ 128*(2:Nat) ^ 131 by rw [<- pow_add]]
      norm_num
     exact_mod_cast h'
    change (729:RR)*((6*(191*t) ^ 2) ^ 12*(2*(191*t)) ^ 3*(7*(191*t)))<= _;rw [hfac,ht28,show (2:RR) ^ 1323=(2:RR) ^ 259*(2:RR) ^ 1064 by rw [<- pow_add]]
    exact mLr hnat (by positivity)
   rw [show ((729:Nat):RR)=(729:RR) by norm_num]
   exact le_trans (mLl hmul (by norm_num)) hnum
 · have hc_ne:cU ≠ []:=List.cons_ne_nil _ _
   have hx_ne:xU ≠ []:=List.cons_ne_nil _ _;have h2:=uMls cU cU hc_ne;have h4:=uMls c2U c2U (uMnn _ _ hc_ne);have h8:=uMls c4U c4U (uMnn _ _ (uMnn _ _ hc_ne));have h12:=uMls c8U c4U (uMnn _ _ (uMnn _ _ hc_ne));have hx2:=uMls xU xU hx_ne;have hx3:=uMls xU (uMl xU xU) (uMnn _ _ hx_ne);have hp1:=uMls c12U x3U (uMnn _ _ hx_ne);have hp2:=uMls (uMl c12U x3U) lU (List.cons_ne_nil _ _);change (uSc 729 (uMl (uMl c12U x3U) lU)).length<=29;simp only [uSc,List.length_map];have hlc:cU.length=3:=rfl;have hlx:xU.length=2:=rfl;have hll:lU.length=2:=rfl;dsimp only [c2U,c4U,c8U,c12U,x3U] at h2 h4 h8 h12 hx2 hx3 hp1 hp2 ⊢
   omega
lemma bSkU (b q Y1 Y2 Y3 Y4:Nat) (hq:q=Q38) (hz:Y1+Y2+Y3+Y4<=ZMx):∃ tb:UP,uPk b tb=bSk b q Y1 Y2 Y3 Y4 /\  uEv tb=bSc (q:CC) (qC (Y1,Y2,Y3,Y4))/\  uAb (191*(2:RR) ^ 38) tb <=(2:RR) ^ 1320 /\  tb.length<=28:=by
 set R:RR:=191*(2:RR) ^ 38;have hR0:0<=R:=by positivity
 have hZ:(Y1:RR)+Y2+Y3+Y4<=R:=by
  have:ZMx=191*2 ^ 38:=by norm_num [ZMx]
  rw [this] at hz;have hR':((191*2 ^ 38:Nat):RR)=R:=by norm_num [R]
  rw [<- hR'];exact_mod_cast hz
 have hqR:(q:RR)=(2:RR) ^ 38:=by rw [hq];norm_num [Q38]
 set Z1:=Y1*Y1+Y2*Y2+Y3*Y4+Y4*Y3;set Z2:=Y1*Y2+Y2*Y1+Y3*Y3+Y4*Y4;set Z3:=Y1*Y3+Y2*Y4+Y3*Y1+Y4*Y2;set Z4:=Y1*Y4+Y2*Y3+Y3*Y2+Y4*Y1;let z2p:Q4:=(Z1 - Z2,Z2 - Z1,Z3 - Z4,Z4 - Z3);let zp:Q4:=(Y1,Y2,Y3,Y4);let z3:=qMl z2p zp;have hz2sum:(qSm z2p:RR)<= R ^ 2:=by
  have h1:(qSm z2p:RR)<=(Z1:RR)+Z2+Z3+Z4:=by exact_mod_cast qSd Z1 Z2 Z3 Z4
  have heq:(Z1:RR)+Z2+Z3+Z4=((Y1:RR)+Y2+Y3+Y4) ^ 2:=by
   simp only [Z1,Z2,Z3,Z4,Nat.cast_add,Nat.cast_mul];ring
  rw [heq] at h1;nlinarith [show 0 <=(Y1:RR)+Y2+Y3+Y4 by positivity]
 have hz3sum:(qSm z3:RR)<= R ^ 3:=by
  show (qSm (qMl z2p zp):RR)<= R ^ 3
  rw [qSm2,Nat.cast_mul];have h1:(qSm zp:RR)<= R:=by simpa [qSm,zp,Nat.cast_add] using hZ
  exact (mul_le_mul hz2sum h1 (Nat.cast_nonneg _) (by positivity)).trans (by ring_nf;rfl)
 set N1:=z3.1+3*q*z2p.1;set N2:=z3.2.1+3*q*z2p.2.1+3*q*q*q;set N3:=z3.2.2.1+3*q*z2p.2.2.1;set N4:=z3.2.2.2+3*q*z2p.2.2.2;set J1:=3*z2p.1+6*q*Y1;set J2:=3*z2p.2.1+6*q*Y2;set J3:=3*z2p.2.2.1+6*q*Y3;set J4:=3*z2p.2.2.2+6*q*Y4;set K1:=3*Y1+3*q;set K2:=3*Y2;set K3:=3*Y3;set K4:=3*Y4;let h0:Q4:=(N1 - N2,N2 - N1,N3 - N4,N4 - N3);let h1:Q4:=(J1 - J2,J2 - J1,J3 - J4,J4 - J3);let h2:Q4:=(K1 - K2,K2 - K1,K3 - K4,K4 - K3);let hU:UP:=[h0,h1,h2,(1,0,0,0)];let h2U:=uMl hU hU;let h4U:=uMl h2U h2U;let h8U:=uMl h4U h4U;let h9U:=uMl h8U hU;let tb:=uSc (262144*q) h9U;refine ⟨tb,?_,?_,?_,?_⟩
 · have hhP:uPk b hU=
    ⟨(N1 - N2)+(J1 - J2)*b+(K1 - K2)*(b*b)+b*b*b,
     (N2 - N1)+(J2 - J1)*b+(K2 - K1)*(b*b),
     (N3 - N4)+(J3 - J4)*b+(K3 - K4)*(b*b),
     (N4 - N3)+(J4 - J3)*b+(K4 - K3)*(b*b)⟩:=by
    simp only [hU,uPk,kCn,kZr,h0,h1,h2,KPoly.mk.injEq];exact ⟨by ring,by ring,by ring,by ring⟩
   change uPk b (uSc (262144*q) (uMl (uMl (uMl (uMl hU hU) (uMl hU hU))
    (uMl (uMl hU hU) (uMl hU hU))) hU))=_
   simp only [uPs,uPm,hhP];unfold bSk bSkFromZ2 bSkQ5 bSkZ2 kP9 kSq;rfl
 · set z:=qC zp
   have hz2c:qC z2p=z ^ 2:=by
    dsimp only [z2p];rw [qCd];simp only [z,zp,qC,Z1,Z2,Z3,Z4,Nat.cast_add,Nat.cast_mul];ring_nf;rw [I_sq];ring
   have hz3c:qC z3=z ^ 3:=by rw [show z3=qMl z2p zp from rfl,qCm,hz2c];ring
   have hh0E:qC h0=z ^ 3+3*(q:CC)*z ^ 2 - 3*(q:CC) ^ 3:=by
    simp only [h0,qCd,N1,N2,N3,N4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];have h2c:((z2p.1:CC) - z2p.2.1)+I*((z2p.2.2.1:CC) - z2p.2.2.2)=z ^ 2:=hz2c;have h3c:((z3.1:CC) - z3.2.1)+I*((z3.2.2.1:CC) - z3.2.2.2)=z ^ 3:=hz3c
    linear_combination h3c+3*(q:CC)*h2c
   have hh1E:qC h1=3*z ^ 2+6*(q:CC)*z:=by
    simp only [h1,qCd,J1,J2,J3,J4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];have h2c:((z2p.1:CC) - z2p.2.1)+I*((z2p.2.2.1:CC) - z2p.2.2.2)=z ^ 2:=hz2c;have hzc:((Y1:CC) - Y2)+I*((Y3:CC) - Y4)=z:=rfl
    linear_combination 3*h2c+6*(q:CC)*hzc
   have hh2E:qC h2=3*z+3*(q:CC):=by
    dsimp only [h2];rw [qCd];simp only [K1,K2,K3,K4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,z,zp,qC];ring
   have hhU:uEv hU=hPc (q:CC) z:=by
    change C (qC h0)+X*(C (qC h1)+X*(C (qC h2)+X*(C (qC (1,0,0,0))+X*0)))=_;rw [hh0E,hh1E,hh2E,show qC (1,0,0,0)=1 by simp [qC]];simp only [hPc,map_one];ring
   show uEv (uSc (262144*q) (uMl h8U hU))=_
   rw [uEs,uEm];simp only [h8U,h4U,h2U,uEm,hhU,bSc,Nat.cast_mul,Nat.cast_ofNat];ring
 · have hqle:6*(q:RR)<= R:=by rw [hqR];norm_num [R]
   have hq0:0 <=(q:RR):=by positivity
   have hz0:0 <=(Y1:RR)+Y2+Y3+Y4:=by positivity
   have hh0:(qSm h0:RR)<= 3*R ^ 3:=by
    have h1_:(qSm h0:RR)<=(N1:RR)+N2+N3+N4:=by exact_mod_cast qSd N1 N2 N3 N4
    have heq:(N1:RR)+N2+N3+N4=(qSm z3:RR)+3*q*(qSm z2p:RR)+3*q*q*q:=by
     simp only [N1,N2,N3,N4,qSm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
    rw [heq] at h1_;nlinarith [show 3*(q:RR)*q*q<=R ^ 3 by rw [hqR];norm_num [R],Nat.cast_nonneg (α:=RR) (qSm z2p)]
   have hh1:(qSm h1:RR)<= 5*R ^ 2:=by
    have h1_:(qSm h1:RR)<=(J1:RR)+J2+J3+J4:=by exact_mod_cast qSd J1 J2 J3 J4
    have heq:(J1:RR)+J2+J3+J4=3*(qSm z2p:RR)+6*q*((Y1:RR)+Y2+Y3+Y4):=by
     simp only [J1,J2,J3,J4,qSm,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
    rw [heq] at h1_;nlinarith
   have hh2:(qSm h2:RR)<= 4*R:=by
    have h1_:(qSm h2:RR)<=(K1:RR)+K2+K3+K4:=by exact_mod_cast qSd K1 K2 K3 K4
    have heq:(K1:RR)+K2+K3+K4=3*((Y1:RR)+Y2+Y3+Y4)+3*q:=by
     simp only [K1,K2,K3,K4,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat];ring
    rw [heq] at h1_;linarith
   have hhU:uAb R hU<=13*R ^ 3:=by
    change (qSm h0:RR)+R*((qSm h1:RR)+R*((qSm h2:RR)+R*((qSm (1,0,0,0):RR)+R*0)))<= _;rw [show (qSm (1,0,0,0):RR)=1 by simp [qSm]];nlinarith
   have hh9:uAb R h9U <=(13*R ^ 3) ^ 9:=by
    show uAb R (uMl h8U hU)<= _
    simp only [h8U,h4U,h2U,uAm]
    calc (uAb R hU*uAb R hU*(uAb R hU*uAb R hU))*
     (uAb R hU*uAb R hU*(uAb R hU*uAb R hU))*uAb R hU
     =(uAb R hU) ^ 9:=by ring
     _ <=(13*R ^ 3) ^ 9:=pow_le_pow_left₀ (uAn hR0 hU) hhU 9
   show uAb R (uSc (262144*q) h9U)<= _
   rw [uAs,Nat.cast_mul,Nat.cast_ofNat];have hmul:(262144:RR)*q*uAb R h9U <=(262144:RR)*(2:RR) ^ 38*(13*R ^ 3) ^ 9:=by
    rw [hqR];exact mLl hh9 (by positivity)
   have hnum:(262144:RR)*(2:RR) ^ 38*(13*R ^ 3) ^ 9 <=(2:RR) ^ 1320:=by
    set t:RR:=(2:RR) ^ 38;have hfac:(262144:RR)*t*(13*(191*t) ^ 3) ^ 9=
     ((13*191 ^ 3:RR) ^ 9)*((2:RR) ^ 18*t ^ 28):=by
     rw [show (262144:RR)=(2:RR) ^ 18 by norm_num];ring
    have ht28:(2:RR) ^ 18*t ^ 28=(2:RR) ^ 1082:=by dsimp only [t];rw [<- pow_mul,<- pow_add]
    have hnat:((13*191 ^ 3:RR) ^ 9)<=(2:RR) ^ 238:=by
     exact_mod_cast (by norm_num:(13*191 ^ 3) ^ 9 <=(2:Nat) ^ 238)
    change (262144:RR)*t*(13*(191*t) ^ 3) ^ 9<=_;rw [hfac,ht28,show (2:RR) ^ 1320=(2:RR) ^ 238*(2:RR) ^ 1082 by rw [<- pow_add]]
    exact mLr hnat (by positivity)
   exact le_trans hmul hnum
 · have hh_ne:hU ≠ []:=List.cons_ne_nil _ _
   have h2:=uMls hU hU hh_ne;have h4:=uMls h2U h2U (uMnn _ _ hh_ne);have h8:=uMls h4U h4U (uMnn _ _ (uMnn _ _ hh_ne));have h9:=uMls h8U hU hh_ne;change (uSc (262144*q) h9U).length<=28;simp only [uSc,List.length_map];have hlh:hU.length=4:=rfl;dsimp only [h2U,h4U,h8U,h9U] at h2 h4 h8 h9 ⊢
   omega
lemma cKU (b _q t_:Nat) (taU tbU:UP) (T1 T2 T3 T4:Nat) (hb:b=B13) (ht_:t_=T16) (hta_abs:uAb (191*(2:RR) ^ 38) taU <=(2:RR) ^ 1323) (htb_abs:uAb (191*(2:RR) ^ 38) tbU <=(2:RR) ^ 1320) (hta_len:taU.length<=29) (htb_len:tbU.length<=28) (ht:T1+T2+T3+T4<=TMx):∃ fU:UP,uPk b fU=coeffK t_ (uPk b taU) (uPk b tbU) T1 T2 T3 T4 /\  uEv fU=C (t_:CC)*uEv taU - C (qC (T1,T2,T3,T4))*uEv tbU /\  (∀ x ∈ fU,qSm x < b)/\  fU.length<=29:=by
 set R:RR:=191*(2:RR) ^ 38;let fU:UP:=uAd (uSc t_ taU) (tbU.map (qMl (T2,T1,T4,T3)));refine ⟨fU,?_,?_,?_,?_⟩
 · show uPk b (uAd (uSc t_ taU) (tbU.map (qMl (T2,T1,T4,T3))))=_
   rw [uPa,uPs,uPmm];rfl
 · show uEv (uAd (uSc t_ taU) (tbU.map (qMl (T2,T1,T4,T3))))=_
   rw [uEa,uEs,uEmm];rw [show qC (T2,T1,T4,T3)= -qC (T1,T2,T3,T4) by simp only [qC];ring,map_neg]
   ring
 · refine cLtUa (by norm_num [R]:(1:RR)<= R) fU ?_
   show uAb R (uAd (uSc t_ taU) (tbU.map (qMl (T2,T1,T4,T3)))) < (b:RR)
   rw [uAa,uAs,uAmm];have hsum_t:(qSm (T2,T1,T4,T3):RR)<=(2:RR) ^ 17:=by
    have h1:qSm (T2,T1,T4,T3)<= 2 ^ 17:=by
     simp only [qSm];have htm:TMx=2 ^ 17:=by norm_num [TMx]
     rw [htm] at ht;omega
    exact_mod_cast h1
   have htR:(t_:RR)=(2:RR) ^ 16:=by rw [ht_];norm_num [T16]
   have hbR:(b:RR)=(2:RR) ^ 1344:=by
    have hbn:B13=2 ^ 1344:=by
     simp only [B13,show 65536=2 ^ 16 by norm_num,<- pow_add]
    rw [hb,hbn,Nat.cast_pow,Nat.cast_ofNat]
   rw [htR,hbR];have h1:(2:RR) ^ 16*uAb R taU <=(2:RR) ^ 16*(2:RR) ^ 1323:=
    mLl hta_abs (by positivity)
   have h2:(qSm (T2,T1,T4,T3):RR)*uAb R tbU <=(2:RR) ^ 17*(2:RR) ^ 1320:=
    mul_le_mul hsum_t htb_abs (uAn (by positivity) tbU) (by positivity)
   have hlt:(2:RR) ^ 16*(2:RR) ^ 1323+(2:RR) ^ 17*(2:RR) ^ 1320 < (2:RR) ^ 1344:=by
    have:(2:RR) ^ 16*(2:RR) ^ 1323+(2:RR) ^ 17*(2:RR) ^ 1320=
     ((2:RR) ^ 2+1)*(2:RR) ^ 1337:=by
     rw [<- pow_add,<- pow_add,show 16+1323=2+1337 by norm_num,
      show 17+1320=1337 by norm_num,pow_add 2 2 1337,add_mul,one_mul]
    rw [this,show (2:RR) ^ 1344=(2:RR) ^ 7*(2:RR) ^ 1337 by rw [<- pow_add,show 7+1337=1344 by norm_num]]
    exact mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num:(0:RR) < 2) 1337)
   exact lt_of_le_of_lt (add_le_add h1 h2) hlt
 · have h1:=uAl (uSc t_ taU) (tbU.map (qMl (T2,T1,T4,T3)))
   simp only [uSc,List.length_map] at h1;exact h1.trans (max_le hta_len (by omega))
lemma chkITg {r F1 F2 F3 F4 G1 G2 G3 G4 err:Nat} (h:chkIT r F1 F2 F3 F4 G1 G2 G3 G4 err=true):
 let px:=(F1+G1 - (F2+G2))+((F2+G2) - (F1+G1));let py:=(F3+G3 - (F4+G4))+((F4+G4) - (F3+G3));let mx:=(F1+G2 - (F2+G1))+((F2+G1) - (F1+G2));let my:=(F3+G4 - (F4+G3))+((F4+G3) - (F3+G4));let P:=px*px+py*py;let M:=mx*mx+my*my;let E:=2*err;let r2:=r*r;let e2:=E*E;let rhs:=M*r2+e2;let pr2:=P*r2
 pr2 > rhs /\(pr2 - rhs)*(pr2 - rhs) > 4*r2*e2*M:=by
 unfold chkIT at h
 dsimp only at h;by_cases hc:
  (((F1+G1 - (F2+G2))+((F2+G2) - (F1+G1)))*
   ((F1+G1 - (F2+G2))+((F2+G2) - (F1+G1)))+
   ((F3+G3 - (F4+G4))+((F4+G4) - (F3+G3)))*
    ((F3+G3 - (F4+G4))+((F4+G4) - (F3+G3))))*(r*r)<= 
  (((F1+G2 - (F2+G1))+((F2+G1) - (F1+G2)))*
   ((F1+G2 - (F2+G1))+((F2+G1) - (F1+G2)))+
   ((F3+G4 - (F4+G3))+((F4+G3) - (F3+G4)))*
    ((F3+G4 - (F4+G3))+((F4+G3) - (F3+G4))))*(r*r)+
    (2*err)*(2*err)
 · rw [if_pos hc] at h;cases h
 · rw [if_neg hc,decide_eq_true_eq] at h;exact ⟨by omega,h⟩
lemma qNs (a b c d:Nat):‖qC (a,b,c,d)‖ ^ 2=((((a - b)+(b - a)) ^ 2+((c - d)+(d - c)) ^ 2:Nat):RR):=nqEs a b c d
lemma chkIP (a b c d:Nat):‖qC (a,b,c,d)‖=Real.sqrt (((((a - b)+(b - a))*((a - b)+(b - a))+ ((c - d)+(d - c))*((c - d)+(d - c))):Nat):RR):=by rw [<- Real.sqrt_sq (nNn _),qNs];congr 1;push_cast;ring
lemma chkIsoE {b r err:Nat} {f g:KPoly} {fU gU:UP} {P₁ P₂:CC[X]} (hr:0 < r) (hfP:uPk b fU=f) (hgP:uPk b gU=g) (hfB:∀ x ∈ fU,qSm x < b) (hgB:∀ x ∈ gU,qSm x < b) (hfL:fU.length<=29) (hgL:gU.length<=29) (hPf_eq:uEv fU=P₁) (hPg_eq:uEv gU=P₂) (herr_ge:(∑ j ∈ Finset.range 29,if 0+j=1 then (0:RR) else max (‖(((f.rp / b ^ j) % b:Nat):CC) - (((f.rn / b ^ j) % b:Nat):CC)+ I*((((f.ip / b ^ j) % b:Nat):CC) - (((f.in_ / b ^ j) % b:Nat):CC))‖) (‖(((g.rp / b ^ j) % b:Nat):CC) - (((g.rn / b ^ j) % b:Nat):CC)+ I*((((g.ip / b ^ j) % b:Nat):CC) - (((g.in_ / b ^ j) % b:Nat):CC))‖)* (r:RR) ^ (0+j))<=(err:RR)) (hok:chkIT r ((f.rp / b) % b) ((f.rn / b) % b) ((f.ip / b) % b) ((f.in_ / b) % b) ((g.rp / b) % b) ((g.rn / b) % b) ((g.ip / b) % b) ((g.in_ / b) % b) err=true):∀ lam ∈ I01,
  let P:=C ((1 - lam:RR):CC)*P₁+C (lam:CC)*P₂;let c1:=P.coeff 1
  ∀ w ∈ sphere (0:CC) (r:RR),‖P.eval w - c1*w‖ < ‖c1*w‖:=by
 have hfc:∀ k:Nat,(uEv fU).coeff k=
  qC (((f.rp / b ^ k) % b),((f.rn / b ^ k) % b),((f.ip / b ^ k) % b),((f.in_ / b ^ k) % b)):=by
  intro k;rw [<- hfP,pkUp b fU hfB k,uEc]
 have hgc:∀ k:Nat,(uEv gU).coeff k=
  qC (((g.rp / b ^ k) % b),((g.rn / b ^ k) % b),((g.ip / b ^ k) % b),((g.in_ / b ^ k) % b)):=by
  intro k;rw [<- hgP,pkUp b gU hgB k,uEc]
 have hcond:=chkITg hok;set F1:=(f.rp / b) % b;set F2:=(f.rn / b) % b;set F3:=(f.ip / b) % b;set F4:=(f.in_ / b) % b;set G1:=(g.rp / b) % b;set G2:=(g.rn / b) % b;set G3:=(g.ip / b) % b;set G4:=(g.in_ / b) % b;set px:=(F1+G1 - (F2+G2))+((F2+G2) - (F1+G1));set py:=(F3+G3 - (F4+G4))+((F4+G4) - (F3+G3));set mx:=(F1+G2 - (F2+G1))+((F2+G1) - (F1+G2));set my:=(F3+G4 - (F4+G3))+((F4+G3) - (F3+G4));set P_nat:=px*px+py*py;set M_nat:=mx*mx+my*my;set E:=2*err;set r2:=r*r;set e2:=E*E;set rhs:=M_nat*r2+e2;set pr2:=P_nat*r2;have hcond':pr2 > rhs /\(pr2 - rhs)*(pr2 - rhs) > 4*r2*e2*M_nat:=hcond;have h1:(M_nat:RR)*(r:RR) ^ 2+(E:RR) ^ 2 < (P_nat:RR)*(r:RR) ^ 2:=by
  have hR:(rhs:RR) < (pr2:RR):=by exact_mod_cast hcond'.1
  dsimp only [rhs,pr2,r2,e2] at hR;push_cast at hR;simp only [sq];exact hR
 have h2:4*(r:RR) ^ 2*(E:RR) ^ 2*(M_nat:RR) <
  ((P_nat:RR)*(r:RR) ^ 2 - ((M_nat:RR)*(r:RR) ^ 2+(E:RR) ^ 2)) ^ 2:=by
  have hR:((4*r2*e2*M_nat:Nat):RR) < (((pr2 - rhs)*(pr2 - rhs):Nat):RR):=by
   exact_mod_cast hcond'.2
  rw [Nat.cast_mul (pr2 - rhs) (pr2 - rhs),Nat.cast_sub (le_of_lt hcond'.1)] at hR;dsimp only [rhs,pr2,r2,e2] at hR;push_cast at hR;simp only [sq];exact hR
 have hds:=dsGt (Nat.cast_nonneg P_nat) (Nat.cast_nonneg M_nat)
  (Nat.cast_nonneg E) (by exact_mod_cast hr:(0:RR) < (r:RR)) h1 h2
 have hPeq:‖(uEv fU).coeff 1+(uEv gU).coeff 1‖=Real.sqrt (P_nat:RR):=by
  have hsum:(uEv fU).coeff 1+(uEv gU).coeff 1=qC (F1+G1,F2+G2,F3+G3,F4+G4):=by
   have hf1:=hfc 1;have hg1:=hgc 1;simp only [pow_one] at hf1 hg1;rw [hf1,hg1,<- qCa];rfl
  rw [hsum];exact chkIP _ _ _ _
 have hMeq:‖(uEv fU).coeff 1 - (uEv gU).coeff 1‖=Real.sqrt (M_nat:RR):=by
  have hsub:(uEv fU).coeff 1 - (uEv gU).coeff 1=qC (F1+G2,F2+G1,F3+G4,F4+G3):=by
   have hf1:=hfc 1;have hg1:=hgc 1;simp only [pow_one] at hf1 hg1;rw [hf1,hg1];simp only [qC,Nat.cast_add];ring
  rw [hsub];exact chkIP _ _ _ _
 have hsum_tail:(∑ j ∈ Finset.range 29,if j=1 then (0:RR)
  else max ‖(uEv fU).coeff j‖ ‖(uEv gU).coeff j‖*(r:RR) ^ j)<=(err:RR):=by
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)) herr_ge
  simp only [zero_add,hfc j,hgc j,qC]
 intro lam hlam;dsimp only;rw [<- hPf_eq,<- hPg_eq];set P:=C ((1 - lam:RR):CC)*uEv fU+C (lam:CC)*uEv gU;have hc1_lo:(‖(uEv fU).coeff 1+(uEv gU).coeff 1‖ - ‖(uEv fU).coeff 1 - (uEv gU).coeff 1‖) / 2 <= ‖P.coeff 1‖:=by
  set u1:=(uEv fU).coeff 1;set v1:=(uEv gU).coeff 1;have hcoeff:P.coeff 1=(1 / 2:CC)*(u1+v1)+((lam - 1 / 2:RR):CC)*(v1 - u1):=by
   simp only [P,coeff_add,coeff_C_mul];push_cast;ring
  rw [hcoeff];have hrev:‖(1 / 2:CC)*(u1+v1)‖ - ‖((lam - 1 / 2:RR):CC)*(v1 - u1)‖ <= 
   ‖(1 / 2:CC)*(u1+v1)+((lam - 1 / 2:RR):CC)*(v1 - u1)‖:=by
   have:=norm_add_le ((1 / 2:CC)*(u1+v1)+((lam - 1 / 2:RR):CC)*(v1 - u1))
    (-(((lam - 1 / 2:RR):CC)*(v1 - u1)))
   simp only [add_neg_cancel_right,norm_neg] at this;linarith
  have habs:|lam - 1 / 2| <= 1 / 2:=abs_le.mpr ⟨by linarith [hlam.1],by linarith [hlam.2]⟩
  have hn1:‖(1 / 2:CC)*(u1+v1)‖=‖u1+v1‖ / 2:=by rw [norm_mul];norm_num;ring
  have hn2:‖((lam - 1 / 2:RR):CC)*(v1 - u1)‖ <= ‖u1 - v1‖ / 2:=by
   rw [norm_mul,norm_real,Real.norm_eq_abs,norm_sub_rev]
   have:=mLr habs (nNn (u1 - v1));linarith
  linarith
 intro w hw;have hnw:‖w‖=(r:RR):=by simpa [mem_sphere,dist_zero_right] using hw
 have heval_sum:P.eval w=∑ j ∈ Finset.range 29,P.coeff j*w ^ j:=by
  refine Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)) w
  simp only [P,coeff_add,coeff_C_mul,uEz fU k (by omega),
   uEz gU k (by omega),mul_zero,add_zero]
 have hdiff_eq:P.eval w - P.coeff 1*w=∑ j ∈ Finset.range 29,if j=1 then (0:CC) else P.coeff j*w ^ j:=by
  rw [heval_sum];have hmem:(1:Nat) ∈ Finset.range 29:=by norm_num
  rw [<- Finset.add_sum_erase _ _ hmem,<- Finset.add_sum_erase _ _ hmem];simp only [pow_one,↓reduceIte,zero_add];have hcongr:Set.EqOn (fun j => if j=1 then (0:CC) else P.coeff j*w ^ j)
   (fun j => P.coeff j*w ^ j) ((Finset.range 29).erase 1):=
   fun x hx => if_neg (Finset.mem_erase.mp hx).1
  rw [Finset.sum_congr rfl hcongr];ring
 have htail:‖P.eval w - P.coeff 1*w‖ <=(err:RR):=by
  rw [hdiff_eq]
  calc ‖∑ j ∈ Finset.range 29,if j=1 then (0:CC) else P.coeff j*w ^ j‖
    <= ∑ j ∈ Finset.range 29,‖if j=1 then (0:CC) else P.coeff j*w ^ j‖:=norm_sum_le _ _
   _ <= ∑ j ∈ Finset.range 29,if j=1 then (0:RR) else max ‖(uEv fU).coeff j‖ ‖(uEv gU).coeff j‖*(r:RR) ^ j:=by
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · simp
    · rw [norm_mul,norm_pow,hnw]
      refine mLr ?_ (pow_nonneg (Nat.cast_nonneg (α:=RR) r) j)
      simp only [P,coeff_add,coeff_C_mul];set uf:=(uEv fU).coeff j;set vg:=(uEv gU).coeff j;have t1:=norm_add_le (((1 - lam:RR):CC)*uf) ((lam:CC)*vg);rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
       abs_of_nonneg (by linarith [hlam.2]),abs_of_nonneg hlam.1] at t1
      have h1:=mLl (le_max_left ‖uf‖ ‖vg‖) (by linarith [hlam.2]:0<=1 - lam)
      have h2:=mLl (le_max_right ‖uf‖ ‖vg‖) hlam.1;linarith
   _ <=(err:RR):=hsum_tail
 rw [norm_mul,hnw];have hEeq:(E:RR)=2*(err:RR):=by dsimp only [E];rw [Nat.cast_mul,Nat.cast_ofNat]
 rw [<- hPeq,<- hMeq,hEeq] at hds;nlinarith [Nat.cast_nonneg (α:=RR) r]
lemma chkIsoC {b r:Nat} {f g:KPoly} {fU gU:UP} {P₁ P₂:CC[X]} (hr:0 < r) (hfP:uPk b fU=f) (hgP:uPk b gU=g) (hfB:∀ x ∈ fU,qSm x < b) (hgB:∀ x ∈ gU,qSm x < b) (hfL:fU.length<=29) (hgL:gU.length<=29) (hPf_eq:uEv fU=P₁) (hPg_eq:uEv gU=P₂) (hok:chkIB b r f g=true):∀ lam ∈ I01,
  let P:=C ((1 - lam:RR):CC)*P₁+C (lam:CC)*P₂;let c1:=P.coeff 1
  ∀ w ∈ sphere (0:CC) (r:RR),‖P.eval w - c1*w‖ < ‖c1*w‖:=
 chkIsoE hr hfP hgP hfB hgB hfL hgL hPf_eq hPg_eq
  (chkErrG b r 29 f g 0 1 (by simp))
  (by unfold chkIB at hok;exact hok)
lemma chkIsoR {b q t_ r:Nat} {Y1 Y2 Y3 Y4 A1 A2 A3 A4 B1 B2 B3 B4:Nat} (hb:b=B13) (hq:q=Q38) (ht_:t_=T16) (hr:0 < r) (hz:Y1+Y2+Y3+Y4<=ZMx) (ha:A1+A2+A3+A4<=TMx) (hbp:B1+B2+B3+B4<=TMx) (hok:chkIso b q t_ r Y1 Y2 Y3 Y4 A1 A2 A3 A4 B1 B2 B3 B4=true):∀ lam ∈ I01,
  let tlam:CC:=((1 - lam:RR):CC)*qC (A1,A2,A3,A4)+
   (lam:CC)*qC (B1,B2,B3,B4)
  let P:=fSc (q:CC) (t_:CC) (qC (Y1,Y2,Y3,Y4)) tlam;let c1:=P.coeff 1
  ∀ w ∈ sphere (0:CC) (r:RR),‖P.eval w - c1*w‖ < ‖c1*w‖:=by
 obtain ⟨taU,htaP,htaE,htaA,htaL⟩:=aSkU b q Y1 Y2 Y3 Y4 hq hz;obtain ⟨tbU,htbP,htbE,htbA,htbL⟩:=bSkU b q Y1 Y2 Y3 Y4 hq hz;obtain ⟨fU,hfP,hfE,hfB,hfL⟩:=cKU b q t_ taU tbU A1 A2 A3 A4 hb ht_ htaA htbA htaL htbL ha;obtain ⟨gU,hgP,hgE,hgB,hgL⟩:=cKU b q t_ taU tbU B1 B2 B3 B4 hb ht_ htaA htbA htaL htbL hbp;have hPf_eq:uEv fU=fSc (q:CC) (t_:CC) (qC (Y1,Y2,Y3,Y4)) (qC (A1,A2,A3,A4)):=by
  rw [hfE,htaE,htbE];rfl
 have hPg_eq:uEv gU=fSc (q:CC) (t_:CC) (qC (Y1,Y2,Y3,Y4)) (qC (B1,B2,B3,B4)):=by
  rw [hgE,htaE,htbE];rfl
 have hok':chkIB b r (uPk b fU) (uPk b gU)=true:=by
  rw [hfP,hgP];unfold chkIso chkIsoFG at hok;rw [<- htaP,<- htbP] at hok;exact hok
 have hcore:=chkIsoC hr rfl rfl hfB hgB hfL hgL hPf_eq hPg_eq hok';intro lam hlam;dsimp only;have hlin:fSc (q:CC) (t_:CC) (qC (Y1,Y2,Y3,Y4))
  (((1 - lam:RR):CC)*qC (A1,A2,A3,A4)+(lam:CC)*qC (B1,B2,B3,B4))=
  C ((1 - lam:RR):CC)*fSc (q:CC) (t_:CC) (qC (Y1,Y2,Y3,Y4)) (qC (A1,A2,A3,A4))+
  C (lam:CC)*fSc (q:CC) (t_:CC) (qC (Y1,Y2,Y3,Y4)) (qC (B1,B2,B3,B4)):=by
  simp only [fSc];push_cast;simp only [map_add,map_mul,map_sub,map_one];ring
 rw [hlin];exact hcore lam hlam
lemma msLd (a:CC) (ha:a ≠ 0):∀ (L:Multiset CC) (w:CC),(∀ ξ ∈ L,w ≠ ξ)->  (C a*(L.map fun ξ => X - C ξ).prod).derivative.eval w / (C a*(L.map fun ξ => X - C ξ).prod).eval w= (L.map fun ξ => (w - ξ)⁻¹).sum:=by
 intro L;induction L using Multiset.induction_on with
 | empty => intro w _;simp
 | cons ξ L ih =>
  intro w hw;have hξ:w - ξ ≠ 0:=sub_ne_zero.mpr (hw ξ (Multiset.mem_cons_self _ _));have hL:∀ η ∈ L,w ≠ η:=fun η hη => hw η (Multiset.mem_cons_of_mem hη)
  have hprod_ne:(C a*(L.map fun η => X - C η).prod).eval w ≠ 0:=by
   have hne_all:∀ M:Multiset CC,(∀ η ∈ M,w ≠ η)->(M.map fun η => X - C η).prod.eval w ≠ 0:=by
    intro M;induction M using Multiset.induction_on with
    | empty => intro _;simp
    | cons η M ihM =>
     intro hM;simp only [Multiset.map_cons,Multiset.prod_cons,eval_mul,eval_sub,eval_X,eval_C];exact mul_ne_zero (sub_ne_zero.mpr (hM η (Multiset.mem_cons_self _ _)))
      (ihM fun ζ hζ => hM ζ (Multiset.mem_cons_of_mem hζ))
   rw [eval_mul,eval_C];exact mul_ne_zero ha (hne_all L hL)
  set Q:=C a*(L.map fun η => X - C η).prod
  have heq:C a*((ξ ::ₘ L).map fun η => X - C η).prod=(X - C ξ)*Q:=by
   simp only [Q,Multiset.map_cons,Multiset.prod_cons];ring
  rw [heq];have hnum:((X - C ξ)*Q).derivative.eval w=Q.eval w+(w - ξ)*Q.derivative.eval w:=by
   rw [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
    eval_add,eval_mul (p:=X - C ξ),eval_sub,eval_X,eval_C]
  have hden:((X - C ξ)*Q).eval w=(w - ξ)*Q.eval w:=by rw [eval_mul,eval_sub,eval_X,eval_C]
  rw [hnum,hden,add_div,
   show Q.eval w / ((w - ξ)*Q.eval w)=(w - ξ)⁻¹ by field_simp [hξ,hprod_ne],
   show (w - ξ)*Q.derivative.eval w / ((w - ξ)*Q.eval w)=Q.derivative.eval w / Q.eval w by
    field_simp [hξ,hprod_ne],
   ih w hL]
  simp
lemma ciOut {R:RR} {ξ:CC} (hR:0 < R) (hgt:R < ‖ξ‖):(∮ w in C(0,R),(w - ξ)⁻¹)=0:=by
 have hne:∀ w ∈ Metric.closedBall (0:CC) R,w - ξ ≠ 0:=fun w hw heq => by
  have h1:‖w‖ <= R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hw
  rw [sub_eq_zero.mp heq] at h1;linarith
 have hd:DifferentiableOn CC (fun w => (w - ξ)⁻¹) (Metric.closedBall (0:CC) R):=
  fun w hw => ((differentiableAt_id.sub (differentiableAt_const ξ)).inv (hne w hw)).differentiableWithinAt
 exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hR.le
  Set.countable_empty hd.continuousOn (fun w hw => (hd w (Metric.ball_subset_closedBall hw.1)).differentiableAt
   (Filter.mem_of_superset (isOpen_ball.mem_nhds hw.1) Metric.ball_subset_closedBall))
lemma ciMsv {R:RR} (hR:0 < R):∀ (L:Multiset CC),(∀ ξ ∈ L,‖ξ‖ ≠ R)->  (2*rpi*I)⁻¹*(∮ w in C(0,R),(L.map fun ξ => (w - ξ)⁻¹).sum)= ((L.countP (fun ξ => decide (‖ξ‖ < R)):Nat):CC):=by
 intro L;induction L using Multiset.induction_on with
 | empty => simp [circleIntegral]
 | cons ξ L ih =>
  intro hne;have hξ:‖ξ‖ ≠ R:=hne ξ (Multiset.mem_cons_self _ _);have hL:∀ η ∈ L,‖η‖ ≠ R:=fun η hη => hne η (Multiset.mem_cons_of_mem hη)
  have hci1:CircleIntegrable (fun w => (w - ξ)⁻¹) 0 R:=
   ContinuousOn.circleIntegrable hR.le <| (cOi.sub cOc).inv₀ fun w hw heq => by
    have hnw:‖w‖=R:=by simpa [mem_sphere,dist_zero_right] using hw
    have:w=ξ:=sub_eq_zero.mp heq
    rw [this] at hnw;exact hξ hnw
  have hci2:CircleIntegrable (fun w => (L.map fun η => (w - η)⁻¹).sum) 0 R:=
   ContinuousOn.circleIntegrable hR.le <| by
    have hcontM:∀ M:Multiset CC,(∀ η ∈ M,‖η‖ ≠ R)-> 
     ContinuousOn (fun w => (M.map fun η => (w - η)⁻¹).sum) (sphere 0 R):=by
     intro M;induction M using Multiset.induction_on with
     | empty => intro _;simpa using cOc
     | cons η M ihM =>
      intro hM;simp only [Multiset.map_cons,Multiset.sum_cons];refine ContinuousOn.add ?_ (ihM fun ζ hζ => hM ζ (Multiset.mem_cons_of_mem hζ))
      exact (cOi.sub cOc).inv₀ fun w hw heq => by
       have hnw:‖w‖=R:=by simpa [mem_sphere,dist_zero_right] using hw
       have:w=η:=sub_eq_zero.mp heq
       rw [this] at hnw;exact hM η (Multiset.mem_cons_self _ _) hnw
    exact hcontM L hL
  have hadd:(∮ w in C(0,R),((ξ ::ₘ L).map fun η => (w - η)⁻¹).sum)=
   (∮ w in C(0,R),(w - ξ)⁻¹)+(∮ w in C(0,R),(L.map fun η => (w - η)⁻¹).sum):=by
   simpa [Multiset.map_cons,Multiset.sum_cons] using circleIntegral.integral_add hci1 hci2
  rw [hadd,mul_add,ih hL];rcases lt_or_gt_of_ne hξ with hlt | hgt
  · have h1:=circleIntegral.integral_sub_inv_of_mem_ball (by simpa [mem_ball,dist_zero_right] using hlt:ξ ∈ ball (0:CC) R)
    rw [h1,inv_mul_cancel₀ (by simp [Real.pi_ne_zero,Complex.I_ne_zero])]
    simp [hlt,add_comm]
  · rw [ciOut hR hgt,mul_zero,zero_add]
    simp [show ¬ ‖ξ‖ < R by linarith]
lemma argPp (Q:CC[X]) {R:RR} (hR:0 < R) (hne:∀ w ∈ sphere (0:CC) R,Q.eval w ≠ 0):(2*rpi*I)⁻¹*(∮ w in C(0,R),Q.derivative.eval w / Q.eval w)= ((Q.roots.countP (fun ξ => decide (‖ξ‖ < R)):Nat):CC):=by
 have hQne:Q ≠ 0:=fun h => hne (R:CC) (by simp [abs_of_pos hR]) (by simp [h])
 have hsp:Q.Splits:=IsAlgClosed.splits Q;have hfac:Q=C Q.leadingCoeff*(Q.roots.map fun ξ => X - C ξ).prod:=hsp.eq_prod_roots
 have hlc:Q.leadingCoeff ≠ 0:=leadingCoeff_ne_zero.mpr hQne;have hrne:∀ ξ ∈ Q.roots,‖ξ‖ ≠ R:=fun ξ hξ hn =>
  hne ξ (by simpa [mem_sphere,dist_zero_right] using hn) ((mem_roots hQne).mp hξ)
 have hcongr:Set.EqOn (fun w => Q.derivative.eval w / Q.eval w)
  (fun w => (Q.roots.map fun ξ => (w - ξ)⁻¹).sum) (sphere (0:CC) R):=by
  intro w hw;have hwne:∀ ξ ∈ Q.roots,w ≠ ξ:=fun ξ hξ heq => by
   subst heq;exact hne w hw ((mem_roots hQne).mp hξ)
  have hld:=msLd Q.leadingCoeff hlc Q.roots w hwne;rw [<- hfac] at hld;exact hld
 rw [circleIntegral.integral_congr hR.le hcongr];exact ciMsv hR Q.roots hrne
lemma euRou (P:CC[X]) (c₁:CC) {R:RR} (hR:0 < R) (h:∀ w ∈ sphere (0:CC) R,‖P.eval w - c₁*w‖ < ‖c₁*w‖):(∃! w ∈ ball (0:CC) R,P.eval w=0)/\  (∀ w ∈ sphere (0:CC) R,P.eval w ≠ 0):=by
 have hR_mem:(R:CC) ∈ sphere (0:CC) R:=by simp [abs_of_pos hR]
 have hc1:c₁ ≠ 0:=fun hz => by
  have hlt:=h (R:CC) hR_mem;simp only [hz,zero_mul,sub_zero,norm_zero] at hlt;linarith [nNn (P.eval (R:CC))]
 let Ps:RR->CC[X]:=fun s => C c₁*X+C (s:CC)*(P - C c₁*X)
 have hPs_ne:∀ s ∈ I01,∀ w ∈ sphere (0:CC) R,(Ps s).eval w ≠ 0:=by
  intro s hs w hw hz;have heq:(Ps s).eval w=c₁*w+(s:CC)*(P.eval w - c₁*w):=by simp [Ps]
  rw [heq] at hz;have hne:‖c₁*w‖=s*‖P.eval w - c₁*w‖:=by
   have h1:c₁*w= -((s:CC)*(P.eval w - c₁*w)):=eq_neg_of_add_eq_zero_left hz
   conv_lhs => rw [h1]
   rw [norm_neg,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  have hs1:s*‖P.eval w - c₁*w‖ <= ‖P.eval w - c₁*w‖:=by
   simpa [one_mul] using mLr hs.2 (nNn (P.eval w - c₁*w))
  linarith [h w hw]
 have hcount:∀ s ∈ I01,
  (2*rpi*I)⁻¹*(∮ w in C(0,R),(Ps s).derivative.eval w / (Ps s).eval w)=
  (((Ps s).roots.countP (fun ξ => decide (‖ξ‖ < R)):Nat):CC):=
  fun s hs => argPp (Ps s) hR (hPs_ne s hs)
 let G:RR×RR->CC:=fun p =>
  deriv (circleMap 0 R) p.2*((Ps p.1).derivative.eval (circleMap 0 R p.2) / (Ps p.1).eval (circleMap 0 R p.2))
 let F:RR->CC:=fun s => (2*rpi*I)⁻¹*∫ θ in (0:RR)..(2*rpi),G (s,θ)
 have hG_cont:ContinuousOn G (I01×ˢ Set.Icc 0 (2*rpi)):=by
  have hcm:Continuous (fun p:RR×RR => circleMap 0 R p.2):=(continuous_circleMap 0 R).comp continuous_snd
  have hdcm:Continuous (fun p:RR×RR => deriv (circleMap 0 R) p.2):=by
   simp only [deriv_circleMap];exact hcm.mul c_c
  have hnum:Continuous (fun p:RR×RR => (Ps p.1).derivative.eval (circleMap 0 R p.2)):=by
   have heq:∀ p:RR×RR,(Ps p.1).derivative.eval (circleMap 0 R p.2)=
    c₁+(p.1:CC)*(P.derivative.eval (circleMap 0 R p.2) - c₁):=fun p => by
    simp [Ps,derivative_add,derivative_mul,derivative_sub]
   simp_rw [heq];exact c_c.add ((continuous_ofReal.comp continuous_fst).mul
    ((P.derivative.continuous.comp hcm).sub c_c))
  have hden:Continuous (fun p:RR×RR => (Ps p.1).eval (circleMap 0 R p.2)):=by
   have heq:∀ p:RR×RR,(Ps p.1).eval (circleMap 0 R p.2)=
    c₁*circleMap 0 R p.2+(p.1:CC)*(P.eval (circleMap 0 R p.2) - c₁*circleMap 0 R p.2):=fun p => by
    simp [Ps]
   simp_rw [heq];exact (c_c.mul hcm).add ((continuous_ofReal.comp continuous_fst).mul
    ((P.continuous.comp hcm).sub (c_c.mul hcm)))
  exact hdcm.continuousOn.mul (hnum.continuousOn.div hden.continuousOn fun p hp =>
   hPs_ne p.1 hp.1 _ (circleMap_mem_sphere 0 hR.le p.2))
 have hcont:ContinuousOn (fun s => (F s).re) (I01):=by
  have huc:UniformContinuousOn G (I01×ˢ Set.Icc 0 (2*rpi)):=
   (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hG_cont
  have hint_c:ContinuousOn (fun s => ∫ θ in (0:RR)..(2*rpi),G (s,θ)) (I01):=by
   rw [Metric.continuousOn_iff];intro s hs ε hε;have hden_pos:0 < 2*rpi+1:=by linarith [Real.two_pi_pos]
   obtain ⟨δ,hδ,hδu⟩:=Metric.uniformContinuousOn_iff.mp huc (ε / (2*rpi+1)) (div_pos hε hden_pos);refine ⟨δ,hδ,fun t ht hst => ?_⟩
   have hi_t:IntervalIntegrable (fun θ => G (t,θ)) MeasureTheory.volume 0 (2*rpi):=
    (hG_cont.comp (cOc.prodMk cOi) fun θ hθ =>
     ⟨ht,by simpa [Set.uIcc_of_le Real.two_pi_pos.le] using hθ⟩).intervalIntegrable
   have hi_s:IntervalIntegrable (fun θ => G (s,θ)) MeasureTheory.volume 0 (2*rpi):=
    (hG_cont.comp (cOc.prodMk cOi) fun θ hθ =>
     ⟨hs,by simpa [Set.uIcc_of_le Real.two_pi_pos.le] using hθ⟩).intervalIntegrable
   rw [dEn,<- intervalIntegral.integral_sub hi_t hi_s];have hbd:∀ θ ∈ Set.uIoc (0:RR) (2*rpi),‖G (t,θ) - G (s,θ)‖ <= ε / (2*rpi+1):=by
    intro θ hθ;have hθ':θ ∈ Set.Icc 0 (2*rpi):=Set.Ioc_subset_Icc_self (by simpa [Set.uIoc_of_le Real.two_pi_pos.le] using hθ)
    exact (by rw [<- dEn];exact (hδu (t,θ) ⟨ht,hθ'⟩ (s,θ) ⟨hs,hθ'⟩ (by
     simp only [Prod.dist_eq,max_lt_iff,dist_self,hδ,and_true];exact hst)).le)
   have hn:=intervalIntegral.norm_integral_le_of_norm_le_const hbd;rw [sub_zero,abs_of_pos Real.two_pi_pos] at hn
   have:ε / (2*rpi+1)*(2*rpi) < ε:=by
    rw [div_mul_eq_mul_div,div_lt_iff₀ hden_pos];nlinarith
   linarith
  exact continuous_re.comp_continuousOn (cOc.mul hint_c)
 have hF_nat:∀ s ∈ I01,(F s).re=(((Ps s).roots.countP (fun ξ => decide (‖ξ‖ < R)):Nat):RR):=by
  intro s hs;have h:=hcount s hs;have hFeq:F s=(2*rpi*I)⁻¹*(∮ w in C(0,R),(Ps s).derivative.eval w / (Ps s).eval w):=by
   simp [F,G,circleIntegral,smul_eq_mul]
  rw [hFeq,h];simp
 have hn_eq:(P.roots.countP (fun ξ => decide (‖ξ‖ < R)))=((Ps 0).roots.countP (fun ξ => decide (‖ξ‖ < R))):=by
  set n1:=P.roots.countP (fun ξ => decide (‖ξ‖ < R))
  set n0:=(Ps 0).roots.countP (fun ξ => decide (‖ξ‖ < R))
  have hF0:(F 0).re=(n0:RR):=hF_nat 0 ⟨le_rfl,zero_le_one⟩;have hF1:(F 1).re=(n1:RR):=by
   have:=hF_nat 1 ⟨zero_le_one,le_rfl⟩;rwa [show Ps 1=P by simp [Ps]] at this
  by_contra hne
  have hno_half:∀ k:Nat,∀ s ∈ I01,(F s).re ≠ (k:RR)+1 / 2:=by
   intro k s hs heq;rw [hF_nat s hs] at heq;have h2m:2*(Ps s).roots.countP (fun ξ => decide (‖ξ‖ < R))=2*k+1:=by
    exact_mod_cast (show 2*(((Ps s).roots.countP (fun ξ => decide (‖ξ‖ < R)):Nat):RR)=2*(k:RR)+1 by linarith)
   omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨s,hs,hfs⟩:=intermediate_value_Icc' (by norm_num:(0:RR)<= 1) hcont
     (show (n1:RR)+1 / 2 ∈ Set.Icc (F 1).re (F 0).re from
      ⟨by rw [hF1];linarith,by rw [hF0];linarith [show (n1:RR)+1 <=(n0:RR) by exact_mod_cast hlt]⟩)
    exact hno_half n1 s hs hfs
  · obtain ⟨s,hs,hfs⟩:=intermediate_value_Icc (by norm_num:(0:RR)<= 1) hcont
     (show (n0:RR)+1 / 2 ∈ Set.Icc (F 0).re (F 1).re from
      ⟨by rw [hF0];linarith,by rw [hF1];linarith [show (n0:RR)+1 <=(n1:RR) by exact_mod_cast hgt]⟩)
    exact hno_half n0 s hs hfs
 rw [show (Ps 0).roots.countP (fun ξ => decide (‖ξ‖ < R))=1 by
  rw [show Ps 0=C c₁*X by simp [Ps],roots_C_mul _ hc1,roots_X,
   Multiset.countP_eq_card_filter,Multiset.filter_singleton,if_pos (by simpa using hR),
   Multiset.card_singleton]] at hn_eq
 refine ⟨?_,fun w hw => by simpa [Ps] using hPs_ne 1 ⟨zero_le_one,le_rfl⟩ w hw⟩
 have hPne:P ≠ 0:=fun hz => hPs_ne 1 ⟨zero_le_one,le_rfl⟩ (R:CC) hR_mem (by simp [Ps,hz])
 set L:=P.roots.filter (fun ξ => decide (‖ξ‖ < R))
 obtain ⟨w,hwL⟩:=Multiset.card_eq_one.mp (by simpa [L,Multiset.countP_eq_card_filter] using hn_eq)
 have hL_eq:L={w}:=by simpa [L] using hwL
 have hwm:w ∈ L:=by rw [hL_eq];exact Multiset.mem_singleton_self w
 refine ⟨w,⟨by simpa [mem_ball,dist_zero_right] using (Multiset.mem_filter.mp hwm).2,
  (mem_roots hPne).mp (Multiset.mem_filter.mp hwm).1⟩,fun u hu => ?_⟩
 have hum:u ∈ L:=Multiset.mem_filter.mpr
  ⟨(mem_roots hPne).mpr hu.2,by simpa [mem_ball,dist_zero_right] using hu.1⟩
 rw [hL_eq] at hum;exact Multiset.mem_singleton.mp hum
abbrev Dom:Type:={x:CC // (polyB CC).eval x ≠ 0}
def U:Set CC:=({0,1}:Set CC)ᶜ
noncomputable def cMap (x:Dom):CC:=(polyA CC).eval x.1 / (polyB CC).eval x.1
lemma polyC_natDegree:(polyC CC).natDegree=2:=by unfold polyC;compute_degree!
lemma polyH_natDegree:(polyH CC).natDegree=3:=by unfold polyH;compute_degree!
lemma polyA_natDegree:(polyA CC).natDegree=28:=by unfold polyA polyC;compute_degree!
lemma polyA_leadingCoeff:(polyA CC).leadingCoeff=3 ^ 7:=by
 unfold polyA polyC
 have h1:((X:CC[X]) ^ 2+C 6*X+C 6).leadingCoeff=1:=by
  have hd:((X:CC[X]) ^ 2+C 6*X+C 6).natDegree=2:=by compute_degree!
  rw [leadingCoeff,hd];simp [coeff_X_pow]
 have h2:(C (3:CC)*X+C 4).leadingCoeff=3:=by
  have hd:(C (3:CC)*X+C 4).natDegree=1:=by compute_degree!
  rw [leadingCoeff,hd];simp
 simp only [leadingCoeff_mul,leadingCoeff_C,leadingCoeff_pow,leadingCoeff_X,h1,h2];norm_num
lemma polyB_natDegree_le:(polyB CC).natDegree<=27:=by unfold polyB polyH;compute_degree!
lemma pfDeg (t:CC):(polyFt t).natDegree=28:=by
 unfold polyFt
 have hlt:(C t*polyB CC).natDegree < (polyA CC).natDegree:=by
  rw [polyA_natDegree]
  calc (C t*polyB CC).natDegree <=(C t).natDegree+(polyB CC).natDegree:=natDegree_mul_le
   _<=0+27:=by simpa using polyB_natDegree_le
   _ < 28:=by norm_num
 rw [natDegree_sub_eq_left_of_natDegree_lt hlt,polyA_natDegree]
lemma polyFt_leadingCoeff (t:CC):(polyFt t).leadingCoeff=3 ^ 7:=by
 unfold polyFt
 have hlt:(C t*polyB CC).natDegree < (polyA CC).natDegree:=by
  rw [polyA_natDegree]
  calc (C t*polyB CC).natDegree <=(C t).natDegree+(polyB CC).natDegree:=natDegree_mul_le
   _<=0+27:=by simpa using polyB_natDegree_le
   _ < 28:=by norm_num
 rw [leadingCoeff_sub_of_degree_lt (degree_lt_degree hlt),polyA_leadingCoeff]
lemma pfNe0 (t:CC):polyFt t ≠ 0:=by
 intro h
 have:=polyFt_leadingCoeff t
 rw [h,leadingCoeff_zero] at this;norm_num at this
lemma polyA_polyB_not_both_zero (x:CC) (hA:(polyA CC).eval x=0) (hB:(polyB CC).eval x=0):False:=by
 have hH:(polyH CC).eval x=0:=by
  simp only [polyB,eval_mul,eval_C,eval_pow,mul_eq_zero,pow_eq_zero_iff (by norm_num:9 ≠ 0)] at hB
  rcases hB with hc | hh
  · norm_num at hc
  · exact hh
 simp only [polyA,eval_mul,eval_C,eval_pow,mul_eq_zero,
  pow_eq_zero_iff (by norm_num:12 ≠ 0),pow_eq_zero_iff (by norm_num:3 ≠ 0)] at hA
 simp only [polyH,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C] at hH;simp only [polyC,eval_add,eval_mul,eval_pow,eval_X,eval_C] at hA;rcases hA with (((hc | hCx) | hx0) | hl)
 · norm_num at hc
 · have hlin:12*x+15=0:=by linear_combination hH - (x - 3)*hCx
   have hx:x= -5 / 4:=by linear_combination hlin / 12
   rw [hx] at hCx;norm_num at hCx
 · rw [hx0] at hH;norm_num at hH
 · have hx:x= -4 / 3:=by linear_combination hl / 3
   rw [hx] at hH;norm_num at hH
lemma polyA_polyB_wronskian:(polyA CC).derivative*polyB CC - polyA CC*(polyB CC).derivative= C ((3:CC) ^ 7*2 ^ 18)*X ^ 2*polyC CC ^ 11*polyH CC ^ 8*polyR CC:=by
 have hdC:(polyC CC).derivative=C 2*X+C 6:=by
  rw [show polyC CC=X ^ 2+C 6*X+C 6 from rfl,
   derivative_add,derivative_add,derivative_pow,derivative_C_mul,derivative_X,derivative_C]
  simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_one,add_zero,map_ofNat]
 have hdH:(polyH CC).derivative=C 3*X ^ 2+C 6*X:=by
  rw [show polyH CC=X ^ 3+C 3*X ^ 2 - C 3 from rfl,
   derivative_sub,derivative_add,derivative_pow,derivative_C_mul,derivative_pow,derivative_X,derivative_C]
  simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,mul_one,sub_zero,map_ofNat];ring
 have hdA:(polyA CC).derivative=
  C (3 ^ 6*12)*X ^ 2*polyC CC ^ 11*
   ((C 2*X+C 6)*X*(C 3*X+C 4)+polyC CC*(X+C 1)):=by
  unfold polyA
  rw [show C ((3:CC) ^ 6)*polyC CC ^ 12*X ^ 3*(C 3*X+C 4)=
   C ((3:CC) ^ 6)*((polyC CC ^ 12*X ^ 3)*(C 3*X+C 4)) by ring,
   derivative_C_mul,derivative_mul,derivative_mul,derivative_pow,derivative_pow,
   hdC,derivative_add,derivative_C_mul,derivative_X,derivative_C]
  simp only [Nat.cast_ofNat,Nat.add_one_sub_one,mul_one,add_zero,map_ofNat,map_mul,map_pow,map_one];ring
 have hdB:(polyB CC).derivative=
  C (2 ^ 18*9)*polyH CC ^ 8*(C 3*X ^ 2+C 6*X):=by
  unfold polyB
  rw [derivative_C_mul,derivative_pow,hdH];simp only [Nat.cast_ofNat,Nat.add_one_sub_one,map_ofNat,map_mul,map_pow];ring
 rw [hdA,hdB]
 unfold polyA polyB
 have hcore:
  C (4:CC)*((C 2*X+C 6)*X*(C 3*X+C 4)+polyC CC*(X+C 1))*polyH CC -
  C 9*polyC CC*X ^ 2*(C 3*X+C 4)*(X+C 2)=polyR CC:=by
  unfold polyC polyH polyR
  simp only [map_ofNat,map_one];ring
 have hfac:
  C (3 ^ 6*12:CC)*X ^ 2*polyC CC ^ 11*
   ((C 2*X+C 6)*X*(C 3*X+C 4)+polyC CC*(X+C 1))*(C (2 ^ 18)*polyH CC ^ 9) -
  C (3 ^ 6)*polyC CC ^ 12*X ^ 3*(C 3*X+C 4)*
   (C (2 ^ 18*9)*polyH CC ^ 8*(C 3*X ^ 2+C 6*X))=
  C ((3:CC) ^ 7*2 ^ 18)*X ^ 2*polyC CC ^ 11*polyH CC ^ 8*
   (C 4*((C 2*X+C 6)*X*(C 3*X+C 4)+polyC CC*(X+C 1))*polyH CC -
    C 9*polyC CC*X ^ 2*(C 3*X+C 4)*(X+C 2)):=by
  simp only [map_mul,map_pow,map_ofNat];ring
 rw [hfac,hcore]
lemma polyR_dvd_polyA_sub_polyB (x:CC) (hx:(polyR CC).eval x=0):(polyA CC).eval x=(polyB CC).eval x:=by
 have h:(polyA CC).eval x - (polyB CC).eval x=
  (polyR CC).eval x ^ 2*
   (995328 - 11943936*x+77635584*x ^ 2+828631296*x ^ 3+
    2766902976*x ^ 4+5169795840*x ^ 5+6309665856*x ^ 6+
    5398394688*x ^ 7+3367688400*x ^ 8+1570834368*x ^ 9+
    558251136*x ^ 10+153584208*x ^ 11+33060516*x ^ 12+
    5529888*x ^ 13+685404*x ^ 14+55700*x ^ 15+2187*x ^ 16):=by
  simp only [polyA,polyB,polyC,polyH,polyR,eval_mul,eval_pow,eval_add,eval_sub,
   eval_X,eval_C]
  ring
 rw [hx] at h;linear_combination h
lemma pfRmd {t:CC} {x:CC} (h:(polyFt t).eval x=0):(polyB CC).eval x ≠ 0:=by
 intro hB;have hA:(polyA CC).eval x=0:=by
  simp only [polyFt,eval_sub,eval_mul,eval_C,hB,mul_zero,sub_zero] at h;exact h
 exact polyA_polyB_not_both_zero x hA hB
lemma pfDne {t:CC} (ht:t ∈ U) {x:CC} (h:(polyFt t).eval x=0):(polyFt t).derivative.eval x ≠ 0:=by
 intro hd;have h0:t ≠ 0:=fun he => ht (by simp [he])
 have h1:t ≠ 1:=fun he => ht (by simp [he])
 have hB:(polyB CC).eval x ≠ 0:=pfRmd h;have hA:(polyA CC).eval x=t*(polyB CC).eval x:=by
  simp only [polyFt,eval_sub,eval_mul,eval_C,sub_eq_zero] at h;exact h
 have hdA:(polyA CC).derivative.eval x=t*(polyB CC).derivative.eval x:=by
  simp only [polyFt,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
   eval_sub,eval_mul,eval_C,sub_eq_zero] at hd;exact hd
 have hW:=congrArg (Polynomial.eval x) polyA_polyB_wronskian;simp only [eval_sub,eval_mul,eval_pow,eval_C,eval_X,hA,hdA] at hW;have hlhs:t*(polyB CC).derivative.eval x*(polyB CC).eval x -
  t*(polyB CC).eval x*(polyB CC).derivative.eval x=0:=by ring
 rw [hlhs] at hW;have hW0:(3:CC) ^ 7*2 ^ 18*x ^ 2*(polyC CC).eval x ^ 11*(polyH CC).eval x ^ 8*
  (polyR CC).eval x=0:=hW.symm
 simp only [mul_eq_zero,pow_eq_zero_iff (by norm_num:2 ≠ 0),
  pow_eq_zero_iff (by norm_num:11 ≠ 0),pow_eq_zero_iff (by norm_num:8 ≠ 0)] at hW0
 rcases hW0 with ((((hc | hx0) | hCx) | hHx) | hRx)
 · norm_num at hc
 · rw [hx0] at hA;simp [polyA] at hA
   have hB0:(polyB CC).eval 0 ≠ 0:=by rwa [hx0] at hB
   exact h0 (hA.resolve_right hB0)
 · have hA0:(polyA CC).eval x=0:=by simp [polyA,hCx]
   rw [hA0] at hA;exact h0 ((mul_eq_zero.mp hA.symm).resolve_right hB)
 · exact hB (by simp [polyB,hHx])
 · have hAB:=polyR_dvd_polyA_sub_polyB x hRx
   rw [hAB] at hA;exact h1 (mul_right_cancel₀ hB (by linear_combination -hA))
lemma cf28 {t:CC} (ht:t ∈ U):(polyFt t).roots.toFinset.card=28:=by
 have hne:=pfNe0 t;have hnd:(polyFt t).roots.Nodup:=by
  rw [Multiset.nodup_iff_count_le_one];intro x;by_contra hgt
  push Not at hgt
  have h2:2 <=(polyFt t).rootMultiplicity x:=by
   rwa [<- count_roots]
  have hdvd:(X - C x) ^ 2∣polyFt t:=
   (le_rootMultiplicity_iff hne).mp h2
  rcases hdvd with ⟨q,hq⟩
  have hroot:(polyFt t).eval x=0:=by rw [hq];simp
  have hder:(polyFt t).derivative.eval x=0:=by
   rw [hq,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C];simp
  exact pfDne ht hroot hder
 have hcard:(polyFt t).roots.card=28:=by
  rw [<- (IsAlgClosed.splits (polyFt t)).natDegree_eq_card_roots,pfDeg]
 rw [Multiset.toFinset_card_of_nodup hnd,hcard]
lemma exists_fiber_equiv {t:CC} (ht:t ∈ U):∃ x:Fin 28->Dom,Function.Injective x /\(∀ i,cMap (x i)=t)/\  (∀ y:Dom,cMap y=t -> ∃ i,x i=y):=by
 have hcard:=cf28 ht;let e:Fin 28 ≃ (polyFt t).roots.toFinset:=
  (Fintype.equivFinOfCardEq (by simp [hcard])).symm
 have hmem_root:∀ i:Fin 28,(polyFt t).eval (e i).1=0:=fun i =>
  (mem_roots (pfNe0 t)).mp (Multiset.mem_toFinset.mp (e i).2)
 refine ⟨fun i => ⟨(e i).1,pfRmd (hmem_root i)⟩,?_,?_,?_⟩
 · intro i j hij
   have hval:(e i).1=(e j).1:=congrArg (fun z:Dom => z.1) hij
   exact e.injective (Subtype.ext hval)
 · intro i
   have h:=hmem_root i;have hB:=pfRmd h;simp only [polyFt,eval_sub,eval_mul,eval_C,sub_eq_zero] at h;exact (div_eq_iff hB).mpr h
 · intro y hy
   have hroot:(polyFt t).eval y.1=0:=by
    have:=(div_eq_iff y.2).mp hy
    simp only [polyFt,eval_sub,eval_mul,eval_C,this,sub_self]
   have hm:y.1 ∈ (polyFt t).roots.toFinset:=
    Multiset.mem_toFinset.mpr ((mem_roots (pfNe0 t)).mpr hroot)
   refine ⟨e.symm ⟨y.1,hm⟩,Subtype.ext ?_⟩
   simp
def IsEvenlyCovered (W:Set CC):Prop:=
 IsOpen W/\W⊆U /\ 
 ∃ s:Fin 28->W->Dom,
  (∀ i,Continuous (s i))/\ 
  (∀ i w,cMap (s i w)=w.1)/\ 
  (∀ w,Function.Injective (fun i => s i w))
lemma exUsh {W:Set CC} {s:Fin 28->W->Dom} (hcov:∀ i w,cMap (s i w)=w.1) (hinj:∀ w,Function.Injective (fun i => s i w)) (w:W) (x:Dom) (hx:cMap x=w.1):∃! i:Fin 28,s i w=x:=by
 have hmem:∀ i:Fin 28,(s i w).1 ∈ (polyFt w.1).roots.toFinset:=fun i => by
  refine Multiset.mem_toFinset.mpr ((mem_roots (pfNe0 w.1)).mpr ?_)
  have h:=(div_eq_iff (s i w).2).mp (hcov i w);simp [polyFt,h]
 have hx_mem:x.1 ∈ (polyFt w.1).roots.toFinset:=by
  refine Multiset.mem_toFinset.mpr ((mem_roots (pfNe0 w.1)).mpr ?_)
  have h:=(div_eq_iff x.2).mp hx;simp [polyFt,h]
 have hcard:(polyFt w.1).roots.toFinset.card<=28:=
  calc (polyFt w.1).roots.toFinset.card <=(polyFt w.1).roots.card:=Multiset.toFinset_card_le _
   _ <=(polyFt w.1).natDegree:=Polynomial.card_roots' _
   _=28:=pfDeg w.1
 have himg:Finset.univ.image (fun i:Fin 28 => (s i w).1)=(polyFt w.1).roots.toFinset:=by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    rcases Finset.mem_image.mp hz with ⟨i,_,rfl⟩
    exact hmem i
  · rw [Finset.card_image_of_injective _ (fun i j h => hinj w (Subtype.ext h)),Finset.card_fin]
    exact hcard
 have hxe:x.1 ∈ Finset.univ.image (fun i:Fin 28 => (s i w).1):=by rw [himg];exact hx_mem
 rcases Finset.mem_image.mp hxe with ⟨i,_,hi⟩
 exact ⟨i,Subtype.ext hi,fun j hj => hinj w (hj.trans (Subtype.ext hi).symm)⟩
lemma exECn {t0:CC} (ht₀:t0 ∈ U):∃ W:Set CC,t0 ∈ W/\IsEvenlyCovered W:=by
 obtain ⟨x,hxinj,hxcov,_⟩:=exists_fiber_equiv ht₀;have hloc:∀ i:Fin 28,∃ (W_i:Set CC) (φ_i:CC->CC),
  IsOpen W_i/\t0 ∈ W_i/\ContinuousOn φ_i W_i /\ φ_i t0=(x i).1 /\ 
  (∀ w ∈ W_i,(polyB CC).eval (φ_i w) ≠ 0)/\ 
  (∀ w ∈ W_i,(polyA CC).eval (φ_i w) / (polyB CC).eval (φ_i w)=w):=by
  intro i;have hBi:(polyB CC).eval (x i).1 ≠ 0:=(x i).2;have hti:(polyA CC).eval (x i).1=t0*(polyB CC).eval (x i).1:=(div_eq_iff hBi).mp (hxcov i);have hf:HasStrictDerivAt (fun z => (polyA CC).eval z / (polyB CC).eval z)
   (((polyA CC).derivative.eval (x i).1*(polyB CC).eval (x i).1 -
    (polyA CC).eval (x i).1*(polyB CC).derivative.eval (x i).1) /
    (polyB CC).eval (x i).1 ^ 2) (x i).1:=
   ((polyA CC).hasStrictDerivAt (x i).1).div ((polyB CC).hasStrictDerivAt (x i).1) hBi
  have hdne:((polyA CC).derivative.eval (x i).1*(polyB CC).eval (x i).1 -
   (polyA CC).eval (x i).1*(polyB CC).derivative.eval (x i).1) /
   (polyB CC).eval (x i).1 ^ 2 ≠ 0:=by
   refine div_ne_zero ?_ (pow_ne_zero 2 hBi)
   have hroot:(polyFt t0).eval (x i).1=0:=by simp [polyFt,hti]
   have hdn:=pfDne ht₀ hroot;have heq:(polyA CC).derivative.eval (x i).1*(polyB CC).eval (x i).1 -
    (polyA CC).eval (x i).1*(polyB CC).derivative.eval (x i).1=
    (polyFt t0).derivative.eval (x i).1*(polyB CC).eval (x i).1:=by
    simp only [polyFt,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
     eval_sub,eval_mul,eval_C,hti];ring
   rw [heq];exact mul_ne_zero hdn hBi
  let e:=(hf.hasStrictFDerivAt_equiv hdne).toOpenPartialHomeomorph _;have hB_open:IsOpen {z:CC | (polyB CC).eval z ≠ 0}:=
   isOpen_compl_singleton.preimage (polyB CC).continuous
  have hmem_t0:t0 ∈ e.target:=by
   have hs:(x i).1 ∈ e.source:=(hf.hasStrictFDerivAt_equiv hdne).mem_toOpenPartialHomeomorph_source;have hm:=e.map_source hs;change (polyA CC).eval (x i).1 / (polyB CC).eval (x i).1 ∈ e.target at hm
   rwa [show (polyA CC).eval (x i).1 / (polyB CC).eval (x i).1=t0 from hxcov i] at hm
  have hmem_x:e.symm t0=(x i).1:=by
   have hs:(x i).1 ∈ e.source:=(hf.hasStrictFDerivAt_equiv hdne).mem_toOpenPartialHomeomorph_source;have hl:=e.left_inv hs;change e.symm ((polyA CC).eval (x i).1 / (polyB CC).eval (x i).1)=(x i).1 at hl
   rwa [show (polyA CC).eval (x i).1 / (polyB CC).eval (x i).1=t0 from hxcov i] at hl
  let W_i:=e.target∩e.symm ⁻¹' {z:CC | (polyB CC).eval z ≠ 0};have hW_open:IsOpen W_i:=e.continuousOn_symm.isOpen_inter_preimage e.open_target hB_open;exact ⟨W_i,e.symm,hW_open,⟨hmem_t0,by simp [hmem_x,hBi]⟩,
   e.continuousOn_symm.mono Set.inter_subset_left,hmem_x,fun w hw => hw.2,fun w hw => e.right_inv hw.1⟩
 choose W_ φ_ hspec using hloc
 have hW_open:∀ i,IsOpen (W_ i):=fun i => (hspec i).1
 have ht0_mem:∀ i,t0 ∈ W_ i:=fun i => (hspec i).2.1
 have hφ_cont:∀ i,ContinuousOn (φ_ i) (W_ i):=fun i => (hspec i).2.2.1
 have hφ_t0:∀ i,φ_ i t0=(x i).1:=fun i => (hspec i).2.2.2.1
 have hφ_B:∀ i w,w ∈ W_ i ->(polyB CC).eval (φ_ i w) ≠ 0:=fun i => (hspec i).2.2.2.2.1
 have hφ_cov:∀ i w,w ∈ W_ i ->(polyA CC).eval (φ_ i w) / (polyB CC).eval (φ_ i w)=w:=fun i => (hspec i).2.2.2.2.2
 have hε_all:∃ δ:RR,0 < δ /\ ∀ i j:Fin 28,i ≠ j -> 
  Disjoint (ball (x i).1 δ) (ball (x j).1 δ):=by
  let pairs:=(Finset.univ×ˢ Finset.univ).filter (fun p:Fin 28×Fin 28 => p.1 ≠ p.2)
  have hpne:pairs.Nonempty:=⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp [pairs]⟩
  let vals:Finset RR:=pairs.image fun p => dist (x p.1).1 (x p.2).1 / 2
  let d:=vals.min' (hpne.image _);refine ⟨d,?_,?_⟩
  · rcases Finset.mem_image.mp (Finset.min'_mem vals (hpne.image _)) with ⟨p,hp,hpe⟩
    dsimp only [d];rw [<- hpe];have hpne':p.1 ≠ p.2:=(Finset.mem_filter.mp hp).2
    have:=dist_pos.mpr fun heq => hpne' (hxinj (Subtype.ext heq))
    linarith
  · intro i j hij
    refine Set.disjoint_left.mpr fun z hzi hzj => ?_
    have hmem_p:(i,j) ∈ pairs:=
     Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i,Finset.mem_univ j⟩,hij⟩
    have hle:d<=dist (x i).1 (x j).1 / 2:=
     Finset.min'_le vals _ (Finset.mem_image_of_mem _ hmem_p)
    have h1:dist z (x i).1 < d:=mem_ball.mp hzi;have h2:dist z (x j).1 < d:=mem_ball.mp hzj;have htri:=dist_triangle_left (x i).1 (x j).1 z;linarith
 obtain ⟨δ,hδ_pos,hdisj⟩:=hε_all;let W:=U∩⋂ i:Fin 28,(W_ i∩{w ∈ W_ i | φ_ i w ∈ ball (x i).1 δ});have hU_open:IsOpen U:=isOpen_compl_iff.mpr (Set.toFinite ({0,1}:Set CC)).isClosed;have hW_open':IsOpen W:=by
  refine hU_open.inter (isOpen_iInter_of_finite fun i => ?_)
  have hpre:IsOpen (W_ i∩φ_ i ⁻¹' ball (x i).1 δ):=
   (hφ_cont i).isOpen_inter_preimage (hW_open i) isOpen_ball
  convert hpre using 1
  ext w;simp
 have ht0W:t0 ∈ W:=by
  refine ⟨ht₀,Set.mem_iInter.mpr fun i => ⟨ht0_mem i,ht0_mem i,?_⟩⟩
  simp [hφ_t0 i,hδ_pos]
 let s:Fin 28->W->Dom:=fun i w =>
  ⟨φ_ i w.1,hφ_B i w.1 (Set.mem_iInter.mp w.2.2 i).1⟩
 refine ⟨W,ht0W,hW_open',Set.inter_subset_left,s,?_,?_,?_⟩
 · intro i
   refine Continuous.subtype_mk ?_ _
   refine (hφ_cont i).comp_continuous cSv fun w => (Set.mem_iInter.mp w.2.2 i).1
 · intro i w
   exact hφ_cov i w.1 (Set.mem_iInter.mp w.2.2 i).1
 · intro w i j hij
   by_contra hne
   have hi:(s i w).1 ∈ ball (x i).1 δ:=(Set.mem_iInter.mp w.2.2 i).2.2;have hj:(s j w).1 ∈ ball (x j).1 δ:=(Set.mem_iInter.mp w.2.2 j).2.2;have heq:(s i w).1=(s j w).1:=congrArg Subtype.val hij;rw [heq] at hi;exact Set.disjoint_left.mp (hdisj i j hne) hi hj
lemma euLft {γ:RR->CC} {a b:RR} (hab:a<=b) (hcont:ContinuousOn γ (Set.Icc a b)) (hU:∀ t ∈ Set.Icc a b,γ t ∈ U) (x₀:Dom) (hx₀:cMap x₀=γ a):∃ (f:RR->Dom),ContinuousOn f (Set.Icc a b)/\ f a=x₀ /\  (∀ t ∈ Set.Icc a b,cMap (f t)=γ t)/\  (∀ g:RR->Dom,ContinuousOn g (Set.Icc a b)-> g a=x₀ ->  (∀ t ∈ Set.Icc a b,cMap (g t)=γ t)-> Set.EqOn g f (Set.Icc a b)):=by
 have huniq:∀ {c d:RR} (hcd:c<=d) {f g:RR->Dom},
  ContinuousOn f (Set.Icc c d)-> ContinuousOn g (Set.Icc c d)-> 
  (∀ t ∈ Set.Icc c d,cMap (f t)=γ t)-> 
  (∀ t ∈ Set.Icc c d,cMap (g t)=γ t)-> 
  (∀ t ∈ Set.Icc c d,γ t ∈ U)-> 
  (∀ t ∈ Set.Icc c d,γ t=γ t)-> 
  ContinuousOn γ (Set.Icc c d)-> 
  f c=g c->Set.EqOn g f (Set.Icc c d):=by
  intro c d hcd f g hf hg hcf hcg hUc _ hcgam h0;let A:Set (Set.Icc c d):={t | g t.1=f t.1};have hlocal:∀ t:Set.Icc c d,∃ V:Set (Set.Icc c d),IsOpen V/\t ∈ V /\ 
   (V⊆A\/V⊆Aᶜ):=by
   intro t;obtain ⟨W,htW,hWopen,_,s,hs_cont,hs_cov,hs_inj⟩:=exECn (hUc t.1 t.2);have hV_pre:IsOpen {u:Set.Icc c d | γ u.1 ∈ W}:=
    hWopen.preimage (hcgam.domRestrict)
   have ht_pre:t ∈ {u:Set.Icc c d | γ u.1 ∈ W}:=htW;have hind_cont:∀ (h:RR->Dom),ContinuousOn h (Set.Icc c d)-> 
    (∀ u ∈ Set.Icc c d,cMap (h u)=γ u)-> 
    ∃ V:Set (Set.Icc c d),IsOpen V/\t ∈ V /\ 
     ∃ i:Fin 28,∀ u ∈ V,∃ hw:γ u.1 ∈ W,h u.1=s i ⟨γ u.1,hw⟩:=by
    intro h hh hch;obtain ⟨i₀,hi₀,_⟩:=exUsh hs_cov hs_inj ⟨γ t.1,htW⟩ (h t.1) (hch t.1 t.2);have hopen_j:∀ j:Fin 28,j ≠ i₀ -> 
     ∃ Vj:Set (Set.Icc c d),IsOpen Vj/\t ∈ Vj /\ 
      ∀ u ∈ Vj,∃ hw:γ u.1 ∈ W,h u.1 ≠ s j ⟨γ u.1,hw⟩:=by
     intro j hj;let T:Set (Set.Icc c d):={u | γ u.1 ∈ W};let hsub:T->Dom:=fun u => h u.1.1
     let ssub:T->Dom:=fun u => s j ⟨γ u.1.1,u.2⟩
     have hhsub:Continuous hsub:=hh.domRestrict.comp cSv;have hssub:Continuous ssub:=(hs_cont j).comp
      (Continuous.subtype_mk (hcgam.domRestrict.comp cSv) _)
     have hne_set:IsOpen {u:T | hsub u ≠ ssub u}:=
      isOpen_ne_fun hhsub hssub
     have hne_t:hsub ⟨t,ht_pre⟩ ≠ ssub ⟨t,ht_pre⟩:=by
      show h t.1 ≠ s j ⟨γ t.1,htW⟩
      rw [<- hi₀];intro heq;exact hj (hs_inj ⟨γ t.1,htW⟩ heq.symm)
     let Vj:Set (Set.Icc c d):=Subtype.val '' {u:T | hsub u ≠ ssub u};have hVj_open:IsOpen Vj:=hV_pre.isOpenEmbedding_subtypeVal.isOpenMap _ hne_set;refine ⟨Vj,hVj_open,⟨⟨t,ht_pre⟩,hne_t,rfl⟩,?_⟩
     rintro u ⟨⟨u',hu'⟩,hne',rfl⟩
     exact ⟨hu',hne'⟩
    choose Vj hVj_open ht_Vj hVj_ne using hopen_j
    let V:Set (Set.Icc c d):={u | γ u.1 ∈ W}∩
     ⋂ j:{j:Fin 28 // j ≠ i₀},Vj j.1 j.2
    refine ⟨V,hV_pre.inter (isOpen_iInter_of_finite fun j => hVj_open j.1 j.2),
     ⟨ht_pre,Set.mem_iInter.mpr fun j => ht_Vj j.1 j.2⟩,i₀,fun u hu => ?_⟩
    refine ⟨hu.1,?_⟩
    obtain ⟨k,hk,_⟩:=exUsh hs_cov hs_inj ⟨γ u.1,hu.1⟩ (h u.1) (hch u.1 u.2);have hkeq:k=i₀:=by
     by_contra hkne
     have:=(hVj_ne k hkne u (Set.mem_iInter.mp hu.2 ⟨k,hkne⟩)).2
     exact this hk.symm
    subst hkeq;exact hk.symm
   obtain ⟨Vf,hVf_o,ht_Vf,if_,hVf_eq⟩:=hind_cont f hf hcf;obtain ⟨Vg,hVg_o,ht_Vg,ig_,hVg_eq⟩:=hind_cont g hg hcg;refine ⟨Vf∩Vg,hVf_o.inter hVg_o,⟨ht_Vf,ht_Vg⟩,?_⟩;by_cases hij:ig_=if_
   · left;intro u hu
     obtain ⟨hw,hfu⟩:=hVf_eq u hu.1;obtain ⟨_,hgu⟩:=hVg_eq u hu.2;show g u.1=f u.1;rw [hgu,hfu,hij]
   · right;intro u hu heq
     obtain ⟨hw,hfu⟩:=hVf_eq u hu.1;obtain ⟨_,hgu⟩:=hVg_eq u hu.2
     have:s ig_ ⟨γ u.1,hw⟩=s if_ ⟨γ u.1,hw⟩:=by rw [<- hgu,<- hfu];exact heq
     exact hij (hs_inj ⟨γ u.1,hw⟩ this)
  have hA_open:IsOpen A:=isOpen_iff_forall_mem_open.mpr fun t ht => by
   obtain ⟨V,hVo,htV,hsub⟩:=hlocal t;exact ⟨V,hsub.resolve_right (fun hc => hc htV ht),hVo,htV⟩
  have hAc_open:IsOpen Aᶜ:=isOpen_iff_forall_mem_open.mpr fun t ht => by
   obtain ⟨V,hVo,htV,hsub⟩:=hlocal t;exact ⟨V,hsub.resolve_left (fun hs => ht (hs htV)),hVo,htV⟩
  have hclopen:IsClopen A:=⟨isOpen_compl_iff.mp hAc_open,hA_open⟩
  have:ConnectedSpace (Set.Icc c d):=isConnected_iff_connectedSpace.mp (isConnected_Icc hcd)
  have hA_ne:A.Nonempty:=⟨⟨c,Set.left_mem_Icc.mpr hcd⟩,h0.symm⟩;have hA_univ:A=Set.univ:=hclopen.eq_univ hA_ne;intro t ht
  have:(⟨t,ht⟩:Set.Icc c d) ∈ A:=by rw [hA_univ];trivial
  exact this
 have hlebesgue:∃ δ:RR,0 < δ /\ ∀ t ∈ Set.Icc a b,
  ∃ W:Set CC,IsEvenlyCovered W /\ 
   ∀ u ∈ Set.Icc a b,|u - t| < δ -> γ u ∈ W:=by
  have hcov:∀ t:Set.Icc a b,∃ W:Set CC,t.1 ∈ (γ ⁻¹' W)/\ IsEvenlyCovered W:=fun t => by
   obtain ⟨W,htW,hW⟩:=exECn (hU t.1 t.2);exact ⟨W,htW,hW⟩
  choose Wt htWt hWt using hcov
  let Vt:Set.Icc a b->Set (Set.Icc a b):=fun t => {u | γ u.1 ∈ Wt t}
  have hVt_open:∀ t,IsOpen (Vt t):=fun t => (hWt t).1.preimage hcont.domRestrict
  have hsub_cov:(Set.univ:Set (Set.Icc a b))⊆⋃ t,Vt t:=fun u _ =>
   Set.mem_iUnion.mpr ⟨u,htWt u⟩
  obtain ⟨δ,hδ_pos,hδ⟩:=lebesgue_number_lemma_of_metric isCompact_univ hVt_open hsub_cov;refine ⟨δ,hδ_pos,fun t ht => ?_⟩
  obtain ⟨s,hs⟩:=hδ ⟨t,ht⟩ (Set.mem_univ _);refine ⟨Wt s,hWt s,fun u hu hlt => hs (show dist (⟨u,hu⟩:Set.Icc a b) ⟨t,ht⟩ < δ by
   simpa [Subtype.dist_eq,Real.dist_eq] using hlt)⟩
 obtain ⟨δ,hδ_pos,hδ_cov⟩:=hlebesgue;obtain ⟨N,hN_gt⟩:=exists_nat_gt ((b - a) / δ);have hN_pos:0 < N:=by
  have h0:(0:RR)<=(b - a) / δ:=div_nonneg (by linarith) hδ_pos.le
  by_contra h
  push Not at h
  have:N=0:=by omega
  subst this;simp at hN_gt;linarith
 let pt:Nat->RR:=fun k => a+((k:RR) / (N:RR))*(b - a)
 have hpt_step:∀ k,pt (k+1) - pt k=(b - a) / (N:RR):=fun k => by
  simp only [pt,Nat.cast_add,Nat.cast_one];field_simp;ring
 have hpt_mono:∀ k,pt k<=pt (k+1):=fun k => by
  have:=hpt_step k
  have h0:0 <=(b - a) / (N:RR):=div_nonneg (by linarith) (Nat.cast_nonneg N)
  linarith
 have hpt_lt_δ:(b - a) / (N:RR) < δ:=by
  have hNR:(0:RR) < (N:RR):=Nat.cast_pos.mpr hN_pos;rw [div_lt_iff₀ hNR]
  have:=(div_lt_iff₀ hδ_pos).mp hN_gt
  linarith
 have hpt_mem:∀ k ≤ N,pt k ∈ Set.Icc a b:=fun k hk => by
  have hNR:(0:RR) < (N:RR):=Nat.cast_pos.mpr hN_pos;have hk0:0 <=(k:RR) / (N:RR):=div_nonneg (Nat.cast_nonneg k) hNR.le;have hk1:(k:RR) / (N:RR)<= 1:=(div_le_one hNR).mpr (by exact_mod_cast hk)
  simp only [pt,Set.mem_Icc];constructor <;> nlinarith
 have hbuild:∀ k ≤ N,∃ f:RR->Dom,ContinuousOn f (Set.Icc a (pt k))/\ f a=x₀ /\ 
  ∀ t ∈ Set.Icc a (pt k),cMap (f t)=γ t:=by
  intro k;induction k with
  | zero =>
   intro _;have h0:pt 0=a:=by simp [pt]
   rw [h0];exact ⟨fun _ => x₀,cOc,rfl,fun t ht => by
    have:t=a:=le_antisymm ht.2 ht.1;subst this;exact hx₀⟩
  | succ k ih =>
   intro hk;obtain ⟨fk,hfk_c,hfk_a,hfk_cov⟩:=ih (by omega)
   have hpk_mem:pt k ∈ Set.Icc a b:=hpt_mem k (by omega)
   have hpk1_mem:pt (k+1) ∈ Set.Icc a b:=hpt_mem (k+1) hk;obtain ⟨W,⟨_,_,s,hs_c,hs_cov,hs_inj⟩,hW_ball⟩:=hδ_cov (pt k) hpk_mem;have hsub_W:∀ t ∈ Set.Icc (pt k) (pt (k+1)),γ t ∈ W:=fun t ht => by
    refine hW_ball t ⟨by linarith [hpk_mem.1,ht.1],by linarith [ht.2,hpk1_mem.2]⟩ ?_
    rw [abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2,hpt_step k,hpt_lt_δ]
   have hpk_W:γ (pt k) ∈ W:=hsub_W (pt k) ⟨le_rfl,hpt_mono k⟩;obtain ⟨i,hi,_⟩:=exUsh hs_cov hs_inj ⟨γ (pt k),hpk_W⟩ (fk (pt k))
    (hfk_cov (pt k) ⟨hpk_mem.1,le_rfl⟩)
   classical
   let f:RR->Dom:=fun t =>
    if t<=pt k then fk t
    else if h:γ t ∈ W then s i ⟨γ t,h⟩ else x₀
   have hglue:ContinuousOn (fun t => if h:γ t ∈ W then s i ⟨γ t,h⟩ else x₀)
    (Set.Icc (pt k) (pt (k+1))):=by
    let subγ:Set.Icc (pt k) (pt (k+1))-> W:=fun u =>
     ⟨γ u.1,hsub_W u.1 u.2⟩
    have hsubγ:Continuous subγ:=Continuous.subtype_mk
     ((hcont.mono (fun t ht => ⟨by linarith [hpk_mem.1,ht.1],by linarith [ht.2,hpk1_mem.2]⟩)).domRestrict) _
    have hsc:Continuous (fun u:Set.Icc (pt k) (pt (k+1)) => s i (subγ u)):=
     (hs_c i).comp hsubγ
    rw [continuousOn_iff_continuous_domRestrict]
    convert hsc using 1
    funext u;simp [subγ,hsub_W u.1 u.2]
   refine ⟨f,?_,?_,?_⟩
   · have h1:Set.Icc a (pt (k+1))=Set.Icc a (pt k)∪Set.Icc (pt k) (pt (k+1)):=by
      ext t;simp only [Set.mem_Icc,Set.mem_union];constructor
      · intro ⟨h1,h2⟩;by_cases h:t<=pt k <;> [exact Or.inl ⟨h1,h⟩;exact Or.inr ⟨by linarith,h2⟩]
      · rintro (⟨h1,h2⟩ | ⟨h1,h2⟩) <;> exact ⟨by linarith [hpk_mem.1],by linarith [hpt_mono k]⟩
     rw [h1];have hf1:ContinuousOn f (Set.Icc a (pt k)):=hfk_c.congr fun t ht => by simp [f,ht.2]
     have hf2:ContinuousOn f (Set.Icc (pt k) (pt (k+1))):=by
      refine hglue.congr fun t ht => ?_
      by_cases h:t<=pt k
      · have heq:t=pt k:=le_antisymm h ht.1
        subst heq;simp [f,hpk_W,hi]
      · simp [f,h]
     exact (hf1.union_of_isClosed hf2 isClosed_Icc isClosed_Icc)
   · simp [f,hpk_mem.1,hfk_a]
   · intro t ht
     by_cases h:t<=pt k
     · simp [f,h];exact hfk_cov t ⟨ht.1,h⟩
     · have htW:=hsub_W t ⟨by linarith,ht.2⟩
       simp [f,h,htW];exact hs_cov i ⟨γ t,htW⟩
 obtain ⟨f,hf_c,hf_a,hf_cov⟩:=hbuild N le_rfl;have hptN:pt N=b:=by
  have hNR:(N:RR) ≠ 0:=Nat.cast_ne_zero.mpr hN_pos.ne';simp [pt,hNR]
 rw [hptN] at hf_c hf_cov;exact ⟨f,hf_c,hf_a,hf_cov,fun g hg hga hgc =>
  huniq hab hf_c hg hf_cov hgc hU (fun _ _ => rfl) hcont (hf_a.trans hga.symm)⟩
noncomputable def pLf (γ:RR->CC) (x₀:Dom):RR->Dom:=
 open scoped Classical in
 if h:ContinuousOn γ (I01)/\(∀ t ∈ I01,γ t ∈ U)/\ cMap x₀=γ 0 then
  Classical.choose (euLft (by norm_num:(0:RR)<= 1) h.1 h.2.1 x₀ h.2.2)
 else fun _ => x₀
lemma plSpc {γ:RR->CC} {x₀:Dom} (hcont:ContinuousOn γ (I01)) (hU:∀ t ∈ I01,γ t ∈ U) (hx₀:cMap x₀=γ 0):ContinuousOn (pLf γ x₀) (I01)/\  pLf γ x₀ 0=x₀ /\  (∀ t ∈ I01,cMap (pLf γ x₀ t)=γ t):=by
 classical
 have hh:ContinuousOn γ (I01)/\(∀ t ∈ I01,γ t ∈ U)/\ cMap x₀=γ 0:=
  ⟨hcont,hU,hx₀⟩
 have hdef:pLf γ x₀=Classical.choose (euLft (by norm_num:(0:RR)<= 1) hcont hU x₀ hx₀):=by
  unfold pLf;exact dif_pos hh
 rw [hdef];have hs:=Classical.choose_spec (euLft (by norm_num:(0:RR)<= 1) hcont hU x₀ hx₀)
 exact ⟨hs.1,hs.2.1,hs.2.2.1⟩
lemma plUnq {γ:RR->CC} {x₀:Dom} {g:RR->Dom} (hcont:ContinuousOn γ (I01)) (hU:∀ t ∈ I01,γ t ∈ U) (hx₀:cMap x₀=γ 0) (hg:ContinuousOn g (I01)) (hg0:g 0=x₀) (hgcov:∀ t ∈ I01,cMap (g t)=γ t):Set.EqOn g (pLf γ x₀) (I01):=by
 classical
 have hh:ContinuousOn γ (I01)/\(∀ t ∈ I01,γ t ∈ U)/\ cMap x₀=γ 0:=
  ⟨hcont,hU,hx₀⟩
 have hdef:pLf γ x₀=Classical.choose (euLft (by norm_num:(0:RR)<= 1) hcont hU x₀ hx₀):=by
  unfold pLf;exact dif_pos hh
 rw [hdef];exact (Classical.choose_spec (euLft (by norm_num:(0:RR)<= 1) hcont hU x₀ hx₀)).2.2.2
  g hg hg0 hgcov
lemma hlEnd {H:RR×RR->CC} {p q:CC} {x₀:Dom} (hcont:ContinuousOn H (I01×ˢ I01)) (hU:∀ t ∈ I01,∀ s ∈ I01,H (t,s) ∈ U) (h0:∀ s ∈ I01,H (0,s)=p) (h1:∀ s ∈ I01,H (1,s)=q) (hx₀:cMap x₀=p):pLf (fun t => H (t,0)) x₀ 1=pLf (fun t => H (t,1)) x₀ 1:=by
 let endPt:RR->Dom:=fun s => pLf (fun t => H (t,s)) x₀ 1
 have hslice_spec:∀ s ∈ I01,
  ContinuousOn (pLf (fun t => H (t,s)) x₀) (I01)/\ 
  pLf (fun t => H (t,s)) x₀ 0=x₀ /\ 
  (∀ t ∈ I01,cMap (pLf (fun t => H (t,s)) x₀ t)=H (t,s)):=by
  intro s hs;exact plSpc
   (hcont.comp (cOi.prodMk cOc) fun t ht => ⟨ht,hs⟩)
   (fun t ht => hU t ht s hs)
   (by rw [hx₀,h0 s hs])
 have hloc_const:∀ s0 ∈ I01,∃ δ:RR,0 < δ /\ 
  ∀ s ∈ I01,|s - s0| < δ -> endPt s=endPt s0:=by
  intro s0 hs₀;have hcover:∀ t ∈ I01,∃ (W:Set CC) (r:RR),0 < r/\IsEvenlyCovered W /\ 
   ∀ t' ∈ I01,∀ s ∈ I01,
    |t' - t| < r -> |s - s0| < r->H (t',s) ∈ W:=by
   intro t ht;obtain ⟨W,htW,hW⟩:=exECn (hU t ht s0 hs₀);have hopen:IsOpen ((fun p:I01×I01 => H (p.1.1,p.2.1)) ⁻¹' W):=
    hW.1.preimage (hcont.comp_continuous (cSv.prodMap cSv)
     fun p => ⟨p.1.2,p.2.2⟩)
   obtain ⟨r,hr,hball⟩:=Metric.isOpen_iff.mp hopen (⟨t,ht⟩,⟨s0,hs₀⟩) htW;refine ⟨W,r,hr,hW,fun t' ht' s hs hdt hds => ?_⟩
   exact hball (a:=(⟨t',ht'⟩,⟨s,hs⟩)) (by
    simp only [mem_ball,Prod.dist_eq,max_lt_iff,Subtype.dist_eq,Real.dist_eq];exact ⟨hdt,hds⟩)
  have hunif:∃ r:RR,0 < r /\ ∀ t ∈ I01,∃ W:Set CC,IsEvenlyCovered W /\ 
   ∀ t' ∈ I01,∀ s ∈ I01,
    |t' - t| < r -> |s - s0| < r->H (t',s) ∈ W:=by
   have hc:∀ t:I01,∃ (W:Set CC) (r:RR),0 < r/\IsEvenlyCovered W /\ 
    ∀ t' ∈ I01,∀ s ∈ I01,
     |t' - t.1| < r -> |s - s0| < r->H (t',s) ∈ W:=fun t => hcover t.1 t.2
   choose Wt rt hrt hWt hballt using hc
   obtain ⟨F,hF⟩:=isCompact_univ.elim_finite_subcover
    (fun t:I01 => ball t (rt t / 2))
    (fun _ => isOpen_ball)
    (fun t _ => Set.mem_iUnion.mpr ⟨t,mem_ball_self (by linarith [hrt t])⟩)
   have hFne:F.Nonempty:=by
    have:=hF (Set.mem_univ (⟨0,by norm_num⟩:I01))
    rcases Set.mem_iUnion₂.mp this with ⟨t,htF,_⟩
    exact ⟨t,htF⟩
   let r:=(F.image fun t => rt t / 2).min' (hFne.image _)
   refine ⟨r,?_,fun t ht => ?_⟩
   · rcases Finset.mem_image.mp (Finset.min'_mem (F.image fun t => rt t / 2) (hFne.image _)) with ⟨u,_,hu⟩
     dsimp only [r];rw [<- hu];linarith [hrt u]
   · rcases Set.mem_iUnion₂.mp (hF (Set.mem_univ (⟨t,ht⟩:I01))) with ⟨u,huF,htu⟩
     have hrle:r<=rt u / 2:=Finset.min'_le _ _ (Finset.mem_image_of_mem _ huF);refine ⟨Wt u,hWt u,fun t' ht' s hs hdt hds => ?_⟩
     refine hballt u t' ht' s hs ?_ (by linarith [hrt u])
     have h1:|t - u.1| < rt u / 2:=by simpa [mem_ball,Subtype.dist_eq,Real.dist_eq] using htu
     have h2:|t' - u.1| <= |t' - t| + |t - u.1|:=by
      simpa using abs_add_le (t' - t) (t - u.1)
     linarith
  obtain ⟨r,hr_pos,hr_cov⟩:=hunif;obtain ⟨N,hN_gt⟩:=exists_nat_gt (1 / r);have hN_pos:0 < N:=by
   by_contra h;push Not at h
   have:N=0:=by omega
   subst this;simp at hN_gt;linarith [div_pos one_pos hr_pos]
  have hstep_lt:(1:RR) / (N:RR) < r:=by
   have hNR:(0:RR) < (N:RR):=Nat.cast_pos.mpr hN_pos;rw [div_lt_iff₀ hNR];linarith [(div_lt_iff₀ hr_pos).mp hN_gt]
  refine ⟨r,hr_pos,fun s hs hds => ?_⟩
  set J:=Set.Icc (min s0 s) (max s0 s);have hJ_sub:J⊆I01:=fun s' hs' =>
   ⟨le_trans (le_min hs₀.1 hs.1) hs'.1,le_trans hs'.2 (max_le hs₀.2 hs.2)⟩
  have hJ_dist:∀ s' ∈ J,|s' - s0| < r:=fun s' hs' => by
   have h1:min s0 s<=s':=hs'.1;have h2:s'<=max s0 s:=hs'.2;have hds':|s - s0| < r:=hds;rw [abs_lt] at hds' ⊢
   rcases le_total s0 s with hle | hle
   · simp only [min_eq_left hle,max_eq_right hle] at h1 h2
     constructor <;> linarith
   · simp only [min_eq_right hle,max_eq_left hle] at h1 h2
     constructor <;> linarith
  have hs0J:s0 ∈ J:=⟨min_le_left _ _,le_max_left _ _⟩;have hsJ:s ∈ J:=⟨min_le_right _ _,le_max_right _ _⟩;have hbuild:∀ k ≤ N,∃ F:RR×RR->Dom,
   ContinuousOn F (Set.Icc (0:RR) ((k:RR) / N)×ˢ J)/\ 
   (∀ s' ∈ J,F (0,s')=x₀)/\ 
   (∀ t ∈ Set.Icc (0:RR) ((k:RR) / N),∀ s' ∈ J,cMap (F (t,s'))=H (t,s')):=by
   intro k;induction k with
   | zero =>
    intro _;refine ⟨fun _ => x₀,cOc,fun _ _ => rfl,fun t ht s' hs' => ?_⟩
    have ht0:t=0:=by
     have:=ht.2;simp at this;linarith [ht.1]
    subst ht0;rw [hx₀,h0 s' (hJ_sub hs')]
   | succ k ih =>
    intro hk;obtain ⟨Fk,hFk_c,hFk_0,hFk_cov⟩:=ih (by omega)
    have hNR:(0:RR) < (N:RR):=Nat.cast_pos.mpr hN_pos;have htk_mem:(k:RR) / N ∈ I01:=
     ⟨by positivity,(div_le_one hNR).mpr (by exact_mod_cast (by omega:k<=N))⟩
    have htk_le:(k:RR) / N <=((k+1:Nat):RR) / N:=by
     apply div_le_div_of_nonneg_right _ hNR.le;exact_mod_cast Nat.le_succ k
    have htk1_le1:((k+1:Nat):RR) / N<=1:=
     (div_le_one hNR).mpr (by exact_mod_cast hk)
    obtain ⟨W,⟨hW_o,_,sh,hsh_c,hsh_cov,hsh_inj⟩,hW_ball⟩:=hr_cov ((k:RR) / N) htk_mem;have hrect_W:∀ t' ∈ Set.Icc ((k:RR) / N) (((k+1:Nat):RR) / N),∀ s' ∈ J,
     H (t',s') ∈ W:=fun t' ht' s' hs' => by
     refine hW_ball t' ⟨by linarith [htk_mem.1,ht'.1],by linarith [ht'.2,htk1_le1]⟩
      s' (hJ_sub hs') ?_ (hJ_dist s' hs')
     rw [abs_of_nonneg (by linarith [ht'.1])]
     have hdiff:((k+1:Nat):RR) / N - (k:RR) / N=1 / N:=by
      simp only [Nat.cast_add,Nat.cast_one];ring
     linarith [ht'.2,hstep_lt]
    have hs0W:H ((k:RR) / N,s0) ∈ W:=hrect_W _ ⟨le_rfl,htk_le⟩ s0 hs0J;obtain ⟨i₀,hi₀,_⟩:=exUsh hsh_cov hsh_inj ⟨_,hs0W⟩
     (Fk ((k:RR) / N,s0)) (hFk_cov _ ⟨htk_mem.1,le_rfl⟩ s0 hs0J)
    have hall_i0:∀ (s':RR) (hs':s' ∈ J),Fk ((k:RR) / N,s')=sh i₀ ⟨H ((k:RR) / N,s'),
     hrect_W _ ⟨le_rfl,htk_le⟩ s' hs'⟩:=by
     let gJ:J->Dom:=fun u => Fk ((k:RR) / N,u.1)
     let sJ:J->Dom:=fun u => sh i₀ ⟨H ((k:RR) / N,u.1),hrect_W _ ⟨le_rfl,htk_le⟩ u.1 u.2⟩
     have hgJ:Continuous gJ:=hFk_c.comp_continuous (c_c.prodMk cSv)
      fun u => ⟨⟨htk_mem.1,le_rfl⟩,u.2⟩
     have hsJ_c:Continuous sJ:=(hsh_c i₀).comp (Continuous.subtype_mk
      (hcont.comp_continuous (c_c.prodMk cSv)
       fun u => ⟨htk_mem,hJ_sub u.2⟩) _)
     let A:Set J:={u | gJ u=sJ u};have hA_closed:IsClosed A:=isClosed_eq hgJ hsJ_c;have hA_open:IsOpen A:=isOpen_iff_forall_mem_open.mpr fun u hu => by
      let B:Set J:=⋂ j:{j:Fin 28 // j ≠ i₀},
       {v:J | gJ v ≠ sh j.1 ⟨H ((k:RR) / N,v.1),hrect_W _ ⟨le_rfl,htk_le⟩ v.1 v.2⟩}
      have hB_open:IsOpen B:=isOpen_iInter_of_finite fun j =>
       isOpen_ne_fun hgJ ((hsh_c j.1).comp (Continuous.subtype_mk
        (hcont.comp_continuous (c_c.prodMk cSv)
         fun v => ⟨htk_mem,hJ_sub v.2⟩) _))
      have huB:u ∈ B:=Set.mem_iInter.mpr fun j heq =>
       j.2 (hsh_inj ⟨_,hrect_W _ ⟨le_rfl,htk_le⟩ u.1 u.2⟩ (heq.symm.trans hu))
      refine ⟨B,fun v hv => ?_,hB_open,huB⟩
      obtain ⟨m,hm,_⟩:=exUsh hsh_cov hsh_inj
       ⟨_,hrect_W _ ⟨le_rfl,htk_le⟩ v.1 v.2⟩ (gJ v) (hFk_cov _ ⟨htk_mem.1,le_rfl⟩ v.1 v.2)
      have hmeq:m=i₀:=by
       by_contra hne
       exact Set.mem_iInter.mp hv ⟨m,hne⟩ hm.symm
      subst hmeq;exact hm.symm
     have hcl:IsClopen A:=⟨hA_closed,hA_open⟩
     have:ConnectedSpace J:=isConnected_iff_connectedSpace.mp
      (isConnected_Icc (min_le_max))
     have hAu:A=Set.univ:=hcl.eq_univ ⟨⟨s0,hs0J⟩,hi₀.symm⟩;intro s' hs'
     have:(⟨s',hs'⟩:J) ∈ A:=by rw [hAu];trivial
     exact this
    classical
    let F:RR×RR->Dom:=fun p =>
     if p.1 <=(k:RR) / N then Fk p
     else if h:H p ∈ W then sh i₀ ⟨H p,h⟩ else x₀
    refine ⟨F,?_,?_,?_⟩
    · have hunion:Set.Icc (0:RR) (((k+1:Nat):RR) / N)×ˢ J=
       (Set.Icc (0:RR) ((k:RR) / N)×ˢ J)∪
       (Set.Icc ((k:RR) / N) (((k+1:Nat):RR) / N)×ˢ J):=by
       ext ⟨t',s'⟩;simp only [Set.mem_prod,Set.mem_Icc,Set.mem_union];constructor
       · rintro ⟨⟨h1,h2⟩,hs'⟩
         by_cases h:t' <=(k:RR) / N
         · exact Or.inl ⟨⟨h1,h⟩,hs'⟩
         · exact Or.inr ⟨⟨by linarith,h2⟩,hs'⟩
       · rintro (⟨⟨h1,h2⟩,hs'⟩ | ⟨⟨h1,h2⟩,hs'⟩) <;>
          exact ⟨⟨by linarith [htk_mem.1],by linarith [htk_le]⟩,hs'⟩
      rw [hunion];have hF1:ContinuousOn F (Set.Icc (0:RR) ((k:RR) / N)×ˢ J):=
       hFk_c.congr fun p hp => by simp [F,hp.1.2]
      have hF2:ContinuousOn F (Set.Icc ((k:RR) / N) (((k+1:Nat):RR) / N)×ˢ J):=by
       let R:=Set.Icc ((k:RR) / N) (((k+1:Nat):RR) / N)×ˢ J;have hRc:Continuous (fun p:R =>
        sh i₀ ⟨H p.1,hrect_W p.1.1 p.2.1 p.1.2 p.2.2⟩):=
        (hsh_c i₀).comp (Continuous.subtype_mk
         (hcont.comp_continuous cSv fun p =>
          ⟨⟨by linarith [htk_mem.1,p.2.1.1],by linarith [p.2.1.2,htk1_le1]⟩,hJ_sub p.2.2⟩) _)
       have hG:ContinuousOn (fun p:RR×RR => if h:H p ∈ W then sh i₀ ⟨H p,h⟩ else x₀) R:=by
        rw [continuousOn_iff_continuous_domRestrict]
        convert hRc using 1
        funext p;simp [hrect_W p.1.1 p.2.1 p.1.2 p.2.2]
       refine hG.congr fun p hp => ?_
       by_cases h:p.1 <=(k:RR) / N
       · have heq:p.1=(k:RR) / N:=le_antisymm h hp.1.1
         rcases p with ⟨t',s'⟩;simp only at heq;subst heq
         simp [F,hrect_W _ ⟨le_rfl,htk_le⟩ s' hp.2,hall_i0 s' hp.2]
       · simp [F,h]
      exact hF1.union_of_isClosed hF2 (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
    · intro s' hs';simp [F,htk_mem.1,hFk_0 s' hs']
    · intro t' ht' s' hs'
      by_cases h:t' <=(k:RR) / N
      · simp [F,h];exact hFk_cov t' ⟨ht'.1,h⟩ s' hs'
      · have hW:=hrect_W t' ⟨by linarith,ht'.2⟩ s' hs'
        simp [F,h,hW];exact hsh_cov i₀ ⟨H (t',s'),hW⟩
  obtain ⟨F,hFc,hF0,hFcov⟩:=hbuild N le_rfl;have hNN:((N:RR) / (N:RR))=1:=div_self (Nat.cast_ne_zero.mpr hN_pos.ne');rw [hNN] at hFc hFcov;have hu0:=plUnq (γ:=fun t => H (t,s0))
   (hcont.comp (cOi.prodMk cOc) fun t ht => ⟨ht,hs₀⟩)
   (fun t ht => hU t ht s0 hs₀) (by rw [hx₀,h0 s0 hs₀])
   (hFc.comp (cOi.prodMk cOc) fun t ht => ⟨ht,hs0J⟩)
   (hF0 s0 hs0J) (fun t ht => hFcov t ht s0 hs0J) (by norm_num:(1:RR) ∈ I01)
  have hus:=plUnq (γ:=fun t => H (t,s))
   (hcont.comp (cOi.prodMk cOc) fun t ht => ⟨ht,hs⟩)
   (fun t ht => hU t ht s hs) (by rw [hx₀,h0 s hs])
   (hFc.comp (cOi.prodMk cOc) fun t ht => ⟨ht,hsJ⟩)
   (hF0 s hsJ) (fun t ht => hFcov t ht s hsJ) (by norm_num:(1:RR) ∈ I01)
  have hconst_1:F (1,s)=F (1,s0):=by
   have hqU:q ∈ U:=by rw [<- h1 s0 hs₀];exact hU 1 (by norm_num) s0 hs₀
   obtain ⟨Wq,hqWq,_,_,shQ,hshQ_c,hshQ_cov,hshQ_inj⟩:=exECn hqU;obtain ⟨iQ,hiQ,_⟩:=exUsh hshQ_cov hshQ_inj ⟨q,hqWq⟩ (F (1,s0))
    (by rw [hFcov 1 (by norm_num) s0 hs0J,h1 s0 hs₀])
   let g1:J->Dom:=fun u => F (1,u.1)
   have hg1:Continuous g1:=hFc.comp_continuous (c_c.prodMk cSv)
    fun u => ⟨by norm_num,u.2⟩
   let A:Set J:={u | g1 u=F (1,s0)};have hA_closed:IsClosed A:=isClosed_eq hg1 c_c;have hA_open:IsOpen A:=isOpen_iff_forall_mem_open.mpr fun u hu => by
    let B:Set J:=⋂ j:{j:Fin 28 // j ≠ iQ},{v:J | g1 v ≠ shQ j.1 ⟨q,hqWq⟩};have hB_open:IsOpen B:=isOpen_iInter_of_finite fun j => isOpen_ne_fun hg1 c_c
    have huB:u ∈ B:=Set.mem_iInter.mpr fun j heq =>
     j.2 (hshQ_inj ⟨q,hqWq⟩ (heq.symm.trans (hu.trans hiQ.symm)))
    refine ⟨B,fun v hv => ?_,hB_open,huB⟩
    obtain ⟨m,hm,_⟩:=exUsh hshQ_cov hshQ_inj ⟨q,hqWq⟩ (g1 v)
     (by rw [hFcov 1 (by norm_num) v.1 v.2,h1 v.1 (hJ_sub v.2)])
    have hmeq:m=iQ:=by
     by_contra hne;exact Set.mem_iInter.mp hv ⟨m,hne⟩ hm.symm
    subst hmeq;exact hm.symm.trans hiQ
   have:ConnectedSpace J:=isConnected_iff_connectedSpace.mp (isConnected_Icc min_le_max)
   have hAu:A=Set.univ:=IsClopen.eq_univ ⟨hA_closed,hA_open⟩ ⟨⟨s0,hs0J⟩,rfl⟩
   have:(⟨s,hsJ⟩:J) ∈ A:=by rw [hAu];trivial
   exact this
  show pLf (fun t => H (t,s)) x₀ 1=pLf (fun t => H (t,s0)) x₀ 1
  exact hus.symm.trans (hconst_1.trans hu0)
 have hclopen:∀ v:Dom,IsClopen {s:I01 | endPt s.1=v}:=by
  intro v;constructor
  · refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun s hs => ?_)
    obtain ⟨δ,hδ,hconst⟩:=hloc_const s.1 s.2;refine ⟨ball s δ,fun u hu heq => hs ((hconst u.1 u.2 (by
     simpa [mem_ball,Subtype.dist_eq,Real.dist_eq] using hu)).symm.trans heq),
     isOpen_ball,mem_ball_self hδ⟩
  · refine isOpen_iff_forall_mem_open.mpr fun s hs => ?_
    obtain ⟨δ,hδ,hconst⟩:=hloc_const s.1 s.2;refine ⟨ball s δ,fun u hu => (hconst u.1 u.2 (by
     simpa [mem_ball,Subtype.dist_eq,Real.dist_eq] using hu)).trans hs,
     isOpen_ball,mem_ball_self hδ⟩
 have heq:{s:I01 | endPt s.1=endPt 0}=Set.univ:=
  (hclopen (endPt 0)).eq_univ ⟨⟨0,by norm_num⟩,rfl⟩
 have:(⟨1,by norm_num⟩:I01) ∈ {s:I01 | endPt s.1=endPt 0}:=by
  rw [heq];trivial
 exact this.symm
def seg (a b:CC) (t:RR):CC:=((1 - t:RR):CC)*a+(t:CC)*b
noncomputable def pCat (g1 g2:RR->CC) (t:RR):CC:=if t<=1 / 2 then g1 (2*t) else g2 (2*t - 1)
def pRv (γ:RR->CC) (t:RR):CC:=γ (1 - t)
def pCnj (γ:RR->CC) (t:RR):CC:=star (γ t)
lemma coSeg (a b:CC):ContinuousOn (seg a b) (I01):=by unfold seg;fun_prop
lemma seg_zero (a b:CC):seg a b 0=a:=by simp [seg]
lemma seg_one (a b:CC):seg a b 1=b:=by simp [seg]
lemma coCat {g1 g2:RR->CC} (h1:ContinuousOn g1 (I01)) (h2:ContinuousOn g2 (I01)) (hjoin:g1 1=g2 0):ContinuousOn (pCat g1 g2) (I01):=by
 have hunion:I01=Set.Icc 0 (1 / 2)∪Set.Icc (1 / 2) 1:=by
  ext t;simp only [Set.mem_Icc,Set.mem_union];constructor
  · intro ⟨a,b⟩;by_cases h:t<=1 / 2 <;> [exact Or.inl ⟨a,h⟩;exact Or.inr ⟨by linarith,b⟩]
  · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> constructor <;> linarith
 rw [hunion];refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
 · refine (h1.comp (f:=fun t:RR => 2*t) (by fun_prop) (fun (t:RR) (ht:t ∈ Set.Icc (0:RR) (1 / 2)) =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩)).congr (fun t (ht:t ∈ Set.Icc (0:RR) (1 / 2)) =>
     show pCat g1 g2 t=g1 (2*t) by unfold pCat;exact if_pos ht.2)
 · refine (h2.comp (f:=fun t:RR => 2*t - 1) (by fun_prop) (fun (t:RR) (ht:t ∈ Set.Icc (1 / 2:RR) 1) =>
    ⟨by linarith [ht.1],by linarith [ht.2]⟩)).congr (fun t (ht:t ∈ Set.Icc (1 / 2:RR) 1) => ?_)
   show pCat g1 g2 t=g2 (2*t - 1);unfold pCat
   by_cases h:t<=1 / 2
   · have ht':t=1 / 2:=le_antisymm h ht.1;subst ht';rw [if_pos (le_refl _)];norm_num [hjoin]
   · rw [if_neg h]
lemma pCmU {g1 g2:RR->CC} (h1:∀ t ∈ I01,g1 t ∈ U) (h2:∀ t ∈ I01,g2 t ∈ U):∀ t ∈ I01,pCat g1 g2 t ∈ U:=by
 intro t ht;by_cases h:t<=1 / 2
 · simp only [pCat,h,↓reduceIte];exact h1 (2*t) ⟨by linarith [ht.1],by linarith⟩
 · simp only [pCat,h,↓reduceIte];exact h2 (2*t - 1) ⟨by linarith,by linarith [ht.2]⟩
lemma plCat {g1 g2:RR->CC} {x₀:Dom} (h1c:ContinuousOn g1 (I01)) (h2c:ContinuousOn g2 (I01)) (h1U:∀ t ∈ I01,g1 t ∈ U) (h2U:∀ t ∈ I01,g2 t ∈ U) (hjoin:g1 1=g2 0) (hx₀:cMap x₀=g1 0):pLf (pCat g1 g2) x₀ 1=pLf g2 (pLf g1 x₀ 1) 1:=by
 set L1:=pLf g1 x₀;have hL1:=plSpc h1c h1U hx₀;set L2:=pLf g2 (L1 1);have hL2:=plSpc h2c h2U (by rw [hL1.2.2 1 (by norm_num),hjoin])
 let g:RR->Dom:=fun t => if t<=1 / 2 then L1 (2*t) else L2 (2*t - 1)
 have hgc:ContinuousOn g (I01):=by
  have hunion:I01=Set.Icc 0 (1 / 2)∪Set.Icc (1 / 2) 1:=by
   ext t;simp only [Set.mem_Icc,Set.mem_union];constructor
   · intro ⟨a,b⟩;by_cases h:t<=1 / 2 <;> [exact Or.inl ⟨a,h⟩;exact Or.inr ⟨by linarith,b⟩]
   · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> constructor <;> linarith
  rw [hunion];refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine (hL1.1.comp (f:=fun t:RR => 2*t) (by fun_prop) (fun (t:RR) (ht:t ∈ Set.Icc (0:RR) (1 / 2)) =>
     ⟨by linarith [ht.1],by linarith [ht.2]⟩)).congr (fun t (ht:t ∈ Set.Icc (0:RR) (1 / 2)) =>
      show g t=L1 (2*t) by dsimp only [g];exact if_pos ht.2)
  · refine (hL2.1.comp (f:=fun t:RR => 2*t - 1) (by fun_prop) (fun (t:RR) (ht:t ∈ Set.Icc (1 / 2:RR) 1) =>
     ⟨by linarith [ht.1],by linarith [ht.2]⟩)).congr (fun t (ht:t ∈ Set.Icc (1 / 2:RR) 1) => ?_)
    show g t=L2 (2*t - 1);dsimp only [g]
    by_cases h:t<=1 / 2
    · have ht':t=1 / 2:=le_antisymm h ht.1
      subst ht';rw [if_pos (le_refl _)];norm_num [hL2.2.1,L1,L2]
    · rw [if_neg h]
 have hgu:=plUnq (coCat h1c h2c hjoin) (pCmU h1U h2U)
  (by unfold pCat;rw [if_pos (by norm_num:(0:RR)<= 1 / 2),mul_zero];exact hx₀)
  hgc (by dsimp only [g];rw [if_pos (by norm_num:(0:RR)<= 1 / 2),mul_zero];exact hL1.2.1) (fun t ht => by
   by_cases h:t<=1 / 2
   · simp only [g,pCat,h,↓reduceIte];exact hL1.2.2 (2*t) ⟨by linarith [ht.1],by linarith⟩
   · simp only [g,pCat,h,↓reduceIte];exact hL2.2.2 (2*t - 1) ⟨by linarith,by linarith [ht.2]⟩)
 have h1eq:=hgu (by norm_num:(1:RR) ∈ I01)
 have hg1:g 1=L2 1:=by simp [g];norm_num
 exact h1eq.symm.trans hg1
lemma plRev {γ:RR->CC} {x₀:Dom} (hc:ContinuousOn γ (I01)) (hU:∀ t ∈ I01,γ t ∈ U) (hx₀:cMap x₀=γ 0):pLf (pRv γ) (pLf γ x₀ 1) 1=x₀:=by
 set L:=pLf γ x₀;have hL:=plSpc hc hU hx₀;have hrc:ContinuousOn (pRv γ) (I01):=
  hc.comp (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have hrU:∀ t ∈ I01,pRv γ t ∈ U:=
  fun t ht => hU (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have hu:=plUnq hrc hrU (by simpa [pRv] using hL.2.2 1 (by norm_num))
  (hL.1.comp (f:=fun t:RR => 1 - t) (by fun_prop) (fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩))
  (by simp) (fun t ht => hL.2.2 (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  (by norm_num:(1:RR) ∈ I01)
 simpa [L] using hu.symm.trans (by simpa using hL.2.1)
lemma pathLift_const (p:CC) (x₀:Dom) (hp:p ∈ U) (hx₀:cMap x₀=p):pLf (fun _ => p) x₀ 1=x₀:=
 (plUnq cOc (fun _ _ => hp) hx₀ cOc rfl
  (fun _ _ => hx₀) (by norm_num:(1:RR) ∈ I01)).symm
lemma plSr (a b:CC) (x₀:Dom) (hU:∀ t ∈ I01,seg a b t ∈ U) (hx₀:cMap x₀=a):pLf (seg b a) (pLf (seg a b) x₀ 1) 1=x₀:=by
 have heq:seg b a=pRv (seg a b):=by funext t;simp [seg,pRv];ring
 rw [heq];exact plRev (coSeg a b) hU (by simpa [seg] using hx₀)
lemma pAst (x:CC):(polyA CC).eval (star x)=star ((polyA CC).eval x):=by simp [polyA,polyC]
lemma pBst (x:CC):(polyB CC).eval (star x)=star ((polyB CC).eval x):=by simp [polyB,polyH]
def dCnj (x:Dom):Dom:=⟨star x.1,by rw [pBst];exact star_ne_zero.mpr x.2⟩
lemma cMdC (x:Dom):cMap (dCnj x)=star (cMap x):=by simp only [cMap,dCnj,pAst,pBst,star_div₀]
lemma pJmU {γ:RR->CC} (hU:∀ t ∈ I01,γ t ∈ U):∀ t ∈ I01,pCnj γ t ∈ U:=by
 intro t ht hm;have h:=hU t ht;simp only [pCnj,Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h0 | h1
 · exact h (by simp [star_eq_zero.mp h0])
 · have:γ t=1:=by simpa using congrArg star h1
   exact h (by simp [this])
lemma plCnj {γ:RR->CC} {x₀:Dom} (hc:ContinuousOn γ (I01)) (hU:∀ t ∈ I01,γ t ∈ U) (hx₀:cMap x₀=γ 0):pLf (pCnj γ) (dCnj x₀) 1=dCnj (pLf γ x₀ 1):=by
 set L:=pLf γ x₀;have hL:=plSpc hc hU hx₀;have hcc:ContinuousOn (pCnj γ) (I01):=continuous_star.comp_continuousOn hc;have hgc:ContinuousOn (fun t => dCnj (L t)) (I01):=by
  rw [continuousOn_iff_continuous_domRestrict];exact Continuous.subtype_mk (continuous_star.comp (cSv.comp (continuousOn_iff_continuous_domRestrict.mp hL.1))) _
 exact (plUnq hcc (pJmU hU) (by simp [cMdC,pCnj,hx₀])
  hgc (congrArg dCnj hL.2.1)
  (fun t ht => by simp only [cMdC,pCnj];exact congrArg star (hL.2.2 t ht))
  (by norm_num:(1:RR) ∈ I01)).symm
lemma plEqC {C:Set CC} (hC:Convex RR C) (hCU:C⊆U) {g1 g2:RR->CC} {x₀:Dom} (hc1:ContinuousOn g1 (I01)) (hc2:ContinuousOn g2 (I01)) (hm1:∀ t ∈ I01,g1 t ∈ C) (hm2:∀ t ∈ I01,g2 t ∈ C) (h0:g1 0=g2 0) (h1:g1 1=g2 1) (hx₀:cMap x₀=g1 0):pLf g1 x₀ 1=pLf g2 x₀ 1:=by
 let H:RR×RR->CC:=fun p => seg (g1 p.1) (g2 p.1) p.2
 have hHc:ContinuousOn H (I01×ˢ I01):=by
  have h1c:ContinuousOn (fun p:RR×RR => g1 p.1) (I01×ˢ I01):=
   hc1.comp continuousOn_fst (fun _ hp => hp.1)
  have h2c:ContinuousOn (fun p:RR×RR => g2 p.1) (I01×ˢ I01):=
   hc2.comp continuousOn_fst (fun _ hp => hp.1)
  have hs1:ContinuousOn (fun p:RR×RR => ((1 - p.2:RR):CC)) (I01×ˢ I01):=by fun_prop
  have hs2:ContinuousOn (fun p:RR×RR => (p.2:CC)) (I01×ˢ I01):=by fun_prop
  exact (hs1.mul h1c).add (hs2.mul h2c)
 have hHU:∀ t ∈ I01,∀ s ∈ I01,H (t,s) ∈ U:=
  fun t ht s hs => hCU (by
   have heq:H (t,s)=(1 - s)•g1 t+s•g2 t:=by simp [H,seg,real_smul]
   rw [heq];exact hC (hm1 t ht) (hm2 t ht) (by linarith [hs.2]) hs.1 (by ring))
 have hH:=hlEnd hHc hHU
  (fun s _ => by simp [H,seg,h0];ring) (fun s _ => by simp [H,seg,h1];ring) hx₀
 simpa [H,seg] using hH
lemma plCsc {S:Set CC} {p₀ w w':CC} {x₀:Dom} (hSC:StarConvex RR p₀ S) (hSU:S⊆U) (hw:w ∈ S) (hseg:∀ u ∈ segment RR w w',u ∈ S) (hx₀:cMap x₀=p₀):pLf (seg p₀ w') x₀ 1=pLf (seg w w') (pLf (seg p₀ w) x₀ 1) 1:=by
 have hp₀:p₀ ∈ S:=by
  simpa using hSC hw zero_le_one le_rfl (by ring)
 have hS_seg:∀ u ∈ S,∀ t ∈ I01,seg p₀ u t ∈ S:=fun u hu t ht => by
  have heq:seg p₀ u t=(1 - t)•p₀+t•u:=by simp [seg,real_smul]
  rw [heq];exact hSC hu (by linarith [ht.2]) ht.1 (by ring)
 let g0:=pCat (seg p₀ w) (seg w w');let g1:=seg p₀ w';have hc0:=coCat (coSeg p₀ w) (coSeg w w') (by simp [seg])
 have hc1:=coSeg p₀ w';have hcat:=plCat (coSeg p₀ w) (coSeg w w')
  (fun t ht => hSU (hS_seg w hw t ht))
  (fun t ht => hSU (hseg (seg w w' t) ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,
   by simp [seg,real_smul]⟩))
  (by simp [seg]) (by simpa [seg] using hx₀)
 rw [<- hcat];let H:RR×RR->CC:=fun p => seg (g0 p.1) (g1 p.1) p.2
 have hHc:ContinuousOn H (I01×ˢ I01):=by
  have h0c:ContinuousOn (fun p:RR×RR => g0 p.1) (I01×ˢ I01):=
   hc0.comp continuousOn_fst (fun _ hp => hp.1)
  have h1c:ContinuousOn (fun p:RR×RR => g1 p.1) (I01×ˢ I01):=
   hc1.comp continuousOn_fst (fun _ hp => hp.1)
  have hs1:ContinuousOn (fun p:RR×RR => ((1 - p.2:RR):CC)) (I01×ˢ I01):=by fun_prop
  have hs2:ContinuousOn (fun p:RR×RR => (p.2:CC)) (I01×ˢ I01):=by fun_prop
  exact (hs1.mul h0c).add (hs2.mul h1c)
 have hHU:∀ t ∈ I01,∀ s ∈ I01,H (t,s) ∈ U:=by
  intro t ht s hs;refine hSU ?_;by_cases hle:t<=1 / 2
  · set lam:RR:=(1 - s)*(2*t)+s*t
    have hlam0:0<=lam:=by nlinarith [ht.1,hs.1,hs.2]
    have hlam1:lam<=1:=by nlinarith [ht.2,hs.1,hs.2,hle]
    by_cases hz:lam=0
    · have heq:H (t,s)=p₀:=by
       have ht0:t=0\/s=1:=by
        by_contra hc;push Not at hc
        have hlt:0 < t:=lLn ht.1 (Ne.symm hc.1);have h1s:0 < 1 - s:=by linarith [lLn hs.2 hc.2]
        have:0 < (1 - s)*(2*t)+s*t:=by nlinarith [hs.1]
        linarith
       simp only [H,g0,g1,pCat,hle,↓reduceIte,seg];rcases ht0 with rfl | rfl
       · push_cast;ring
       · have:t=0:=by linarith [show (1 - (1:RR))*(2*t)+1*t=0 from hz]
         subst this;push_cast;ring
      rw [heq];exact hp₀
    · have hlp:0 < lam:=lLn hlam0 (Ne.symm hz)
      set mu:RR:=s*t / lam;have hmu0:0<=mu:=div_nonneg (mul_nonneg hs.1 ht.1) hlp.le;have hmu1:mu<=1:=(div_le_one hlp).mpr (by nlinarith [ht.1,hs.2])
      set u:CC:=((1 - mu:RR):CC)*w+(mu:CC)*w';have hu:u ∈ S:=hseg u ⟨1 - mu,mu,by linarith,hmu0,by ring,by simp [u,real_smul]⟩
      have heq:H (t,s)=(1 - lam)•p₀+lam•u:=by
       simp only [H,g0,g1,pCat,hle,↓reduceIte,seg,u,real_smul];have h1m:lam*(1 - mu)=(1 - s)*(2*t):=by
        simp only [mu];field_simp [hlp.ne'];simp only [lam];ring
       have hm:lam*mu=s*t:=by simp only [mu];field_simp [hlp.ne']
       have h1mC:(lam:CC)*(1 - (mu:CC))=(1 - (s:CC))*(2*(t:CC)):=by exact_mod_cast h1m
       have hmC:(lam:CC)*(mu:CC)=(s:CC)*(t:CC):=by exact_mod_cast hm
       have hlamC:(lam:CC)=(1 - (s:CC))*(2*(t:CC))+(s:CC)*(t:CC):=by
        simp only [lam];push_cast;ring
       simp only [ofReal_sub,ofReal_one,ofReal_mul];rw [show (lam:CC)*((1 - (mu:CC))*w+(mu:CC)*w')=
        ((lam:CC)*(1 - (mu:CC)))*w+((lam:CC)*(mu:CC))*w' by ring,
        h1mC,hmC,hlamC];push_cast;ring
      rw [heq];exact hSC hu (by linarith) hlam0 (by ring)
  · set a:RR:=s*(1 - t)
    have ha0:0<=a:=by nlinarith [ht.2,hs.1]
    have ha1:a<=1:=by nlinarith [ht.1,ht.2,hs.1,hs.2]
    by_cases h1:a=1
    · exfalso
      have hst:s*(1 - t)<= 1*(1 / 2):=mul_le_mul hs.2 (by linarith [hle]) (by linarith [ht.2]) zero_le_one
      linarith [show a=s*(1 - t) from rfl]
    · have hb:0 < 1 - a:=by linarith [lLn ha1 h1]
      set mu:RR:=((1 - s)*(2*t - 1)+s*t) / (1 - a);have hmu0:0<=mu:=div_nonneg (by nlinarith [ht.1,ht.2,hs.1,hs.2,hle]) hb.le
      have hmu1:mu<=1:=(div_le_one hb).mpr (by nlinarith [ht.2,hs.2])
      set u:CC:=((1 - mu:RR):CC)*w+(mu:CC)*w';have hu:u ∈ S:=hseg u ⟨1 - mu,mu,by linarith,hmu0,by ring,by simp [u,real_smul]⟩
      have heq:H (t,s)=a•p₀+(1 - a)•u:=by
       simp only [H,g0,g1,pCat,hle,↓reduceIte,seg,u,real_smul];have hm:(1 - a)*mu=(1 - s)*(2*t - 1)+s*t:=by
        simp only [mu];field_simp [hb.ne']
       have h1m:(1 - a)*(1 - mu)=(1 - s)*(2 - 2*t):=by simp only [a];linarith [hm]
       have hmC:(1 - (a:CC))*(mu:CC)=(1 - (s:CC))*(2*(t:CC) - 1)+(s:CC)*(t:CC):=by exact_mod_cast hm
       have h1mC:(1 - (a:CC))*(1 - (mu:CC))=(1 - (s:CC))*(2 - 2*(t:CC)):=by exact_mod_cast h1m
       have haC:(a:CC)=(s:CC)*(1 - (t:CC)):=by simp only [a];push_cast;ring
       push_cast;linear_combination w*h1mC.symm+w'*hmC.symm+p₀*haC.symm
      rw [heq];exact hSC hu ha0 hb.le (by ring)
 have hH:=hlEnd hHc hHU
  (fun s _ => by simp [H,g0,g1,pCat,seg];ring)
  (fun s _ => by simp [H,g0,g1,pCat,seg];norm_num;ring)
  (by simpa [H,g0,pCat,seg] using hx₀)
 simpa [H,seg] using hH.symm
noncomputable def ptC (r i:Int):CC:=((r:CC)+(i:CC)*I) / (Q38:CC)
noncomputable def tmC (r i:Int):CC:=((r:CC)+(i:CC)*I) / (T16:CC)
lemma cpUniq {rad:Nat} {zr zi ar ai:Int} (h:cpN Q38 T16 rad (spI zr).1 (spI zr).2 (spI zi).1 (spI zi).2 (spI ar).1 (spI ar).2 (spI ai).1 (spI ai).2=true) (hr:0 < rad):(∃! x:Dom,dist x.1 (ptC zr zi) < (rad:RR) / (Q38:RR)/\ cMap x=tmC ar ai)/\  (∀ x:Dom,dist x.1 (ptC zr zi)=(rad:RR) / (Q38:RR)-> cMap x ≠ tmC ar ai):=by
 have hQ:(0:RR) < (Q38:RR):=by norm_num [Q38]
 have hQC:(Q38:CC) ≠ 0:=by norm_num [Q38]
 have hTC:(T16:CC) ≠ 0:=by norm_num [T16]
 have hrad:(0:RR) < (rad:RR):=by exact_mod_cast hr
 have hsp_eq:∀ x y:Int,kC ⟨(spI x).1,(spI x).2,(spI y).1,(spI y).2⟩=
  (x:CC)+(y:CC)*I:=by
  intro x y;have hs:∀ a:Int,((spI a).1:CC) - ((spI a).2:CC)=(a:CC):=fun a => by
   cases a with | ofNat n => simp [spI] | negSucc n => simp [spI]
  simp only [kC,hs];ring
 have hr_rouche:=cpRou h;dsimp only at hr_rouche;rw [hsp_eq zr zi,hsp_eq ar ai] at hr_rouche;obtain ⟨⟨w0,⟨hw0_b,hw0_z⟩,hw0_u⟩,hsph⟩:=euRou _ _ hrad hr_rouche;have heval_iff:∀ w:CC,
  (fSc (Q38:CC) (T16:CC) ((zr:CC)+(zi:CC)*I) ((ar:CC)+(ai:CC)*I)).eval w=0↔
   (polyFt (tmC ar ai)).eval (ptC zr zi+w / (Q38:CC))=0:=by
  intro w;rw [fScE _ _ _ _ _ hQC hTC];have h1:(T16:CC)*(Q38:CC) ^ 28 ≠ 0:=mul_ne_zero hTC (pow_ne_zero 28 hQC);simp only [mul_eq_zero,h1,false_or,tmC,ptC,add_div]
 have hcov_iff:∀ x:Dom,cMap x=tmC ar ai↔(polyFt (tmC ar ai)).eval x.1=0:=by
  intro x;simp [cMap,polyFt,div_eq_iff x.2,sub_eq_zero]
 set x0_c:CC:=ptC zr zi+w0 / (Q38:CC);have hx0_r:(polyFt (tmC ar ai)).eval x0_c=0:=(heval_iff w0).mp hw0_z;refine ⟨⟨⟨x0_c,pfRmd hx0_r⟩,⟨?_,(hcov_iff _).mpr hx0_r⟩,?_⟩,?_⟩
 · have:‖w0‖ < (rad:RR):=by simpa [mem_ball,dist_zero_right] using hw0_b
   rw [show dist x0_c (ptC zr zi)=‖w0‖ / (Q38:RR) by
    simp [x0_c,dEn]]
   exact div_lt_div_of_pos_right this hQ
 · intro x ⟨hxd,hxc⟩
   set w:CC:=(Q38:CC)*(x.1 - ptC zr zi);have hwb:w ∈ ball (0:CC) (rad:RR):=by
    simp only [mem_ball,dist_zero_right,w,norm_mul,norm_natCast];rw [<- dEn];linarith [(lt_div_iff₀ hQ).mp hxd]
   have hwz:(fSc (Q38:CC) (T16:CC) ((zr:CC)+(zi:CC)*I) ((ar:CC)+(ai:CC)*I)).eval w=0:=by
    rw [heval_iff];convert (hcov_iff x).mp hxc using 2;simp [w,hQC]
   exact Subtype.ext (by simp [x0_c,<- hw0_u w ⟨hwb,hwz⟩,w,hQC])
 · intro x hxd hxc
   set w:CC:=(Q38:CC)*(x.1 - ptC zr zi);have hws:w ∈ sphere (0:CC) (rad:RR):=by
    simp only [mem_sphere,dist_zero_right,w,norm_mul,norm_natCast];rw [<- dEn,hxd];field_simp [hQ.ne']
   have hwz:(fSc (Q38:CC) (T16:CC) ((zr:CC)+(zi:CC)*I) ((ar:CC)+(ai:CC)*I)).eval w=0:=by
    rw [heval_iff];convert (hcov_iff x).mp hxc using 2;simp [w,hQC]
   exact hsph w hws hwz
lemma csLift {ar ai zr zi:Int} {s:StR} (hok:csF B13 Q38 T16 mS ZMx TMx ar ai zr zi s=true) (hsegU:∀ t ∈ I01,seg (tmC ar ai) (tmC s.br s.bi) t ∈ U) {x_a x_b:Dom} (hxa_d:dist x_a.1 (ptC zr zi) < (mS:RR) / (Q38:RR)) (hxa_c:cMap x_a=tmC ar ai) (hxb_d:dist x_b.1 (ptC s.ur s.ui) < (mS:RR) / (Q38:RR)) (hxb_c:cMap x_b=tmC s.br s.bi):pLf (seg (tmC ar ai) (tmC s.br s.bi)) x_a 1=x_b:=by
 have hQ:(0:RR) < (Q38:RR):=by norm_num [Q38]
 have hQC:(Q38:CC) ≠ 0:=by norm_num [Q38]
 have hTC:(T16:CC) ≠ 0:=by norm_num [T16]
 unfold csF at hok
 simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.ble_eq,Nat.blt_eq] at hok;rcases hok with ⟨⟨⟨⟨⟨⟨⟨hzM,haM⟩,hbM⟩,hrS⟩,hdz⟩,hdu⟩,hiso⟩,hpt⟩
 set mr:=(zr+s.ur) / 2;set mi:=(zi+s.ui) / 2;have hsplit_eq:∀ x:Int,(spI x).1+(spI x).2=x.natAbs /\ 
  qC ((spI x).1,(spI x).2,0,0)=(x:CC):=fun x => by
  cases x with
  | ofNat n => simp [spI,qC]
  | negSucc n => simp [spI,qC]
 have hsplit_C:∀ x y:Int,
  qC ((spI x).1,(spI x).2,(spI y).1,(spI y).2)=
   (x:CC)+(y:CC)*I:=fun x y => by
  have hx:=(hsplit_eq x).2;have hy:=(hsplit_eq y).2;simp only [qC,Nat.cast_zero,sub_zero,mul_zero,add_zero] at hx hy ⊢
  rw [hx,hy];ring
 have hrouche:=chkIsoR rfl rfl rfl (by omega:0 < s.r) hzM haM hbM hiso
 have hball_pt:∀ (pr pi:Int) (x:Dom),
  (pr - mr)*(pr - mr)+(pi - mi)*(pi - mi) < ((s.r - mS:Nat):Int)*((s.r - mS:Nat):Int)-> 
  dist x.1 (ptC pr pi) < (mS:RR) / (Q38:RR)-> 
  dist x.1 (ptC mr mi) < (s.r:RR) / (Q38:RR):=by
  intro pr pi x hds hxd;have hd_pm:dist (ptC pr pi) (ptC mr mi) < ((s.r - mS:Nat):RR) / (Q38:RR):=by
   have hsq:dist (ptC pr pi) (ptC mr mi) ^ 2=
    (((pr - mr)*(pr - mr)+(pi - mi)*(pi - mi):Int):RR) / (Q38:RR) ^ 2:=by
    rw [dEn,ptC,ptC,<- sub_div,norm_div,norm_natCast,div_pow,
     Complex.sq_norm,Complex.normSq_apply];simp [sq]
   have hltR:(((pr - mr)*(pr - mr)+(pi - mi)*(pi - mi):Int):RR) <
    ((s.r - mS:Nat):RR) ^ 2:=by
    have h1:(((pr - mr)*(pr - mr)+(pi - mi)*(pi - mi):Int):RR) <
     ((((s.r - mS:Nat):Int)*((s.r - mS:Nat):Int):Int):RR):=by exact_mod_cast hds
    have h2:((((s.r - mS:Nat):Int)*((s.r - mS:Nat):Int):Int):RR)=
     ((s.r - mS:Nat):RR) ^ 2:=by push_cast;rw [sq]
    linarith
   have hsq':dist (ptC pr pi) (ptC mr mi) ^ 2 < (((s.r - mS:Nat):RR) / (Q38:RR)) ^ 2:=by
    rw [hsq,div_pow];exact div_lt_div_of_pos_right hltR (by positivity)
   set d_:=dist (ptC pr pi) (ptC mr mi);set rad_:=((s.r - mS:Nat):RR) / (Q38:RR);have hr0:0<=rad_:=div_nonneg (Nat.cast_nonneg _) hQ.le;exact lt_of_pow_lt_pow_left₀ 2 hr0 hsq'
  have hsub:((s.r - mS:Nat):RR)=(s.r:RR) - (mS:RR):=Nat.cast_sub (Nat.le_of_lt hrS);rw [hsub] at hd_pm;linarith [dist_triangle x.1 (ptC pr pi) (ptC mr mi),
   show ((s.r:RR) - (mS:RR)) / (Q38:RR)+(mS:RR) / (Q38:RR)=(s.r:RR) / (Q38:RR) by ring]
 have hball_z:=hball_pt zr zi x_a hdz hxa_d;have hball_u:=hball_pt s.ur s.ui x_b hdu hxb_d;set L:=pLf (seg (tmC ar ai) (tmC s.br s.bi)) x_a;have hL:=plSpc (coSeg _ _) hsegU (by simpa [seg] using hxa_c)
 have hne_sph:∀ lam ∈ I01,dist (L lam).1 (ptC mr mi) ≠ (s.r:RR) / (Q38:RR):=by
  intro lam hlam hdist;have hsp:=(euRou _ _ (by exact_mod_cast (by omega:0 < s.r)) (hrouche lam hlam)).2
  set w:CC:=(Q38:CC)*((L lam).1 - ptC mr mi);have hws:w ∈ sphere (0:CC) (s.r:RR):=by
   simp only [mem_sphere,dist_zero_right,w,norm_mul,norm_natCast];rw [<- dEn,hdist];field_simp [hQ.ne']
  have hroot:(polyFt (seg (tmC ar ai) (tmC s.br s.bi) lam)).eval (L lam).1=0:=by
   simp only [polyFt,eval_sub,eval_mul,eval_C];rw [(div_eq_iff (L lam).2).mp (hL.2.2 lam hlam),sub_self]
  apply hsp w hws;rw [fScE _ _ _ _ _ hQC hTC,hsplit_C,hsplit_C,hsplit_C];have harg:((mr:CC)+(mi:CC)*I+w) / (Q38:CC)=(L lam).1:=by
   dsimp only [w,ptC];field_simp [hQC];ring
  have htarg:(((1 - lam:RR):CC)*((ar:CC)+(ai:CC)*I)+
   (lam:CC)*((s.br:CC)+(s.bi:CC)*I)) / (T16:CC)=seg (tmC ar ai) (tmC s.br s.bi) lam:=by
   simp [seg,tmC];ring
  rw [harg,htarg,hroot,mul_zero]
 have hin_ball:dist (L 1).1 (ptC mr mi) < (s.r:RR) / (Q38:RR):=by
  let df:RR->RR:=fun u => dist (L u).1 (ptC mr mi)
  have hdf:ContinuousOn df (I01):=
   continuous_dist.comp_continuousOn ((cSv.comp_continuousOn hL.1).prodMk cOc)
  have h0:df 0 < (s.r:RR) / (Q38:RR):=by simpa [df,L,hL.2.1] using hball_z
  by_contra hge;push Not at hge
  have hgt:(s.r:RR) / (Q38:RR) < df 1:=lLn hge (hne_sph 1 (by norm_num)).symm
  obtain ⟨u,hu,heq⟩:=intermediate_value_Icc (by norm_num:(0:RR)<= 1) hdf ⟨h0.le,hgt.le⟩
  exact hne_sph u hu heq
 obtain ⟨⟨_,_,hw0_u⟩,_⟩:=euRou _ _
  (by exact_mod_cast (by omega:0 < s.r)) (hrouche 1 (by norm_num))
 have hmk_w:∀ x:Dom,dist x.1 (ptC mr mi) < (s.r:RR) / (Q38:RR)-> cMap x=tmC s.br s.bi -> 
  ((Q38:CC)*(x.1 - ptC mr mi)) ∈ ball (0:CC) (s.r:RR)/\ 
  (fSc (Q38:CC) (T16:CC)
   (qC ((spI mr).1,(spI mr).2,(spI mi).1,(spI mi).2))
   (((1 - (1:RR):RR):CC)*qC ((spI ar).1,(spI ar).2,(spI ai).1,(spI ai).2)+
    ((1:RR):CC)*qC ((spI s.br).1,(spI s.br).2,(spI s.bi).1,(spI s.bi).2))).eval
   ((Q38:CC)*(x.1 - ptC mr mi))=0:=by
  intro x hxd hxc;refine ⟨?_,?_⟩
  · simp only [mem_ball,dist_zero_right,norm_mul,norm_natCast]
    rw [<- dEn];linarith [(lt_div_iff₀ hQ).mp hxd]
  · rw [fScE _ _ _ _ _ hQC hTC,hsplit_C,hsplit_C,hsplit_C]
    have harg:((mr:CC)+(mi:CC)*I+(Q38:CC)*(x.1 - ptC mr mi)) / (Q38:CC)=x.1:=by
     dsimp only [ptC];field_simp [hQC];ring
    have htarg:(((1 - (1:RR):RR):CC)*((ar:CC)+(ai:CC)*I)+
     ((1:RR):CC)*((s.br:CC)+(s.bi:CC)*I)) / (T16:CC)=tmC s.br s.bi:=by simp [tmC]
    rw [harg,htarg];simp [polyFt,(div_eq_iff x.2).mp hxc]
 have heq:=(hw0_u _ (hmk_w (L 1) hin_ball (by simpa [seg] using hL.2.2 1 (by norm_num)))).trans
  (hw0_u _ (hmk_w x_b hball_u hxb_c)).symm
 exact Subtype.ext (by linear_combination mul_left_cancel₀ hQC heq)
noncomputable def chainPath (a:CC):List StR->RR->CC
 | [] => fun _ => a
 | [s] => seg a (tmC s.br s.bi)
 | s :: s' :: rest => pCat (seg a (tmC s.br s.bi)) (chainPath (tmC s.br s.bi) (s' :: rest))
lemma chainPath_mem_convex {C:Set CC} (hC:Convex RR C) (a:CC) (ha:a ∈ C):∀ ss:List StR,(∀ s ∈ ss,tmC s.br s.bi ∈ C)->  ∀ t ∈ I01,chainPath a ss t ∈ C
 | [],_,_,_ => ha
 | [s],hall,t,ht => by
  have heq:chainPath a [s] t=(1 - t)•a+t•tmC s.br s.bi:=by simp [chainPath,seg,real_smul]
  rw [heq];exact hC ha (hall s (by simp)) (by linarith [ht.2]) ht.1 (by ring)
 | s :: s' :: rest,hall,t,ht => by
  have hs:=hall s (by simp)
  have hrest:∀ u ∈ s' :: rest,tmC u.br u.bi ∈ C:=fun u hu => hall u (by simp [hu])
  by_cases hle:t<=1 / 2
  · have heq:chainPath a (s :: s' :: rest) t=(1 - 2*t)•a+(2*t)•tmC s.br s.bi:=by
     change (if t<=1 / 2 then seg a (tmC s.br s.bi) (2*t) else _)=_;rw [if_pos hle];simp [seg,real_smul]
    rw [heq];exact hC ha hs (by linarith) (by linarith [ht.1]) (by ring)
  · simp only [chainPath,pCat,hle,↓reduceIte]
    exact chainPath_mem_convex hC (tmC s.br s.bi) hs (s' :: rest) hrest (2*t - 1)
     ⟨by linarith,by linarith [ht.2]⟩
lemma chainPath_continuousOn (a:CC):∀ ss:List StR,ContinuousOn (chainPath a ss) (I01)
 | [] => cOc
 | [_] => coSeg _ _
 | _ :: s' :: rest =>
  coCat (coSeg _ _) (chainPath_continuousOn _ (s' :: rest))
   (by cases rest <;> simp [chainPath,seg,pCat])
lemma chainPath_zero (a:CC):∀ ss:List StR,chainPath a ss 0=a
 | [] => rfl
 | [_] => by simp [chainPath,seg]
 | _ :: _ :: _ => by simp [chainPath,pCat,seg]
lemma chainPath_one (a:CC):∀ (ss:List StR) (er ei:Int),(match ss.getLast? with | none => a | some s => tmC s.br s.bi)=tmC er ei ->  chainPath a ss 1=tmC er ei
 | [],_,_,h => by simpa [chainPath] using h
 | [_],_,_,h => by simpa [chainPath,seg] using h
 | s :: s' :: rest,er,ei,h => by
  have ih:=chainPath_one (tmC s.br s.bi) (s' :: rest) er ei h;simp only [chainPath,pCat,show ¬ ((1:RR)<= 1 / 2) by norm_num,↓reduceIte]
  rwa [show (2:RR)*1 - 1=1 by norm_num]
lemma ccLift {ar ai zr zi er ei ezr ezi:Int} {ss:List StR} {C:Set CC} (hC:Convex RR C) (hCU:C⊆U) (hne:ss ≠ []) (hok:ccF B13 Q38 T16 mS ZMx TMx ar ai zr zi ss er ei ezr ezi=true) (haC:tmC ar ai ∈ C) (hssC:∀ s ∈ ss,tmC s.br s.bi ∈ C) {x_a x_e:Dom} (hxa_d:dist x_a.1 (ptC zr zi) < (mS:RR) / (Q38:RR)) (hxa_c:cMap x_a=tmC ar ai) (hxe_d:dist x_e.1 (ptC ezr ezi) < (mS:RR) / (Q38:RR)) (hxe_c:cMap x_e=tmC er ei):pLf (seg (tmC ar ai) (tmC er ei)) x_a 1=x_e:=by
 have hchain:∀ {ar ai zr zi:Int} {ss:List StR} {x_a:Dom},ss ≠ []-> 
  ccF B13 Q38 T16 mS ZMx TMx ar ai zr zi ss er ei ezr ezi=true -> 
  tmC ar ai ∈ C ->(∀ s ∈ ss,tmC s.br s.bi ∈ C)-> 
  dist x_a.1 (ptC zr zi) < (mS:RR) / (Q38:RR)-> cMap x_a=tmC ar ai -> 
  pLf (chainPath (tmC ar ai) ss) x_a 1=x_e /\ 
  (match ss.getLast? with | none => tmC ar ai | some s => tmC s.br s.bi)=tmC er ei:=by
  intro ar ai zr zi ss;induction ss generalizing ar ai zr zi with
  | nil => intro _ h;exact absurd rfl h
  | cons s rest ih =>
   intro x_a _ hok haC hssC hxa_d hxa_c;simp only [ccF,Bool.and_eq_true] at hok;rcases hok with ⟨hstep,hrest⟩
   have hpt:cpN Q38 T16 mS (spI s.ur).1 (spI s.ur).2 (spI s.ui).1 (spI s.ui).2
    (spI s.br).1 (spI s.br).2 (spI s.bi).1 (spI s.bi).2=true:=by
    unfold csF at hstep;simp only [Bool.and_eq_true] at hstep;exact hstep.2
   obtain ⟨⟨x_b,⟨hxb_d,hxb_c⟩,hxb_u⟩,_⟩:=cpUniq hpt (by norm_num [mS])
   have hsC:tmC s.br s.bi ∈ C:=hssC s (by simp)
   have hseg_U:∀ t ∈ I01,seg (tmC ar ai) (tmC s.br s.bi) t ∈ U:=
    fun t ht => hCU (by
     have heq:seg (tmC ar ai) (tmC s.br s.bi) t=(1 - t)•tmC ar ai+t•tmC s.br s.bi:=by
      simp [seg,real_smul]
     rw [heq];exact hC haC hsC (by linarith [ht.2]) ht.1 (by ring))
   have h1:=csLift hstep hseg_U hxa_d hxa_c hxb_d hxb_c;cases rest with
   | nil =>
    simp only [ccF,Bool.and_eq_true,beq_iff_eq] at hrest;rcases hrest with ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
    exact ⟨by simpa [chainPath,(hxb_u x_e ⟨hxe_d,hxe_c⟩).symm] using h1,rfl⟩
   | cons s' rest' =>
    obtain ⟨h2,hlast⟩:=ih (by simp) hrest hsC (fun u hu => hssC u (by simp [hu])) hxb_d hxb_c
    have hcat:=plCat (coSeg _ _) (chainPath_continuousOn _ (s' :: rest'))
     hseg_U (fun t ht => hCU (chainPath_mem_convex hC _ hsC _ (fun u hu => hssC u (by simp [hu])) t ht))
     (by simp [seg,chainPath_zero]) (by simpa [seg] using hxa_c)
    refine ⟨?_,hlast⟩
    change pLf (pCat (seg (tmC ar ai) (tmC s.br s.bi)) (chainPath (tmC s.br s.bi) (s' :: rest'))) x_a 1=x_e;rw [hcat,h1,h2]
 obtain ⟨hlift,hlast⟩:=hchain hne hok haC hssC hxa_d hxa_c;rw [<- hlift];have heC:tmC er ei ∈ C:=by
  rw [<- hlast];cases hgl:ss.getLast? with
  | none => exact haC
  | some s => exact hssC s (List.mem_of_getLast? hgl)
 exact plEqC hC hCU (coSeg _ _) (chainPath_continuousOn _ ss)
  (fun t ht => by
   have heq:seg (tmC ar ai) (tmC er ei) t=(1 - t)•tmC ar ai+t•tmC er ei:=by
    simp [seg,real_smul]
   rw [heq];exact hC haC heC (by linarith [ht.2]) ht.1 (by ring))
  (chainPath_mem_convex hC _ haC ss hssC)
  (by simp [seg,chainPath_zero]) (by rw [seg_one,chainPath_one _ ss er ei hlast])
  (by simpa [seg] using hxa_c)
def V0:Set CC:={z:CC | z.re < 1/\z ≠ 0}
lemma V0sU:V0⊆U:=by
 intro z hz hm;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with rfl | rfl
 · exact hz.2 rfl
 · have:=hz.1;norm_num at this
lemma nmEad {z u:CC} {c:RR} (hu:u ≠ 0) (hc:Complex.exp (I*(c:CC))=u / (‖u‖:CC)):z=(‖z‖:CC)*Complex.exp (I*((c+Complex.arg (z / u):RR):CC)):=by
 by_cases hz:z=0
 · simp [hz]
 · push_cast
   rw [mul_add,exp_add,hc];have hzu:z / u ≠ 0:=div_ne_zero hz hu;have harg:=norm_mul_exp_arg_mul_I (z / u);rw [mul_comm I];have hnu:(‖u‖:CC) ≠ 0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu);have hnz:(‖z‖:CC) ≠ 0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz);have hexp:Complex.exp ((Complex.arg (z / u):CC)*I)=(z / u) / (‖z / u‖:CC):=by
    have hn:(‖z / u‖:CC) ≠ 0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzu);exact (eq_div_iff hn).mpr (by rw [mul_comm];exact harg)
   rw [hexp,norm_div,ofReal_div];field_simp [hu,hnu,hnz]
lemma angCc {g1 g2:RR->CC} {θ₁ θ₂:RR->RR} (hc1:ContinuousOn θ₁ (I01)) (hc2:ContinuousOn θ₂ (I01)) (hjoin:θ₁ 1=θ₂ 0) (he1:∀ t ∈ I01,g1 t=(‖g1 t‖:CC)*Complex.exp (I*(θ₁ t:CC))) (he2:∀ t ∈ I01,g2 t=(‖g2 t‖:CC)*Complex.exp (I*(θ₂ t:CC))):
 let θ:RR->RR:=fun t => if t<=1 / 2 then θ₁ (2*t) else θ₂ (2*t - 1)
 ContinuousOn θ (I01)/\ θ 0=θ₁ 0 /\ θ 1=θ₂ 1 /\ 
 (∀ t ∈ I01,pCat g1 g2 t=(‖pCat g1 g2 t‖:CC)*Complex.exp (I*(θ t:CC))):=by
 refine ⟨?_,by simp,by simp;norm_num,?_⟩
 · have hunion:I01=Set.Icc 0 (1 / 2)∪Set.Icc (1 / 2) 1:=by
    ext t;simp only [Set.mem_Icc,Set.mem_union];constructor
    · intro ⟨a,b⟩;by_cases h:t<=1 / 2 <;> [exact Or.inl ⟨a,h⟩;exact Or.inr ⟨by linarith,b⟩]
    · rintro (⟨a,b⟩ | ⟨a,b⟩) <;> constructor <;> linarith
   rw [hunion];refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
   · exact (hc1.comp (f:=fun t:RR => 2*t) (by fun_prop) (fun (t:RR) (ht:t ∈ Set.Icc (0:RR) (1 / 2)) =>
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)).congr (fun t (ht:t ∈ Set.Icc (0:RR) (1 / 2)) => if_pos ht.2)
   · refine (hc2.comp (f:=fun t:RR => 2*t - 1) (by fun_prop) (fun (t:RR) (ht:t ∈ Set.Icc (1 / 2:RR) 1) =>
      ⟨by linarith [ht.1],by linarith [ht.2]⟩)).congr (fun t (ht:t ∈ Set.Icc (1 / 2:RR) 1) => ?_)
     by_cases h:t<=1 / 2
     · have ht':t=1 / 2:=le_antisymm h ht.1;subst ht';rw [if_pos (le_refl _)];norm_num [hjoin]
     · exact if_neg h
 · intro t ht
   by_cases h:t<=1 / 2
   · simp only [pCat,h,↓reduceIte];exact he1 (2*t) ⟨by linarith [ht.1],by linarith⟩
   · simp only [pCat,h,↓reduceIte];exact he2 (2*t - 1) ⟨by linarith,by linarith [ht.2]⟩
lemma angCr {γ:RR->CC} {θ:RR->RR} (c:RR) (hce:Complex.exp (I*(c:CC))=1) (hc:ContinuousOn θ (I01)) (he:∀ t ∈ I01,γ t=(‖γ t‖:CC)*Complex.exp (I*(θ t:CC))):
 let θ':RR->RR:=fun t => c - θ (1 - t)
 ContinuousOn θ' (I01)/\ θ' 0=c - θ 1 /\ θ' 1=c - θ 0 /\ 
 (∀ t ∈ I01,pCnj (pRv γ) t=(‖pCnj (pRv γ) t‖:CC)*Complex.exp (I*(θ' t:CC))):=by
 refine ⟨cOc.sub (hc.comp (f:=fun t:RR => 1 - t) (by fun_prop)
  (fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)),
  by simp,by simp,fun t ht => ?_⟩
 have hmem:1 - t ∈ I01:=⟨by linarith [ht.2],by linarith [ht.1]⟩
 simp only [pCnj,pRv,norm_star];have h:=congrArg star (he (1 - t) hmem);simp only [star_mul,star_def,conj_ofReal,<- Complex.exp_conj,map_mul,conj_I] at h;change star (γ (1 - t))=_;rw [show star (γ (1 - t))=(starRingEnd CC) (γ (1 - t)) from rfl,h];push_cast;rw [mul_sub,Complex.exp_sub,hce,one_div,<- Complex.exp_neg];simp only [mul_comm (Complex.exp _) _];congr 1;ring_nf
noncomputable def g0T:RR->CC:=
 pCat (seg (1 / 2) (1 / 2+I / 2))
  (pCat (seg (1 / 2+I / 2) (-1 / 2+I / 2)) (seg (-1 / 2+I / 2) (-1 / 2)))
noncomputable def loop0:RR->CC:=pCat g0T (pCnj (pRv g0T))
noncomputable def loop1:RR->CC:=fun t => 1 - loop0 t
lemma γ0Top_angle:∃ θ:RR->RR,ContinuousOn θ (I01)/\ θ 0=0 /\ θ 1=rpi /\  (∀ t ∈ I01,g0T t=(‖g0T t‖:CC)*Complex.exp (I*(θ t:CC))):=by
 have hcont_arg:∀ {γ:RR->CC} {u:CC},ContinuousOn γ (I01)-> 
  (∀ t ∈ I01,γ t / u ∈ slitPlane)-> 
  ContinuousOn (fun t => Complex.arg (γ t / u)) (I01):=by
  intro γ u hc hsl t ht;exact (continuousAt_arg (hsl t ht)).comp_continuousWithinAt (f:=fun x => γ x / u) ((hc t ht).div_const u)
 let θ1:RR->RR:=fun t => Complex.arg (seg (1 / 2) (1 / 2+I / 2) t)
 have hθ1c:ContinuousOn θ1 (I01):=by
  intro t ht;have hsl:seg (1 / 2) (1 / 2+I / 2) t ∈ slitPlane:=
   Or.inl (by simp [seg];ring_nf;norm_num)
  exact (continuousAt_arg hsl).comp_continuousWithinAt (coSeg _ _ t ht)
 have harg_1pI:Complex.arg (1+I)=rpi / 4:=by
  have heq:(1+I:CC)=(Real.sqrt 2:RR)*(Complex.cos ((rpi / 4:RR):CC)+Complex.sin ((rpi / 4:RR):CC)*I):=by
   rw [<- ofReal_cos,<- ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four];have hs:Real.sqrt 2*(Real.sqrt 2 / 2)=1:=by nlinarith [Real.sq_sqrt (by norm_num:(0:RR)<= 2)]
   apply Complex.ext <;> simp [hs]
  rw [heq,arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num))]
  exact Complex.arg_cos_add_sin_mul_I (⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
 have harg_1mI:Complex.arg (1 - I)= -rpi / 4:=by
  have heq:(1 - I:CC)=(Real.sqrt 2:RR)*(Complex.cos ((-rpi / 4:RR):CC)+Complex.sin ((-rpi / 4:RR):CC)*I):=by
   rw [<- ofReal_cos,<- ofReal_sin,show -rpi / 4= -(rpi / 4) by ring,
    Real.cos_neg,Real.sin_neg,Real.cos_pi_div_four,Real.sin_pi_div_four]
   have hs:Real.sqrt 2*(Real.sqrt 2 / 2)=1:=by nlinarith [Real.sq_sqrt (by norm_num:(0:RR)<= 2)]
   apply Complex.ext <;> simp [hs]
  rw [heq,arg_real_mul _ (Real.sqrt_pos.mpr (by norm_num))]
  exact Complex.arg_cos_add_sin_mul_I (⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩)
 have hθ1_0:θ1 0=0:=by
  rw [show θ1 0=Complex.arg (((1 / 2:RR):CC)) by simp [θ1,seg]]
  exact arg_ofReal_of_nonneg (by norm_num)
 have hθ1_1:θ1 1=rpi / 4:=by
  simp only [θ1,seg_one];have heq:(1 / 2+I / 2:CC)=((1 / 2:RR):CC)*(1+I):=by push_cast;ring
  rw [heq,arg_real_mul _ (by norm_num:(0:RR) < 1 / 2)]
  exact harg_1pI
 have hθ1e:∀ t ∈ I01,seg (1 / 2) (1 / 2+I / 2) t=
  (‖seg (1 / 2) (1 / 2+I / 2) t‖:CC)*Complex.exp (I*(θ1 t:CC)):=by
  intro t _;simp only [θ1];rw [mul_comm I];exact (norm_mul_exp_arg_mul_I _).symm
 let θ2:RR->RR:=fun t => rpi / 2+Complex.arg (seg (1 / 2+I / 2) (-1 / 2+I / 2) t / I)
 have hθ2c:ContinuousOn θ2 (I01):=cOc.add <|
  hcont_arg (coSeg _ _) fun t _ => Or.inl (by simp [seg,div_I];ring_nf;norm_num)
 have hθ2_0:θ2 0=rpi / 4:=by
  simp only [θ2,seg_zero,div_I];have heq:-((1 / 2+I / 2)*I:CC)=((1 / 2:RR):CC)*(1 - I):=by
   push_cast;ring_nf;rw [I_sq];ring
  rw [heq,arg_real_mul _ (by norm_num:(0:RR) < 1 / 2),harg_1mI];ring
 have hθ2_1:θ2 1=3*rpi / 4:=by
  simp only [θ2,seg_one,div_I];have heq:-((-1 / 2+I / 2)*I:CC)=((1 / 2:RR):CC)*(1+I):=by
   push_cast;ring_nf;rw [I_sq];ring
  rw [heq,arg_real_mul _ (by norm_num:(0:RR) < 1 / 2),harg_1pI];ring
 have hθ2e:∀ t ∈ I01,seg (1 / 2+I / 2) (-1 / 2+I / 2) t=
  (‖seg (1 / 2+I / 2) (-1 / 2+I / 2) t‖:CC)*Complex.exp (I*(θ2 t:CC)):=
  fun t _ => nmEad I_ne_zero (by
   rw [show I*((rpi / 2:RR):CC)=((rpi / 2:RR):CC)*I by ring,
    exp_mul_I];simp)
 let θ3:RR->RR:=fun t => rpi+Complex.arg (seg (-1 / 2+I / 2) (-1 / 2) t / (-1))
 have hθ3c:ContinuousOn θ3 (I01):=cOc.add <|
  hcont_arg (coSeg _ _) fun t _ => Or.inl (by simp [seg];ring_nf;norm_num)
 have hθ3_0:θ3 0=3*rpi / 4:=by
  simp only [θ3,seg_zero,div_neg,div_one];have heq:-(-1 / 2+I / 2:CC)=((1 / 2:RR):CC)*(1 - I):=by push_cast;ring
  rw [heq,arg_real_mul _ (by norm_num:(0:RR) < 1 / 2),harg_1mI];ring
 have hθ3_1:θ3 1=rpi:=by
  simp only [θ3,seg_one,div_neg,div_one]
  have:-(-1 / 2:CC)=(1 / 2:RR):=by push_cast;ring
  rw [this,arg_ofReal_of_nonneg (by norm_num)];ring
 have hθ3e:∀ t ∈ I01,seg (-1 / 2+I / 2) (-1 / 2) t=
  (‖seg (-1 / 2+I / 2) (-1 / 2) t‖:CC)*Complex.exp (I*(θ3 t:CC)):=
  fun t _ => nmEad (by norm_num:(-1:CC) ≠ 0) (by
   rw [mul_comm I,exp_mul_I];simp)
 obtain ⟨h23c,h23_0,h23_1,h23e⟩:=angCc hθ2c hθ3c (hθ2_1.trans hθ3_0.symm) hθ2e hθ3e;have h23_0':(if (0:RR)<= 1 / 2 then θ2 (2*0) else θ3 (2*0 - 1))=rpi / 4:=
  h23_0.trans hθ2_0
 have h23_1':(if (1:RR)<= 1 / 2 then θ2 (2*1) else θ3 (2*1 - 1))=rpi:=
  h23_1.trans hθ3_1
 obtain ⟨h123c,h123_0,h123_1,h123e⟩:=angCc hθ1c h23c (hθ1_1.trans h23_0'.symm) hθ1e h23e;exact ⟨_,h123c,h123_0.trans hθ1_0,h123_1.trans h23_1',h123e⟩
lemma l0Ang:∃ θ:RR->RR,ContinuousOn θ (I01)/\ θ 0=0 /\ θ 1=2*rpi /\  (∀ t ∈ I01,loop0 t=(‖loop0 t‖:CC)*Complex.exp (I*(θ t:CC))):=by
 obtain ⟨θ,hθc,hθ0,hθ1,hθe⟩:=γ0Top_angle;have h2pi:Complex.exp (I*((2*rpi:RR):CC))=1:=by
  rw [mul_comm I,exp_mul_I];simp
 obtain ⟨hrc,hr0,hr1,hre⟩:=angCr (2*rpi) h2pi hθc hθe;obtain ⟨hc,h0,h1,he⟩:=angCc hθc hrc (by simp [hθ1];ring) hθe hre
 exact ⟨_,hc,h0.trans hθ0,h1.trans (by simp [hθ0]),he⟩
lemma g0V0:∀ t ∈ I01,g0T t ∈ V0:=by
 intro t ht;by_cases h1:t<=1 / 2
 · simp only [g0T,pCat,h1,↓reduceIte,V0,Set.mem_ofPred_eq]
   have hre:(seg (1 / 2) (1 / 2+I / 2) (2*t)).re=1 / 2:=by simp [seg];ring
   exact ⟨by linarith,fun hz => by rw [hz] at hre;norm_num at hre⟩
 · simp only [g0T,pCat,h1,↓reduceIte]
   by_cases h2:2*t - 1<=1 / 2
   · simp only [h2,↓reduceIte,V0,Set.mem_ofPred_eq]
     have him:(seg (1 / 2+I / 2) (-1 / 2+I / 2) (2*(2*t - 1))).im=1 / 2:=by
      simp [seg];ring
     have hre:(seg (1 / 2+I / 2) (-1 / 2+I / 2) (2*(2*t - 1))).re<=1 / 2:=by
      simp [seg];nlinarith [ht.1]
     exact ⟨by linarith,fun hz => by rw [hz] at him;norm_num at him⟩
   · simp only [h2,↓reduceIte,V0,Set.mem_ofPred_eq]
     have hre:(seg (-1 / 2+I / 2) (-1 / 2) (2*(2*t - 1) - 1)).re= -1 / 2:=by
      simp [seg];ring
     exact ⟨by linarith,fun hz => by rw [hz] at hre;norm_num at hre⟩
lemma l0V0:∀ t ∈ I01,loop0 t ∈ V0:=by
 intro t ht;by_cases h:t<=1 / 2
 · simp only [loop0,pCat,h,↓reduceIte]
   exact g0V0 (2*t) ⟨by linarith [ht.1],by linarith⟩
 · simp only [loop0,pCat,h,↓reduceIte,pCnj,pRv]
   have hv:=g0V0 (1 - (2*t - 1)) ⟨by linarith [ht.2],by linarith⟩
   exact ⟨by simpa using hv.1,star_ne_zero.mpr hv.2⟩
lemma g0Co:ContinuousOn g0T (I01):=
 coCat (coSeg _ _)
  (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
  (by simp [pCat,seg])
lemma l0Co:ContinuousOn loop0 (I01):=
 coCat g0Co
  (continuous_star.comp_continuousOn (g0Co.comp
   (f:=fun t:RR => 1 - t) (by fun_prop) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩))
  (by unfold g0T pCat pCnj pRv seg;norm_num)
noncomputable def p0:CC:=(1 / 2:CC)+I
noncomputable def sl0 (w:CC) (ε:RR):RR->CC:=
 pCat (seg (1 / 2) p0)
  (pCat (seg p0 (w - (ε:CC)))
   (pCat (seg (w - (ε:CC)) (w+(ε:CC)))
    (pCat (seg (w+(ε:CC)) p0) (seg p0 (1 / 2)))))
lemma convex_seg_subset_U {a b:CC} (ha:∀ t ∈ I01,seg a b t ∈ U):Convex RR (segment RR a b)/\ segment RR a b⊆U:=by
 refine ⟨convex_segment a b,?_⟩
 rintro _ ⟨u,v,hu,hv,huv,rfl⟩
 have h:u•a+v•b=seg a b v:=by
  simp only [seg,real_smul]
  have:u=1 - v:=by linarith
  rw [this]
 rw [h];exact ha v ⟨hv,by linarith⟩
lemma seg_re_pos_U {a b:CC} (ha:0 < a.re) (hb:0 < b.re) (h1:a.re < 1) (h2:b.re < 1):∀ t ∈ I01,seg a b t ∈ U:=by
 intro t ht hm;have hre:(seg a b t).re=(1 - t)*a.re+t*b.re:=by simp [seg]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;have hpos:0 < (1 - t)*a.re+t*b.re:=by
  have h1:=mul_nonneg (sub_nonneg.mpr ht.2) ha.le;have h2:=mul_nonneg ht.1 hb.le;by_cases hz:t=0
  · subst hz;simpa using ha
  · linarith [mul_pos (lLn ht.1 (Ne.symm hz)) hb]
 have hlt1:(1 - t)*a.re+t*b.re < 1:=by
  by_cases hz:t=0
  · subst hz;simpa using h1
  · have:(1 - t)*a.re+t*b.re < (1 - t)*1+t*1:=
     add_lt_add_of_le_of_lt (mLl h1.le (sub_nonneg.mpr ht.2))
      (mul_lt_mul_of_pos_left h2 (lLn ht.1 (Ne.symm hz)))
    linarith
 rcases hm with h0 | h1'
 · rw [h0] at hre;norm_num at hre;linarith
 · rw [h1'] at hre;norm_num at hre;linarith
lemma seg_im_pos_U {a b:CC} (ha:0 < a.im) (hb:0 < b.im):∀ t ∈ I01,seg a b t ∈ U:=by
 intro t ht hm;have him:(seg a b t).im=(1 - t)*a.im+t*b.im:=by simp [seg]
 have hpos:0 < (1 - t)*a.im+t*b.im:=by
  by_cases hz:t=0
  · subst hz;simpa using ha
  · linarith [mul_nonneg (sub_nonneg.mpr ht.2) ha.le,mul_pos (lLn ht.1 (Ne.symm hz)) hb]
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h0 | h1'
 · rw [h0] at him;norm_num at him;linarith
 · rw [h1'] at him;norm_num at him;linarith
lemma seg_re_neg_U {a b:CC} (ha:a.re < 0) (hb:b.re < 0):∀ t ∈ I01,seg a b t ∈ U:=by
 intro t ht hm;have hre:(seg a b t).re=(1 - t)*a.re+t*b.re:=by simp [seg]
 have hneg:(1 - t)*a.re+t*b.re < 0:=by
  by_cases hz:t=0
  · subst hz;simpa using ha
  · have:(1 - t)*a.re+t*b.re < (1 - t)*0+t*0:=
     add_lt_add_of_le_of_lt (mLl ha.le (sub_nonneg.mpr ht.2))
      (mul_lt_mul_of_pos_left hb (lLn ht.1 (Ne.symm hz)))
    linarith
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h0 | h1'
 · rw [h0] at hre;norm_num at hre;linarith
 · rw [h1'] at hre;norm_num at hre;linarith
lemma seg_re_gt1_U {a b:CC} (ha:1 < a.re) (hb:1 < b.re):∀ t ∈ I01,seg a b t ∈ U:=by
 intro t ht hm;have hre:(seg a b t).re=(1 - t)*a.re+t*b.re:=by simp [seg]
 have hgt:1 < (1 - t)*a.re+t*b.re:=by
  by_cases hz:t=0
  · subst hz;simpa using ha
  · have:(1 - t)*1+t*1 < (1 - t)*a.re+t*b.re:=
     add_lt_add_of_le_of_lt (mLl ha.le (sub_nonneg.mpr ht.2))
      (mul_lt_mul_of_pos_left hb (lLn ht.1 (Ne.symm hz)))
    linarith
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h0 | h1'
 · rw [h0] at hre;norm_num at hre;linarith
 · rw [h1'] at hre;norm_num at hre;linarith
lemma cLSs {cr ci:Int} {p1 p2:StR->Bool}:∀ (ss:List StR),cLS cr ci p1 p2 ss=true ->  ∃ l1 l2:List StR,ss=l1++l2/\l1 ≠ []/\ l2 ≠ []/\  (∀ s ∈ l1,p1 s=true)/\(∀ s ∈ l2,p2 s=true)/\  (match l1.getLast? with | none => False | some s => s.br=cr/\s.bi=ci)
 | [],h => by simp [cLS] at h
 | s :: rest,h => by
  unfold cLS at h
  by_cases hc:(s.br==cr&&s.bi==ci)=true
  · rw [if_pos hc] at h
    simp only [Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h;simp only [Bool.and_eq_true,beq_iff_eq] at hc;refine ⟨[s],rest,rfl,by simp,h.2,by simpa using h.1.1,h.1.2,by simpa using hc⟩
  · rw [if_neg hc] at h
    simp only [Bool.and_eq_true] at h;obtain ⟨l1,l2,heq,hne1,hne2,hp1,hp2,hlast⟩:=cLSs rest h.2;refine ⟨s :: l1,l2,by simp [heq],by simp,hne2,?_,hp2,?_⟩
    · intro u hu;rcases List.mem_cons.mp hu with rfl | hm <;> [exact h.1;exact hp1 u hm]
    · have:(s :: l1).getLast?=l1.getLast?:=by
       cases l1 with | nil => exact absurd rfl hne1 | cons _ _ => rfl
      rw [this];exact hlast
lemma ccApp {b q t_ rad zM tM:Nat} {ar ai zr zi er ei ezr ezi:Int} {l1 l2:List StR} (h:ccF b q t_ rad zM tM ar ai zr zi (l1++l2) er ei ezr ezi=true):∃ mr mi uzr uzi:Int,ccF b q t_ rad zM tM ar ai zr zi l1 mr mi uzr uzi=true /\  ccF b q t_ rad zM tM mr mi uzr uzi l2 er ei ezr ezi=true /\  (match l1.getLast? with | none => ar=mr/\ai=mi | some s => s.br=mr/\s.bi=mi):=by
 induction l1 generalizing ar ai zr zi with
 | nil => exact ⟨ar,ai,zr,zi,by simp [ccF],by simpa using h,⟨rfl,rfl⟩⟩
 | cons s rest ih =>
  simp only [List.cons_append,ccF,Bool.and_eq_true] at h;obtain ⟨mr,mi,uzr,uzi,h1,h2,hlast⟩:=ih h.2;refine ⟨mr,mi,uzr,uzi,by simp [ccF,h.1,h1],h2,?_⟩
  cases rest with
  | nil =>
   simp only [ccF,Bool.and_eq_true,beq_iff_eq] at h1;simpa using ⟨h1.1.1.1,h1.1.1.2⟩
  | cons _ _ => exact hlast
lemma ccLast {b q t_ rad zM tM:Nat} {ar ai zr zi er ei ezr ezi:Int} {l:List StR} (hne:l ≠ []) (h:ccF b q t_ rad zM tM ar ai zr zi l er ei ezr ezi=true):cpN q t_ rad (spI ezr).1 (spI ezr).2 (spI ezi).1 (spI ezi).2 (spI er).1 (spI er).2 (spI ei).1 (spI ei).2=true:=by
 induction l generalizing ar ai zr zi with
 | nil => exact absurd rfl hne
 | cons s rest ih =>
  simp only [ccF,Bool.and_eq_true] at h;cases rest with
  | nil =>
   simp only [ccF,Bool.and_eq_true,beq_iff_eq] at h;rcases h with ⟨hstep,⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩⟩
   unfold csF at hstep;simp only [Bool.and_eq_true] at hstep;exact hstep.2
  | cons _ _ => exact ih (by simp) h.2
lemma mCcL {b q t_ rad zM tM:Nat} {ar ai er ei:Int} {xs:List (Int×Int×Int×Int×List StR)} (h:cclF b q t_ rad zM tM ar ai er ei xs=true) {item:Int×Int×Int×Int×List StR} (hm:item ∈ xs):ccF b q t_ rad zM tM ar ai item.1 item.2.1 item.2.2.2.2 er ei item.2.2.1 item.2.2.2.1=true:=by
 induction xs with
 | nil => cases hm
 | cons x rest ih =>
  simp only [cclF,Bool.and_eq_true] at h;rcases List.mem_cons.mp hm with rfl | hrest
  · exact h.1
  · exact ih h.2 hrest
lemma mCfP {q t_ rad zM:Nat} {ar ai:Int} {pts:List (Int×Int)} (h:cfPts q t_ rad zM ar ai pts=true) {i:Nat} (hi:i < pts.length):
 let p:=pts.getD i (0,0)
 cpN q t_ rad (spI p.1).1 (spI p.1).2 (spI p.2).1 (spI p.2).2 (spI ar).1 (spI ar).2 (spI ai).1 (spI ai).2=true:=by
 induction pts generalizing i with
 | nil => simp at hi
 | cons x rest ih =>
  simp only [cfPts,Bool.and_eq_true] at h;cases i with
  | zero => simpa using h.1.2
  | succ i =>
   simp only [List.length_cons] at hi;simpa using ih h.2 (by omega)
lemma pSepC {mD:Int} {pts:List (Int×Int)} (h:checkSep mD pts=true) {i j:Nat} (hi:i < pts.length) (hj:j < pts.length) (hij:i ≠ j):
 let p:=pts.getD i (0,0);let q:=pts.getD j (0,0)
 (p.1 - q.1)*(p.1 - q.1)+(p.2 - q.2)*(p.2 - q.2) > mD:=by
 have haux:∀ (xs:List (Int×Int)),checkSep mD xs=true -> 
  ∀ (i j:Nat),i < xs.length->j < xs.length->i < j -> 
   ((xs.getD i (0,0)).1 - (xs.getD j (0,0)).1)*((xs.getD i (0,0)).1 - (xs.getD j (0,0)).1)+
   ((xs.getD i (0,0)).2 - (xs.getD j (0,0)).2)*((xs.getD i (0,0)).2 - (xs.getD j (0,0)).2) > mD:=by
  intro xs;induction xs with
  | nil => intro _ _ _ h1;simp at h1
  | cons x rest ih =>
   intro hs i j hi hj hlt;simp only [checkSep,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hs;cases i with
   | zero =>
    cases j with
    | zero => omega
    | succ j =>
     simp only [List.length_cons] at hj;have hm:rest.getD j (0,0) ∈ rest:=by
      rw [List.getD_eq_getElem _ _ (by omega)];exact List.getElem_mem _
     simpa using hs.1 _ hm
   | succ i =>
    cases j with
    | zero => omega
    | succ j =>
     simp only [List.length_cons] at hi hj;simpa using ih hs.2 i j (by omega) (by omega) (by omega)
 rcases lt_or_gt_of_ne hij with hlt | hgt
 · exact haux pts h i j hi hj hlt
 · have:=haux pts h j i hj hi hgt
   dsimp only;linarith
noncomputable def frR (pts:List (Int×Int)) (ar ai:Int) (i:Fin 28):Dom:=
 let p:=pts.getD i.val (0,0)
 if h:cpN Q38 T16 mS (spI p.1).1 (spI p.1).2 (spI p.2).1 (spI p.2).2
  (spI ar).1 (spI ar).2 (spI ai).1 (spI ai).2=true then
  Classical.choose (cpUniq h (by norm_num [mS])).1
 else
  ⟨0,by simp [polyB,polyH]⟩
lemma frSp {pts:List (Int×Int)} {ar ai:Int} {i:Fin 28} (h:cpN Q38 T16 mS (spI (pts.getD i.val (0,0)).1).1 (spI (pts.getD i.val (0,0)).1).2 (spI (pts.getD i.val (0,0)).2).1 (spI (pts.getD i.val (0,0)).2).2 (spI ar).1 (spI ar).2 (spI ai).1 (spI ai).2=true):dist (frR pts ar ai i).1 (ptC (pts.getD i.val (0,0)).1 (pts.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (frR pts ar ai i)=tmC ar ai:=by simp only [frR,h,↓reduceDIte];exact (Classical.choose_spec (cpUniq h (by norm_num [mS])).1).1
lemma frInj {pts:List (Int×Int)} {ar ai:Int} (hpts:cfPts Q38 T16 mS ZMx ar ai pts=true) (hsep:checkSep (4*mS*mS) pts=true) (hlen:pts.length=28):Function.Injective (frR pts ar ai):=by
 intro i j hij;by_contra hne;have hpi:=mCfP hpts (by omega:i.val < pts.length)
 have hpj:=mCfP hpts (by omega:j.val < pts.length)
 have hdi:=(frSp (i:=i) hpi).1;have hdj:=(frSp (i:=j) hpj).1;rw [hij] at hdi;have htri:=dist_triangle_left
  (ptC (pts.getD i.val (0,0)).1 (pts.getD i.val (0,0)).2)
  (ptC (pts.getD j.val (0,0)).1 (pts.getD j.val (0,0)).2)
  (frR pts ar ai j).1
 have hlt:dist (ptC (pts.getD i.val (0,0)).1 (pts.getD i.val (0,0)).2)
  (ptC (pts.getD j.val (0,0)).1 (pts.getD j.val (0,0)).2) < 2*((mS:RR) / (Q38:RR)):=by
  linarith
 have hsep_ij:=pSepC hsep (by omega:i.val < pts.length)
  (by omega:j.val < pts.length) (fun he => hne (Fin.ext he))
 have hQ:(0:RR) < (Q38:RR):=by norm_num [Q38]
 set p:=pts.getD i.val (0,0);set q:=pts.getD j.val (0,0);have hsq:dist (ptC p.1 p.2) (ptC q.1 q.2) ^ 2=
  (((p.1 - q.1)*(p.1 - q.1)+(p.2 - q.2)*(p.2 - q.2):Int):RR) / (Q38:RR) ^ 2:=by
  rw [dEn,ptC,ptC,<- sub_div,norm_div,norm_natCast,div_pow,
   Complex.sq_norm,Complex.normSq_apply];simp [sq]
 have hgtR:((4*mS*mS:Int):RR) <
  (((p.1 - q.1)*(p.1 - q.1)+(p.2 - q.2)*(p.2 - q.2):Int):RR):=by exact_mod_cast hsep_ij
 have hsq_gt:(2*((mS:RR) / (Q38:RR))) ^ 2 < dist (ptC p.1 p.2) (ptC q.1 q.2) ^ 2:=by
  rw [hsq,show (2*((mS:RR) / (Q38:RR))) ^ 2=(4*(mS:RR)*(mS:RR)) / (Q38:RR) ^ 2 by ring]
  have hnum:4*(mS:RR)*(mS:RR) < (((p.1 - q.1)*(p.1 - q.1)+(p.2 - q.2)*(p.2 - q.2):Int):RR):=by
   have:((4*mS*mS:Int):RR)=4*(mS:RR)*(mS:RR):=by push_cast;ring
   linarith
  exact div_lt_div_of_pos_right hnum (by positivity)
 exact not_lt_of_gt (lt_of_pow_lt_pow_left₀ 2 dist_nonneg hsq_gt) hlt
lemma frCnj {pts:List (Int×Int)} {perm:List Nat} {ar:Int} (hpts:cfPts Q38 T16 mS ZMx ar 0 pts=true) (hconj:cCj pts perm=true) (i:Fin 28):
 let j:Fin 28:=⟨perm.getD i.val 0,by
  simp only [cCj,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hconj;have h:=hconj.2 i.val (List.mem_range.mpr i.2);have hlt:perm.getD i.val 28 < 28:=h.1.1.1;have hlen:i.val < perm.length:=by rw [hconj.1.2];exact i.2
  rwa [List.getD_eq_getElem _ _ hlen] at hlt ⊢⟩
 dCnj (frR pts ar 0 i)=frR pts ar 0 j:=by
 intro j;simp only [cCj,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hconj;have hplen:pts.length=28:=hconj.1.1;have hci:=hconj.2 i.val (List.mem_range.mpr i.2);have hml:i.val < perm.length:=by rw [hconj.1.2];exact i.2
 have hj_eq:j.val=perm.getD i.val 28:=by
  simp only [j,List.getD_eq_getElem _ _ hml]
 have hp_eq:(pts.getD j.val (1,1)).1=(pts.getD i.val (0,0)).1 /\ 
  (pts.getD j.val (1,1)).2= -(pts.getD i.val (0,0)).2:=by
  rw [hj_eq];exact ⟨hci.1.2,hci.2⟩
 have hpi:=mCfP hpts (by omega:i.val < pts.length)
 have hpj:=mCfP hpts (by omega:j.val < pts.length)
 have hdi:=frSp (i:=i) hpi;have hget_eq:pts.getD j.val (0,0)=pts.getD j.val (1,1):=by
  rw [List.getD_eq_getElem _ _ (by omega:j.val < pts.length),
   List.getD_eq_getElem _ _ (by omega:j.val < pts.length)]
 have hpt_conj:star (ptC (pts.getD i.val (0,0)).1 (pts.getD i.val (0,0)).2)=
  ptC (pts.getD j.val (0,0)).1 (pts.getD j.val (0,0)).2:=by
  rw [hget_eq];simp only [ptC,hp_eq.1,hp_eq.2,star_div₀,star_add,star_mul',
   star_def,map_natCast,map_intCast,conj_I,Int.cast_neg]
  ring
 have hd_conj:dist (dCnj (frR pts ar 0 i)).1
  (ptC (pts.getD j.val (0,0)).1 (pts.getD j.val (0,0)).2) < (mS:RR) / (Q38:RR):=by
  rw [<- hpt_conj];have hnorm:dist (dCnj (frR pts ar 0 i)).1
   (star (ptC (pts.getD i.val (0,0)).1 (pts.getD i.val (0,0)).2))=
   dist (frR pts ar 0 i).1
   (ptC (pts.getD i.val (0,0)).1 (pts.getD i.val (0,0)).2):=by
   rw [dEn,dEn];show ‖star _ - star _‖=_;rw [<- star_sub,norm_star]
  rw [hnorm];exact hdi.1
 have hc_conj:cMap (dCnj (frR pts ar 0 i))=tmC ar 0:=by
  rw [cMdC,hdi.2];simp [tmC]
 have huniq:=(cpUniq hpj (by norm_num [mS])).1
 obtain ⟨x0,_,hx0_u⟩:=huniq;have h1:=hx0_u (dCnj (frR pts ar 0 i)) ⟨hd_conj,hc_conj⟩;have h2:=hx0_u (frR pts ar 0 j) (frSp (i:=j) hpj);exact h1.trans h2.symm
def ray0:Set CC:={w:CC | w.im<=0/\2*w.re=w.im}
def ray1:Set CC:={w:CC | w.im<=0/\2*(w.re - 1)= -w.im}
def O:Set CC:=(ray0∪ray1)ᶜ
lemma opO:IsOpen O:=
 isOpen_compl_iff.mpr ((isClosed_le continuous_im c_c).inter
  (isClosed_eq (c_c.mul continuous_re) continuous_im)
  |>.union ((isClosed_le continuous_im c_c).inter
   (isClosed_eq (c_c.mul (continuous_re.sub c_c))
    continuous_im.neg)))
lemma rlO {x:RR} (h0:x ≠ 0) (h1:x ≠ 1):(x:CC) ∈ O:=by
 intro hm;rcases hm with ⟨_,hr⟩ | ⟨_,hr⟩
 · simp at hr;exact h0 hr
 · simp at hr;exact h1 (by linarith)
lemma ipO {w:CC} (h:0 < w.im):w ∈ O:=by intro hm;rcases hm with ⟨h0,_⟩ | ⟨h1,_⟩ <;> linarith
lemma OsU:O⊆U:=by
 intro w hw hm;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with rfl | rfl
 · exact hw (Or.inl ⟨by simp,by simp⟩)
 · exact hw (Or.inr ⟨by simp,by simp⟩)
lemma p0O:p0 ∈ O:=ipO (by simp [p0])
lemma scO:StarConvex RR p0 O:=by
 intro w hw a b ha hb hab hmem;have hre:(a•p0+b•w).re=a*(1 / 2)+b*w.re:=by simp [p0,real_smul]
 have him:(a•p0+b•w).im=a+b*w.im:=by simp [p0,real_smul]
 rcases hmem with ⟨h1,h2⟩ | ⟨h1,h2⟩
 · rw [him] at h1;rw [hre,him] at h2
   have hbw:b*(2*w.re - w.im)=0:=by linarith
   rcases eq_or_lt_of_le hb with rfl | hbp
   · simp at hab;subst hab;linarith
   · have heq:2*w.re=w.im:=by nlinarith
     have hpos:0 < w.im:=by by_contra hle;exact hw (Or.inl ⟨by linarith,heq⟩)
     nlinarith
 · rw [him] at h1;rw [hre,him] at h2
   have hbw:b*(2*(w.re - 1)+w.im)=0:=by linarith
   rcases eq_or_lt_of_le hb with rfl | hbp
   · simp at hab;subst hab;linarith
   · have heq:2*(w.re - 1)= -w.im:=by nlinarith
     have hpos:0 < w.im:=by by_contra hle;exact hw (Or.inr ⟨by linarith,heq⟩)
     nlinarith
lemma pfRbd {t x:CC} (h:(polyFt t).eval x=0):‖x‖ <= 2000000000000+2000000000000*‖t‖:=by
 by_contra hgt
 push Not at hgt
 have hnorm_gt:1 <= ‖x‖:=by linarith [nNn t]
 have hx20:20 <= ‖x‖:=by linarith [nNn t]
 have hB:‖(polyB CC).eval x‖ <= 262144*5 ^ 9*‖x‖ ^ 27:=by
  have hH:‖(polyH CC).eval x‖ <= 5*‖x‖ ^ 3:=by
   simp only [polyH,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C];have t1:=norm_sub_le (x ^ 3+3*x ^ 2) 3;have t2:=norm_add_le (x ^ 3) (3*x ^ 2);simp only [norm_pow,norm_mul,Complex.norm_ofNat] at t1 t2 ⊢
   nlinarith [pow_le_pow_right₀ hnorm_gt (by norm_num:2<=3),
    pow_le_pow_right₀ hnorm_gt (by norm_num:0<=3)]
  simp only [polyB,eval_mul,eval_C,eval_pow,norm_mul,norm_pow,Complex.norm_ofNat];have hp:=pow_le_pow_left₀ (nNn _) hH 9;rw [mul_pow,<- pow_mul] at hp;norm_num at hp ⊢
  nlinarith
 have hC_lo:‖x‖ ^ 2 / 2 <= ‖(polyC CC).eval x‖:=by
  simp only [polyC,eval_add,eval_mul,eval_pow,eval_X,eval_C];have htri:‖x ^ 2‖ - ‖6*x+6‖ <= ‖x ^ 2+6*x+6‖:=by
   have:=norm_add_le (x ^ 2+6*x+6) (-(6*x+6))
   simp only [norm_neg] at this;have heq:x ^ 2+6*x+6+ -(6*x+6)=x ^ 2:=by ring
   rw [heq] at this;linarith
  have h2:=norm_add_le (6*x) 6;simp only [norm_pow,norm_mul,Complex.norm_ofNat] at htri h2;nlinarith
 have hl_lo:2*‖x‖ <= ‖(3:CC)*x+4‖:=by
  have htri:‖(3:CC)*x‖ - ‖(4:CC)‖ <= ‖(3:CC)*x+4‖:=by
   have:=norm_add_le ((3:CC)*x+4) (-(4:CC))
   simp only [add_neg_cancel_right,norm_neg] at this;linarith
  simp only [norm_mul,Complex.norm_ofNat] at htri;linarith
 have hA:(729*2 / 2 ^ 12:RR)*‖x‖ ^ 28 <= ‖(polyA CC).eval x‖:=by
  simp only [polyA,eval_mul,eval_C,eval_pow,norm_mul,norm_pow,Complex.norm_ofNat];have hCp:=pow_le_pow_left₀ (by positivity) hC_lo 12
  have h1:729*(‖x‖ ^ 2 / 2) ^ 12*‖x‖ ^ 3*(2*‖x‖)<= 
   729*‖(polyC CC).eval x‖ ^ 12*‖x‖ ^ 3*‖3*x+4‖:=by gcongr
  calc (729*2 / 2 ^ 12:RR)*‖x‖ ^ 28
   =729*(‖x‖ ^ 2 / 2) ^ 12*‖x‖ ^ 3*(2*‖x‖):=by ring
   _<=729*‖(polyC CC).eval x‖ ^ 12*‖x‖ ^ 3*‖3*x+4‖:=h1
   _=_:=by simp only [eval_X,eval_add,eval_mul,eval_C];norm_num
 have heq:(polyA CC).eval x=t*(polyB CC).eval x:=by
  simp only [polyFt,eval_sub,eval_mul,eval_C,sub_eq_zero] at h;exact h
 rw [heq,norm_mul] at hA;have hpos:0 < ‖x‖ ^ 27:=by positivity
 rw [show ‖x‖ ^ 28=‖x‖*‖x‖ ^ 27 by ring] at hA
 have hmul:(729*2 / 2 ^ 12:RR)*‖x‖ <= 262144*5 ^ 9*‖t‖:=by nlinarith [nNn t]
 norm_num at hmul;linarith [nNn t]
lemma orbit_sep {v:Fin 28->CC} (hv:Function.Injective v) {τ₁ τ₂:Equiv.Perm (Fin 28)} (h:∀ I:MvQ,(∀ g ∈ M,MvPolynomial.rename g I=I)->  MvPolynomial.aeval (v∘τ₁) I=MvPolynomial.aeval (v∘τ₂) I):∃ m ∈ M,τ₁=τ₂*m:=by
 classical
 have hN:∀ N:ℕ,∃ m ∈ M,
  ∑ j:Fin 28,((N:CC) ^ j.val)*v (τ₁ j)=
  ∑ j:Fin 28,((N:CC) ^ j.val)*v (τ₂ (m j)):=by
  intro N;let L:MvQ:=
   ∑ j:Fin 28,MvPolynomial.C ((N:ℚ) ^ j.val)*MvPolynomial.X j
  let Q:Polynomial (MvQ):=
   ∏ m:M,(Polynomial.X - Polynomial.C (MvPolynomial.rename m.1 L))
  have hcoeff:∀ k:ℕ,∀ g ∈ M,MvPolynomial.rename g (Q.coeff k)=Q.coeff k:=by
   intro k g hg;have hmap:Q.map (MvPolynomial.rename g).toRingHom=Q:=by
    simp only [Q,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C];have hcomp:∀ m:M,
     MvPolynomial.rename g (MvPolynomial.rename m.1 L)=
     MvPolynomial.rename (g*m.1) L:=fun m => by
     rw [MvPolynomial.rename_rename];rfl
    simp_rw [AlgHom.toRingHom_eq_coe,RingHom.coe_coe,hcomp];exact Fintype.prod_equiv (Equiv.mulLeft (⟨g,hg⟩:M)) _ _ fun _ => rfl
   have:=congrArg (fun p => p.coeff k) hmap
   simpa [Polynomial.coeff_map] using this
  let ev1:CC:=MvPolynomial.aeval (v∘τ₁) L;have heval_eq:(Q.map (MvPolynomial.aeval (v∘τ₁)).toRingHom).eval ev1=
   (Q.map (MvPolynomial.aeval (v∘τ₂)).toRingHom).eval ev1:=by
   rw [Polynomial.eval_map,Polynomial.eval_map,
    Polynomial.eval₂_eq_sum_range' _ (lt_of_le_of_lt le_rfl (Nat.lt_succ_self Q.natDegree)),
    Polynomial.eval₂_eq_sum_range' _ (lt_of_le_of_lt le_rfl (Nat.lt_succ_self Q.natDegree))]
   refine Finset.sum_congr rfl fun k _ => ?_
   congr 1;exact h (Q.coeff k) (hcoeff k)
  have hzero1:(Q.map (MvPolynomial.aeval (v∘τ₁)).toRingHom).eval ev1=0:=by
   simp only [Q,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    Polynomial.eval_prod]
   refine Finset.prod_eq_zero (Finset.mem_univ (1:M)) ?_
   simp only [eval_sub,eval_X,eval_C,
    OneMemClass.coe_one,
    show MvPolynomial.rename (1:Equiv.Perm (Fin 28)) L=L from MvPolynomial.rename_id_apply L]
   exact sub_self ev1
  rw [hzero1] at heval_eq;have hzero2:∏ m:M,(ev1 - MvPolynomial.aeval (v∘τ₂) (MvPolynomial.rename m.1 L))=0:=by
   have h1:=heval_eq.symm;simp only [Q,Polynomial.map_prod,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,
    Polynomial.eval_prod,eval_sub,eval_X,eval_C]
    at h1
   exact h1
  rcases Finset.prod_eq_zero_iff.mp hzero2 with ⟨m,_,hm⟩
  refine ⟨m.1,m.2,?_⟩
  simpa [ev1,L,MvPolynomial.aeval_rename,Function.comp_def] using sub_eq_zero.mp hm
 choose f hfM hfeq using hN
 let S:Finset ℕ:=Finset.range (28*Fintype.card M+1);have hfib:∃ m:M,28 <=(S.filter fun N => (⟨f N,hfM N⟩:M)=m).card:=by
  by_contra hlt;push Not at hlt
  have hsum:S.card=∑ m:M,(S.filter fun N => (⟨f N,hfM N⟩:M)=m).card:=by
   rw [<- Finset.card_biUnion]
   · congr 1;ext N;simp [S]
   · intro a _ b _ hab;refine Finset.disjoint_left.mpr fun N hNa hNb => hab ?_
     exact (Finset.mem_filter.mp hNa).2.symm.trans (Finset.mem_filter.mp hNb).2
  have hle:∑ m:M,(S.filter fun N => (⟨f N,hfM N⟩:M)=m).card <= ∑ _m:M,27:=
   Finset.sum_le_sum fun m _ => by have:=hlt m;omega
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,S,Finset.card_range] at hsum hle;have hpos:0 < Fintype.card M:=Fintype.card_pos_iff.mpr ⟨1⟩;omega
 obtain ⟨m,hm_card⟩:=hfib;let P:Polynomial CC:=∑ j:Fin 28,Polynomial.C (v (τ₁ j) - v (τ₂ (m.1 j)))*Polynomial.X ^ j.val;have hP_deg:P.natDegree < 28:=by
  calc P.natDegree<=Finset.univ.sup (fun j:Fin 28 =>
   (Polynomial.C (v (τ₁ j) - v (τ₂ (m.1 j)))*Polynomial.X ^ j.val).natDegree):=
   Polynomial.natDegree_sum_le _ _
   _<=27:=Finset.sup_le fun j _ => by
    calc (Polynomial.C _*Polynomial.X ^ j.val).natDegree
      <=(Polynomial.C _).natDegree+(Polynomial.X ^ j.val).natDegree:=Polynomial.natDegree_mul_le
     _<=0+j.val:=by simp
     _<=27:=by omega
   _ < 28:=by norm_num
 have hP_zero:P=0:=by
  by_contra hne
  have hroots:((S.filter fun N => (⟨f N,hfM N⟩:M)=m).image (fun N:ℕ => (N:CC)))⊆
   P.roots.toFinset:=by
   intro z hz;rcases Finset.mem_image.mp hz with ⟨N,hN_mem,rfl⟩
   have hfm:f N=m.1:=congrArg Subtype.val (Finset.mem_filter.mp hN_mem).2;refine Multiset.mem_toFinset.mpr ((mem_roots hne).mpr ?_);change P.eval (N:CC)=0;simp only [P,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
   have:=hfeq N;rw [hfm] at this
   calc ∑ j:Fin 28,v (τ₁ j)*(N:CC) ^ j.val
    =∑ j:Fin 28,(N:CC) ^ j.val*v (τ₁ j):=Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _=∑ j:Fin 28,(N:CC) ^ j.val*v (τ₂ (m.1 j)):=this
    _=∑ j:Fin 28,v (τ₂ (m.1 j))*(N:CC) ^ j.val:=Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hle:=Finset.card_le_card hroots;rw [Finset.card_image_of_injective _ Nat.cast_injective] at hle;have hrc:P.roots.toFinset.card<=P.natDegree:=
   (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
  omega
 refine ⟨m.1,m.2,?_⟩
 ext i;have hc:P.coeff i.val=0:=by rw [hP_zero];simp
 simp only [P,finsetSum_coeff,coeff_C_mul_X_pow] at hc;have hval:v (τ₁ i) - v (τ₂ (m.1 i))=0:=by
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hji;simp [show i.val ≠ j.val from fun h => hji (Fin.ext h.symm)]
  · intro h;exact absurd (Finset.mem_univ i) h
 exact congrArg Fin.val (hv (sub_eq_zero.mp hval))
lemma entPg {G:CC->CC} {d:ℕ} {K:RR} (hK:0<=K) (hG:Differentiable CC G) (hgrowth:∀ w:CC,‖G w‖ <= K*(1+‖w‖) ^ d):∃ P:CC[X],P.natDegree<=d /\ ∀ w:CC,G w=P.eval w:=by
 have hderiv_zero:∀ w:CC,iteratedDeriv (d+1) G w=0:=by
  intro w;refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_)
  rw [zero_add];let C0:RR:=(Nat.factorial (d+1):RR)*K*(3:RR) ^ d;let R:RR:=max (max 1 ‖w‖) (C0 / ε+1);have hR1:1<=R:=le_trans (le_max_left 1 ‖w‖) (le_max_left _ _);have hRw:‖w‖ <= R:=le_trans (le_max_right 1 ‖w‖) (le_max_left _ _);have hRC:C0 / ε <= R:=by linarith [le_max_right (max 1 ‖w‖) (C0 / ε+1)]
  have hRpos:0 < R:=by linarith
  have hM:∀ z ∈ sphere w R,‖G z‖ <= K*(1+2*R) ^ d:=by
   intro z hz;have hnz:‖z‖ <= 2*R:=by
    have:=mem_sphere.mp hz
    rw [dEn] at this
    have:=norm_add_le (z - w) w
    simp only [sub_add_cancel] at this;linarith
   exact (hgrowth z).trans (by gcongr)
  have hbound:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
   (n:=d+1) hRpos hG.diffContOnCl hM
  have hstep:(Nat.factorial (d+1):RR)*(K*(1+2*R) ^ d) / R ^ (d+1)<= C0 / R:=by
   rw [div_le_div_iff₀ (by positivity) hRpos]
   have hp:(1+2*R) ^ d <=(3*R) ^ d:=by gcongr;linarith
   rw [mul_pow] at hp
   calc (Nat.factorial (d+1):RR)*(K*(1+2*R) ^ d)*R
     <=(Nat.factorial (d+1):RR)*(K*((3:RR) ^ d*R ^ d))*R:=by gcongr
    _=C0*R ^ (d+1):=by simp only [C0,pow_succ];ring
  have hC0R:C0 / R <= ε:=by
   rw [div_le_iff₀ hRpos];linarith [(div_le_iff₀ hε).mp hRC]
  linarith
 have hind:∀ (n:ℕ) (f:CC->CC),Differentiable CC f -> 
  (∀ w:CC,iteratedDeriv (n+1) f w=0)-> 
  ∃ P:CC[X],P.natDegree<=n /\ ∀ w:CC,f w=P.eval w:=by
  intro n;induction n with
  | zero =>
   intro f hf hz;have h0:∀ w,deriv f w=0:=fun w => by simpa [iteratedDeriv_one] using hz w
   have hc:∀ w,f w=f 0:=fun w => is_const_of_deriv_eq_zero hf h0 w 0
   exact ⟨Polynomial.C (f 0),by simp,fun w => by simp [hc w]⟩
  | succ n ih =>
   intro f hf hz;have hfd:Differentiable CC (deriv f):=
    differentiableOn_univ.mp (hf.differentiableOn.deriv isOpen_univ)
   have hz':∀ w,iteratedDeriv (n+1) (deriv f) w=0:=fun w => by
    rw [<- iteratedDeriv_succ'];exact hz w
   obtain ⟨Q,hQdeg,hQeq⟩:=ih (deriv f) hfd hz';let P:CC[X]:=Polynomial.C (f 0)+∑ k ∈ Finset.range (Q.natDegree+1),
    Polynomial.C (Q.coeff k / ((k+1:ℕ):CC))*Polynomial.X ^ (k+1)
   have hpd:P.derivative=Q:=by
    simp only [P,derivative_add,derivative_C,zero_add,derivative_sum,derivative_C_mul,
     derivative_X_pow,Nat.add_one_sub_one]
    have hterm:∀ k ∈ Finset.range (Q.natDegree+1),
     C (Q.coeff k / ((k+1:ℕ):CC))*(C ((k+1:ℕ):CC)*X ^ k)=C (Q.coeff k)*X ^ k:=by
     intro k _;rw [<- mul_assoc,<- map_mul,div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]
    rw [Finset.sum_congr rfl (fun k hk => by simpa [map_natCast] using hterm k hk)]
    exact (Polynomial.as_sum_range_C_mul_X_pow Q).symm
   have hPderiv:∀ w:CC,deriv (fun z => f z - P.eval z) w=0:=fun w => by
    have hd1:HasDerivAt f (deriv f w) w:=(hf w).hasDerivAt;have hd2:HasDerivAt (fun z => P.eval z) (P.derivative.eval w) w:=P.hasDerivAt w
    have hsub:deriv (fun z => f z - P.eval z) w=deriv f w - P.derivative.eval w:=(hd1.sub hd2).deriv
    rw [hsub,hpd,hQeq w,sub_self]
   have hconst:∀ w,f w - P.eval w=f 0 - P.eval 0:=fun w =>
    is_const_of_deriv_eq_zero (hf.sub P.differentiable) hPderiv w 0
   have hP0:P.eval 0=f 0:=by simp [P,eval_finsetSum]
   refine ⟨P,?_,fun w => by have:=hconst w;rw [hP0,sub_self] at this;exact sub_eq_zero.mp this⟩
   refine (Polynomial.natDegree_add_le _ _).trans ?_
   simp only [Polynomial.natDegree_C,zero_max];refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
   have hkle:k<=Q.natDegree:=by have:=Finset.mem_range.mp hk;omega
   exact (Polynomial.natDegree_mul_le).trans (by simp;omega)
 exact hind d G hG hderiv_zero
lemma angHm (f:CC->CC) (hf:Continuous f) (hfU:∀ z ∈ V0,f z ∈ U) {g1 g2:RR->CC} {θ₁ θ₂:RR->RR} {x₀:Dom} (hc1:ContinuousOn g1 (I01)) (hc2:ContinuousOn g2 (I01)) (ht1:ContinuousOn θ₁ (I01)) (ht2:ContinuousOn θ₂ (I01)) (hV1:∀ t ∈ I01,g1 t ∈ V0) (hV2:∀ t ∈ I01,g2 t ∈ V0) (h01:g1 0=1 / 2) (h11:g1 1=1 / 2) (h02:g2 0=1 / 2) (h12:g2 1=1 / 2) (ha10:θ₁ 0=0) (ha11:θ₁ 1=2*rpi) (ha20:θ₂ 0=0) (ha21:θ₂ 1=2*rpi) (heq1:∀ t ∈ I01,g1 t=(‖g1 t‖:CC)*Complex.exp (I*(θ₁ t:CC))) (heq2:∀ t ∈ I01,g2 t=(‖g2 t‖:CC)*Complex.exp (I*(θ₂ t:CC))) (hx₀:cMap x₀=f (1 / 2)):pLf (f∘g1) x₀ 1=pLf (f∘g2) x₀ 1:=by
 let std:RR->CC:=fun t => (1 / 2:CC)*Complex.exp (I*((2*rpi*t:RR):CC))
 have hdeform:∀ (γ:RR->CC) (θ:RR->RR),
  ContinuousOn γ (I01)-> ContinuousOn θ (I01)-> 
  (∀ t ∈ I01,γ t ∈ V0)-> 
  γ 0=1 / 2 -> γ 1=1 / 2 -> θ 0=0 -> θ 1=2*rpi -> 
  (∀ t ∈ I01,γ t=(‖γ t‖:CC)*Complex.exp (I*(θ t:CC)))-> 
  pLf (f∘γ) x₀ 1=pLf (f∘std) x₀ 1:=by
  intro γ θ hc ht hV h0 h1 hθ0 hθ1 heq;let H1:RR×RR->CC:=fun p =>
   f ((((1 - p.2)*‖γ p.1‖+p.2*(1 / 2):RR):CC)*Complex.exp (I*(θ p.1:CC)))
  have hH1c:ContinuousOn H1 (I01×ˢ I01):=by
   have hnc:ContinuousOn (fun p:RR×RR => ‖γ p.1‖) (I01×ˢ I01):=
    continuous_norm.comp_continuousOn (hc.comp continuousOn_fst fun _ hp => hp.1)
   have htc:ContinuousOn (fun p:RR×RR => θ p.1) (I01×ˢ I01):=
    ht.comp continuousOn_fst fun _ hp => hp.1
   have hrad:ContinuousOn (fun p:RR×RR => ((1 - p.2)*‖γ p.1‖+p.2*(1 / 2):RR)) (I01×ˢ I01):=
    ((cOc.sub continuousOn_snd).mul hnc).add (continuousOn_snd.mul cOc)
   exact hf.comp_continuousOn ((continuous_ofReal.comp_continuousOn hrad).mul
    (continuous_exp.comp_continuousOn (cOc.mul
     (continuous_ofReal.comp_continuousOn htc))))
  have hH1U:∀ t ∈ I01,∀ s ∈ I01,H1 (t,s) ∈ U:=by
   intro t ht_ s hs;refine hfU _ ⟨?_,?_⟩
   · have hpos:0 < ‖γ t‖:=norm_pos_iff.mpr (hV t ht_).2
     have hcos:(Complex.exp (I*(θ t:CC))).re=Real.cos (θ t):=by
      rw [mul_comm,exp_mul_I,<- ofReal_cos,<- ofReal_sin];simp only [add_re,mul_re,I_re,I_im,ofReal_re,ofReal_im];ring
     have hre_γ:(γ t).re=‖γ t‖*Real.cos (θ t):=by
      have:=congrArg Complex.re (heq t ht_)
      rw [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,hcos] at this;exact this
     have hrad0:0 <=(1 - s)*‖γ t‖+s*(1 / 2):=add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hpos.le) (by linarith [hs.1])
     simp only [mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,hcos];by_cases hle:‖γ t‖ <= 1 / 2
     · have hrad_le:(1 - s)*‖γ t‖+s*(1 / 2)<= 1 / 2:=by
        linarith [mLl hle (sub_nonneg.mpr hs.2)]
       have hc1:Real.cos (θ t)<= 1:=Real.cos_le_one _;nlinarith [mLl hc1 hrad0]
     · push Not at hle
       have hγre:‖γ t‖*Real.cos (θ t) < 1:=by rw [<- hre_γ];exact (hV t ht_).1
       by_cases hcp:0<=Real.cos (θ t)
       · have hrad_le:(1 - s)*‖γ t‖+s*(1 / 2)<= ‖γ t‖:=by
          linarith [mLl hle.le hs.1]
         exact lt_of_le_of_lt (mLr hrad_le hcp) hγre
       · push Not at hcp
         have hrad_pos:0 < (1 - s)*‖γ t‖+s*(1 / 2):=by
          by_cases hz:s=0
          · subst hz;simpa using hpos
          · linarith [mul_nonneg (sub_nonneg.mpr hs.2) hpos.le,mul_pos (lLn hs.1 (Ne.symm hz)) (by norm_num:(0:RR) < 1 / 2)]
         linarith [mul_neg_of_pos_of_neg hrad_pos hcp]
   · have hpos:0 < ‖γ t‖:=norm_pos_iff.mpr (hV t ht_).2
     have hrad:0 < (1 - s)*‖γ t‖+s*(1 / 2):=by
      by_cases hz:s=0
      · subst hz;simpa using hpos
      · linarith [mul_nonneg (sub_nonneg.mpr hs.2) hpos.le,mul_pos (lLn hs.1 (Ne.symm hz)) (by norm_num:(0:RR) < 1 / 2)]
     exact mul_ne_zero (ofReal_ne_zero.mpr hrad.ne') (exp_ne_zero _)
  have hstep1:=hlEnd hH1c hH1U
   (fun s _ => by
    show H1 (0,s)=f (1 / 2)
    dsimp only [H1];rw [h0,hθ0,ofReal_zero,mul_zero,exp_zero,mul_one];congr 1;push_cast;norm_num;ring)
   (fun s _ => by
    show H1 (1,s)=f (1 / 2)
    dsimp only [H1];rw [h1,hθ1];have hexp:Complex.exp (I*((2*rpi:RR):CC))=1:=by
     rw [mul_comm,exp_mul_I];simp
    have hnorm:‖(1 / 2:CC)‖=1 / 2:=by norm_num
    rw [hnorm,hexp,mul_one];congr 1;push_cast;ring)
   hx₀
  let H2:RR×RR->CC:=fun p =>
   f ((1 / 2:CC)*Complex.exp (I*((((1 - p.2)*θ p.1+p.2*(2*rpi*p.1)):RR):CC)))
  have hH2c:ContinuousOn H2 (I01×ˢ I01):=by
   have htc:ContinuousOn (fun p:RR×RR => θ p.1) (I01×ˢ I01):=
    ht.comp continuousOn_fst fun _ hp => hp.1
   have ha:ContinuousOn (fun p:RR×RR => ((1 - p.2)*θ p.1+p.2*(2*rpi*p.1):RR)) (I01×ˢ I01):=
    ((cOc.sub continuousOn_snd).mul htc).add
     (continuousOn_snd.mul (cOc.mul continuousOn_fst))
   exact hf.comp_continuousOn (cOc.mul
    (continuous_exp.comp_continuousOn (cOc.mul
     (continuous_ofReal.comp_continuousOn ha))))
  have hH2U:∀ t ∈ I01,∀ s ∈ I01,H2 (t,s) ∈ U:=by
   intro t _ s _;refine hfU _ ⟨?_,mul_ne_zero (by norm_num) (exp_ne_zero _)⟩
   have hre:((1 / 2:CC)*Complex.exp (I*((((1 - s)*θ t+s*(2*rpi*t)):RR):CC))).re=
    (1 / 2)*Real.cos ((1 - s)*θ t+s*(2*rpi*t)):=by
    rw [mul_comm I,exp_mul_I,<- ofReal_cos,<- ofReal_sin];simp only [mul_re,add_re,ofReal_re,ofReal_im,I_re,I_im];norm_num
   rw [hre];linarith [Real.cos_le_one ((1 - s)*θ t+s*(2*rpi*t))]
  have hstep2:=hlEnd hH2c hH2U
   (fun s _ => by simp [H2,hθ0])
   (fun s _ => by
    simp only [H2,hθ1,mul_one]
    have:(1 - s)*(2*rpi)+s*(2*rpi)=2*rpi:=by ring
    rw [this,mul_comm I,show ((2*rpi:RR):CC)*I=2*rpi*I by push_cast;ring,exp_two_pi_mul_I,mul_one])
   hx₀
  have h2l:pLf (fun t => H1 (t,0)) x₀ 1=pLf (f∘γ) x₀ 1:=by
   have hL:=plSpc (hf.comp_continuousOn hc) (fun t ht_ => hfU _ (hV t ht_)) (by rw [Function.comp_apply,h0,hx₀])
   exact (plUnq
    (hH1c.comp (cOi.prodMk cOc) fun t ht_ => ⟨ht_,by norm_num⟩)
    (fun t ht_ => hH1U t ht_ 0 (by norm_num))
    (by rw [hx₀];simp [H1,h0,hθ0])
    hL.1 hL.2.1 (fun t ht_ => by rw [hL.2.2 t ht_];simp [H1,<- heq t ht_])
    (by norm_num:(1:RR) ∈ I01)).symm
  have h2r:(fun t => H1 (t,1))=(fun t => H2 (t,0)):=by funext t;simp [H1,H2]
  have h3r:(fun t => H2 (t,1))=f∘std:=by funext t;simp [H2,std]
  rw [<- h2l,hstep1,h2r,hstep2,h3r]
 rw [hdeform g1 θ₁ hc1 ht1 hV1 h01 h11 ha10 ha11 heq1,
  hdeform g2 θ₂ hc2 ht2 hV2 h02 h12 ha20 ha21 heq2]
lemma sl0D {s ε:RR} (hs:0 < s) (hε:0 < ε) (hε1:ε < 1 / 4) (hε2:ε < s / 2):
 let w:CC:=(s:CC)*(-(1 / 2:CC) - I)
 ContinuousOn (sl0 w ε) (I01)/\ 
 (∀ t ∈ I01,sl0 w ε t ∈ V0)/\ 
 sl0 w ε 0=1 / 2/\sl0 w ε 1=1 / 2 /\ 
 ∃ θ:RR->RR,ContinuousOn θ (I01)/\ θ 0=0 /\ θ 1=2*rpi /\ 
  (∀ t ∈ I01,sl0 w ε t=(‖sl0 w ε t‖:CC)*Complex.exp (I*(θ t:CC))):=by
 intro w;have hw_eq:w= -(s:CC)*p0:=by simp [w,p0];ring
 have hp0_ne:p0 ≠ 0:=by intro h;have:=congrArg Complex.im h;simp [p0] at this
 have hw_ne:w ≠ 0:=by rw [hw_eq];exact mul_ne_zero (neg_ne_zero.mpr (ofReal_ne_zero.mpr hs.ne')) hp0_ne
 have hinv_p0:(p0⁻¹:CC).im= -4 / 5:=by
  have:p0⁻¹=((1 / 2:CC) - I)*(4 / 5:CC):=by
   apply inv_eq_of_mul_eq_one_right;dsimp only [p0];ring_nf;rw [I_sq];norm_num
  rw [this];norm_num
 have h1_im_pos:∀ t ∈ I01,0 < t->0 < (seg p0 (w - ε) t / p0).im:=by
  intro t _ htp;have hdiv:seg p0 (w - ε) t / p0=(((1 - t - t*s:RR):CC)) - ((t*ε:RR):CC)*p0⁻¹:=by
   simp only [seg,hw_eq];push_cast;field_simp [hp0_ne];ring
  rw [hdiv];simp [hinv_p0];nlinarith
 have h2_im_neg:∀ t ∈ I01,t < 1 ->(seg (w+ε) p0 t / p0).im < 0:=by
  intro t _ htl;have hdiv:seg (w+ε) p0 t / p0=(((t - (1 - t)*s:RR):CC))+(((1 - t)*ε:RR):CC)*p0⁻¹:=by
   simp only [seg,hw_eq];push_cast;field_simp [hp0_ne];ring
  rw [hdiv];simp [hinv_p0];nlinarith
 have hmid_re_pos:∀ t ∈ I01,0 < (seg (w - ε) (w+ε) t / w).re:=by
  intro t ht;have hdiv:seg (w - ε) (w+ε) t / w=1+(((2*t - 1)*ε:RR):CC)*w⁻¹:=by
   simp only [seg];push_cast;field_simp [hw_ne];ring
  rw [hdiv];have hnorm:‖(((2*t - 1)*ε:RR):CC)*w⁻¹‖ < 1:=by
   rw [norm_mul,norm_real,Real.norm_eq_abs,norm_inv];have hnw:s <= ‖w‖:=by
    have him:=abs_im_le_norm w;have hwim:w.im= -s:=by simp [w]
    rw [hwim,abs_neg,abs_of_pos hs] at him;exact him
   have h2t:|2*t - 1| <= 1:=abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
   have habs:|(2*t - 1)*ε| < s:=by rw [abs_mul,abs_of_pos hε];nlinarith
   exact (mul_inv_lt_iff₀ (by linarith)).mpr (by linarith)
  have hr:=abs_re_le_norm ((((2*t - 1)*ε:RR):CC)*w⁻¹);simp only [add_re,one_re];linarith [(abs_le.mp hr).1]
 have hcont_slit:ContinuousOn (sl0 w ε) (I01):=
  coCat (coSeg _ _)
   (coCat (coSeg _ _)
    (coCat (coSeg _ _)
     (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
     (by simp [pCat,seg]))
    (by simp [pCat,seg]))
   (by simp [pCat,seg])
 have hre_w:w.re= -s / 2:=by simp [w];ring
 have hV_slit:∀ t ∈ I01,sl0 w ε t ∈ V0:=by
  intro t ht;refine ⟨?_,?_⟩
  · have hv_re:∀ a b:CC,a.re < 1->b.re < 1 -> ∀ u ∈ I01,(seg a b u).re < 1:=
     fun a b ha hb u hu => by
      have hr:(seg a b u).re=(1 - u)*a.re+u*b.re:=by simp [seg]
      rw [hr];by_cases hz:u=0
      · subst hz;simpa using ha
      · have:(1 - u)*a.re+u*b.re < (1 - u)*1+u*1:=
         add_lt_add_of_le_of_lt (mLl ha.le (sub_nonneg.mpr hu.2))
          (mul_lt_mul_of_pos_left hb (lLn hu.1 (Ne.symm hz)))
        linarith
    have hre_p0:p0.re < 1:=by simp [p0];norm_num
    have hre_wm:(w - ε).re < 1:=by simp [hre_w];linarith
    have hre_wp:(w+ε).re < 1:=by simp [hre_w];linarith
    have hre_h:(1 / 2:CC).re < 1:=by norm_num
    by_cases h1:t<=1 / 2
    · simp only [sl0,pCat,h1,↓reduceIte]
      exact hv_re _ _ hre_h hre_p0 _ ⟨by linarith [ht.1],by linarith⟩
    · simp only [sl0,pCat,h1,↓reduceIte]
      by_cases h2:2*t - 1<=1 / 2
      · simp only [h2,↓reduceIte];exact hv_re _ _ hre_p0 hre_wm _ ⟨by linarith,by linarith⟩
      · simp only [h2,↓reduceIte]
        by_cases h3:2*(2*t - 1) - 1<=1 / 2
        · simp only [h3,↓reduceIte];exact hv_re _ _ hre_wm hre_wp _ ⟨by linarith,by linarith⟩
        · simp only [h3,↓reduceIte]
          by_cases h4:2*(2*(2*t - 1) - 1) - 1<=1 / 2
          · simp only [h4,↓reduceIte];exact hv_re _ _ hre_wp hre_p0 _ ⟨by linarith,by linarith⟩
          · simp only [h4,↓reduceIte];exact hv_re _ _ hre_p0 hre_h _ ⟨by linarith,by linarith [ht.2]⟩
  · have hne_sp:∀ {z u:CC},z / u ∈ slitPlane->z ≠ 0:=
     fun h hz => by simp [hz,slitPlane] at h
    by_cases h1:t<=1 / 2
    · simp only [sl0,pCat,h1,↓reduceIte]
      intro hz;have:=congrArg Complex.re hz;simp [seg,p0] at this;linarith
    · simp only [sl0,pCat,h1,↓reduceIte]
      by_cases h2:2*t - 1<=1 / 2
      · simp only [h2,↓reduceIte]
        set u:=2*(2*t - 1);rcases eq_or_lt_of_le (show 0<=u by linarith) with h0 | hpos
        · rw [<- h0,seg_zero];exact hp0_ne
        · exact hne_sp (Or.inr (h1_im_pos u ⟨by linarith,by linarith⟩ hpos).ne')
      · simp only [h2,↓reduceIte]
        by_cases h3:2*(2*t - 1) - 1<=1 / 2
        · simp only [h3,↓reduceIte];exact hne_sp (Or.inl (hmid_re_pos _ ⟨by linarith,by linarith⟩))
        · simp only [h3,↓reduceIte]
          by_cases h4:2*(2*(2*t - 1) - 1) - 1<=1 / 2
          · simp only [h4,↓reduceIte]
            set u:=2*(2*(2*(2*t - 1) - 1) - 1);rcases eq_or_lt_of_le (show u<=1 by linarith) with h1u | hlt
            · rw [h1u,seg_one];exact hp0_ne
            · exact hne_sp (Or.inr (h2_im_neg u ⟨by linarith,by linarith⟩ hlt).ne)
          · simp only [h4,↓reduceIte]
            intro hz;have:=congrArg Complex.re hz;simp [seg,p0] at this;linarith
 refine ⟨hcont_slit,hV_slit,by simp [sl0,pCat,seg],by simp [sl0,pCat,seg];norm_num,?_⟩
 have hcont_arg:∀ {γ:RR->CC} {u:CC},ContinuousOn γ (I01)-> 
  (∀ t ∈ I01,γ t / u ∈ slitPlane)-> 
  ContinuousOn (fun t => Complex.arg (γ t / u)) (I01):=
  fun {γ u} hc hsl t ht => (continuousAt_arg (hsl t ht)).comp_continuousWithinAt (f:=fun x => γ x / u) ((hc t ht).div_const _)
 let θa:RR->RR:=fun t => Complex.arg (seg (1 / 2) p0 t)
 have hθac:ContinuousOn θa (I01):=fun t ht =>
  (continuousAt_arg (Or.inl (by simp [seg,p0];ring_nf;norm_num))).comp_continuousWithinAt
   (coSeg _ _ t ht)
 have hθa0:θa 0=0:=by
  rw [show θa 0=Complex.arg ((1 / 2:RR):CC) by simp [θa,seg]]
  exact arg_ofReal_of_nonneg (by norm_num)
 have hθa1:θa 1=Complex.arg p0:=by simp [θa,seg]
 have hθae:∀ t ∈ I01,seg (1 / 2) p0 t=(‖seg (1 / 2) p0 t‖:CC)*Complex.exp (I*(θa t:CC)):=
  fun t _ => by simp only [θa];rw [mul_comm I];exact (norm_mul_exp_arg_mul_I _).symm
 have hp0_exp:Complex.exp (I*(Complex.arg p0:CC))=p0 / (‖p0‖:CC):=by
  have hn:(‖p0‖:CC) ≠ 0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp0_ne);exact (eq_div_iff hn).mpr (by rw [mul_comm I,mul_comm];exact norm_mul_exp_arg_mul_I p0)
 let θb:RR->RR:=fun t => Complex.arg p0+Complex.arg (seg p0 (w - ε) t / p0)
 have hθbc:ContinuousOn θb (I01):=cOc.add <|
  hcont_arg (coSeg _ _) fun t ht => by
   rcases eq_or_lt_of_le ht.1 with rfl | htp
   · left;simp [seg,div_self hp0_ne]
   · right;exact (h1_im_pos t ht htp).ne'
 have hθb0:θb 0=Complex.arg p0:=by simp [θb,seg,div_self hp0_ne]
 have hθbe:∀ t ∈ I01,seg p0 (w - ε) t=
  (‖seg p0 (w - ε) t‖:CC)*Complex.exp (I*(θb t:CC)):=
  fun t _ => nmEad hp0_ne hp0_exp
 have hw_exp:Complex.exp (I*((Complex.arg p0+rpi:RR):CC))=w / (‖w‖:CC):=by
  push_cast;rw [mul_add,exp_add,hp0_exp,
   show I*(rpi:CC)=(rpi:CC)*I by ring,exp_mul_I]
  have hnw:‖w‖=s*‖p0‖:=by
   rw [hw_eq,norm_mul,norm_neg,norm_real,Real.norm_eq_abs,abs_of_pos hs]
  rw [hnw,hw_eq];rw [<- ofReal_cos,<- ofReal_sin];simp only [Real.cos_pi,Real.sin_pi,ofReal_neg,ofReal_one,
   ofReal_zero,zero_mul,add_zero,ofReal_mul]
  have hsC:(s:CC) ≠ 0:=ofReal_ne_zero.mpr hs.ne';have hnp0:(‖p0‖:CC) ≠ 0:=ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hp0_ne);field_simp [hsC,hnp0]
 let θc:RR->RR:=fun t => (Complex.arg p0+rpi)+Complex.arg (seg (w - ε) (w+ε) t / w)
 have hθcc:ContinuousOn θc (I01):=cOc.add <|
  hcont_arg (coSeg _ _) fun t ht => Or.inl (hmid_re_pos t ht)
 have hθce:∀ t ∈ I01,seg (w - ε) (w+ε) t=
  (‖seg (w - ε) (w+ε) t‖:CC)*Complex.exp (I*(θc t:CC)):=
  fun t _ => nmEad hw_ne hw_exp
 have hθb_c:θb 1=θc 0:=by
  simp only [θb,θc,seg_one,seg_zero];have hdiv:(w - ε) / p0= -(s:CC)*((w - ε) / w):=by
   rw [hw_eq];field_simp [hp0_ne,hs.ne']
  have him_neg:((w - ε) / w).im < 0:=by
   have:(w - ε) / w=1 - (ε:CC)*(-(s:CC)*p0)⁻¹:=by
    rw [<- hw_eq];field_simp [hw_ne]
   rw [this,show (-(s:CC)*p0)⁻¹= -((s⁻¹:RR):CC)*p0⁻¹ by push_cast;field_simp]
   simp only [sub_im,one_im,mul_im,ofReal_re,ofReal_im,add_zero,zero_mul,
    neg_mul,neg_im,neg_re,hinv_p0,zero_sub]
   have:0 < ε*(s⁻¹*(4 / 5)):=mul_pos hε (mul_pos (inv_pos.mpr hs) (by norm_num))
   linarith
  have harg_m:Complex.arg ((w - ε) / p0)=Complex.arg ((w - ε) / w)+rpi:=by
   rw [hdiv,show -(s:CC)*((w - ε) / w)=(s:CC)*(-((w - ε) / w)) by ring,
    arg_real_mul _ hs,arg_neg_eq_arg_add_pi_of_im_neg him_neg]
  rw [harg_m];ring
 let θd:RR->RR:=fun t => (Complex.arg p0+2*rpi)+Complex.arg (seg (w+ε) p0 t / p0)
 have hθdc:ContinuousOn θd (I01):=cOc.add <|
  hcont_arg (coSeg _ _) fun t ht => by
   rcases eq_or_lt_of_le ht.2 with rfl | htl
   · left;simp [seg,div_self hp0_ne]
   · right;exact (h2_im_neg t ht htl).ne
 have hθde:∀ t ∈ I01,seg (w+ε) p0 t=
  (‖seg (w+ε) p0 t‖:CC)*Complex.exp (I*(θd t:CC)):=
  fun t _ => nmEad hp0_ne (by
   push_cast;rw [mul_add,exp_add,hp0_exp,
    show I*(2*(rpi:CC))=((2*rpi:RR):CC)*I by push_cast;ring,
    exp_mul_I];simp)
 have hθc_d:θc 1=θd 0:=by
  simp only [θc,θd,seg_one,seg_zero];have hdiv:(w+ε) / p0= -(s:CC)*((w+ε) / w):=by
   rw [hw_eq];field_simp [hp0_ne,hs.ne']
  have him_pos:0 < ((w+ε) / w).im:=by
   have:(w+ε) / w=1+(ε:CC)*(-(s:CC)*p0)⁻¹:=by
    rw [<- hw_eq];field_simp [hw_ne]
   rw [this,show (-(s:CC)*p0)⁻¹= -((s⁻¹:RR):CC)*p0⁻¹ by push_cast;field_simp]
   simp only [add_im,one_im,mul_im,ofReal_re,ofReal_im,add_zero,zero_mul,
    neg_mul,neg_im,neg_re,hinv_p0,zero_add]
   have:0 < ε*(s⁻¹*(4 / 5)):=mul_pos hε (mul_pos (inv_pos.mpr hs) (by norm_num))
   linarith
  have harg_p:Complex.arg ((w+ε) / p0)=Complex.arg ((w+ε) / w) - rpi:=by
   rw [hdiv,show -(s:CC)*((w+ε) / w)=(s:CC)*(-((w+ε) / w)) by ring,
    arg_real_mul _ hs,arg_neg_eq_arg_sub_pi_of_im_pos him_pos]
  rw [harg_p];ring
 let θe:RR->RR:=fun t => 2*rpi+Complex.arg (seg p0 (1 / 2) t)
 have hθec:ContinuousOn θe (I01):=cOc.add fun t ht =>
  (continuousAt_arg (Or.inl (by simp [seg,p0];ring_nf;norm_num))).comp_continuousWithinAt
   (coSeg _ _ t ht)
 have hθee:∀ t ∈ I01,seg p0 (1 / 2) t=
  (‖seg p0 (1 / 2) t‖:CC)*Complex.exp (I*(θe t:CC)):=
  fun t _ => by
   simp only [θe];push_cast;rw [mul_add,exp_add,
    show I*(2*(rpi:CC))=2*rpi*I by ring,
    exp_two_pi_mul_I,one_mul]
   rw [mul_comm I];exact (norm_mul_exp_arg_mul_I _).symm
 have hθd_e:θd 1=θe 0:=by simp [θd,θe,seg,div_self hp0_ne];ring
 have hθe1:θe 1=2*rpi:=by
  simp only [θe,seg_one];rw [show (1 / 2:CC)=((1 / 2:RR):CC) by norm_num,arg_ofReal_of_nonneg (by norm_num),add_zero]
 obtain ⟨hde_c,hde_0,hde_1,hde_e⟩:=angCc hθdc hθec hθd_e hθde hθee;obtain ⟨hcde_c,hcde_0,hcde_1,hcde_e⟩:=angCc hθcc hde_c (hθc_d.trans hde_0.symm) hθce hde_e;obtain ⟨hbcde_c,hbcde_0,hbcde_1,hbcde_e⟩:=angCc hθbc hcde_c (hθb_c.trans hcde_0.symm) hθbe hcde_e;obtain ⟨hall_c,hall_0,hall_1,hall_e⟩:=angCc hθac hbcde_c (hθa1.trans (hθb0.symm.trans hbcde_0.symm)) hθae hbcde_e;exact ⟨_,hall_c,hall_0.trans hθa0,hall_1.trans (hbcde_1.trans (hcde_1.trans (hde_1.trans hθe1))),hall_e⟩
lemma pfMap {A B:Type*} [CommRing A] [CommRing B] (f:A→+* B) (q:A):(polyFt q).map f=polyFt (f q):=by
 have h2:f 2=2:=by simpa using map_natCast f 2
 have h3:f 3=3:=by simpa using map_natCast f 3
 have h4:f 4=4:=by simpa using map_natCast f 4
 have h6:f 6=6:=by simpa using map_natCast f 6
 simp [polyFt,polyA,polyB,polyC,polyH,h2,h3,h4,h6]
private lemma mk_hsHp : ∀ t ∈ I01, seg (1 / 2) p0 t ∈ O := fun t ht => by
 rcases eq_or_lt_of_le ht.1 with rfl | htp
 · simpa [seg] using rlO (x:=1 / 2) (by norm_num) (by norm_num)
 · exact ipO (by simp [seg,p0];linarith)

noncomputable abbrev mk_p0Root (bRt:Fin 28->Dom):Fin 28->Dom:=fun i => pLf (seg (1 / 2) p0) (bRt i) 1
noncomputable abbrev mk_zDom (bRt:Fin 28->Dom):Fin 28->CC->Dom:=fun i w => pLf (seg p0 w) (mk_p0Root bRt i) 1
noncomputable abbrev mk_z (bRt:Fin 28->Dom):Fin 28->CC->CC:=fun i w => (mk_zDom bRt i w).1
noncomputable abbrev mk_rootsAt2 (bRt:Fin 28->Dom):Fin 28->CC:=fun i => mk_z bRt i 2

private lemma mk_hp0C (bRt:Fin 28->Dom) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ i,cMap (mk_p0Root bRt i)=p0 := by
 intro i
 have hsHp := mk_hsHp
 have hs:=plSpc (coSeg _ _) (fun t ht => OsU (hsHp t ht))
  (by simpa [seg] using bRc i)
 have h1:=hs.2.2 1 (by norm_num:(1:RR) ∈ I01)
 rwa [seg_one] at h1

private lemma mk_hz_cov (bRt:Fin 28->Dom) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ i,∀ w ∈ O,cMap (mk_zDom bRt i w)=w := by
 intro i w hw
 have hp0C := mk_hp0C bRt bRc
 have hs:=plSpc (coSeg _ _)
  (fun t ht => OsU (by
   have heq:seg p0 w t=(1 - t)•p0+t•w:=by simp [seg,real_smul]
   rw [heq];exact scO hw (by linarith [ht.2]) ht.1 (by ring)))
  (by simpa [seg] using hp0C i)
 have h1:=hs.2.2 1 (by norm_num:(1:RR) ∈ I01)
 rwa [seg_one] at h1

private lemma mk_hz_root (bRt:Fin 28->Dom) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ i,∀ w ∈ O,(polyFt w).eval (mk_z bRt i w)=0 := by
 intro i w hw
 have hz_cov := mk_hz_cov bRt bRc
 have:=(div_eq_iff (mk_zDom bRt i w).2).mp (hz_cov i w hw)
 simp [polyFt,mk_z,this]

private lemma mk_hz_inj (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ w ∈ O,Function.Injective (fun i => mk_zDom bRt i w) := by
 let p0Root := mk_p0Root bRt
 let zDom := mk_zDom bRt
 have hsHp := mk_hsHp
 have hp0C := mk_hp0C bRt bRc
 intro w hw i j hij;have hback:=fun k => plSr p0 w (p0Root k)
  (fun t ht => OsU (by
   have heq:seg p0 w t=(1 - t)•p0+t•w:=by simp [seg,real_smul]
   rw [heq];exact scO hw (by linarith [ht.2]) ht.1 (by ring)))
  (hp0C k)
 have hp0_eq:p0Root i=p0Root j:=by
  have hi:=hback i;have hj:=hback j;change pLf (seg w p0) (zDom i w) 1=p0Root i at hi;change pLf (seg w p0) (zDom j w) 1=p0Root j at hj;change zDom i w=zDom j w at hij;rw [<- hi,<- hj,hij]
 have hback0:=fun k => plSr (1 / 2) p0 (bRt k)
  (fun t ht => OsU (hsHp t ht)) (bRc k)
 exact bRi ((hback0 i).symm.trans (by
  rw [show pLf (seg (1 / 2) p0) (bRt i) 1=p0Root i from rfl,hp0_eq];exact hback0 j))

private lemma mk_hz_val_inj (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ w ∈ O,Function.Injective (fun i => mk_z bRt i w) :=
 fun w hw _ _ h => mk_hz_inj bRt bRi bRc w hw (Subtype.ext h)

private lemma mk_hsDf : ∀ {W:Set CC}, IsOpen W -> W⊆U -> ∀ (φ:CC->Dom),
  ContinuousOn (fun u => (φ u).1) W ->(∀ u ∈ W,cMap (φ u)=u)-> 
  DifferentiableOn CC (fun u => (φ u).1) W := by
 intro W hWo hWU φ hcont hcov u hu;have hB:(polyB CC).eval (φ u).1 ≠ 0:=(φ u).2;have hti:(polyA CC).eval (φ u).1=u*(polyB CC).eval (φ u).1:=(div_eq_iff hB).mp (hcov u hu);have hf:HasStrictDerivAt (fun x => (polyA CC).eval x / (polyB CC).eval x)
  (((polyA CC).derivative.eval (φ u).1*(polyB CC).eval (φ u).1 -
   (polyA CC).eval (φ u).1*(polyB CC).derivative.eval (φ u).1) /
   (polyB CC).eval (φ u).1 ^ 2) (φ u).1:=
  ((polyA CC).hasStrictDerivAt _).div ((polyB CC).hasStrictDerivAt _) hB
 have hdne:((polyA CC).derivative.eval (φ u).1*(polyB CC).eval (φ u).1 -
  (polyA CC).eval (φ u).1*(polyB CC).derivative.eval (φ u).1) /
  (polyB CC).eval (φ u).1 ^ 2 ≠ 0:=by
  refine div_ne_zero ?_ (pow_ne_zero 2 hB)
  have heq:(polyA CC).derivative.eval (φ u).1*(polyB CC).eval (φ u).1 -
   (polyA CC).eval (φ u).1*(polyB CC).derivative.eval (φ u).1=
   (polyFt u).derivative.eval (φ u).1*(polyB CC).eval (φ u).1:=by
   simp only [polyFt,derivative_sub,derivative_mul,derivative_C,zero_mul,zero_add,
    eval_sub,eval_mul,eval_C,hti];ring
  rw [heq];exact mul_ne_zero (pfDne (hWU hu) (by simp [polyFt,hti])) hB
 have hca:ContinuousAt (fun v => (φ v).1) u:=(hcont u hu).continuousAt (hWo.mem_nhds hu)
 set dφ:CC:=((polyA CC).derivative.eval (φ u).1*(polyB CC).eval (φ u).1 -
  (polyA CC).eval (φ u).1*(polyB CC).derivative.eval (φ u).1) /
  (polyB CC).eval (φ u).1 ^ 2
 have hinv:=hf.to_localInverse hdne;let e:=(hf.hasStrictFDerivAt_equiv hdne).toOpenPartialHomeomorph _;have hev:(fun v => (φ v).1)=ᶠ[𝓝 u] hf.localInverse (fun x => (polyA CC).eval x / (polyB CC).eval x) dφ (φ u).1 hdne:=by
  have hsrc:=hca.eventually (e.open_source.mem_nhds
   (hf.hasStrictFDerivAt_equiv hdne).mem_toOpenPartialHomeomorph_source)
  filter_upwards [hsrc,hWo.mem_nhds hu] with v hv hvW
  have:=e.left_inv hv
  rw [show e (φ v).1=v from hcov v hvW] at this;exact this.symm
 have hinv':HasStrictDerivAt (hf.localInverse (fun x => (polyA CC).eval x / (polyB CC).eval x) dφ (φ u).1 hdne) dφ⁻¹ u:=by
  simpa only [show (polyA CC).eval (φ u).1 / (polyB CC).eval (φ u).1=u from hcov u hu] using hinv
 exact (hinv'.hasDerivAt.congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt

private lemma mk_hsmS (bRt:Fin 28->Dom) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ {w w0 u:CC} {δ:RR} {ψ:CC->Dom} {i:Fin 28},
  ContinuousOn ψ (ball w δ)->(∀ v ∈ ball w δ,cMap (ψ v)=v)-> 
  w0 ∈ O ->(∀ v ∈ segment RR w0 u,v ∈ O /\ v ∈ ball w δ)-> 
  mk_zDom bRt i w0=ψ w0->mk_zDom bRt i u=ψ u := by
 let p0Root := mk_p0Root bRt
 let zDom := mk_zDom bRt
 have hp0C := mk_hp0C bRt bRc
 have hz_cov := mk_hz_cov bRt bRc
 intro w w0 u δ ψ i hψc hψcov hw0 hseg heq0;rw [show mk_zDom bRt i u=pLf (seg p0 u) (p0Root i) 1 from rfl,
  plCsc scO OsU hw0 (fun v hv => (hseg v hv).1) (hp0C i)]
 have h1:=plUnq (coSeg w0 u)
  (fun t ht => OsU (hseg _ ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,
   by simp [seg,real_smul]⟩).1)
  (by simpa [seg] using hz_cov i w0 hw0)
  (g:=fun t => ψ (seg w0 u t))
  (hψc.comp (coSeg w0 u) fun t ht =>
   (hseg _ ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,by simp [seg,real_smul]⟩).2)
  (by simpa [seg] using heq0.symm)
  (fun t ht => hψcov _ (hseg _ ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,
   by simp [seg,real_smul]⟩).2)
  (by norm_num:(1:RR) ∈ I01)
 simpa [seg] using h1.symm

private lemma mk_hshA (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ {w:CC},w ∈ U -> 
  ∃ (δ:RR) (ψ:Fin 28->CC->Dom),0 < δ /\ ball w δ⊆U /\ 
   (∀ i,ContinuousOn (ψ i) (ball w δ))/\ 
   (∀ i,DifferentiableOn CC (fun u => (ψ i u).1) (ball w δ))/\ 
   (∀ i,∀ u ∈ ball w δ,cMap (ψ i u)=u)/\ 
   (∀ u ∈ ball w δ,Function.Injective (fun i => ψ i u))/\ 
   (∀ w0 ∈ ball w δ,w0 ∈ O -> 
    ∃ π:Equiv.Perm (Fin 28),∀ i,mk_zDom bRt i w0=ψ (π i) w0) := by
 let zDom := mk_zDom bRt
 have hsDf := @mk_hsDf
 have hz_cov := mk_hz_cov bRt bRc
 have hz_inj := mk_hz_inj bRt bRi bRc
 intro w hw
 classical
 obtain ⟨W,hwW,hWo,hWU,sh,hsh_c,hsh_cov,hsh_inj⟩:=exECn hw;obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp hWo w hwW;let ψ:Fin 28->CC->Dom:=fun i u =>
  if h:u ∈ W then sh i ⟨u,h⟩ else ⟨0,by simp [polyB,polyH]⟩
 have hψc:∀ i,ContinuousOn (ψ i) (ball w δ):=fun i => by
  rw [continuousOn_iff_continuous_domRestrict]
  have:=(hsh_c i).comp (Continuous.subtype_mk cSv (fun u:ball w δ => hball u.2))
  convert this using 1;funext u;simp [ψ,hball u.2]
 refine ⟨δ,ψ,hδ,hball.trans hWU,hψc,
  fun i => hsDf isOpen_ball (hball.trans hWU) (ψ i)
   (cSv.comp_continuousOn (hψc i)) (fun u hu => by simp [ψ,hball hu,hsh_cov]),
  fun i u hu => by simp [ψ,hball hu,hsh_cov],
  fun u hu i j hij => by simp only [ψ,hball hu,↓reduceDIte] at hij;exact hsh_inj ⟨u,hball hu⟩ hij,
  fun w0 hw0B hw0O => ?_⟩
 have hf_ex:∀ i:Fin 28,∃ k:Fin 28,ψ k w0=zDom i w0:=fun i => by
  obtain ⟨k,hk,_⟩:=exUsh hsh_cov hsh_inj ⟨w0,hball hw0B⟩ (zDom i w0) (hz_cov i w0 hw0O);exact ⟨k,by simp [ψ,hball hw0B,hk]⟩
 choose fn hfn using hf_ex
 have hfn_inj:Function.Injective fn:=fun i j hij =>
  hz_inj w0 hw0O ((hfn i).symm.trans (by rw [hij];exact hfn j))
 exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj),fun i => (hfn i).symm⟩

private lemma mk_hz_diff (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) : ∀ i,DifferentiableOn CC (mk_z bRt i) O := by
 intro i w hw
 let z := mk_z bRt
 have hshA := @mk_hshA bRt bRi bRc
 have hsmS := @mk_hsmS bRt bRc
 obtain ⟨δ,ψ,hδ,_,hψc,hψd,hψcov,_,hrIx⟩:=hshA (OsU hw);obtain ⟨π,hπ⟩:=hrIx w (mem_ball_self hδ) hw;have hev:z i=ᶠ[𝓝 w] fun u => (ψ (π i) u).1:=by
  obtain ⟨η,hη,hηsub⟩:=Metric.isOpen_iff.mp opO w hw;filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (lt_min hδ hη))] with u hu
  have hu1:u ∈ ball w δ:=mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hu) (min_le_left _ _));have hu2:u ∈ ball w η:=mem_ball.mpr (lt_of_lt_of_le (mem_ball.mp hu) (min_le_right _ _));exact congrArg Subtype.val (hsmS (hψc (π i)) (hψcov (π i)) hw
   (fun v hv => ⟨hηsub ((convex_ball w η).segment_subset (mem_ball_self hη) hu2 hv),
    (convex_ball w δ).segment_subset (mem_ball_self hδ) hu1 hv⟩) (hπ i))
 have hd:=(hψd (π i) w (mem_ball_self hδ)).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hδ));exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt

private lemma mk_hcr0 (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) (l0m:∀ i,pLf loop0 (bRt i) 1=bRt (permA i)) : ∀ {w:CC},w ∈ ray0->w ≠ 0 -> 
  ∃ (δ:RR) (ψ:Fin 28->CC->Dom),0 < δ /\ ball w δ⊆U /\ 
   (∀ u ∈ ball w δ,u.im < 0/\u.re < 0)/\ 
   (∀ i,DifferentiableOn CC (fun u => (ψ i u).1) (ball w δ))/\ 
   (∀ i,∀ u ∈ ball w δ,cMap (ψ i u)=u)/\ 
   (∀ i,∀ u ∈ ball w δ,2*u.re < u.im->mk_zDom bRt i u=ψ i u)/\ 
   (∀ i,∀ u ∈ ball w δ,u.im < 2*u.re->mk_zDom bRt (permA i) u=ψ i u) := by
 let p0Root := mk_p0Root bRt
 let zDom := mk_zDom bRt
 have hsHp := mk_hsHp
 have hp0C := mk_hp0C bRt bRc
 have hz_cov := mk_hz_cov bRt bRc
 have hsmS := @mk_hsmS bRt bRc
 have hshA := @mk_hshA bRt bRi bRc
 intro w hw hwnz;set s:RR:= -w.im;have hs_pos:0 < s:=by
  rcases lt_or_eq_of_le hw.1 with hlt | heq
  · simp [s];linarith
  · exfalso;apply hwnz;apply Complex.ext
    · simp;linarith [hw.2,heq]
    · simp [heq]
 have hw_eq:w=(s:CC)*(-(1 / 2:CC) - I):=by
  apply Complex.ext
  · simp [s];linarith [hw.2]
  · simp [s]
 obtain ⟨δ0,ψ0,hδ0,hsU0,hψ0c,hψ0d,hψ0cov,_,hrIx⟩:=hshA (w:=w) (by
  intro hm;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h0 | h1
  · exact hwnz h0
  · rw [h1] at hw;have:=hw.2;norm_num at this)
 let δ:RR:=min (min δ0 (1 / 4)) (s / 2);have hδ_pos:0 < δ:=by positivity
 have hδ_le0:δ <= δ0:=(min_le_left _ _).trans (min_le_left _ _);have hδ_14:δ <= 1 / 4:=(min_le_left _ _).trans (min_le_right _ _);have hδ_s2:δ <= s / 2:=min_le_right _ _;let ε:RR:=δ / 2;have hε_pos:0 < ε:=div_pos hδ_pos (by norm_num)
 have hwm_B:w - ε ∈ ball w δ:=by
  rw [mem_ball,dEn];simp [abs_of_pos hε_pos];dsimp only [ε];linarith
 have hwp_B:w+ε ∈ ball w δ:=by
  rw [mem_ball,dEn];simp [abs_of_pos hε_pos];dsimp only [ε];linarith
 have hLO:∀ u ∈ ball w δ,2*u.re < u.im->u ∈ O:=by
  intro u hu hlt hm;rcases hm with ⟨_,heq⟩ | ⟨h1,h2⟩
  · linarith
  · have hd:|u.re - w.re| < δ /\ |u.im - w.im| < δ:=by
     have:=mem_ball.mp hu;rw [dEn] at this
     exact ⟨lt_of_le_of_lt (by simpa using abs_re_le_norm (u - w)) this,
      lt_of_le_of_lt (by simpa using abs_im_le_norm (u - w)) this⟩
    have hwre:w.re= -s / 2:=by linarith [hw.2]
    have hwim:w.im= -s:=by simp [s]
    have:u.re < 0:=by linarith [(abs_lt.mp hd.1).2,hδ_s2]
    linarith
 have hRO:∀ u ∈ ball w δ,u.im < 2*u.re->u ∈ O:=by
  intro u hu hlt hm;rcases hm with ⟨_,heq⟩ | ⟨h1,h2⟩
  · linarith
  · have hd:|u.re - w.re| < δ /\ |u.im - w.im| < δ:=by
     have:=mem_ball.mp hu;rw [dEn] at this
     exact ⟨lt_of_le_of_lt (by simpa using abs_re_le_norm (u - w)) this,
      lt_of_le_of_lt (by simpa using abs_im_le_norm (u - w)) this⟩
    have hwre:w.re= -s / 2:=by linarith [hw.2]
    have:u.re < 0:=by linarith [(abs_lt.mp hd.1).2,hδ_s2]
    linarith
 have hwmL:2*(w - ε).re < (w - ε).im:=by simp;linarith [hw.2]
 have hwpR:(w+ε).im < 2*(w+ε).re:=by simp;linarith [hw.2]
 obtain ⟨π,hπ⟩:=hrIx (w - ε) (bSb hδ_le0 hwm_B) (hLO _ hwm_B hwmL);let ψ:Fin 28->CC->Dom:=fun i u => ψ0 (π i) u
 have hψ_left:∀ i,∀ u ∈ ball w δ,2*u.re < u.im->zDom i u=ψ i u:=fun i u hu hlt =>
  hsmS (hψ0c (π i)) (hψ0cov (π i)) (hLO _ hwm_B hwmL)
   (fun v hv => by
    have hvB:=(convex_ball w δ).segment_subset hwm_B hu hv;rcases hv with ⟨a,b,ha,hb,hab,rfl⟩
    have hvl:2*(a•(w - ε)+b•u).re < (a•(w - ε)+b•u).im:=by
     simp only [real_smul,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
      zero_mul,sub_zero,add_zero]
     by_cases hz:b=0
     · subst hz;simp at hab;subst hab;simpa using hwmL
     · linarith [mLl hwmL.le ha,mul_lt_mul_of_pos_left hlt (lLn hb (Ne.symm hz))]
    exact ⟨hLO _ hvB hvl,bSb hδ_le0 hvB⟩)
   (hπ i)
 have hψ_wp:∀ i,zDom (permA i) (w+ε)=ψ i (w+ε):=by
  intro i;obtain ⟨hcs,hVs,_,_,θs,hθsc,hθs0,hθs1,hθse⟩:=
   sl0D hs_pos hε_pos (by dsimp only [ε];linarith) (by dsimp only [ε];linarith)
  obtain ⟨θL,hθLc,hθL0,hθL1,hθLe⟩:=l0Ang;have hlEq:pLf (sl0 w ε) (bRt i) 1=bRt (permA i):=by
   rw [hw_eq];have h:=angHm id continuous_id (fun _ hz => V0sU hz)
    hcs l0Co hθsc hθLc hVs l0V0
    (by simp [sl0,pCat,seg]) (by simp [sl0,pCat,seg];norm_num)
    (by simp [loop0,g0T,pCat,seg]) (by unfold loop0 g0T pCat pCnj pRv seg;norm_num)
    hθs0 hθs1 hθL0 hθL1 hθse hθLe (by simpa using bRc i)
   simpa [Function.comp_def,hw_eq] using h.trans (l0m i)
  have hU_wm:∀ t ∈ I01,seg p0 (w - ε) t ∈ U:=fun t ht =>
   OsU (by
    have heq:seg p0 (w - ε) t=(1 - t)•p0+t•(w - ε):=by simp [seg,real_smul]
    rw [heq];exact scO (hLO _ hwm_B hwmL) (by linarith [ht.2]) ht.1 (by ring))
  have hU_wp:∀ t ∈ I01,seg (w+ε) p0 t ∈ U:=fun t ht =>
   OsU (by
    have:seg (w+ε) p0 t=t•p0+(1 - t)•(w+ε):=by simp [seg,real_smul];ring
    rw [this];exact scO (hRO _ hwp_B hwpR) ht.1 (by linarith [ht.2]) (by ring))
  have hU_mid:∀ t ∈ I01,seg (w - ε) (w+ε) t ∈ U:=fun t ht =>
   hsU0 (bSb hδ_le0 ((convex_ball w δ).segment_subset hwm_B hwp_B
    ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,by simp [seg,real_smul];ring⟩))
  have hU_p0h:∀ t ∈ I01,seg p0 (1 / 2) t ∈ U:=fun t ht =>
   OsU (by
    have heq:seg p0 (1 / 2) t=seg (1 / 2) p0 (1 - t):=by simp [seg];ring
    rw [heq];exact hsHp (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have hmLf:pLf (seg (w - ε) (w+ε)) (zDom i (w - ε)) 1=ψ i (w+ε):=by
   have h1:=plUnq (coSeg _ _) hU_mid
    (by simpa [seg] using hz_cov i _ (hLO _ hwm_B hwmL))
    (g:=fun t => ψ i (seg (w - ε) (w+ε) t))
    ((hψ0c (π i)).comp (coSeg _ _) fun t ht =>
     bSb hδ_le0 ((convex_ball w δ).segment_subset hwm_B hwp_B
      ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,by simp [seg,real_smul];ring⟩))
    (by simpa [seg] using (hπ i).symm)
    (fun t ht => hψ0cov (π i) _ (bSb hδ_le0
     ((convex_ball w δ).segment_subset hwm_B hwp_B
      ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,by simp [seg,real_smul];ring⟩)))
    (by norm_num:(1:RR) ∈ I01)
   simpa [seg] using h1.symm
  unfold sl0 at hlEq
  rw [plCat (coSeg _ _)
   (coCat (coSeg _ _)
    (coCat (coSeg _ _)
     (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
     (by simp [pCat,seg]))
    (by simp [pCat,seg]))
   (fun t ht => OsU (hsHp t ht))
   (pCmU hU_wm (pCmU hU_mid (pCmU hU_wp hU_p0h)))
   (by simp [pCat,seg]) (by rw [seg_zero];exact bRc i),
   plCat (coSeg _ _)
    (coCat (coSeg _ _)
     (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
     (by simp [pCat,seg]))
    hU_wm
    (pCmU hU_mid (pCmU hU_wp hU_p0h))
    (by simp [pCat,seg]) (by rw [seg_zero];exact hp0C i),
   plCat (coSeg _ _)
    (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
    hU_mid (pCmU hU_wp hU_p0h)
    (by simp [pCat,seg]) (by rw [seg_zero];exact hz_cov i _ (hLO _ hwm_B hwmL)),
   hmLf,
   plCat (coSeg _ _) (coSeg _ _) hU_wp hU_p0h
    (by simp [seg]) (by rw [seg_zero];exact hψ0cov (π i) _ (bSb hδ_le0 hwp_B))] at hlEq
  have hback1:=plSr p0 (1 / 2) (pLf (seg (w+ε) p0) (ψ i (w+ε)) 1)
   hU_p0h (by
    have hs:=plSpc (coSeg _ _) hU_wp
     (by rw [seg_zero];exact hψ0cov (π i) _ (bSb hδ_le0 hwp_B))
    simpa [seg] using hs.2.2 1 (by norm_num))
  rw [hlEq] at hback1;have hback2:=plSr (w+ε) p0 (ψ i (w+ε)) hU_wp
   (hψ0cov (π i) _ (bSb hδ_le0 hwp_B))
  rw [<- hback1] at hback2;exact hback2
 refine ⟨δ,ψ,hδ_pos,(bSb hδ_le0).trans hsU0,
  fun u hu => by
   have hd:=mem_ball.mp hu;rw [dEn] at hd;have hre_d:=lt_of_le_of_lt (by simpa using abs_re_le_norm (u - w)) hd
   have him_d:=lt_of_le_of_lt (by simpa using abs_im_le_norm (u - w)) hd
   exact ⟨by linarith [(abs_lt.mp him_d).2,hδ_s2],by linarith [(abs_lt.mp hre_d).2,hw.2,hδ_s2]⟩,
  fun i => (hψ0d (π i)).mono (bSb hδ_le0),
  fun i u hu => hψ0cov (π i) u (bSb hδ_le0 hu),
  hψ_left,
  fun i u hu hgt => hsmS (hψ0c (π i)) (hψ0cov (π i)) (hRO _ hwp_B hwpR)
   (fun v hv => by
    have hvB:=(convex_ball w δ).segment_subset hwp_B hu hv;rcases hv with ⟨a,b,ha,hb,hab,rfl⟩
    have hvr:(a•(w+ε)+b•u).im < 2*(a•(w+ε)+b•u).re:=by
     simp only [real_smul,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
      zero_mul,sub_zero,add_zero]
     by_cases hz:b=0
     · subst hz;simp at hab;subst hab;simpa using hwpR
     · have h1:=mLl hwpR.le ha
       have h2:=mul_lt_mul_of_pos_left hgt (lLn hb (Ne.symm hz));simp only [add_re,add_im,ofReal_re,ofReal_im,add_zero] at h1 ⊢
       linarith
    exact ⟨hRO _ hvB hvr,bSb hδ_le0 hvB⟩)
   (hψ_wp i)⟩

private lemma mk_hcr1 (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) (l1m:∀ i,pLf loop1 (bRt i) 1=bRt (permB i)) : ∀ {w:CC},w ∈ ray1->w ≠ 1 -> 
  ∃ (δ:RR) (ψ:Fin 28->CC->Dom),0 < δ /\ ball w δ⊆U /\ 
   (∀ u ∈ ball w δ,u.im < 0/\1 < u.re)/\ 
   (∀ i,DifferentiableOn CC (fun u => (ψ i u).1) (ball w δ))/\ 
   (∀ i,∀ u ∈ ball w δ,cMap (ψ i u)=u)/\ 
   (∀ i,∀ u ∈ ball w δ,2*(u.re - 1) < -u.im->mk_zDom bRt i u=ψ i u)/\ 
   (∀ i,∀ u ∈ ball w δ,-u.im < 2*(u.re - 1)-> mk_zDom bRt (permB i) u=ψ i u) := by
 let p0Root := mk_p0Root bRt
 let zDom := mk_zDom bRt
 have hsHp := mk_hsHp
 have hz_cov := mk_hz_cov bRt bRc
 have hsmS := @mk_hsmS bRt bRc
 have hshA := @mk_hshA bRt bRi bRc
 intro w hw hwn1;set s:RR:= -w.im;have hs_pos:0 < s:=by
  rcases lt_or_eq_of_le hw.1 with hlt | heq
  · simp [s];linarith
  · exfalso;apply hwn1;apply Complex.ext
    · simp;linarith [hw.2,heq]
    · simp [heq]
 have hw_eq:w=1+(s:CC)*((1 / 2:CC) - I):=by
  apply Complex.ext
  · simp [s];linarith [hw.2]
  · simp [s]
 obtain ⟨δ0,ψ0,hδ0,hsU0,hψ0c,hψ0d,hψ0cov,_,hrIx⟩:=hshA (w:=w) (by
  intro hm;simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h0 | h1
  · rw [h0] at hw;have:=hw.2;norm_num at this
  · exact hwn1 h1)
 let δ:RR:=min (min δ0 (1 / 4)) (s / 2);have hδ_pos:0 < δ:=by positivity
 have hδ_le0:δ <= δ0:=(min_le_left _ _).trans (min_le_left _ _);have hδ_14:δ <= 1 / 4:=(min_le_left _ _).trans (min_le_right _ _);have hδ_s2:δ <= s / 2:=min_le_right _ _;let ε:RR:=δ / 2;have hε_pos:0 < ε:=div_pos hδ_pos (by norm_num)
 have hwm_B:w - ε ∈ ball w δ:=by
  rw [mem_ball,dEn];simp [abs_of_pos hε_pos];dsimp only [ε];linarith
 have hwp_B:w+ε ∈ ball w δ:=by
  rw [mem_ball,dEn];simp [abs_of_pos hε_pos];dsimp only [ε];linarith
 have hLO:∀ u ∈ ball w δ,2*(u.re - 1) < -u.im->u ∈ O:=by
  intro u hu hlt hm;rcases hm with ⟨_,h2⟩ | ⟨_,h2⟩
  · have hd:=mem_ball.mp hu;rw [dEn] at hd
    have hre_d:|u.re - w.re| < δ:=lt_of_le_of_lt (by simpa using abs_re_le_norm (u - w)) hd
    have hwre:w.re=1+s / 2:=by linarith [hw.2]
    have:1 < u.re:=by linarith [(abs_lt.mp hre_d).1,hδ_s2]
    linarith
  · linarith
 have hRO:∀ u ∈ ball w δ,-u.im < 2*(u.re - 1)-> u ∈ O:=by
  intro u hu hlt hm;rcases hm with ⟨_,h2⟩ | ⟨_,h2⟩
  · have hd:=mem_ball.mp hu;rw [dEn] at hd
    have hre_d:|u.re - w.re| < δ:=lt_of_le_of_lt (by simpa using abs_re_le_norm (u - w)) hd
    have hwre:w.re=1+s / 2:=by linarith [hw.2]
    have:1 < u.re:=by linarith [(abs_lt.mp hre_d).1,hδ_s2]
    linarith
  · linarith
 have hwmL:2*((w - ε).re - 1) < -(w - ε).im:=by simp;linarith [hw.2]
 have hwpR:-(w+ε).im < 2*((w+ε).re - 1):=by simp;linarith [hw.2]
 obtain ⟨π,hπ⟩:=hrIx (w - ε) (bSb hδ_le0 hwm_B) (hLO _ hwm_B hwmL);let ψ:Fin 28->CC->Dom:=fun i u => ψ0 (π i) u
 have hψ_left:∀ i,∀ u ∈ ball w δ,2*(u.re - 1) < -u.im->zDom i u=ψ i u:=fun i u hu hlt =>
  hsmS (hψ0c (π i)) (hψ0cov (π i)) (hLO _ hwm_B hwmL)
   (fun v hv => by
    have hvB:=(convex_ball w δ).segment_subset hwm_B hu hv;rcases hv with ⟨a,b,ha,hb,hab,rfl⟩
    have hvl:2*((a•(w - ε)+b•u).re - 1) < -(a•(w - ε)+b•u).im:=by
     simp only [real_smul,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
      zero_mul,sub_zero,add_zero]
     by_cases hz:b=0
     · subst hz;simp at hab;subst hab;simpa using hwmL
     · linarith [mLl hwmL.le ha,mul_lt_mul_of_pos_left hlt (lLn hb (Ne.symm hz))]
    exact ⟨hLO _ hvB hvl,bSb hδ_le0 hvB⟩)
   (hπ i)
 have hψ_wp:∀ i,zDom (permB i) (w+ε)=ψ i (w+ε):=by
  intro i;let w0:CC:=(s:CC)*(-(1 / 2:CC) - I);obtain ⟨hcs,hVs,h0s,h1s,θs,hθsc,hθs0,hθs1,hθse⟩:=
   sl0D hs_pos hε_pos (by dsimp only [ε];linarith) (by dsimp only [ε];linarith)
  have h2pi:Complex.exp (I*((2*rpi:RR):CC))=1:=by
   rw [mul_comm I,exp_mul_I];simp
  obtain ⟨hrc,hr0,hr1,hre⟩:=angCr (2*rpi) h2pi hθsc hθse;obtain ⟨θL,hθLc,hθL0,hθL1,hθLe⟩:=l0Ang;have hfU:∀ z ∈ V0,(1 - z) ∈ U:=fun z hz hm => by
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with h0 | h1
   · have:z=1:=by linear_combination -h0
     rw [this] at hz;have:=hz.1;norm_num at this
   · have:z=0:=by linear_combination -h1
     exact hz.2 this
  have hcr_V0:∀ t ∈ I01,pCnj (pRv (sl0 w0 ε)) t ∈ V0:=fun t ht => by
   have hv:=hVs (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
   exact ⟨by simpa only [pCnj,pRv,Function.comp_apply,star_def,conj_re] using hv.1,
    star_ne_zero.mpr hv.2⟩
  have hlEq:pLf (fun t => 1 - pCnj (pRv (sl0 w0 ε)) t) (bRt i) 1=
   bRt (permB i):=by
   have h:=angHm (fun z => 1 - z) (c_c.sub continuous_id) hfU
    (continuous_star.comp_continuousOn (hcs.comp (f:=fun t:RR => 1 - t) (by fun_prop)
     fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩))
    l0Co hrc hθLc hcr_V0 l0V0
    (by show star (sl0 w0 ε (1 - 0))=1 / 2;rw [sub_zero,h1s];norm_num)
    (by show star (sl0 w0 ε (1 - 1))=1 / 2;rw [sub_self,h0s];norm_num)
    (by simp [loop0,g0T,pCat,seg]) (by unfold loop0 g0T pCat pCnj pRv seg;norm_num)
    (by rw [sub_zero,hθs1,sub_self]) (by rw [sub_self,hθs0,sub_zero])
    hθL0 hθL1 hre hθLe (by rw [bRc i];norm_num)
   have h1eq:((fun z:CC => 1 - z)∘loop0)=loop1:=rfl
   rw [h1eq] at h;exact h.trans (l1m i)
  have h1p0:1 - star p0=p0:=by apply Complex.ext <;> simp [p0];norm_num
  have h1wm:1 - star (w0+ε)=w - ε:=by apply Complex.ext <;> simp [w0,hw_eq];ring
  have h1wp:1 - star (w0 - ε)=w+ε:=by apply Complex.ext <;> simp [w0,hw_eq];ring
  have h1h:1 - star (1 / 2:CC)=1 / 2:=by norm_num
  have hU_wm:∀ t ∈ I01,seg p0 (w - ε) t ∈ U:=fun t ht =>
   OsU (by
    have heq:seg p0 (w - ε) t=(1 - t)•p0+t•(w - ε):=by simp [seg,real_smul]
    rw [heq];exact scO (hLO _ hwm_B hwmL) (by linarith [ht.2]) ht.1 (by ring))
  have hU_wp:∀ t ∈ I01,seg (w+ε) p0 t ∈ U:=fun t ht =>
   OsU (by
    have:seg (w+ε) p0 t=t•p0+(1 - t)•(w+ε):=by simp [seg,real_smul];ring
    rw [this];exact scO (hRO _ hwp_B hwpR) ht.1 (by linarith [ht.2]) (by ring))
  have hU_mid:∀ t ∈ I01,seg (w - ε) (w+ε) t ∈ U:=fun t ht =>
   hsU0 (bSb hδ_le0 ((convex_ball w δ).segment_subset hwm_B hwp_B
    ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,by simp [seg,real_smul];ring⟩))
  have hU_p0h:∀ t ∈ I01,seg p0 (1 / 2) t ∈ U:=fun t ht =>
   OsU (by
    have heq:seg p0 (1 / 2) t=seg (1 / 2) p0 (1 - t):=by simp [seg];ring
    rw [heq];exact hsHp (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
  have hRvC:∀ {a b:RR->CC} {y:Dom},
   ContinuousOn a (I01)-> ContinuousOn b (I01)-> 
   (∀ t ∈ I01,a t ∈ U)->(∀ t ∈ I01,b t ∈ U)-> 
   a 1=b 0->cMap y=b 1 -> 
   pLf (fun t => pRv (pCat a b) t) y 1=
    pLf (pRv a) (pLf (pRv b) y 1) 1:=by
   intro a b y ha hb hUa hUb hj hy;have hcat_eq:pLf (pRv (pCat a b)) y 1=
    pLf (pCat (pRv b) (pRv a)) y 1:=by
    have hrc:=(coCat ha hb hj).comp (f:=fun t:RR => 1 - t) (s:=I01)
     (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hrU:∀ t ∈ I01,pRv (pCat a b) t ∈ U:=
     fun t ht => pCmU hUa hUb (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have hLp:=plSpc
     (coCat
      (hb.comp (f:=fun t:RR => 1 - t) (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
      (ha.comp (f:=fun t:RR => 1 - t) (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
      (by simp [hj]))
     (pCmU (fun t ht => hUb (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
      (fun t ht => hUa (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩))
     (by simpa [pCat,pRv] using hy)
    exact (plUnq hrc hrU (by simp [pCat];norm_num;exact hy)
     hLp.1 hLp.2.1 (fun t ht => by
      rw [hLp.2.2 t ht];simp only [pCat,Function.comp_apply];by_cases h:t<=1 / 2
      · by_cases he:t=1 / 2
        · subst he;rw [if_pos le_rfl,if_pos (by norm_num)];norm_num;exact hj.symm
        · have hlt:t < 1 / 2:=lLn h he
          rw [if_pos h,if_neg (by linarith)];congr 1;ring
      · rw [if_neg h,if_pos (by linarith)];congr 1;ring)
     (by norm_num:(1:RR) ∈ I01)).symm
   rw [hcat_eq];exact plCat
    (hb.comp (f:=fun t:RR => 1 - t) (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    (ha.comp (f:=fun t:RR => 1 - t) (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    (fun t ht => hUb (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    (fun t ht => hUa (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    (by show b (1 - 1)=a (1 - 0);rw [sub_self,sub_zero,hj.symm])
    (by show cMap y=b (1 - 0);rw [sub_zero];exact hy)
  have hcomp_eq:(fun t => 1 - pCnj (pRv (sl0 w0 ε)) t)=
   pRv (fun t => 1 - pCnj (sl0 w0 ε) t):=by funext t;simp [pRv,pCnj]
  have hcr_cat:∀ (a b:RR->CC),
   (fun t => 1 - pCnj (pCat a b) t)=
   pCat (fun t => 1 - pCnj a t) (fun t => 1 - pCnj b t):=by
   intro a b;funext t;simp only [pCnj,pCat];split_ifs <;> rfl
  have hcr_seg:∀ (a b:CC),(fun t => 1 - pCnj (seg a b) t)=seg (1 - star a) (1 - star b):=by
   intro a b;funext t;simp [pCnj,seg];ring
  rw [hcomp_eq] at hlEq;simp only [sl0,hcr_cat,hcr_seg,h1h,h1p0,h1wm,h1wp] at hlEq;have hU_wmp:∀ t ∈ I01,seg (w+ε) (w - ε) t ∈ U:=fun t ht => by
   rw [show seg (w+ε) (w - ε) t=seg (w - ε) (w+ε) (1 - t) by simp [seg];ring]
   exact hU_mid (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hU_p0wp:∀ t ∈ I01,seg p0 (w+ε) t ∈ U:=fun t ht => by
   rw [show seg p0 (w+ε) t=seg (w+ε) p0 (1 - t) by simp [seg];ring]
   exact hU_wp (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hU_hp0:∀ t ∈ I01,seg (1 / 2) p0 t ∈ U:=fun t ht => OsU (hsHp t ht)
  have hRvS:∀ a b:CC,pRv (seg a b)=seg b a:=fun a b => by funext t;simp [pRv,seg];ring
  have hU_c_p0:∀ t ∈ I01,seg (w - ε) p0 t ∈ U:=fun t ht =>
   OsU (by
    have:seg (w - ε) p0 t=t•p0+(1 - t)•(w - ε):=by simp [seg,real_smul];ring
    rw [this];exact scO (hLO _ hwm_B hwmL) ht.1 (by linarith [ht.2]) (by ring))
  rw [hRvC (coSeg _ _)
   (coCat (coSeg _ _)
    (coCat (coSeg _ _)
     (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
     (by simp [pCat,seg]))
    (by simp [pCat,seg]))
   hU_hp0
   (pCmU hU_p0wp (pCmU hU_wmp (pCmU hU_c_p0 hU_p0h)))
   (by simp [pCat,seg]) (by rw [pCat,if_neg (by norm_num),pCat,if_neg (by norm_num),pCat,if_neg (by norm_num)];norm_num;rw [seg_one];exact bRc i),
   hRvC (coSeg _ _)
    (coCat (coSeg _ _)
     (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
     (by simp [pCat,seg]))
    hU_p0wp
    (pCmU hU_wmp (pCmU hU_c_p0 hU_p0h))
    (by simp [pCat,seg]) (by rw [pCat,if_neg (by norm_num),pCat,if_neg (by norm_num)];norm_num;rw [seg_one];exact bRc i),
   hRvC (coSeg _ _)
    (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
    hU_wmp (pCmU hU_c_p0 hU_p0h)
    (by simp [pCat,seg]) (by rw [pCat,if_neg (by norm_num)];norm_num;rw [seg_one];exact bRc i),
   hRvC (coSeg _ _) (coSeg _ _) hU_c_p0 hU_p0h
    (by simp [seg]) (by rw [seg_one];exact bRc i)] at hlEq
  simp only [hRvS] at hlEq;have hmLf:pLf (seg (w - ε) (w+ε)) (zDom i (w - ε)) 1=ψ i (w+ε):=by
   have h1:=plUnq (coSeg _ _) hU_mid
    (by rw [seg_zero];exact hz_cov i _ (hLO _ hwm_B hwmL))
    (g:=fun t => ψ i (seg (w - ε) (w+ε) t))
    ((hψ0c (π i)).comp (coSeg _ _) fun t ht =>
     bSb hδ_le0 ((convex_ball w δ).segment_subset hwm_B hwp_B
      ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,by simp [seg,real_smul];ring⟩))
    (by simpa [seg] using (hπ i).symm)
    (fun t ht => hψ0cov (π i) _ (bSb hδ_le0
     ((convex_ball w δ).segment_subset hwm_B hwp_B
      ⟨1 - t,t,by linarith [ht.2],ht.1,by ring,by simp [seg,real_smul];ring⟩)))
    (by norm_num:(1:RR) ∈ I01)
   simpa [seg] using h1.symm
  rw [show pLf (seg (1 / 2) p0) (bRt i) 1=p0Root i from rfl,
   show pLf (seg p0 (w - ε)) (p0Root i) 1=zDom i (w - ε) from rfl,
   hmLf] at hlEq
  have hback1:=plSr p0 (1 / 2) (pLf (seg (w+ε) p0) (ψ i (w+ε)) 1) hU_p0h
   (by
    have hs:=plSpc (coSeg _ _) hU_wp
     (by rw [seg_zero];exact hψ0cov (π i) _ (bSb hδ_le0 hwp_B))
    simpa [seg] using hs.2.2 1 (by norm_num))
  rw [hlEq] at hback1;have hback2:=plSr (w+ε) p0 (ψ i (w+ε)) hU_wp
   (hψ0cov (π i) _ (bSb hδ_le0 hwp_B))
  rw [<- hback1] at hback2;exact hback2
 refine ⟨δ,ψ,hδ_pos,(bSb hδ_le0).trans hsU0,
  fun u hu => by
   have hd:=mem_ball.mp hu;rw [dEn] at hd;have hre_d:=lt_of_le_of_lt (by simpa using abs_re_le_norm (u - w)) hd
   have him_d:=lt_of_le_of_lt (by simpa using abs_im_le_norm (u - w)) hd
   exact ⟨by linarith [(abs_lt.mp him_d).2,hδ_s2],by linarith [(abs_lt.mp hre_d).1,hw.2,hδ_s2]⟩,
  fun i => (hψ0d (π i)).mono (bSb hδ_le0),
  fun i u hu => hψ0cov (π i) u (bSb hδ_le0 hu),
  hψ_left,
  fun i u hu hgt => hsmS (hψ0c (π i)) (hψ0cov (π i)) (hRO _ hwp_B hwpR)
   (fun v hv => by
    have hvB:=(convex_ball w δ).segment_subset hwp_B hu hv;rcases hv with ⟨a,b,ha,hb,hab,rfl⟩
    have hvr:-(a•(w+ε)+b•u).im < 2*((a•(w+ε)+b•u).re - 1):=by
     simp only [real_smul,add_re,add_im,mul_re,mul_im,ofReal_re,ofReal_im,
      zero_mul,sub_zero,add_zero]
     by_cases hz:b=0
     · subst hz;simp at hab;subst hab;simpa using hwpR
     · have h1:=mLl hwpR.le ha
       have h2:=mul_lt_mul_of_pos_left hgt (lLn hb (Ne.symm hz));simp only [add_re,add_im,ofReal_re,ofReal_im,add_zero] at h1 ⊢
       linarith
    exact ⟨hRO _ hvB hvr,bSb hδ_le0 hvB⟩)
   (hψ_wp i)⟩

private lemma mk_hmv_eq : ∀ (I:MvQ) (v:Fin 28->CC),
  MvPolynomial.aeval v I=∑ s ∈ MvPolynomial.support I,((MvPolynomial.coeff s I:ℚ):CC)*∏ i ∈ s.support,v i ^ s i := by
 intro I v;rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq];rfl

private lemma mk_hdMv : ∀ {S:Set CC} (I:MvQ) (f:Fin 28->CC->CC),
  (∀ i,DifferentiableOn CC (f i) S)-> DifferentiableOn CC (fun v => MvPolynomial.aeval (fun i => f i v) I) S := by
 have hmv_eq := mk_hmv_eq
 intro S I f hf;refine DifferentiableOn.congr (f:=fun v => ∑ s ∈ MvPolynomial.support I,((MvPolynomial.coeff s I:ℚ):CC)*∏ i ∈ s.support,f i v ^ s i)
  (DifferentiableOn.fun_sum fun s _ => (differentiableOn_const _).mul <| by
   induction s.support using Finset.induction_on with
   | empty => simp [differentiableOn_const]
   | @insert a t ha ih =>
    simp only [Finset.prod_insert ha];exact ((hf a).pow (s a)).mul ih)
  (fun v _ => hmv_eq I _)

private lemma mk_hpInv (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) (l0m:∀ i,pLf loop0 (bRt i) 1=bRt (permA i)) (l1m:∀ i,pLf loop1 (bRt i) 1=bRt (permB i)) : ∀ I:MvQ,
  (∀ g ∈ M,MvPolynomial.rename g I=I)-> 
  ∃ P:CC[X],P.natDegree<=I.totalDegree /\ 
   ∀ w ∈ O,P.eval w=MvPolynomial.aeval (fun i => mk_z bRt i w) I := by
 let z := mk_z bRt
 have hmv_eq := mk_hmv_eq
 have hdMv := @mk_hdMv
 have hz_diff := mk_hz_diff bRt bRi bRc
 have hz_root := mk_hz_root bRt bRc
 have hcr0 := @mk_hcr0 bRt bRi bRc l0m
 have hcr1 := @mk_hcr1 bRt bRi bRc l1m
 intro I hI;let Φ:CC->CC:=fun w => MvPolynomial.aeval (fun i => z i w) I
 have hgrR:∀ (w:CC) (v:Fin 28->CC),(∀ i,(polyFt w).eval (v i)=0)-> 
  ‖MvPolynomial.aeval v I‖ <= 
   (∑ s ∈ MvPolynomial.support I,‖((MvPolynomial.coeff s I:ℚ):CC)‖)*(2000000000001:RR) ^ I.totalDegree*
    (1+‖w‖) ^ I.totalDegree:=by
  intro w v hv;rw [hmv_eq]
  calc ‖∑ s ∈ MvPolynomial.support I,((MvPolynomial.coeff s I:ℚ):CC)*∏ i ∈ s.support,v i ^ s i‖
    <= ∑ s ∈ MvPolynomial.support I,‖((MvPolynomial.coeff s I:ℚ):CC)*∏ i ∈ s.support,v i ^ s i‖:=norm_sum_le _ _
   _ <= ∑ s ∈ MvPolynomial.support I,‖((MvPolynomial.coeff s I:ℚ):CC)‖*
    ((2000000000001:RR) ^ I.totalDegree*(1+‖w‖) ^ I.totalDegree):=by
    refine Finset.sum_le_sum fun s hs => ?_
    rw [norm_mul,norm_prod];refine mLl ?_ (nNn _);have hrb:∀ i,‖v i‖ <= 2000000000001*(1+‖w‖):=fun i => by
     linarith [pfRbd (hv i),nNn w]
    calc ∏ i ∈ s.support,‖v i ^ s i‖
     =∏ i ∈ s.support,‖v i‖ ^ s i:=Finset.prod_congr rfl fun i _ => norm_pow _ _
     _ <= ∏ i ∈ s.support,(2000000000001*(1+‖w‖)) ^ s i:=
      Finset.prod_le_prod (fun _ _ => by positivity) (fun i _ => pow_le_pow_left₀ (nNn _) (hrb i) _)
     _=(2000000000001*(1+‖w‖)) ^ (∑ i ∈ s.support,s i):=Finset.prod_pow_eq_pow_sum _ _ _
     _ <=(2000000000001*(1+‖w‖)) ^ I.totalDegree:=
      pow_le_pow_right₀ (by linarith [nNn w])
       (MvPolynomial.le_totalDegree hs)
     _=(2000000000001:RR) ^ I.totalDegree*(1+‖w‖) ^ I.totalDegree:=mul_pow _ _ _
   _=_:=by rw [<- Finset.sum_mul];ring
 set K:RR:=(∑ s ∈ MvPolynomial.support I,‖((MvPolynomial.coeff s I:ℚ):CC)‖)*(2000000000001:RR) ^ I.totalDegree;have hK0:0<=K:=by positivity
 have hLEx:∀ u ∈ U,∃ (δ:RR) (g:CC->CC),0 < δ /\ ball u δ⊆U /\ 
  DifferentiableOn CC g (ball u δ)/\ 
  (∀ v ∈ ball u δ,v ∈ O -> g v=Φ v)/\ 
  (∀ v ∈ ball u δ,‖g v‖ <= K*(1+‖v‖) ^ I.totalDegree):=by
  intro u hu;by_cases huO:u ∈ O
  · obtain ⟨δ,hδ,hball⟩:=Metric.isOpen_iff.mp opO u huO
    refine ⟨δ,Φ,hδ,hball.trans OsU,hdMv I z fun i => (hz_diff i).mono hball,
     fun _ _ _ => rfl,fun v hv => hgrR v (fun i => z i v) (fun i => hz_root i v (hball hv))⟩
  · simp only [O,Set.mem_compl_iff,not_not,Set.mem_union] at huO
    rcases huO with hr0 | hr1
    · have hne0:u ≠ 0:=fun hz => hu (by simp [hz])
      obtain ⟨δ,ψ,hδ,hsubU,hball_neg,hψd,hψcov,hleft,hright⟩:=hcr0 hr0 hne0;let g:CC->CC:=fun v => MvPolynomial.aeval (fun i => (ψ i v).1) I
      refine ⟨δ,g,hδ,hsubU,hdMv I (fun i v => (ψ i v).1) hψd,?_,?_⟩
      · intro v hv hvO
        rcases lt_or_gt_of_ne (show 2*v.re ≠ v.im from fun heq =>
         hvO (Or.inl ⟨(hball_neg v hv).1.le,heq⟩)) with hlt | hgt
        · exact congrArg (fun f => MvPolynomial.aeval f I) (funext fun i => congrArg Subtype.val (hleft i v hv hlt).symm)
        · change MvPolynomial.aeval (fun i => (ψ i v).1) I=MvPolynomial.aeval (fun i => z i v) I
          have heq:(fun i => (ψ i v).1)=(fun i => z i v)∘permA:=by
           funext i;exact congrArg Subtype.val (hright i v hv hgt).symm
          rw [heq,<- MvPolynomial.aeval_rename,hI permA permA_mem_M]
      · intro v hv
        exact hgrR v (fun i => (ψ i v).1) fun i => by
         simp [polyFt,(div_eq_iff (ψ i v).2).mp (hψcov i v hv)]
    · have hne1:u ≠ 1:=fun hz => hu (by simp [hz])
      obtain ⟨δ,ψ,hδ,hsubU,hball_neg,hψd,hψcov,hleft,hright⟩:=hcr1 hr1 hne1;let g:CC->CC:=fun v => MvPolynomial.aeval (fun i => (ψ i v).1) I
      refine ⟨δ,g,hδ,hsubU,hdMv I (fun i v => (ψ i v).1) hψd,?_,?_⟩
      · intro v hv hvO
        rcases lt_or_gt_of_ne (show 2*(v.re - 1) ≠ -v.im from fun heq =>
         hvO (Or.inr ⟨(hball_neg v hv).1.le,heq⟩)) with hlt | hgt
        · exact congrArg (fun f => MvPolynomial.aeval f I) (funext fun i => congrArg Subtype.val (hleft i v hv hlt).symm)
        · change MvPolynomial.aeval (fun i => (ψ i v).1) I=MvPolynomial.aeval (fun i => z i v) I
          have heq:(fun i => (ψ i v).1)=(fun i => z i v)∘permB:=by
           funext i;exact congrArg Subtype.val (hright i v hv hgt).symm
          rw [heq,<- MvPolynomial.aeval_rename,hI permB permB_mem_M]
      · intro v hv
        exact hgrR v (fun i => (ψ i v).1) fun i => by
         simp [polyFt,(div_eq_iff (ψ i v).2).mp (hψcov i v hv)]
 have hO_neBot:∀ v:CC,(𝓝[O] v).NeBot:=fun v => by
  rw [<- mem_closure_iff_nhdsWithin_neBot];refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let x1:=v+(ε / 2:RR);by_cases h1:x1 ∈ O
  · exact ⟨x1,h1,by rw [dEn];simp [x1,abs_of_pos hε];linarith⟩
  · let x2:=v+(ε / 3:RR)
    by_cases h2:x2 ∈ O
    · exact ⟨x2,h2,by rw [dEn];simp [x2,abs_of_pos hε];linarith⟩
    · refine ⟨v+(ε / 4:RR),?_,by rw [dEn];simp [abs_of_pos hε];linarith⟩
      intro hm;simp only [O,Set.mem_compl_iff,not_not,Set.mem_union,ray0,ray1,Set.mem_ofPred_eq] at h1 h2 hm;simp only [x1,x2,add_re,add_im,ofReal_re,ofReal_im,add_zero] at h1 h2 hm;rcases h1 with ⟨_,a1⟩ | ⟨_,a1⟩ <;> rcases h2 with ⟨_,a2⟩ | ⟨_,a2⟩ <;>
       rcases hm with ⟨_,a3⟩ | ⟨_,a3⟩ <;> linarith
 let Φt:CC->CC:=fun v => limUnder (𝓝[O] v) Φ
 have hΦEq:∀ u ∈ U,∃ δ:RR,0 < δ /\ ball u δ⊆U /\ 
  DifferentiableOn CC Φt (ball u δ)/\ 
  (∀ v ∈ ball u δ,v ∈ O -> Φt v=Φ v)/\ 
  (∀ v ∈ ball u δ,‖Φt v‖ <= K*(1+‖v‖) ^ I.totalDegree):=by
  intro u hu;obtain ⟨δ,g,hδ,hsubU,hgd,hgO,hgb⟩:=hLEx u hu;have hgv:∀ v ∈ ball u δ,Φt v=g v:=fun v hv => by
   have hgc:ContinuousAt g v:=((hgd v hv).differentiableAt (isOpen_ball.mem_nhds hv)).continuousAt;have htd:Tendsto Φ (𝓝[O] v) (𝓝 (g v)):=
    (hgc.tendsto.mono_left nhdsWithin_le_nhds).congr'
     (eventually_of_mem (inter_mem_nhdsWithin O (isOpen_ball.mem_nhds hv))
      fun y hy => hgO y hy.2 hy.1)
   exact @Tendsto.limUnder_eq _ _ _ _ _ _ (hO_neBot v) _ htd
  exact ⟨δ,hδ,hsubU,hgd.congr hgv,fun v hv hvO => (hgv v hv).trans (hgO v hv hvO),
   fun v hv => by rw [hgv v hv];exact hgb v hv⟩
 have hΦDf:DifferentiableOn CC Φt U:=fun u hu => by
  obtain ⟨δ,hδ,_,hd,_,_⟩:=hΦEq u hu;exact ((hd u (mem_ball_self hδ)).differentiableAt
   (isOpen_ball.mem_nhds (mem_ball_self hδ))).differentiableWithinAt
 have hΦt_O:∀ w ∈ O,Φt w=Φ w:=fun w hw => by
  obtain ⟨δ,hδ,_,_,heq,_⟩:=hΦEq w (OsU hw);exact heq w (mem_ball_self hδ) hw
 have hΦt_bd:∀ w ∈ U,‖Φt w‖ <= K*(1+‖w‖) ^ I.totalDegree:=fun w hw => by
  obtain ⟨δ,hδ,_,_,_,hb⟩:=hΦEq w hw;exact hb w (mem_ball_self hδ)
 let G0:CC->CC:=Function.update Φt 0 (limUnder (𝓝[≠] 0) Φt);have hG0D:DifferentiableOn CC G0 ({1}ᶜ):=by
  intro w hw;by_cases hw0:w=0
  · subst hw0
    have hbdd:BddAbove (norm∘Φt '' (ball (0:CC) 1 \ {0})):=by
     refine ⟨K*(2:RR) ^ I.totalDegree,?_⟩
     rintro _ ⟨v,⟨hvB,hv0⟩,rfl⟩
     have hv1:v ≠ 1:=fun h => by subst h;simp [mem_ball] at hvB
     have hvU:v ∈ U:=fun hm => by rcases hm with h | h;exact hv0 h;exact hv1 h
     have hnv:‖v‖ <= 1:=(by simpa [mem_ball,dist_zero_right] using hvB:‖v‖ < 1).le
     exact (hΦt_bd v hvU).trans (by gcongr;linarith)
    have hdiff_s:DifferentiableOn CC Φt (ball (0:CC) 1 \ {0}):=
     hΦDf.mono fun v ⟨hvB,hv0⟩ hm => by
      rcases hm with h | h;exact hv0 h;subst h;simp [mem_ball] at hvB
    have hd:=Complex.differentiableOn_update_limUnder_of_bddAbove
     (isOpen_ball.mem_nhds (mem_ball_self (by norm_num:(0:RR) < 1))) hdiff_s hbdd
    exact ((hd 0 (mem_ball_self (by norm_num))).differentiableAt
     (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))).differentiableWithinAt
  · have hwU:w ∈ U:=fun hm => by rcases hm with h | h;exact hw0 h;exact hw h
    have hd:=(hΦDf w hwU).differentiableAt ((isOpen_compl_iff.mpr (Set.toFinite _).isClosed).mem_nhds hwU);have hev:G0=ᶠ[𝓝 w] Φt:=eventually_of_mem (isOpen_compl_singleton.mem_nhds hw0)
     fun v hv => Function.update_of_ne hv _ _
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
 have hG0B:∀ w:CC,w ≠ 1 -> ‖G0 w‖ <= K*(1+‖w‖) ^ I.totalDegree:=by
  intro w hw1;by_cases hw0:w=0
  · subst hw0
    have hc:ContinuousAt G0 0:=((hG0D 0 (by norm_num)).differentiableAt (isOpen_compl_singleton.mem_nhds (by norm_num))).continuousAt
    have h1:Tendsto (fun v => ‖G0 v‖) (𝓝[≠] (0:CC)) (𝓝 ‖G0 0‖):=
     hc.norm.tendsto.mono_left (nhdsWithin_le_nhds (s:=({0}ᶜ:Set CC)))
    have h2:Tendsto (fun v:CC => K*(1+‖v‖) ^ I.totalDegree) (𝓝[≠] (0:CC)) (𝓝 (K*(1+‖(0:CC)‖) ^ I.totalDegree)):=
     ((c_c.mul ((c_c.add continuous_norm).pow _)).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=({0}ᶜ:Set CC)))
    exact le_of_tendsto_of_tendsto h1 h2
     (eventually_of_mem (inter_mem_nhdsWithin ({0}ᶜ:Set CC) (isOpen_compl_singleton.mem_nhds (by norm_num:(0:CC) ≠ 1)))
      fun v ⟨hv0,hv1⟩ => by
       dsimp only [G0];rw [Function.update_of_ne hv0];exact hΦt_bd v (fun hm => by rcases hm with h | h;exact hv0 h;exact hv1 h))
  · dsimp only [G0];rw [Function.update_of_ne hw0]
    exact hΦt_bd w (fun hm => by rcases hm with h | h;exact hw0 h;exact hw1 h)
 let G:CC->CC:=Function.update G0 1 (limUnder (𝓝[≠] 1) G0);have hGD:Differentiable CC G:=fun w => by
  by_cases hw1:w=1
  · subst hw1
    have hbdd:BddAbove (norm∘G0 '' (ball (1:CC) 1 \ {1})):=by
     refine ⟨K*(3:RR) ^ I.totalDegree,?_⟩
     rintro _ ⟨v,⟨hvB,hv1⟩,rfl⟩
     have hnv:‖v‖ <= 2:=by
      have:=mem_ball.mp hvB;rw [dEn] at this
      have:=norm_add_le (v - 1) 1;simp at this;linarith
     exact (hG0B v hv1).trans (by gcongr;linarith)
    have hdiff_s:DifferentiableOn CC G0 (ball (1:CC) 1 \ {1}):=
     hG0D.mono fun _ hv => hv.2
    have hd:=Complex.differentiableOn_update_limUnder_of_bddAbove
     (isOpen_ball.mem_nhds (mem_ball_self (by norm_num:(0:RR) < 1))) hdiff_s hbdd
    exact (hd 1 (mem_ball_self (by norm_num))).differentiableAt
     (isOpen_ball.mem_nhds (mem_ball_self (by norm_num)))
  · have hd:=(hG0D w hw1).differentiableAt (isOpen_compl_singleton.mem_nhds hw1)
    exact hd.congr_of_eventuallyEq (eventually_of_mem (isOpen_compl_singleton.mem_nhds hw1)
     fun v hv => Function.update_of_ne hv _ _)
 have hGB:∀ w:CC,‖G w‖ <= K*(1+‖w‖) ^ I.totalDegree:=fun w => by
  by_cases hw1:w=1
  · subst hw1
    have h1:Tendsto (fun v => ‖G v‖) (𝓝[≠] (1:CC)) (𝓝 ‖G 1‖):=
     (hGD 1).continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds (s:=({1}ᶜ:Set CC)))
    have h2:Tendsto (fun v:CC => K*(1+‖v‖) ^ I.totalDegree) (𝓝[≠] (1:CC)) (𝓝 (K*(1+‖(1:CC)‖) ^ I.totalDegree)):=
     ((c_c.mul ((c_c.add continuous_norm).pow _)).continuousAt).tendsto.mono_left
      (nhdsWithin_le_nhds (s:=({1}ᶜ:Set CC)))
    exact le_of_tendsto_of_tendsto h1 h2
     (eventually_of_mem self_mem_nhdsWithin fun v hv => by
      change ‖Function.update G0 1 (limUnder (𝓝[≠] 1) G0) v‖ <= _;rw [Function.update_of_ne hv];exact hG0B v hv)
  · change ‖Function.update G0 1 (limUnder (𝓝[≠] 1) G0) w‖ <= _
    rw [Function.update_of_ne hw1];exact hG0B w hw1
 obtain ⟨P,hPdeg,hPeq⟩:=entPg hK0 hGD hGB;refine ⟨P,hPdeg,fun w hw => ?_⟩
 rw [<- hPeq w];have hwU:=OsU hw;have hw0:w ≠ 0:=fun h => hwU (by simp [h])
 have hw1:w ≠ 1:=fun h => hwU (by simp [h])
 simp only [G,G0,Function.update_of_ne hw1,Function.update_of_ne hw0,hΦt_O w hw];rfl

private lemma mk_hrat (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) (l0m:∀ i,pLf loop0 (bRt i) 1=bRt (permA i)) (l1m:∀ i,pLf loop1 (bRt i) 1=bRt (permB i)) : ∀ (hNorm:∀ τ,(∀ g ∈ M,τ*g*τ⁻¹ ∈ M)-> τ ∈ M)
  (I:MvQ),(∀ g ∈ M,MvPolynomial.rename g I=I)-> 
  ∃ q:ℚ,MvPolynomial.aeval (mk_rootsAt2 bRt) I=(q:CC) := by
 let zDom := mk_zDom bRt
 let z := mk_z bRt
 have h2O : (2:CC) ∈ O := by simpa using rlO (x:=2) (by norm_num) (by norm_num)
 have hz_root := mk_hz_root bRt bRc
 have hz_val_inj := mk_hz_val_inj bRt bRi bRc
 have hz_diff := mk_hz_diff bRt bRi bRc
 have hdMv := @mk_hdMv
 have hpInv := mk_hpInv bRt bRi bRc l0m l1m
 have hcr0 := @mk_hcr0 bRt bRi bRc l0m
 have hcr1 := @mk_hcr1 bRt bRi bRc l1m
 intro hNorm I hI
 classical
 let Abar:=AlgebraicClosure ℚ
 have:Algebra.IsAlgebraic ℚ Abar:=AlgebraicClosure.isAlgebraic ℚ
 obtain ⟨emb⟩:Nonempty (Abar →ₐ[ℚ] CC):=⟨IsAlgClosed.lift⟩;have hpull:∀ (q:ℚ),q ≠ 0->q ≠ 1 -> 
  ∃ α:Fin 28->Abar,(∀ i,emb (α i)=z i (q:CC))/\ 
   ∀ σ:Abar ≃ₐ[ℚ] Abar,∃ τ:Equiv.Perm (Fin 28),∀ i,σ (α i)=α (τ i):=by
  intro q hq0 hq1;have hqO:(q:CC) ∈ O:=rlO (by exact_mod_cast hq0) (by exact_mod_cast hq1)
  let fq:Abar[X]:=polyFt (algebraMap ℚ Abar q);have hmap:fq.map emb.toRingHom=polyFt (q:CC):=by
   dsimp only [fq];rw [pfMap];congr 1;change emb (algebraMap ℚ Abar q)=(q:CC);rw [emb.commutes];rfl
  have hfq_deg:fq.natDegree=28:=by
   rw [<- Polynomial.natDegree_map_eq_of_injective emb.injective,hmap,pfDeg]
  have hfq_ne:fq ≠ 0:=fun h => by
   have:=pfNe0 (q:CC);rw [<- hmap,h,Polynomial.map_zero] at this;exact this rfl
  have hroots_eq:fq.roots.toFinset.image emb=(polyFt (q:CC)).roots.toFinset:=by
   refine Finset.eq_of_subset_of_card_le ?_ ?_
   · intro x hx
     rcases Finset.mem_image.mp hx with ⟨a,ha,rfl⟩
     refine Multiset.mem_toFinset.mpr ((mem_roots (pfNe0 _)).mpr ?_)
     have ha':=(mem_roots hfq_ne).mp (Multiset.mem_toFinset.mp ha);rw [<- hmap];change (fq.map emb.toRingHom).eval (emb.toRingHom a)=0;rw [eval_map_apply,ha',map_zero]
   · rw [Finset.card_image_of_injective fq.roots.toFinset (f:=(emb:Abar->CC)) emb.injective]
     have hcardC:=cf28 (OsU hqO);rw [hcardC];have hsp:fq.Splits:=IsAlgClosed.splits fq;have hcardA:fq.roots.card=28:=by rw [<- hsp.natDegree_eq_card_roots,hfq_deg]
     have hnd:fq.roots.Nodup:=by
      have hmap_r:fq.roots.map emb.toRingHom=(polyFt (q:CC)).roots:=by
       rw [<- hmap];exact roots_map_of_injective_of_card_eq_natDegree emb.injective
        hsp.natDegree_eq_card_roots.symm
      have hndC:(polyFt (q:CC)).roots.Nodup:=by
       rw [Multiset.nodup_iff_count_le_one];intro x;by_contra hgt;push Not at hgt;have h2:2 <=(polyFt (q:CC)).rootMultiplicity x:=by rwa [<- count_roots]
       rcases (le_rootMultiplicity_iff (pfNe0 _)).mp h2 with ⟨r,hr⟩
       exact pfDne (OsU hqO)
        (show (polyFt (q:CC)).eval x=0 by rw [hr];simp [eval_mul,eval_pow,eval_sub,eval_X,eval_C])
        (show (polyFt (q:CC)).derivative.eval x=0 by
         rw [hr,derivative_mul,derivative_pow,derivative_sub,derivative_X,derivative_C];simp [eval_add,eval_mul,eval_pow,eval_sub,eval_X,eval_C])
      rw [<- hmap_r] at hndC;exact Multiset.Nodup.of_map emb.toRingHom hndC
     rw [Multiset.toFinset_card_of_nodup hnd,hcardA]
  have hα_ex:∀ i:Fin 28,∃ a:Abar,emb a=z i (q:CC):=fun i => by
   have hm:z i (q:CC) ∈ (polyFt (q:CC)).roots.toFinset:=
    Multiset.mem_toFinset.mpr ((mem_roots (pfNe0 _)).mpr (hz_root i _ hqO))
   rw [<- hroots_eq] at hm;rcases Finset.mem_image.mp hm with ⟨a,_,ha⟩
   exact ⟨a,ha⟩
  choose α hα using hα_ex
  refine ⟨α,hα,fun σ => ?_⟩
  have hα_inj:Function.Injective α:=fun i j hij =>
   hz_val_inj _ hqO ((hα i).symm.trans (by rw [hij];exact hα j))
  have hσ_ex:∀ i:Fin 28,∃ j:Fin 28,σ (α i)=α j:=fun i => by
   have ha_r:fq.eval (α i)=0:=emb.injective (by
    rw [map_zero];change emb.toRingHom (fq.eval (α i))=0;rw [<- eval_map_apply,hmap];exact (by change (polyFt (q:CC)).eval (emb (α i))=0;rw [hα i,hz_root i _ hqO]))
   have hσ_r:fq.eval (σ (α i))=0:=by
    have:fq.map σ.toRingHom=fq:=by
     dsimp only [fq];rw [pfMap];congr 1;change σ (algebraMap ℚ Abar q)=algebraMap ℚ Abar q;exact σ.commutes q
    have h1:(fq.map σ.toRingHom).eval (σ.toRingHom (α i))=0:=by
     rw [eval_map_apply,ha_r,map_zero]
    rw [this] at h1;exact h1
   have hm:emb (σ (α i)) ∈ (polyFt (q:CC)).roots.toFinset:=
    Multiset.mem_toFinset.mpr ((mem_roots (pfNe0 _)).mpr (by
     change (polyFt (q:CC)).eval (emb.toRingHom (σ (α i)))=0;rw [<- hmap,eval_map_apply,hσ_r,map_zero]))
   have himg:Finset.univ.image (fun j:Fin 28 => z j (q:CC))=(polyFt (q:CC)).roots.toFinset:=
    Finset.eq_of_subset_of_card_le
     (fun x hx => by rcases Finset.mem_image.mp hx with ⟨j,_,rfl⟩;exact Multiset.mem_toFinset.mpr ((mem_roots (pfNe0 _)).mpr (hz_root j _ hqO)))
     (by rw [Finset.card_image_of_injective _ (hz_val_inj _ hqO),Finset.card_fin,cf28 (OsU hqO)])
   rw [<- himg] at hm;rcases Finset.mem_image.mp hm with ⟨j,_,hj⟩
   exact ⟨j,emb.injective (hj.symm.trans (hα j).symm)⟩
  choose fn hfn using hσ_ex
  have hfn_inj:Function.Injective fn:=fun i j hij =>
   hα_inj (σ.injective ((hfn i).trans (by rw [hij];exact (hfn j).symm)))
  exact ⟨Equiv.ofBijective fn (Finite.injective_iff_bijective.mp hfn_inj),hfn⟩
 let tn:ℕ -> ℚ:=fun n => (1 / 2:ℚ)+1 / ((n:ℚ)+3)
 have htn0:∀ n,tn n ≠ 0:=fun n => by positivity
 have htn1:∀ n,tn n ≠ 1:=fun n => by
  have:(0:ℚ) < (n:ℚ)+3:=by positivity
  have:1 / ((n:ℚ)+3)<= 1 / 3:=div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  simp only [tn];linarith
 have htn_inj:Function.Injective tn:=fun m n h => by
  simp only [tn] at h;have hm:(0:ℚ) < (m:ℚ)+3:=by positivity
  have hn:(0:ℚ) < (n:ℚ)+3:=by positivity
  have:=(div_eq_div_iff hm.ne' hn.ne').mp (by linarith:1 / ((m:ℚ)+3)=1 / ((n:ℚ)+3))
  exact_mod_cast (by linarith:(m:ℚ)=(n:ℚ))
 have htn_O:∀ n,(tn n:CC) ∈ O:=fun n =>
  rlO (by exact_mod_cast htn0 n) (by exact_mod_cast htn1 n)
 choose αn hαn_emb hαn_σ using fun n => hpull (tn n) (htn0 n) (htn1 n)
 have hQIn:∀ J:MvQ,
  (∀ g ∈ M,MvPolynomial.rename g J=J)-> 
  ∃ Q:Abar[X],∀ w ∈ O,(Q.map emb.toRingHom).eval w=MvPolynomial.aeval (fun i => z i w) J:=by
  intro J hJ;obtain ⟨P,hPdeg,hPeq⟩:=hpInv J hJ;let s:Finset ℕ:=Finset.range (J.totalDegree+1);let Q:Abar[X]:=Lagrange.interpolate s (fun n => algebraMap ℚ Abar (tn n))
   (fun n => MvPolynomial.aeval (αn n) J)
  have hQdeg:Q.natDegree<=J.totalDegree:=by
   have h:=Lagrange.degree_interpolate_lt (s:=s) (v:=fun n => algebraMap ℚ Abar (tn n))
    (fun n => MvPolynomial.aeval (αn n) J)
    (fun a _ b _ hab => htn_inj (RingHom.injective (algebraMap ℚ Abar) hab))
   simp only [s,Finset.card_range] at h;by_cases hQ0:Q=0
   · simp [hQ0]
   · exact Nat.lt_succ_iff.mp ((natDegree_lt_iff_degree_lt hQ0).mpr h)
  have hQP:Q.map emb.toRingHom=P:=by
   refine eq_of_degree_sub_lt_of_eval_finset_eq (s:=s.image (fun n => (tn n:CC))) ?_ ?_
   ·
    by_cases h0:Q.map emb.toRingHom - P=0
    · rw [h0];simp
    · rw [Finset.card_image_of_injective _ (fun m n h => htn_inj (by exact_mod_cast h))]
      simp only [s,Finset.card_range];have hle:(Q.map emb.toRingHom - P).natDegree<=J.totalDegree:=
       (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hQdeg) hPdeg)
      exact (natDegree_lt_iff_degree_lt h0).mp (Nat.lt_succ_of_le hle)
   · intro x hx
     rcases Finset.mem_image.mp hx with ⟨n,hn,rfl⟩
     have h1:Q.eval (algebraMap ℚ Abar (tn n))=MvPolynomial.aeval (αn n) J:=
      Lagrange.eval_interpolate_at_node _
       (fun a _ b _ hab => htn_inj (RingHom.injective (algebraMap ℚ Abar) hab)) hn
     have hLHS:(Q.map emb.toRingHom).eval (tn n:CC)=emb (Q.eval (algebraMap ℚ Abar (tn n))):=by
      conv_lhs => rw [show (tn n:CC)=emb.toRingHom (algebraMap ℚ Abar (tn n)) by simp]
      exact eval_map_apply emb.toRingHom (algebraMap ℚ Abar (tn n))
     have:emb (Q.eval (algebraMap ℚ Abar (tn n)))=MvPolynomial.aeval (fun i => z i (tn n:CC)) J:=by
      rw [h1];have hcomp:emb.comp (MvPolynomial.aeval (αn n))=MvPolynomial.aeval (fun i => z i (tn n:CC)):=by
       apply MvPolynomial.algHom_ext;intro i;simp [hαn_emb n i]
      exact AlgHom.congr_fun hcomp J
     rw [hLHS,this,hPeq _ (htn_O n)]
  exact ⟨Q,fun w hw => by rw [hQP,hPeq w hw]⟩
 obtain ⟨QI,hQI⟩:=hQIn I hI;have hfix:∀ σ:Abar ≃ₐ[ℚ] Abar,σ (QI.eval 2)=QI.eval 2:=by
  intro σ
  choose τn hτn using fun n => hαn_σ n σ
  have hinf:∃ τσ:Equiv.Perm (Fin 28),Set.Infinite {n:ℕ | τn n=τσ}:=by
   have hcover:(Set.univ:Set ℕ)⊆⋃ τ:Equiv.Perm (Fin 28),{n:ℕ | τn n=τ}:=
    fun n _ => Set.mem_iUnion.mpr ⟨τn n,rfl⟩
   by_contra hfin
   push Not at hfin
   exact Set.infinite_univ ((Set.finite_iUnion hfin).subset hcover)
  obtain ⟨τσ,hτσ_inf⟩:=hinf;have hσ_eq:∀ J:MvQ,
   (∀ g ∈ M,MvPolynomial.rename g J=J)-> 
   ∀ Q:Abar[X],(∀ w ∈ O,(Q.map emb.toRingHom).eval w=MvPolynomial.aeval (fun i => z i w) J)-> 
   ∀ w ∈ O,(Q.map (emb.comp σ.toAlgHom).toRingHom).eval w=MvPolynomial.aeval ((fun i => z i w)∘τσ) J:=by
   intro J _ Q hQ;have hO_conn:IsPreconnected O:=(scO.isPathConnected p0O).isConnected.isPreconnected;have han1:AnalyticOnNhd CC (fun w => (Q.map (emb.comp σ.toAlgHom).toRingHom).eval w) O:=
    (Q.map (emb.comp σ.toAlgHom).toRingHom).differentiable.differentiableOn.analyticOnNhd opO
   have han2:AnalyticOnNhd CC (fun w => MvPolynomial.aeval ((fun i => z i w)∘τσ) J) O:=
    (hdMv J (fun i w => z (τσ i) w) fun i => hz_diff (τσ i)).analyticOnNhd opO
   have hfreq:∃ᶠ w in 𝓝[≠] (1 / 2:CC),
    (Q.map (emb.comp σ.toAlgHom).toRingHom).eval w=MvPolynomial.aeval ((fun i => z i w)∘τσ) J:=by
    rw [frequently_iff];intro V hV;obtain ⟨ε,hε,hball⟩:=Metric.mem_nhdsWithin_iff.mp hV;obtain ⟨M_nat,hM⟩:=exists_nat_gt (1 / ε);obtain ⟨n,hn_mem,hn_gt⟩:=hτσ_inf.exists_gt M_nat
    refine ⟨(tn n:CC),hball ⟨?_,?_⟩,?_⟩
    · rw [mem_ball,dEn]
      have hdiff:(tn n:CC) - 1 / 2=((1 / ((n:RR)+3):RR):CC):=by
       simp [tn]
      rw [hdiff,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
      have:1 / ε < (n:RR)+3:=by
       have:(M_nat:RR) < (n:RR):=by exact_mod_cast hn_gt
       linarith
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hε).mp this])
    · intro heq
      have:(tn n:RR)=1 / 2:=by simpa using congrArg Complex.re heq
      simp only [tn,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat,
       Rat.cast_natCast] at this
      have:(0:RR) < 1 / ((n:RR)+3):=by positivity
      linarith
    · have hQ_n:Q.eval (algebraMap ℚ Abar (tn n))=MvPolynomial.aeval (αn n) J:=
       emb.injective (by
        have hLHS:(Q.map emb.toRingHom).eval (tn n:CC)=emb (Q.eval (algebraMap ℚ Abar (tn n))):=by
         conv_lhs => rw [show (tn n:CC)=emb.toRingHom (algebraMap ℚ Abar (tn n)) by simp]
         exact eval_map_apply emb.toRingHom (algebraMap ℚ Abar (tn n))
        change emb (Q.eval (algebraMap ℚ Abar (tn n)))=emb (MvPolynomial.aeval (αn n) J);rw [<- hLHS,hQ (tn n:CC) (htn_O n)];have hcomp:emb.comp (MvPolynomial.aeval (αn n))=MvPolynomial.aeval (fun i => z i (tn n:CC)):=by
         apply MvPolynomial.algHom_ext;intro i;simp [hαn_emb n i]
        exact (AlgHom.congr_fun hcomp J).symm)
      have hLHS2:(Q.map (emb.comp σ.toAlgHom).toRingHom).eval (tn n:CC)=
       emb (σ (Q.eval (algebraMap ℚ Abar (tn n)))):=by
       conv_lhs => rw [show (tn n:CC)=(emb.comp σ.toAlgHom).toRingHom (algebraMap ℚ Abar (tn n)) by simp]
       exact eval_map_apply (emb.comp σ.toAlgHom).toRingHom (algebraMap ℚ Abar (tn n))
      rw [hLHS2,hQ_n];have hcomp:(emb.comp σ.toAlgHom).comp (MvPolynomial.aeval (αn n))=
       MvPolynomial.aeval ((fun i => z i (tn n:CC))∘τσ):=by
       apply MvPolynomial.algHom_ext;intro i;simp [hτn n i,show τn n=τσ from hn_mem,hαn_emb n (τσ i)]
      exact AlgHom.congr_fun hcomp J
   exact han1.eqOn_of_preconnected_of_frequently_eq han2 hO_conn
    (by simpa using rlO (x:=1 / 2) (by norm_num) (by norm_num)) hfreq
  have hCjR:∀ {w:CC} {gp:Equiv.Perm (Fin 28)} {side:CC->Prop},
   (∃ (δ:RR) (ψ:Fin 28->CC->Dom),0 < δ /\ 
    (∀ u ∈ ball w δ,side u->u ∈ O)/\ 
    (∀ i,DifferentiableOn CC (fun u => (ψ i u).1) (ball w δ))/\ 
    (∀ i,∀ u ∈ ball w δ,side u->zDom i u=ψ i u)/\ 
    (∀ i,∀ u ∈ ball w δ,¬side u->u ∈ O -> zDom (gp i) u=ψ i u)/\ 
    IsOpen {u:CC | u ∈ ball w δ /\ side u}/\ 
    (w - (δ / 2:RR)) ∈ ball w δ /\ side (w - (δ / 2:RR))/\ 
    (w+(δ / 2:RR)) ∈ ball w δ /\(w+(δ / 2:RR)) ∈ O /\ ¬side (w+(δ / 2:RR))/\ 
    ∃ V:Set CC,IsOpen V /\(w+(δ / 2:RR)) ∈ V /\ ∀ u ∈ V,u ∈ ball w δ /\ u ∈ O /\ ¬side u)-> 
   τσ⁻¹*gp*τσ ∈ M:=by
   rintro w gp side ⟨δ,ψ,hδ,hsO,hψd,hleft,hright,hLo,hwlB,hwlS,hwrB,hwrO,_,V,hVo,hwrV,hV⟩
   have hperm_eq:∀ J:MvQ,(∀ g ∈ M,MvPolynomial.rename g J=J)-> 
    MvPolynomial.aeval ((fun i => z i (1 / 2))∘(gp*τσ)) J=
    MvPolynomial.aeval ((fun i => z i (1 / 2))∘τσ) J:=by
    intro J hJ;obtain ⟨Q,hQ⟩:=hQIn J hJ;have heqO:=hσ_eq J hJ Q hQ;have hP_an:AnalyticOnNhd CC (fun u => (Q.map (emb.comp σ.toAlgHom).toRingHom).eval u) (ball w δ):=
     (Q.map (emb.comp σ.toAlgHom).toRingHom).differentiable.differentiableOn.analyticOnNhd isOpen_ball
    have hψ_an:AnalyticOnNhd CC (fun u => MvPolynomial.aeval ((fun i => (ψ i u).1)∘τσ) J) (ball w δ):=
     (hdMv J (fun i u => (ψ (τσ i) u).1) fun i => hψd (τσ i)).analyticOnNhd isOpen_ball
    have hball_eq:=hP_an.eqOn_of_preconnected_of_eventuallyEq hψ_an (convex_ball w δ).isPreconnected hwlB
     (eventually_of_mem (hLo.mem_nhds ⟨hwlB,hwlS⟩) fun u ⟨huB,huS⟩ => by
      dsimp only;rw [heqO u (hsO u huB huS)];exact congrArg (fun f => MvPolynomial.aeval f J) (funext fun i => congrArg Subtype.val (hleft (τσ i) u huB huS)))
    have hright_an:AnalyticOnNhd CC (fun u => MvPolynomial.aeval ((fun i => z i u)∘(gp*τσ)) J) O:=
     (hdMv J (fun i u => z (gp (τσ i)) u) fun i => hz_diff (gp (τσ i))).analyticOnNhd opO
    have hP_anO:=(Q.map (emb.comp σ.toAlgHom).toRingHom).differentiable.differentiableOn.analyticOnNhd opO;have hO_eq2:=hP_anO.eqOn_of_preconnected_of_eventuallyEq hright_an
     (scO.isPathConnected p0O).isConnected.isPreconnected hwrO
     (eventually_of_mem (hVo.mem_nhds hwrV) fun u hu => by
      obtain ⟨huB,huO,hns⟩:=hV u hu;rw [hball_eq huB];exact congrArg (fun f => MvPolynomial.aeval f J) (funext fun i => congrArg Subtype.val (hright (τσ i) u huB hns huO).symm))
    have hhalfO:(1 / 2:CC) ∈ O:=by simpa using rlO (x:=1 / 2) (by norm_num) (by norm_num)
    exact (hO_eq2 hhalfO).symm.trans (heqO (1 / 2) hhalfO)
   obtain ⟨m,hm,heq⟩:=orbit_sep (hz_val_inj (1 / 2)
    (by simpa using rlO (x:=1 / 2) (by norm_num) (by norm_num))) hperm_eq
   have:τσ⁻¹*gp*τσ=m:=by calc τσ⁻¹*gp*τσ=τσ⁻¹*(gp*τσ):=by group
    _=τσ⁻¹*(τσ*m):=by rw [heq]
    _=m:=by group
   rw [this];exact hm
  have hCjA:τσ⁻¹*permA*τσ ∈ M:=by
   let w:CC:= -(1 / 2:CC) - Complex.I;obtain ⟨δ,ψ,hδ,_,hbn,hψd,_,hleft,hright⟩:=hcr0 (w:=w)
    ⟨by simp [w],by simp [w]⟩ (by intro h;have:=congrArg Complex.im h;simp [w] at this)
   refine hCjR (w:=w) (gp:=permA) (side:=fun u => 2*u.re < u.im) ⟨δ,ψ,hδ,
    fun u hu hlt hm => by rcases hm with ⟨_,h⟩ | ⟨_,h⟩;linarith;linarith [(hbn u hu).2],
    hψd,hleft,
    fun i u hu hns huO => hright i u hu (lLn (not_lt.mp hns) fun heq => huO (Or.inl ⟨(hbn u hu).1.le,heq.symm⟩)),
    isOpen_ball.inter (isOpen_lt (c_c.mul continuous_re) continuous_im),
    by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith,
    by simp [w];linarith,
    by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith,
    fun hm => by
     rcases hm with ⟨_,h⟩ | ⟨_,_⟩
     · simp [w] at h;linarith
     · have:=(hbn (w+(δ / 2:RR)) (by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith)).2;linarith,
    by simp [w];linarith,
    {u | u ∈ ball w δ /\ u.im < 2*u.re},
    isOpen_ball.inter (isOpen_lt continuous_im (c_c.mul continuous_re)),
    ⟨by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith,by simp [w];linarith⟩,
    fun u ⟨huB,hgt⟩ => ⟨huB,fun hm => by rcases hm with ⟨_,h⟩ | ⟨_,h⟩;linarith;linarith [(hbn u huB).2],not_lt.mpr hgt.le⟩⟩
  have hCjB:τσ⁻¹*permB*τσ ∈ M:=by
   let w:CC:=1+((1 / 2:CC) - Complex.I);obtain ⟨δ,ψ,hδ,_,hbn,hψd,_,hleft,hright⟩:=hcr1 (w:=w)
    ⟨by simp [w],by simp [w]⟩ (by intro h;have:=congrArg Complex.im h;simp [w] at this)
   refine hCjR (w:=w) (gp:=permB) (side:=fun u => 2*(u.re - 1) < -u.im) ⟨δ,ψ,hδ,
    fun u hu hlt hm => by rcases hm with ⟨_,h⟩ | ⟨_,h⟩;linarith [(hbn u hu).2];linarith,
    hψd,hleft,
    fun i u hu hns huO => hright i u hu (lLn (not_lt.mp hns) fun heq => huO (Or.inr ⟨(hbn u hu).1.le,heq.symm⟩)),
    isOpen_ball.inter (isOpen_lt (c_c.mul (continuous_re.sub c_c)) (continuous_neg.comp continuous_im)),
    by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith,
    by simp [w];linarith,
    by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith,
    fun hm => by
     rcases hm with ⟨_,_⟩ | ⟨_,h⟩
     · have:=(hbn (w+(δ / 2:RR)) (by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith)).2;linarith
     · simp [w] at h;linarith,
    by simp [w];linarith,
    {u | u ∈ ball w δ /\ -u.im < 2*(u.re - 1)},
    isOpen_ball.inter (isOpen_lt (continuous_neg.comp continuous_im) (c_c.mul (continuous_re.sub c_c))),
    ⟨by rw [mem_ball,dEn];simp [abs_of_pos hδ];linarith,by simp [w];linarith⟩,
    fun u ⟨huB,hgt⟩ => ⟨huB,fun hm => by rcases hm with ⟨_,h⟩ | ⟨_,h⟩;linarith [(hbn u huB).2];linarith,not_lt.mpr hgt.le⟩⟩
  have hNmS:∀ g ∈ M,τσ⁻¹*g*τσ ∈ M:=by
   intro g hg;refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
   · intro x hx;rcases hx with rfl | rfl <;> [exact hCjA;exact hCjB]
   · simp [M.one_mem]
   · intro x y _ _ hx hy
     have:τσ⁻¹*(x*y)*τσ=(τσ⁻¹*x*τσ)*(τσ⁻¹*y*τσ):=by group
     rw [this];exact M.mul_mem hx hy
   · intro x _ hx
     have:τσ⁻¹*x⁻¹*τσ=(τσ⁻¹*x*τσ)⁻¹:=by group
     rw [this];exact M.inv_mem hx
  have hτσ_inv:τσ⁻¹ ∈ M:=hNorm τσ⁻¹ (by simpa using hNmS)
  have hτσ_M:τσ ∈ M:=by simpa using M.inv_mem hτσ_inv
  have h2:=hσ_eq I hI QI hQI 2 h2O;have hinv2:MvPolynomial.aeval ((fun i => z i 2)∘τσ) I=MvPolynomial.aeval (fun i => z i 2) I:=by
   rw [<- MvPolynomial.aeval_rename,hI τσ hτσ_M]
  rw [hinv2,<- hQI 2 h2O] at h2;refine emb.injective ?_;have h2_emb:(2:CC)=emb.toRingHom (2:Abar):=(map_ofNat emb.toRingHom 2).symm;have h2_s:(2:CC)=(emb.comp σ.toAlgHom).toRingHom (2:Abar):=(map_ofNat (emb.comp σ.toAlgHom).toRingHom 2).symm;rw [h2_emb,eval_map_apply] at h2;have h1:(QI.map (emb.comp σ.toAlgHom).toRingHom).eval (emb.toRingHom (2:Abar))=emb (σ (QI.eval 2)):=by
   rw [<- h2_emb,h2_s,eval_map_apply];rfl
  rw [h1] at h2;exact h2
 have:IsAlgClosure ℚ Abar:=⟨AlgebraicClosure.isAlgClosed ℚ,AlgebraicClosure.isAlgebraic ℚ⟩
 have:IsGalois ℚ Abar:=IsAlgClosure.isGalois ℚ Abar
 have hinQ:∃ q:ℚ,QI.eval 2=algebraMap ℚ Abar q:=by
  have hm:=(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ) (K:=Abar) (QI.eval 2)).mpr hfix;rcases hm with ⟨q,hq⟩;exact ⟨q,hq.symm⟩
 obtain ⟨q,hq⟩:=hinQ;refine ⟨q,?_⟩;show MvPolynomial.aeval (fun i => z i 2) I=(q:CC)
 rw [<- hQI 2 h2O,(map_ofNat emb.toRingHom 2).symm,eval_map_apply];change emb (QI.eval 2)=(q:CC);rw [hq];simp

noncomputable def mkM2O (bRt:Fin 28->Dom) (bRi:Function.Injective bRt) (bRc:∀ i,cMap (bRt i)=1 / 2) (l0m:∀ i,pLf loop0 (bRt i) 1=bRt (permA i)) (l1m:∀ i,pLf loop1 (bRt i) 1=bRt (permB i)):Mod2Out where
  rootsAt2 := mk_rootsAt2 bRt
  rootsAt2_injective := mk_hz_val_inj bRt bRi bRc 2 (by simpa using rlO (x:=2) (by norm_num) (by norm_num))
  rootsAt2_eval := fun i => by
    have h := mk_hz_root bRt bRc i 2 (by simpa using rlO (x:=2) (by norm_num) (by norm_num))
    have : Polynomial.aeval (mk_rootsAt2 bRt i) polyF2 = (polyFt (2:CC)).eval (mk_z bRt i 2) := by
      simp [polyF2, polyFt, polyA, polyB, polyC, polyH, mk_rootsAt2]
    rw [this, h]
  gal_perm_mem_M := fun _ τ hτ => by
    obtain ⟨m, hm, heq⟩ := orbit_sep (mk_hz_val_inj bRt bRi bRc 2 (by simpa using rlO (x:=2) (by norm_num) (by norm_num))) (τ₁:=τ) (τ₂:=1) (by simpa [mk_rootsAt2] using hτ)
    simpa [heq] using hm
  mvPoly_invariant_at2_mem_rat := mk_hrat bRt bRi bRc l0m l1m
lemma gDmL {α:Type*} {xs:List α} {d:α} {i:Fin 28} (hlen:xs.length=28):xs.getD i.val d ∈ xs:=by rw [List.getD_eq_getElem _ _ (by omega)];exact List.getElem_mem _
lemma pOlE {f:Fin 28->Nat} {q:Equiv.Perm (Fin 28)} (h:(List.finRange 28).map f=(List.finRange 28).map (fun i => (q i).val)) (i:Fin 28):f i=(q i).val:=by
 have:=congrArg (fun l => l.getD i.val 0) h
 simpa [List.getD_eq_getElem,List.length_finRange,i.2] using this
lemma pAeC (i:Fin 28):cH.getD (cN.getD i.val 0) 0=(permA i).val:=
 pOlE (f:=fun i => cH.getD (cN.getD i.val 0) 0) (q:=permA)
  (by rw [permA_table];decide +kernel) i
lemma pBeC (i:Fin 28):cQ.getD (cH.getD i.val 0) 0=(permB i).val:=
 pOlE (f:=fun i => cQ.getD (cH.getD i.val 0) 0) (q:=permB)
  (by rw [permB_table];decide +kernel) i
lemma oVmc {x y1 y2:Int} (hx:(x:RR) / (T16:RR) ≠ 0 /\(x:RR) / (T16:RR) ≠ 1):
 let C:Set CC:={z:CC | z.re=(x:RR) / (T16:RR)}
 Convex RR C/\C⊆U /\ ∀ s:StR,oVS x y1 y2 s=true->tmC s.br s.bi ∈ C:=by
 intro C;have hre:∀ a b:Int,(tmC a b).re=(a:RR) / (T16:RR):=fun a b => by
  simp only [tmC,show (T16:CC)=((T16:RR):CC) by norm_cast,div_ofReal_re];simp
 refine ⟨fun u hu v hv a b _ _ hab => by simp [C] at hu hv ⊢;rw [hu,hv];linear_combination ((x:RR) / T16)*hab,
  fun z hz hm => by
   simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with rfl | rfl <;> [exact hx.1 (by simpa [C] using hz.symm);exact hx.2 (by simpa [C] using hz.symm)],
  fun s hs => by simp only [oVS,Bool.and_eq_true,beq_iff_eq] at hs;simp [C,hre,hs.1.1]⟩
lemma oHmc {y x1 x2:Int} (hy:y ≠ 0):
 let C:Set CC:={z:CC | z.im=(y:RR) / (T16:RR)}
 Convex RR C/\C⊆U /\ ∀ s:StR,oHS y x1 x2 s=true->tmC s.br s.bi ∈ C:=by
 intro C;have hT:(0:RR) < (T16:RR):=by norm_num [T16]
 have him:∀ a b:Int,(tmC a b).im=(b:RR) / (T16:RR):=fun a b => by
  simp only [tmC,show (T16:CC)=((T16:RR):CC) by norm_cast,div_ofReal_im];simp
 refine ⟨fun u hu v hv a b _ _ hab => by simp [C] at hu hv ⊢;rw [hu,hv];linear_combination ((y:RR) / T16)*hab,
  fun z hz hm => by
   have hy0:(y:RR) / (T16:RR) ≠ 0:=div_ne_zero (Int.cast_ne_zero.mpr hy) hT.ne';simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hm;rcases hm with rfl | rfl <;> exact hy0 (by simpa [C] using hz.symm),
  fun s hs => by simp only [oHS,Bool.and_eq_true,beq_iff_eq] at hs;simp [C,him,hs.1.1]⟩
lemma fiber_sp {pts:List (Int×Int)} {ar:Int} (hpts:cfPts Q38 T16 mS ZMx ar 0 pts=true) (hlen:pts.length=28) (i:Fin 28):dist (frR pts ar 0 i).1 (ptC (pts.getD i.val (0,0)).1 (pts.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (frR pts ar 0 i)=tmC ar 0:=frSp (mCfP hpts (by rw [hlen];exact i.2))
lemma gUn:aT.length=28/\aN.length=28/\aQ.length=28 /\  (∀ x ∈ aT,x.2.2.2.2 ≠ []/\ ∀ s ∈ x.2.2.2.2,oVS 32768 0 32768 s=true)/\  (∀ x ∈ aN,cLS (-32768) 32768 (oHS 32768 (-32768) 32768) (oVS (-32768) 0 32768) x.2.2.2.2=true)/\  (∀ x ∈ aQ,cLS 98304 32768 (oHS 32768 32768 98304) (oVS 98304 0 32768) x.2.2.2.2=true):=by
 have h:=okG;simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h;rcases h with ⟨⟨⟨⟨⟨hlt,hln⟩,hl32⟩,hgt⟩,hgn⟩,hg32⟩
 exact ⟨hlt,hln,hl32,
  fun x hx => ⟨List.isEmpty_eq_false_iff.mp (hgt x hx).1,(hgt x hx).2⟩,hgn,hg32⟩
lemma epI (i:Fin 28):
 let bp:=bP.getD i.val (0,0);let tp:=tP.getD i.val (0,0);let np:=nP.getD i.val (0,0);let qp:=qP.getD i.val (0,0);let ct:=aT.getD i.val (0,0,0,0,[]);let cn:=aN.getD i.val (0,0,0,0,[]);let cq:=aQ.getD i.val (0,0,0,0,[])
 (ct.1=bp.1/\ct.2.1=bp.2/\ct.2.2.1=tp.1/\ct.2.2.2.1=tp.2)/\ 
 (cn.1=tp.1/\cn.2.1=tp.2/\cn.2.2.1=np.1/\cn.2.2.2.1=np.2)/\ 
 (cq.1=tp.1/\cq.2.1=tp.2/\cq.2.2.1=qp.1/\cq.2.2.2.1=qp.2):=by
 have h:=okE;simp only [List.all_eq_true,Bool.and_eq_true,beq_iff_eq] at h;rcases h i.val (List.mem_range.mpr i.2) with
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩,h10⟩,h11⟩,h12⟩
 exact ⟨⟨h1,h2,h3,h4⟩,⟨h5,h6,h7,h8⟩,⟨h9,h10,h11,h12⟩⟩
lemma sUoC {C:Set CC} {a b:CC} (hC:Convex RR C) (hCU:C⊆U) (ha:a ∈ C) (hb:b ∈ C) (t:RR) (ht:t ∈ I01):seg a b t ∈ U:=
 hCU (by
  rw [show seg a b t=(1 - t)•a+t•b by simp [seg,real_smul]]
  exact hC ha hb (by linarith [ht.2]) ht.1 (by ring))
lemma lift_L {all_l:List (Int×Int×Int×Int×List StR)} {cr ci er ei:Int} {endRoot:Fin 28->Dom} {endPts:List (Int×Int)} {C1 C2:Set CC} {p1 p2:StR->Bool} (htop_sp:∀ i:Fin 28,dist (frR tP 32768 32768 i).1 (ptC (tP.getD i.val (0,0)).1 (tP.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (frR tP 32768 32768 i)=1 / 2+I / 2) (hlen:all_l.length=28) (hC1:Convex RR C1) (hC1U:C1⊆U) (hC2:Convex RR C2) (hC2U:C2⊆U) (hp1:∀ s,p1 s=true->tmC s.br s.bi ∈ C1) (hp2:∀ s,p2 s=true->tmC s.br s.bi ∈ C2) (hst1:tmC 32768 32768 ∈ C1) (hcor1:tmC cr ci ∈ C1) (hcor2:tmC cr ci ∈ C2) (hend2:tmC er ei ∈ C2) (hall:cclF B13 Q38 T16 mS ZMx TMx 32768 32768 er ei all_l=true) (hsplit:∀ x ∈ all_l,cLS cr ci p1 p2 x.2.2.2.2=true) (hmatch:∀ i:Fin 28,(all_l.getD i.val (0,0,0,0,[])).1=(tP.getD i.val (0,0)).1 /\  (all_l.getD i.val (0,0,0,0,[])).2.1=(tP.getD i.val (0,0)).2 /\  (all_l.getD i.val (0,0,0,0,[])).2.2.1=(endPts.getD i.val (0,0)).1 /\  (all_l.getD i.val (0,0,0,0,[])).2.2.2.1=(endPts.getD i.val (0,0)).2) (hend_sp:∀ i:Fin 28,dist (endRoot i).1 (ptC (endPts.getD i.val (0,0)).1 (endPts.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (endRoot i)=tmC er ei) (i:Fin 28):pLf (pCat (seg (1 / 2+I / 2) (tmC cr ci)) (seg (tmC cr ci) (tmC er ei))) (frR tP 32768 32768 i) 1=endRoot i:=by
 have htm_ht:tmC 32768 32768=(1 / 2+I / 2:CC):=by simp [tmC,T16];ring
 have hm:=gDmL (d:=(0,0,0,0,[])) hlen (i:=i);obtain ⟨l1,l2,hl_eq,hne1,hne2,hl1p,hl2p,hlast⟩:=cLSs _ (hsplit _ hm);have hch:=mCcL hall hm;rw [hl_eq] at hch;obtain ⟨mr,mi,uzr,uzi,hch1,hch2,hmid⟩:=ccApp hch;have hmr_eq:mr=cr/\mi=ci:=by
  cases hgl:l1.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne1
  | some s => rw [hgl] at hlast hmid;exact ⟨hmid.1.symm.trans hlast.1,hmid.2.symm.trans hlast.2⟩
 rcases hmr_eq with ⟨rfl,rfl⟩
 obtain ⟨⟨x_c,⟨hxc_d,hxc_c⟩,_⟩,_⟩:=cpUniq (ccLast hne1 hch1) (by norm_num [mS])
 have hm_i:=hmatch i
 have h1:=ccLift hC1 hC1U hne1 hch1 hst1 (fun s hs => hp1 s (hl1p s hs))
  (by rw [hm_i.1,hm_i.2.1];exact (htop_sp i).1) (by rw [htm_ht];exact (htop_sp i).2) hxc_d hxc_c
 have h2:=ccLift hC2 hC2U hne2 hch2 hcor2 (fun s hs => hp2 s (hl2p s hs))
  hxc_d hxc_c (by rw [hm_i.2.2.1,hm_i.2.2.2];exact (hend_sp i).1) (hend_sp i).2
 have hcat:=plCat (coSeg _ _) (coSeg _ _)
  (sUoC hC1 hC1U hst1 hcor1) (sUoC hC2 hC2U hcor2 hend2)
  (by simp [seg]) (by rw [seg_zero,htm_ht];exact (htop_sp i).2)
 rw [htm_ht] at h1 hcat
 exact hcat.trans (by rw [h1,h2])
lemma tmC_re (a b:Int):(tmC a b).re=(a:RR) / (T16:RR):=by
 simp only [tmC,show (T16:CC)=((T16:RR):CC) by norm_cast,div_ofReal_re,add_re,mul_re,
  intCast_re,intCast_im,I_re,I_im];ring
lemma tmC_im (a b:Int):(tmC a b).im=(b:RR) / (T16:RR):=by
 simp only [tmC,show (T16:CC)=((T16:RR):CC) by norm_cast,div_ofReal_im,add_im,mul_im,
  intCast_re,intCast_im,I_re,I_im];ring
lemma conj_idx {pts:List (Int×Int)} {perm:List Nat} {ar:Int} (hpts:cfPts Q38 T16 mS ZMx ar 0 pts=true) (hc:cCj pts perm=true) (i:Fin 28):∃ hlt:perm.getD i.val 0 < 28,dCnj (frR pts ar 0 i)=frR pts ar 0 ⟨perm.getD i.val 0,hlt⟩:=by
 have hlt:perm.getD i.val 0 < 28:=by
  simp only [cCj,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at hc;have h:=(hc.2 i.val (List.mem_range.mpr i.2)).1.1;rw [List.getD_eq_getElem _ _ (by rw [hc.1.2];exact i.2)]
  rw [List.getD_eq_getElem _ _ (by rw [hc.1.2];exact i.2)] at h
  exact h.1
 exact ⟨hlt,frCnj hpts hc i⟩
lemma hUhr {x:RR} (h0:x ≠ 0) (h1:x ≠ 1) (a b:CC) (ha:a.re=x) (hb:b.re=x) (t:RR) (_ht:t ∈ I01):seg a b t ∈ U:=
 fun hm => by
  have hre:(seg a b t).re=x:=by simp [seg,ha,hb];ring
  rcases hm with h | h <;> rw [h] at hre <;> simp at hre <;> [exact h0 hre.symm;exact h1 hre.symm]
lemma hUhi {y:RR} (hy:y ≠ 0) (a b:CC) (ha:a.im=y) (hb:b.im=y) (t:RR) (_ht:t ∈ I01):seg a b t ∈ U:=
 fun hm => by
  have him:(seg a b t).im=y:=by simp [seg,ha,hb];ring
  rcases hm with h | h <;> rw [h] at him <;> simp at him <;> exact hy him.symm
lemma htm_h:tmC 32768 0=(1 / 2:CC):=by norm_num [tmC,T16]
lemma htm_ht:tmC 32768 32768=(1 / 2+I / 2:CC):=by simp [tmC,T16];ring
lemma htm_nt:tmC (-32768) 32768=(-1 / 2+I / 2:CC):=by simp [tmC,T16];ring
lemma htm_n:tmC (-32768) 0=(-1 / 2:CC):=by norm_num [tmC,T16]
lemma htm_32t:tmC 98304 32768=(3 / 2+I / 2:CC):=by simp [tmC,T16];ring
lemma htm_32:tmC 98304 0=(3 / 2:CC):=by norm_num [tmC,T16]
lemma base_len:bP.length=28:=by have h:=okF.2.2.2.2.2.2.1;simp only [cCj,Bool.and_eq_true,beq_iff_eq] at h;exact h.1.1
lemma neg_len:nP.length=28:=by have h:=okF.2.2.2.2.2.2.2.1;simp only [cCj,Bool.and_eq_true,beq_iff_eq] at h;exact h.1.1
lemma p32_len:qP.length=28:=by have h:=okF.2.2.2.2.2.2.2.2;simp only [cCj,Bool.and_eq_true,beq_iff_eq] at h;exact h.1.1
lemma base_sp (i:Fin 28):dist (frR bP 32768 0 i).1 (ptC (bP.getD i.val (0,0)).1 (bP.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (frR bP 32768 0 i)=1 / 2:=let h:=fiber_sp okF.1 base_len i;⟨h.1,h.2.trans htm_h⟩
lemma neg_sp (i:Fin 28):dist (frR nP (-32768) 0 i).1 (ptC (nP.getD i.val (0,0)).1 (nP.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (frR nP (-32768) 0 i)=tmC (-32768) 0:=fiber_sp okF.2.1 neg_len i
lemma p32_sp (i:Fin 28):dist (frR qP 98304 0 i).1 (ptC (qP.getD i.val (0,0)).1 (qP.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (frR qP 98304 0 i)=tmC 98304 0:=fiber_sp okF.2.2.1 p32_len i
lemma top_sp (i:Fin 28):dist (frR tP 32768 32768 i).1 (ptC (tP.getD i.val (0,0)).1 (tP.getD i.val (0,0)).2) < (mS:RR) / (Q38:RR)/\  cMap (frR tP 32768 32768 i)=1 / 2+I / 2:=by
 have hm:=gDmL (d:=(0,0,0,0,[])) gUn.1 (i:=i);have hlast:=ccLast (gUn.2.2.2.1 _ hm).1 (mCcL oaT hm);have he:=(epI i).1;have h:=frSp (pts:=tP) (ar:=32768) (ai:=32768) (i:=i)
  (by rw [<- he.2.2.1,<- he.2.2.2];exact hlast)
 exact ⟨h.1,h.2.trans htm_ht⟩
lemma lift_top (i:Fin 28):pLf (seg (1 / 2) (1 / 2+I / 2)) (frR bP 32768 0 i) 1=frR tP 32768 32768 i:=by
 obtain ⟨hC,hCU,hmem⟩:=oVmc (x:=32768) (y1:=0) (y2:=32768) (by norm_num [T16])
 have hm:=gDmL (d:=(0,0,0,0,[])) gUn.1 (i:=i);have he:=(epI i).1;have hc:=ccLift hC hCU (gUn.2.2.2.1 _ hm).1 (mCcL oaT hm)
  (show (tmC 32768 0).re=_ by rw [tmC_re])
  (fun s hs => hmem s ((gUn.2.2.2.1 _ hm).2 s hs))
  (by rw [he.1,he.2.1];exact (base_sp i).1) (by rw [htm_h];exact (base_sp i).2)
  (by rw [he.2.2.1,he.2.2.2];exact (top_sp i).1) (by rw [htm_ht];exact (top_sp i).2)
 rwa [htm_h,htm_ht] at hc
lemma lift_neg (i:Fin 28):pLf (pCat (seg (1 / 2+I / 2) (-1 / 2+I / 2)) (seg (-1 / 2+I / 2) (-1 / 2))) (frR tP 32768 32768 i) 1=frR nP (-32768) 0 i:=by
 obtain ⟨hC1,hC1U,hp1⟩:=oHmc (y:=32768) (x1:= -32768) (x2:=32768) (by norm_num)
 obtain ⟨hC2,hC2U,hp2⟩:=oVmc (x:= -32768) (y1:=0) (y2:=32768) (by norm_num [T16])
 simpa [htm_nt,htm_n] using lift_L top_sp gUn.2.1 hC1 hC1U hC2 hC2U hp1 hp2
  (tmC_im _ _) (tmC_im _ _) (tmC_re _ _) (tmC_re _ _)
  oaN gUn.2.2.2.2.1 (fun j => (epI j).2.1) neg_sp i
lemma lift_p32 (i:Fin 28):pLf (pCat (seg (1 / 2+I / 2) (3 / 2+I / 2)) (seg (3 / 2+I / 2) (3 / 2))) (frR tP 32768 32768 i) 1=frR qP 98304 0 i:=by
 obtain ⟨hC1,hC1U,hp1⟩:=oHmc (y:=32768) (x1:=32768) (x2:=98304) (by norm_num)
 obtain ⟨hC2,hC2U,hp2⟩:=oVmc (x:=98304) (y1:=0) (y2:=32768) (by norm_num [T16])
 simpa [htm_32t,htm_32] using lift_L top_sp gUn.2.2.1 hC1 hC1U hC2 hC2U hp1 hp2
  (tmC_im _ _) (tmC_im _ _) (tmC_re _ _) (tmC_re _ _)
  oaQ gUn.2.2.2.2.2 (fun j => (epI j).2.2) p32_sp i
lemma dCdc (x:Dom):dCnj (dCnj x)=x:=Subtype.ext (by simp [dCnj])
lemma l0Mp (i:Fin 28):pLf loop0 (frR bP 32768 0 i) 1=frR bP 32768 0 (permA i):=by
 have hU_ht:=hUhr (x:=1 / 2) (by norm_num) (by norm_num) (1 / 2) (1 / 2+I / 2) (by norm_num) (by simp)
 have hU_hnt:=hUhi (y:=1 / 2) (by norm_num) (1 / 2+I / 2) (-1 / 2+I / 2) (by simp) (by simp)
 have hU_ntn:=hUhr (x:= -1 / 2) (by norm_num) (by norm_num) (-1 / 2+I / 2) (-1 / 2) (by simp) (by norm_num)
 have h0Lf:∀ k:Fin 28,pLf g0T (frR bP 32768 0 k) 1=frR nP (-32768) 0 k:=fun k => by
  unfold g0T
  rw [plCat (coSeg _ _) (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
   hU_ht (pCmU hU_hnt hU_ntn) (by simp [pCat,seg]) (by rw [seg_zero];exact (base_sp k).2),
   lift_top k,lift_neg k]
 obtain ⟨hj1,hcj1⟩:=conj_idx okF.2.1 okF.2.2.2.2.2.2.2.1 i;obtain ⟨hj2,hcj2⟩:=conj_idx okF.1 okF.2.2.2.2.2.2.1 ⟨cN.getD i.val 0,hj1⟩;have hrev_U:∀ t ∈ I01,pRv g0T t ∈ U:=
  fun t ht => V0sU (g0V0 (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
 have hrev_c:ContinuousOn (pRv g0T) (I01):=
  g0Co.comp (f:=fun t:RR => 1 - t) (s:=I01)
   (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have hγ0_U:∀ t ∈ I01,g0T t ∈ U:=fun t ht => V0sU (g0V0 t ht)
 have hrLf:pLf (pRv g0T) (frR nP (-32768) 0 ⟨cN.getD i.val 0,hj1⟩) 1=
  frR bP 32768 0 ⟨cN.getD i.val 0,hj1⟩:=by
  rw [<- h0Lf ⟨cN.getD i.val 0,hj1⟩];exact plRev g0Co hγ0_U (by simp [g0T,pCat,seg,(base_sp _).2])
 have hEqC:=plCat g0Co (continuous_star.comp_continuousOn hrev_c) hγ0_U
  (pJmU hrev_U)
  (by show g0T 1=star (g0T (1 - 0));rw [sub_zero,show g0T 1= -1 / 2 by simp [g0T,pCat,seg];norm_num];norm_num)
  (by show cMap _=g0T 0;rw [show g0T 0=1 / 2 by simp [g0T,pCat,seg]];exact (base_sp i).2)
 have h2:pLf (pCnj (pRv g0T)) (frR nP (-32768) 0 i) 1=frR bP 32768 0 (permA i):=by
  have hdd:=dCdc (frR nP (-32768) 0 i);rw [<- hdd,hcj1,plCnj hrev_c hrev_U
   (by show cMap _=g0T (1 - 0);rw [sub_zero,show g0T 1= -1 / 2 by simp [g0T,pCat,seg];norm_num,<- htm_n];exact (neg_sp ⟨cN.getD i.val 0,hj1⟩).2),
   hrLf,hcj2]
  exact congrArg (frR bP 32768 0) (Fin.ext (pAeC i))
 exact hEqC.trans (by
  change pLf (pCnj (pRv g0T)) (pLf g0T (frR bP 32768 0 i) 1) 1=_;rw [h0Lf i,h2])
lemma l1Mp (i:Fin 28):pLf loop1 (frR bP 32768 0 i) 1=frR bP 32768 0 (permB i):=by
 have hU_ht:=hUhr (x:=1 / 2) (by norm_num) (by norm_num) (1 / 2) (1 / 2+I / 2) (by norm_num) (by simp)
 have hU_h32t:=hUhi (y:=1 / 2) (by norm_num) (1 / 2+I / 2) (3 / 2+I / 2) (by simp) (by simp)
 have hU_32t32:=hUhr (x:=3 / 2) (by norm_num) (by norm_num) (3 / 2+I / 2) (3 / 2) (by simp) (by norm_num)
 let γ1Top:RR->CC:=pCat (seg (1 / 2) (1 / 2+I / 2))
  (pCat (seg (1 / 2+I / 2) (3 / 2+I / 2)) (seg (3 / 2+I / 2) (3 / 2)))
 have h1Co:ContinuousOn γ1Top (I01):=
  coCat (coSeg _ _)
   (coCat (coSeg _ _) (coSeg _ _) (by simp [seg])) (by simp [pCat,seg])
 have hγ1_U:∀ t ∈ I01,γ1Top t ∈ U:=pCmU hU_ht (pCmU hU_h32t hU_32t32);have h1Lf:∀ k:Fin 28,pLf γ1Top (frR bP 32768 0 k) 1=frR qP 98304 0 k:=fun k => by
  dsimp only [γ1Top];rw [plCat (coSeg _ _) (coCat (coSeg _ _) (coSeg _ _) (by simp [seg]))
   hU_ht (pCmU hU_h32t hU_32t32) (by simp [pCat,seg]) (by rw [seg_zero];exact (base_sp k).2),
   lift_top k,lift_p32 k]
 have hl1E:loop1=pCat (pCnj γ1Top) (pRv γ1Top):=by
  have htr:∀ t:RR,1 - star (g0T t)=γ1Top t:=fun t => by
   simp only [g0T,γ1Top,pCat];by_cases h1:t<=1 / 2
   · simp only [h1,↓reduceIte,seg,star_add,star_mul',star_div₀,star_ofNat,star_one,star_def,conj_ofReal,conj_I];push_cast;ring
   · simp only [h1,↓reduceIte]
     by_cases h2:2*t - 1<=1 / 2 <;>
      (simp only [h2,↓reduceIte,seg,star_add,star_mul',star_div₀,star_ofNat,star_one,star_neg,star_def,conj_ofReal,conj_I];push_cast;ring)
  funext t;simp only [loop1,loop0,pCat,pCnj,pRv];by_cases h:t<=1 / 2
  · simp only [h,↓reduceIte];simpa using congrArg star (htr (2*t))
  · simp only [h,↓reduceIte];exact htr (1 - (2*t - 1))
 obtain ⟨hj1,hcj1⟩:=conj_idx okF.1 okF.2.2.2.2.2.2.1 i;obtain ⟨hj2,hcj2⟩:=conj_idx okF.2.2.1 okF.2.2.2.2.2.2.2.2 ⟨cH.getD i.val 0,hj1⟩;rw [hl1E];have hrev_c:ContinuousOn (pRv γ1Top) (I01):=
  h1Co.comp (f:=fun t:RR => 1 - t) (s:=I01)
   (cOc.sub cOi) fun t ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have hrev_U:∀ t ∈ I01,pRv γ1Top t ∈ U:=fun t ht => hγ1_U (1 - t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have hγ1_0:γ1Top 0=1 / 2:=by simp [γ1Top,pCat,seg]
 have hγ1_1:γ1Top 1=3 / 2:=by simp [γ1Top,pCat,seg];norm_num
 have h1:pLf (pCnj γ1Top) (frR bP 32768 0 i) 1=
  frR qP 98304 0 ⟨cQ.getD (cH.getD i.val 0) 0,hj2⟩:=by
  have hdd:=dCdc (frR bP 32768 0 i);rw [<- hdd,hcj1,plCnj h1Co hγ1_U (by rw [hγ1_0];exact (base_sp _).2),
   h1Lf ⟨cH.getD i.val 0,hj1⟩,hcj2]
 have h2:pLf (pRv γ1Top) (frR qP 98304 0 ⟨cQ.getD (cH.getD i.val 0) 0,hj2⟩) 1=
  frR bP 32768 0 (permB i):=by
  rw [show (⟨cQ.getD (cH.getD i.val 0) 0,hj2⟩:Fin 28)=permB i from Fin.ext (pBeC i),
    <- h1Lf (permB i)]
  exact plRev h1Co hγ1_U (by rw [hγ1_0];exact (base_sp (permB i)).2)
 exact (plCat (continuous_star.comp_continuousOn h1Co) hrev_c (pJmU hγ1_U) hrev_U
  (by show star (γ1Top 1)=γ1Top (1 - 0);rw [sub_zero,hγ1_1];norm_num)
  (by show cMap _=star (γ1Top 0);rw [hγ1_0,(base_sp i).2];norm_num)).trans
  (by change pLf (pRv γ1Top) (pLf (pCnj γ1Top) (frR bP 32768 0 i) 1) 1=_;rw [h1,h2])
noncomputable def mod2Out_proof:Mod2Out:=
 mkM2O (frR bP 32768 0)
  (frInj okF.1 okF.2.2.2.1 base_len)
  (fun i => (base_sp i).2) l0Mp l1Mp
end Mo275684.Mod2
namespace Mo275684
noncomputable def mod2Out:Mod2Out:=Mod2.mod2Out_proof
end Mo275684

/-! ===== MOD3 ===== -/

/-!
# Module 3 (`Mod3_TraceFrob`) for `mo-275684`

Proves separability, degree, leading coefficient, Frobenius elements of orders `9, 10, 7`
(at primes `5, 23, 43`), denominator nonvanishing, and trace orthogonality at `t = 2`
for `Mo275684.polyF2`.
-/

namespace Mo275684.Mod3

open Polynomial
open scoped Polynomial

/-! ### 1. Pure `List Int` / `List Nat` polynomial kernels and soundness -/

def pTrimZ : List Int → List Int
  | [] => []
  | a :: as =>
    match pTrimZ as with
    | [] => if a == 0 then [] else [a]
    | bs => a :: bs

def pAddZ : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: as, b :: bs => (a + b) :: pAddZ as bs

def pSubZ : List Int → List Int → List Int
  | [], q => q.map (fun b => -b)
  | p, [] => p
  | a :: as, b :: bs => (a - b) :: pSubZ as bs

def pScaleZ (c : Int) (p : List Int) : List Int :=
  p.map (fun a => c * a)

def pMulZ : List Int → List Int → List Int
  | [], _ => []
  | a :: as, q => pAddZ (pScaleZ a q) (0 :: pMulZ as q)

def pPowZ (p : List Int) : Nat → List Int
  | 0 => [1]
  | n + 1 => pMulZ p (pPowZ p n)

def pDerivAuxZ (i : Int) : List Int → List Int
  | [] => []
  | a :: as => (i * a) :: pDerivAuxZ (i + 1) as

def pDerivZ : List Int → List Int
  | [] => []
  | _ :: as => pDerivAuxZ 1 as

def pEqZ (p q : List Int) : Bool :=
  pTrimZ p == pTrimZ q

noncomputable def toIntPoly : List Int → ℤ[X]
  | [] => 0
  | a :: as => C a + X * toIntPoly as

lemma toIntPoly_trim (p : List Int) : toIntPoly (pTrimZ p) = toIntPoly p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [pTrimZ]
    cases h : pTrimZ as with
    | nil =>
      rw [h] at ih
      simp only [toIntPoly] at ih ⊢
      by_cases ha : a = 0
      · simp [ha, ← ih, toIntPoly]
      · simp [ha, ← ih, toIntPoly]
    | cons b bs =>
      rw [h] at ih
      simp only [toIntPoly] at ih ⊢
      rw [ih]

lemma toIntPoly_eq_of_pEqZ {p q : List Int} (h : pEqZ p q = true) :
    toIntPoly p = toIntPoly q := by
  rw [← toIntPoly_trim p, ← toIntPoly_trim q]
  simp only [pEqZ, beq_iff_eq] at h
  rw [h]

lemma toIntPoly_add (p q : List Int) : toIntPoly (pAddZ p q) = toIntPoly p + toIntPoly q := by
  induction p generalizing q with
  | nil => simp [pAddZ, toIntPoly]
  | cons a as ih =>
    cases q with
    | nil => simp [pAddZ, toIntPoly]
    | cons b bs =>
      simp only [pAddZ, toIntPoly, ih, map_add]
      ring

lemma toIntPoly_neg_map (q : List Int) : toIntPoly (q.map fun b => -b) = -toIntPoly q := by
  induction q with
  | nil => simp [toIntPoly]
  | cons b bs ih =>
    simp only [List.map_cons, toIntPoly, ih, map_neg]
    ring

lemma toIntPoly_sub (p q : List Int) : toIntPoly (pSubZ p q) = toIntPoly p - toIntPoly q := by
  induction p generalizing q with
  | nil => simp [pSubZ, toIntPoly, toIntPoly_neg_map]
  | cons a as ih =>
    cases q with
    | nil => simp [pSubZ, toIntPoly]
    | cons b bs =>
      simp only [pSubZ, toIntPoly, ih, map_sub]
      ring

lemma toIntPoly_scale (c : Int) (p : List Int) :
    toIntPoly (pScaleZ c p) = C c * toIntPoly p := by
  induction p with
  | nil => simp [pScaleZ, toIntPoly]
  | cons a as ih =>
    simp only [pScaleZ, List.map_cons, toIntPoly, map_mul] at ih ⊢
    rw [ih]
    ring

lemma toIntPoly_mul (p q : List Int) : toIntPoly (pMulZ p q) = toIntPoly p * toIntPoly q := by
  induction p with
  | nil => simp [pMulZ, toIntPoly]
  | cons a as ih =>
    simp only [pMulZ, toIntPoly, toIntPoly_add, toIntPoly_scale, ih, map_zero, zero_add]
    ring

lemma toIntPoly_pow (p : List Int) (n : Nat) : toIntPoly (pPowZ p n) = toIntPoly p ^ n := by
  induction n with
  | zero => simp [pPowZ, toIntPoly]
  | succ n ih =>
    simp only [pPowZ, toIntPoly_mul, ih, pow_succ']

lemma toIntPoly_derivAux (k : Int) (p : List Int) :
    toIntPoly (pDerivAuxZ k p) = C k * toIntPoly p + X * derivative (toIntPoly p) := by
  induction p generalizing k with
  | nil => simp [pDerivAuxZ, toIntPoly]
  | cons a as ih =>
    simp only [pDerivAuxZ, toIntPoly, ih, derivative_C, zero_add, derivative_mul,
      derivative_X, one_mul, map_mul, map_add, map_one]
    ring

lemma toIntPoly_deriv (p : List Int) : toIntPoly (pDerivZ p) = derivative (toIntPoly p) := by
  cases p with
  | nil => simp [pDerivZ, toIntPoly]
  | cons a as =>
    simp only [pDerivZ, toIntPoly, toIntPoly_derivAux, derivative_add, derivative_C, zero_add,
      derivative_mul, derivative_X, one_mul, map_one]

lemma toIntPoly_coeff (p : List Int) (n : Nat) :
    (toIntPoly p).coeff n = p.getD n 0 := by
  induction p generalizing n with
  | nil => simp [toIntPoly]
  | cons a as ih =>
    cases n with
    | zero => simp [toIntPoly]
    | succ n =>
      rw [toIntPoly, coeff_add, coeff_C_of_ne_zero (Nat.succ_ne_zero n), zero_add, coeff_X_mul, ih]
      rfl

lemma toIntPoly_natDegree_lt (p : List Int) : (toIntPoly p).natDegree < p.length ∨ toIntPoly p = 0 := by
  induction p with
  | nil => right; simp [toIntPoly]
  | cons a as ih =>
    rcases ih with h | h
    · left
      simp only [toIntPoly, List.length_cons]
      have h1 : (C a + X * toIntPoly as).natDegree ≤ max (C a).natDegree (X * toIntPoly as).natDegree :=
        natDegree_add_le _ _
      have h2 : (X * toIntPoly as).natDegree ≤ (toIntPoly as).natDegree + 1 := by
        simpa [add_comm] using natDegree_mul_le (p := X) (q := toIntPoly as)
      have h3 : (C a).natDegree = 0 := natDegree_C a
      omega
    · simp only [toIntPoly, h, mul_zero, add_zero, List.length_cons]
      left
      simp

/-! ### 2. `List Nat` arithmetic modulo `p` -/

def pTrimN (p : Nat) : List Nat → List Nat
  | [] => []
  | a :: as =>
    let r := a % p
    match pTrimN p as with
    | [] => if r == 0 then [] else [r]
    | bs => r :: bs

def pAddN (p : Nat) : List Nat → List Nat → List Nat
  | [], q => q.map (fun b => b % p)
  | f, [] => f.map (fun a => a % p)
  | a :: as, b :: bs => ((a + b) % p) :: pAddN p as bs

def pSubN (p : Nat) : List Nat → List Nat → List Nat
  | [], q => q.map (fun b => (p - b % p) % p)
  | f, [] => f.map (fun a => a % p)
  | a :: as, b :: bs => ((a % p + (p - b % p)) % p) :: pSubN p as bs

def pScaleN (p c : Nat) (f : List Nat) : List Nat :=
  f.map (fun a => (c * a) % p)

def pMulN (p : Nat) : List Nat → List Nat → List Nat
  | [], _ => []
  | a :: as, q => pAddN p (pScaleN p a q) (0 :: pMulN p as q)

def pDerivAuxN (p i : Nat) : List Nat → List Nat
  | [] => []
  | a :: as => ((i * a) % p) :: pDerivAuxN p (i + 1) as

def pDerivN (p : Nat) : List Nat → List Nat
  | [] => []
  | _ :: as => pDerivAuxN p 1 as

def pEqN (p : Nat) (f q : List Nat) : Bool :=
  pTrimN p f == pTrimN p q

-- Recursive modulo by a monic polynomial `g` (degree `d = g.length - 1`) in ascending order.
def pModStepN (p : Nat) (g : List Nat) (c : Nat) (r : List Nat) : List Nat :=
  let cm := c % p
  if cm == 0 then pTrimN p r
  else
    let d := g.length - 1
    let shift := if r.length ≥ d then r.length - d else 0
    let sub := List.replicate shift 0 ++ pScaleN p cm g.dropLast
    pTrimN p (pSubN p r sub)

def pModAuxN (p : Nat) (g : List Nat) : List Nat → List Nat
  | [] => []
  | a :: as =>
    let r := a :: pModAuxN p g as
    let r' := pTrimN p r
    if r'.length ≥ g.length then
      match r'.reverse with
      | [] => []
      | lead :: rest => pModStepN p g lead rest.reverse
    else r'

def pModMonicN (p : Nat) (f g : List Nat) : List Nat :=
  pModAuxN p g f

def pPowModN (p : Nat) (g : List Nat) (base : List Nat) : Nat → List Nat
  | 0 => [1 % p]
  | n + 1 =>
    let b := pModMonicN p base g
    let half := pPowModN p g (pMulN p b b) ((n + 1) / 2)
    if (n + 1) % 2 == 0 then half
    else pModMonicN p (pMulN p b half) g
termination_by n => n

noncomputable def toModPoly (p : Nat) : List Nat → (ZMod p)[X]
  | [] => 0
  | a :: as => C (a : ZMod p) + X * toModPoly p as

lemma toModPoly_map_mod (p : Nat) (f : List Nat) :
    toModPoly p (f.map fun a => a % p) = toModPoly p f := by
  induction f with
  | nil => rfl
  | cons a as ih =>
    simp [toModPoly, ih, ZMod.natCast_mod]

lemma toModPoly_trim (p : Nat) (f : List Nat) :
    toModPoly p (pTrimN p f) = toModPoly p f := by
  induction f with
  | nil => rfl
  | cons a as ih =>
    simp only [pTrimN]
    cases h : pTrimN p as with
    | nil =>
      rw [h] at ih
      simp only [toModPoly] at ih ⊢
      by_cases ha : a % p = 0
      · simp [ha, ← ih, toModPoly, ← ZMod.natCast_mod a p]
      · simp [ha, ← ih, toModPoly]
    | cons b bs =>
      rw [h] at ih
      simp only [toModPoly] at ih ⊢
      rw [ih, ZMod.natCast_mod]

lemma toModPoly_eq_of_pEqN {p : Nat} {f q : List Nat} (h : pEqN p f q = true) :
    toModPoly p f = toModPoly p q := by
  rw [← toModPoly_trim p f, ← toModPoly_trim p q]
  simp only [pEqN, beq_iff_eq] at h
  rw [h]

lemma toModPoly_add (p : Nat) (f q : List Nat) :
    toModPoly p (pAddN p f q) = toModPoly p f + toModPoly p q := by
  induction f generalizing q with
  | nil => simp [pAddN, toModPoly, toModPoly_map_mod]
  | cons a as ih =>
    cases q with
    | nil => simp [pAddN, toModPoly, toModPoly_map_mod]
    | cons b bs =>
      simp only [pAddN, toModPoly, ih, ZMod.natCast_mod, Nat.cast_add, map_add]
      ring

lemma toModPoly_sub_aux (p : Nat) [NeZero p] (b : Nat) :
    (((p - b % p) % p : Nat) : ZMod p) = -(b : ZMod p) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hlt : b % p < p := Nat.mod_lt b hp
  rw [ZMod.natCast_mod, Nat.cast_sub (Nat.le_of_lt hlt)]
  simp [ZMod.natCast_mod]

lemma toModPoly_sub_cons (p : Nat) [NeZero p] (a b : Nat) :
    (((a % p + (p - b % p)) % p : Nat) : ZMod p) = (a : ZMod p) - (b : ZMod p) := by
  rw [ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod]
  have h := toModPoly_sub_aux p b
  rw [ZMod.natCast_mod] at h
  rw [h, sub_eq_add_neg]

lemma toModPoly_sub (p : Nat) [NeZero p] (f q : List Nat) :
    toModPoly p (pSubN p f q) = toModPoly p f - toModPoly p q := by
  induction f generalizing q with
  | nil =>
    simp only [pSubN, toModPoly, zero_sub]
    induction q with
    | nil => simp [toModPoly]
    | cons b bs ih =>
      simp only [List.map_cons, toModPoly, ih, toModPoly_sub_aux, map_neg]
      ring
  | cons a as ih =>
    cases q with
    | nil => simp [pSubN, toModPoly, toModPoly_map_mod]
    | cons b bs =>
      simp only [pSubN, toModPoly, ih, toModPoly_sub_cons, map_sub]
      ring

lemma toModPoly_scale (p c : Nat) (f : List Nat) :
    toModPoly p (pScaleN p c f) = C (c : ZMod p) * toModPoly p f := by
  induction f with
  | nil => simp [pScaleN, toModPoly]
  | cons a as ih =>
    simp only [pScaleN, List.map_cons, toModPoly, ZMod.natCast_mod, Nat.cast_mul, map_mul] at ih ⊢
    rw [ih]
    ring

lemma toModPoly_mul (p : Nat) (f q : List Nat) :
    toModPoly p (pMulN p f q) = toModPoly p f * toModPoly p q := by
  induction f with
  | nil => simp [pMulN, toModPoly]
  | cons a as ih =>
    simp only [pMulN, toModPoly, toModPoly_add, toModPoly_scale, ih, Nat.cast_zero, map_zero,
      zero_add]
    ring

lemma toModPoly_derivAux (p k : Nat) (f : List Nat) :
    toModPoly p (pDerivAuxN p k f) = C (k : ZMod p) * toModPoly p f + X * derivative (toModPoly p f) := by
  induction f generalizing k with
  | nil => simp [pDerivAuxN, toModPoly]
  | cons a as ih =>
    simp only [pDerivAuxN, toModPoly, ih, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, derivative_C, zero_add, derivative_mul, derivative_X,
      one_mul, map_mul, map_add, map_one]
    ring

lemma toModPoly_deriv (p : Nat) (f : List Nat) :
    toModPoly p (pDerivN p f) = derivative (toModPoly p f) := by
  cases f with
  | nil => simp [pDerivN, toModPoly]
  | cons a as =>
    simp only [pDerivN, toModPoly, toModPoly_derivAux, Nat.cast_one, derivative_add, derivative_C,
      zero_add, derivative_mul, derivative_X, one_mul, map_one]

lemma toModPoly_append_zero (p k : Nat) (f : List Nat) :
    toModPoly p (List.replicate k 0 ++ f) = X ^ k * toModPoly p f := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, toModPoly, Nat.cast_zero, map_zero, zero_add,
      ih, pow_succ']
    ring

lemma toModPoly_append (p : Nat) (f q : List Nat) :
    toModPoly p (f ++ q) = toModPoly p f + X ^ f.length * toModPoly p q := by
  induction f with
  | nil => simp [toModPoly]
  | cons a as ih =>
    simp only [List.cons_append, toModPoly, ih, List.length_cons, pow_succ']
    ring

lemma toModPoly_eq_mod_of_dvd_sub {p : Nat} {f r g : List Nat}
    (h : ∃ q : (ZMod p)[X], toModPoly p f - toModPoly p r = q * toModPoly p g) :
    ∃ q : (ZMod p)[X], toModPoly p f = toModPoly p r + q * toModPoly p g := by
  obtain ⟨q, hq⟩ := h
  exact ⟨q, by linear_combination hq⟩

lemma toModPoly_dropLast_of_last_one {p : Nat} {g : List Nat}
    (hg_ne : g ≠ []) (hg_last : g.getLast hg_ne = 1) :
    toModPoly p g = toModPoly p g.dropLast + X ^ (g.length - 1) := by
  have hsplit : g.dropLast ++ [1] = g := by
    rw [← hg_last]
    exact List.dropLast_append_getLast hg_ne
  conv_lhs => rw [← hsplit]
  rw [toModPoly_append]
  have hlen : g.dropLast.length = g.length - 1 := by simp
  rw [hlen]
  simp [toModPoly]

lemma toModPoly_modStep_dvd {p : Nat} [NeZero p] {g r : List Nat} (lead : Nat)
    (hg_ne : g ≠ []) (hg_last : g.getLast hg_ne = 1)
    (hr_len : r.length ≥ g.length - 1) :
    ∃ q : (ZMod p)[X],
      toModPoly p (r ++ [lead]) - toModPoly p (pModStepN p g lead r) = q * toModPoly p g := by
  simp only [pModStepN]
  by_cases hcm : lead % p = 0
  · simp only [hcm, beq_self_eq_true, ↓reduceIte, toModPoly_trim, toModPoly_append, toModPoly,
      mul_zero, add_zero]
    have hlead : (lead : ZMod p) = 0 := by rw [← ZMod.natCast_mod, hcm, Nat.cast_zero]
    exact ⟨0, by simp [hlead]⟩
  · have hbeq : (lead % p == 0) = false := by simp [hcm]
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, toModPoly_trim, toModPoly_sub,
      toModPoly_append_zero, toModPoly_scale, ZMod.natCast_mod, hr_len, ↓reduceIte]
    refine ⟨C (lead : ZMod p) * X ^ (r.length - (g.length - 1)), ?_⟩
    rw [toModPoly_append, toModPoly_dropLast_of_last_one hg_ne hg_last]
    have hlen : r.length - (g.length - 1) + (g.length - 1) = r.length :=
      Nat.sub_add_cancel hr_len
    have hpow : X ^ (r.length - (g.length - 1)) * X ^ (g.length - 1) = (X : (ZMod p)[X]) ^ r.length := by
      rw [← pow_add, hlen]
    simp only [toModPoly, mul_zero, add_zero]
    rw [← hpow]
    ring

lemma toModPoly_modAux_dvd {p : Nat} [NeZero p] {g f : List Nat}
    (hg_ne : g ≠ []) (hg_last : g.getLast hg_ne = 1) :
    ∃ q : (ZMod p)[X], toModPoly p f - toModPoly p (pModAuxN p g f) = q * toModPoly p g := by
  induction f with
  | nil => exact ⟨0, by simp [pModAuxN]⟩
  | cons a as ih =>
    obtain ⟨q0, hq0⟩ := ih
    simp only [pModAuxN]
    set r' := pTrimN p (a :: pModAuxN p g as) with hr'_def
    have hr'_eq : toModPoly p r' = toModPoly p (a :: pModAuxN p g as) := toModPoly_trim p _
    by_cases hlen : r'.length ≥ g.length
    · simp only [hlen, ↓reduceIte]
      have hne : r'.reverse ≠ [] := by
        intro hnil
        have : r'.length = 0 := by simpa using congrArg List.length hnil
        have hgpos : 0 < g.length := List.length_pos_of_ne_nil hg_ne
        omega
      cases hrev : r'.reverse with
      | nil => exact absurd hrev hne
      | cons lead rest =>
        have hr_eq : r' = rest.reverse ++ [lead] := by
          have := congrArg List.reverse hrev
          simpa using this
        have hrest_len : rest.reverse.length ≥ g.length - 1 := by
          have := congrArg List.length hr_eq
          simp only [List.length_append, List.length_singleton] at this
          omega
        obtain ⟨q1, hq1⟩ := toModPoly_modStep_dvd (p := p) lead hg_ne hg_last hrest_len
        refine ⟨X * q0 + q1, ?_⟩
        rw [← hr_eq, hr'_eq] at hq1
        simp only [toModPoly] at hq1 ⊢
        linear_combination X * hq0 + hq1
    · simp only [hlen, ↓reduceIte]
      refine ⟨X * q0, ?_⟩
      rw [hr'_eq]
      simp only [toModPoly]
      linear_combination X * hq0

lemma eval_pow_eq_of_powModN {p : Nat} [NeZero p] {g base r : List Nat} (n : Nat) {K : Type*} [CommRing K]
    (φ : ZMod p →+* K) (ξ : K)
    (hg_ne : g ≠ []) (hg_last : g.getLast hg_ne = 1)
    (hg_root : eval₂ φ ξ (toModPoly p g) = 0)
    (hres : pEqN p (pPowModN p g base n) r = true) :
    (eval₂ φ ξ (toModPoly p base)) ^ n = eval₂ φ ξ (toModPoly p r) := by
  have hcore : ∀ m (b : List Nat),
      eval₂ φ ξ (toModPoly p (pPowModN p g b m)) = (eval₂ φ ξ (toModPoly p b)) ^ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro b
      cases m with
      | zero =>
        simp [pPowModN, toModPoly, ZMod.natCast_mod]
      | succ m' =>
        rw [pPowModN]
        have hb : eval₂ φ ξ (toModPoly p (pModMonicN p b g)) = eval₂ φ ξ (toModPoly p b) := by
          obtain ⟨q, hq⟩ := toModPoly_modAux_dvd (p := p) (f := b) hg_ne hg_last
          have hev := congrArg (eval₂ φ ξ) hq
          simp only [eval₂_sub, eval₂_mul, hg_root, mul_zero] at hev
          exact (sub_eq_zero.mp hev).symm
        have hlt : (m' + 1) / 2 < m' + 1 := Nat.div_lt_self (Nat.succ_pos m') (by norm_num)
        have hhalf := ih ((m' + 1) / 2) hlt (pMulN p (pModMonicN p b g) (pModMonicN p b g))
        rw [toModPoly_mul, eval₂_mul, hb, ← pow_two, ← pow_mul] at hhalf
        by_cases hpar : (m' + 1) % 2 = 0
        · simp only [hpar, beq_self_eq_true, ↓reduceIte, hhalf]
          congr 1
          omega
        · have hbeq : ((m' + 1) % 2 == 0) = false := by simp [hpar]
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨q, hq⟩ := toModPoly_modAux_dvd (p := p)
            (f := pMulN p (pModMonicN p b g) (pPowModN p g (pMulN p (pModMonicN p b g) (pModMonicN p b g)) ((m' + 1) / 2)))
            hg_ne hg_last
          have hev := congrArg (eval₂ φ ξ) hq
          simp only [eval₂_sub, eval₂_mul, hg_root, mul_zero] at hev
          rw [pModMonicN, ← sub_eq_zero.mp hev]
          rw [toModPoly_mul, eval₂_mul, hb, hhalf, ← pow_succ']
          congr 1
          omega
  rw [← toModPoly_eq_of_pEqN hres, hcore]

lemma toModPoly_eq_map_int (p : Nat) [NeZero p] (zs : List Int) (ns : List Nat)
    (h : pEqN p (zs.map fun z => (z % (p : Int)).toNat) ns = true) :
    (toIntPoly zs).map (Int.castRingHom (ZMod p)) = toModPoly p ns := by
  have hmap : ∀ ls : List Int,
      (toIntPoly ls).map (Int.castRingHom (ZMod p)) =
      toModPoly p (ls.map fun z => (z % (p : Int)).toNat) := by
    intro ls
    induction ls with
    | nil => simp [toIntPoly, toModPoly]
    | cons a as ih =>
      simp only [toIntPoly, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
        Polynomial.map_X, ih, List.map_cons, toModPoly]
      congr 2
      have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
      have hnn : 0 ≤ a % (p : Int) := Int.emod_nonneg a (by omega)
      have hcast : (((a % (p : Int)).toNat : Nat) : ZMod p) = (a : ZMod p) := by
        rw [← Int.cast_natCast (R := ZMod p), Int.toNat_of_nonneg hnn]
        simp
      exact hcast.symm
  rw [hmap, toModPoly_eq_of_pEqN h]

lemma toModPoly_monic_of_last_one {p : Nat} [Fact p.Prime] {g : List Nat}
    (hg_ne : g ≠ []) (hg_last : g.getLast hg_ne = 1) :
    (toModPoly p g).Monic ∧ (toModPoly p g).natDegree = g.length - 1 := by
  have hdeg_lt : ∀ ls : List Nat, (toModPoly p ls).natDegree < ls.length ∨ toModPoly p ls = 0 := by
    intro ls
    induction ls with
    | nil => right; simp [toModPoly]
    | cons a as ih =>
      rcases ih with h | h
      · left
        simp only [toModPoly, List.length_cons]
        have h1 := natDegree_add_le (C (a : ZMod p)) (X * toModPoly p as)
        have h2 : (X * toModPoly p as).natDegree ≤ (toModPoly p as).natDegree + 1 := by
          simpa [add_comm] using natDegree_mul_le (p := X) (q := toModPoly p as)
        have h3 : (C (a : ZMod p)).natDegree = 0 := natDegree_C _
        omega
      · left
        simp [toModPoly, h]
  rw [toModPoly_dropLast_of_last_one hg_ne hg_last]
  have hlt : (toModPoly p g.dropLast).natDegree < g.length - 1 ∨ toModPoly p g.dropLast = 0 := by
    have := hdeg_lt g.dropLast
    simpa using this
  have hdl : degree (toModPoly p g.dropLast) < ((g.length - 1 : Nat) : WithBot Nat) := by
    rcases hlt with h | h
    · exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)
    · rw [h, degree_zero]; exact WithBot.bot_lt_coe _
  have hmon : ((X : (ZMod p)[X]) ^ (g.length - 1) + toModPoly p g.dropLast).Monic :=
    monic_X_pow_add hdl
  have hdeg : ((X : (ZMod p)[X]) ^ (g.length - 1) + toModPoly p g.dropLast).natDegree = g.length - 1 := by
    rw [natDegree_add_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hdl), natDegree_X_pow]
  rw [add_comm] at hmon hdeg
  exact ⟨hmon, hdeg⟩

/-! ### 3. Explicit integer polynomial `polyF2Int` and equality with `polyF2` -/

def eq2List : List Int := [Int.ofNat 10319560704,Int.ofNat 0,Int.negSucc 92876046335,Int.ofNat 6316538609664,Int.ofNat 81302094655488,Int.ofNat 489004960923648,Int.ofNat 1858991141634048,Int.ofNat 5003076855250944,Int.ofNat 10128178766923776,Int.ofNat 16014967919972352,Int.ofNat 20284933687382016,Int.ofNat 20944281708647424,Int.ofNat 17844776615404800,Int.ofNat 12652372553877504,Int.ofNat 7507114224519168,Int.ofNat 3740202480218112,Int.ofNat 1567442463047424,Int.ofNat 552740544926208,Int.ofNat 163837539095040,Int.ofNat 40677138622656,Int.ofNat 8386005454416,Int.ofNat 1406862416448,Int.ofNat 183519494208,Int.ofNat 16674797376,Int.ofNat 697475016,Int.negSucc 48412079,Int.negSucc 8592047,Int.negSucc 363907,Int.ofNat 2187]

def polyCList : List Int := [6, 6, 1]
def polyHList : List Int := [-3, 0, 3, 1]
def polyRList : List Int := [-72, -432, -756, -600, -234, -36, 1]
def polyDList : List Int := pMulZ [0, 1] (pMulZ (pPowZ polyCList 6) (pMulZ (pPowZ polyHList 4) polyRList))
def polyAList : List Int := pMulZ [729] (pMulZ (pPowZ polyCList 12) (pMulZ [0, 0, 0, 1] [4, 3]))
def polyBList : List Int := pMulZ [262144] (pPowZ polyHList 9)
def polyF2List : List Int := pSubZ polyAList (pScaleZ 2 polyBList)

theorem check_eq2 : pEqZ polyF2List eq2List = true := by
  decide +kernel

noncomputable def polyF2Int : ℤ[X] := toIntPoly eq2List

lemma toIntPoly_polyC : toIntPoly polyCList = polyC ℤ := by
  simp [polyCList, toIntPoly, polyC]; ring

lemma toIntPoly_polyH : toIntPoly polyHList = polyH ℤ := by
  simp [polyHList, toIntPoly, polyH]; ring

lemma toIntPoly_polyR : toIntPoly polyRList = polyR ℤ := by
  simp [polyRList, toIntPoly, polyR]; ring

lemma toIntPoly_polyD : toIntPoly polyDList = polyD ℤ := by
  simp only [polyDList, toIntPoly_mul, toIntPoly_pow, toIntPoly_polyC, toIntPoly_polyH,
    toIntPoly_polyR, polyD]
  simp [toIntPoly]
  ring

lemma polyF2Int_eq_polyFt : polyF2Int = polyFt (2 : ℤ) := by
  rw [polyF2Int, ← toIntPoly_eq_of_pEqZ check_eq2]
  simp only [polyF2List, polyAList, polyBList, toIntPoly_sub, toIntPoly_scale, toIntPoly_mul,
    toIntPoly_pow, toIntPoly_polyC, toIntPoly_polyH, polyFt, polyA, polyB]
  simp [toIntPoly]
  ring

lemma polyF2_eq_map_int : polyF2 = polyF2Int.map (Int.castRingHom ℚ) := by
  rw [polyF2Int_eq_polyFt]
  simp [polyF2, polyFt, polyA, polyB, polyC, polyH, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X, map_ofNat]
  norm_num

lemma polyD_rat_eq_map_int : polyD ℚ = (toIntPoly polyDList).map (Int.castRingHom ℚ) := by
  rw [toIntPoly_polyD]
  simp [polyD, polyC, polyH, polyR, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_add, Polynomial.map_X, map_ofNat]

lemma polyF2Int_natDegree : polyF2Int.natDegree = 28 := by
  apply le_antisymm
  · rw [polyF2Int]
    have h := toIntPoly_natDegree_lt eq2List
    rcases h with h | h
    · have hl : eq2List.length = 29 := by decide +kernel
      omega
    · rw [h, natDegree_zero]; omega
  · apply le_natDegree_of_ne_zero
    rw [polyF2Int, toIntPoly_coeff]
    have h28 : eq2List.getD 28 0 = 2187 := by decide +kernel
    omega

lemma polyF2Int_leadingCoeff : polyF2Int.leadingCoeff = 3 ^ 7 := by
  rw [leadingCoeff, polyF2Int_natDegree, polyF2Int, toIntPoly_coeff]
  decide +kernel

theorem polyF2_natDegree_eq : polyF2.natDegree = 28 := by
  rw [polyF2_eq_map_int, natDegree_map_eq_of_injective Int.cast_injective, polyF2Int_natDegree]

theorem polyF2_leadingCoeff_eq : polyF2.leadingCoeff = 3 ^ 7 := by
  rw [polyF2_eq_map_int, leadingCoeff_map_of_injective Int.cast_injective, polyF2Int_leadingCoeff]
  norm_num

/-! ### 4. Frobenius certificates for `p = 5 (d = 9)`, `p = 23 (d = 10)`, `p = 43 (d = 7)` -/

def frob5F : List Nat := [4, 0, 4, 4, 3, 3, 3, 4, 1, 2, 1, 4, 0, 4, 3, 2, 4, 3, 0, 1, 1, 3, 3, 1, 1, 0, 2, 2, 2]
def frob5U : List Nat := [4, 4, 1, 0, 3, 3, 3, 3, 1, 1, 2, 4, 4, 3, 0, 1, 0, 4, 0, 0, 0, 0, 3, 1, 3, 1, 1]
def frob5V : List Nat := [3, 3, 2, 2, 1, 0, 4, 4, 1, 3, 3, 2, 2, 2, 3, 2, 0, 0, 2, 1, 2, 3, 2, 2, 0, 3, 4, 3]
def frob5G : List Nat := [4, 0, 4, 4, 4, 4, 3, 4, 1, 1]
def frob5Q : List Nat := [1, 0, 0, 0, 1, 1, 4, 3, 4, 0, 0, 2, 0, 2, 4, 2, 0, 4, 0, 2]
def frob5Chain : List (List Nat) :=
[
    [0, 1],
    [0, 0, 0, 0, 0, 1],
    [3, 1, 3, 0, 1, 3, 0, 3, 4],
    [1, 4, 0, 3, 2, 2, 4],
    [3, 0, 2, 2, 3, 3, 4, 3, 2],
    [2, 3, 3, 4, 3, 0, 4, 4, 4],
    [1, 3, 4, 1, 3, 4, 4],
    [1, 4, 3, 3, 3, 0, 0, 1],
    [3, 4, 0, 2, 0, 2, 4, 4],
    [0, 1]
  ]
def frob5A3 : List Nat := [0, 4, 2, 2, 0, 1]
def frob5B3 : List Nat := [1, 1, 4, 1, 3, 4, 4, 3, 1]

def frob23F : List Nat := [8, 0, 20, 15, 9, 21, 0, 12, 7, 4, 18, 19, 22, 5, 4, 21, 17, 7, 17, 7, 16, 21, 19, 6, 16, 22, 16, 21, 2]
def frob23U : List Nat := [3, 20, 17, 19, 4, 19, 19, 12, 8, 15, 10, 19, 11, 12, 13, 0, 9, 8, 15, 2, 0, 19, 14, 16, 12, 3, 3]
def frob23V : List Nat := [19, 18, 15, 14, 7, 11, 20, 10, 20, 18, 20, 8, 9, 9, 0, 5, 15, 19, 22, 9, 10, 17, 21, 7, 15, 20, 17, 4]
def frob23G : List Nat := [10, 20, 0, 8, 13, 5, 21, 22, 2, 9, 1]
def frob23Q : List Nat := [10, 3, 19, 13, 17, 13, 13, 15, 12, 16, 19, 0, 13, 5, 10, 15, 8, 3, 2]
def frob23Chain : List (List Nat) :=
[
    [0, 1],
    [11, 10, 15, 2, 8, 7, 19, 19, 21, 20],
    [22, 7, 3, 6, 3, 22, 18, 22, 15, 17],
    [5, 4, 5, 4, 9, 3, 16, 7, 4, 19],
    [16, 6, 6, 11, 10, 16, 6, 14, 8, 6],
    [11, 1, 13, 1, 9, 13, 11, 3, 10, 20],
    [5, 19, 15, 22, 10, 5, 22, 18, 20, 6],
    [3, 2, 6, 22, 19, 1, 8, 22, 2, 16],
    [17, 2, 9, 6, 5, 0, 2, 15, 11, 10],
    [16, 17, 20, 18, 19, 2, 13, 18, 1, 1],
    [0, 1]
  ]
def frob23A2 : List Nat := [0, 3, 21, 10, 14, 2, 9, 18, 1]
def frob23B2 : List Nat := [22, 1, 20, 16, 17, 22, 13, 5, 3, 4]
def frob23A5 : List Nat := [17, 8, 1, 7, 5, 17, 20, 10, 16]
def frob23B5 : List Nat := [16, 12, 20, 14, 11, 15, 15, 13, 18, 13]

def frob43F : List Nat := [35, 0, 29, 16, 40, 9, 16, 27, 26, 29, 1, 2, 41, 33, 39, 8, 20, 29, 27, 32, 36, 3, 6, 21, 9, 29, 40, 1, 37]
def frob43U : List Nat := [16, 22, 1, 32, 35, 37, 3, 26, 17, 42, 0, 41, 23, 15, 37, 0, 40, 3, 17, 29, 3, 20, 14, 41, 6, 32, 8]
def frob43V : List Nat := [6, 2, 39, 33, 22, 36, 12, 2, 14, 31, 34, 8, 26, 12, 41, 12, 18, 42, 1, 39, 25, 38, 24, 21, 2, 15, 8, 12]
def frob43G : List Nat := [23, 18, 6, 7, 16, 28, 13, 1]
def frob43Q : List Nat := [9, 21, 18, 27, 10, 33, 5, 28, 31, 3, 11, 17, 22, 29, 39, 32, 36, 8, 3, 41, 36, 37]
def frob43Chain : List (List Nat) :=
[
    [0, 1],
    [15, 9, 8, 26, 40, 39, 14],
    [5, 39, 38, 40, 17, 3, 21],
    [36, 37, 16, 39, 16, 6, 6],
    [28, 19, 21, 29, 14, 1, 42],
    [24, 20, 11, 27, 40, 25, 40],
    [8, 4, 35, 11, 2, 12, 6],
    [0, 1]
  ]
def frob43A1 : List Nat := [17, 13, 9, 5, 5, 26]
def frob43B1 : List Nat := [17, 28, 0, 10, 17, 7, 35]

-- Separability and factorizations verified in pure List Nat.
def checkFrobCert (p d : Nat) (f u v g q : List Nat) (chain : List (List Nat)) : Bool :=
  pEqN p (eq2List.map fun z => (z % (p : Int)).toNat) f &&
  pEqN p (pAddN p (pMulN p u f) (pMulN p v (pDerivN p f))) [1] &&
  pEqN p (pMulN p g q) f &&
  (g.length == d + 1) &&
  (g.getLastD 0 == 1) &&
  (chain.length == d + 1) &&
  (chain.headD [] == [0, 1]) &&
  (chain.getLastD [] == [0, 1]) &&
  (List.range d).all fun i =>
    pEqN p (pPowModN p g (chain.getD i []) p) (chain.getD (i + 1) [])

def checkDivWit (p : Nat) (g rk a b : List Nat) : Bool :=
  pEqN p (pAddN p (pMulN p a g) (pMulN p b (pSubN p rk [0, 1]))) [1]

theorem check_frob5 : checkFrobCert 5 9 frob5F frob5U frob5V frob5G frob5Q frob5Chain = true := by
  decide +kernel

theorem check_frob5_d3 : checkDivWit 5 frob5G (frob5Chain.getD 3 []) frob5A3 frob5B3 = true := by
  decide +kernel

theorem check_frob23 : checkFrobCert 23 10 frob23F frob23U frob23V frob23G frob23Q frob23Chain = true := by
  decide +kernel

theorem check_frob23_d2 : checkDivWit 23 frob23G (frob23Chain.getD 2 []) frob23A2 frob23B2 = true := by
  decide +kernel

theorem check_frob23_d5 : checkDivWit 23 frob23G (frob23Chain.getD 5 []) frob23A5 frob23B5 = true := by
  decide +kernel

theorem check_frob43 : checkFrobCert 43 7 frob43F frob43U frob43V frob43G frob43Q frob43Chain = true := by
  decide +kernel

theorem check_frob43_d1 : checkDivWit 43 frob43G (frob43Chain.getD 1 []) frob43A1 frob43B1 = true := by
  decide +kernel

-- Prove separability of `polyF2` from the mod-5 Bezout witness via Gauss's lemma.
lemma isCoprime_frob5 :
    IsCoprime (polyF2Int.map (Int.castRingHom (ZMod 5)))
      (derivative (polyF2Int.map (Int.castRingHom (ZMod 5)))) := by
  have hc := check_frob5
  simp only [checkFrobCert, Bool.and_eq_true] at hc
  have hf : polyF2Int.map (Int.castRingHom (ZMod 5)) = toModPoly 5 frob5F :=
    toModPoly_eq_map_int 5 eq2List frob5F hc.1.1.1.1.1.1.1.1
  have hbez := toModPoly_eq_of_pEqN hc.1.1.1.1.1.1.1.2
  simp only [toModPoly_add, toModPoly_mul, toModPoly_deriv, toModPoly, Nat.cast_one, mul_zero,
    add_zero] at hbez
  rw [hf]
  exact ⟨toModPoly 5 frob5U, toModPoly 5 frob5V, hbez⟩

lemma zmod5_3pow7_int_ne : ((3 ^ 7 : ℤ) : ZMod 5) ≠ 0 := by decide
lemma zmod5_3pow7_ne : (3 ^ 7 : ZMod 5) ≠ 0 := by decide
lemma zmod23_3pow7_ne : (3 ^ 7 : ZMod 23) ≠ 0 := by decide
lemma zmod43_3pow7_ne : (3 ^ 7 : ZMod 43) ≠ 0 := by decide

theorem polyF2_separable_proof : polyF2.Separable := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [Polynomial.Separable]
  by_contra hnc
  set fQ := polyF2
  set gQ := EuclideanDomain.gcd fQ (derivative fQ)
  have hfQ_ne : fQ ≠ 0 := by
    intro h0
    have := polyF2_natDegree_eq
    rw [show polyF2 = fQ from rfl, h0, natDegree_zero] at this
    omega
  have hgQ_ne : gQ ≠ 0 := by
    intro h0
    exact hfQ_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left fQ (derivative fQ)))
  have hgQ_not_unit : ¬ IsUnit gQ := by
    intro hu
    have hcop : IsCoprime fQ (derivative fQ) := by
      have hg_bez := EuclideanDomain.gcd_eq_gcd_ab fQ (derivative fQ)
      obtain ⟨u, hu_eq⟩ := hu
      refine ⟨EuclideanDomain.gcdA fQ (derivative fQ) * ↑u⁻¹,
              EuclideanDomain.gcdB fQ (derivative fQ) * ↑u⁻¹, ?_⟩
      calc
        EuclideanDomain.gcdA fQ (derivative fQ) * ↑u⁻¹ * fQ +
            EuclideanDomain.gcdB fQ (derivative fQ) * ↑u⁻¹ * derivative fQ
          = (fQ * EuclideanDomain.gcdA fQ (derivative fQ) +
              derivative fQ * EuclideanDomain.gcdB fQ (derivative fQ)) * ↑u⁻¹ := by ring
        _ = gQ * ↑u⁻¹ := by rw [← hg_bez]
        _ = 1 := by rw [← hu_eq]; simp
    exact hnc hcop
  have hgQ_deg : 1 ≤ gQ.natDegree := by
    by_contra h0
    have hd : gQ.natDegree = 0 := by omega
    rw [eq_C_of_natDegree_eq_zero hd] at hgQ_not_unit hgQ_ne
    exact hgQ_not_unit (IsUnit.map C (isUnit_iff_ne_zero.mpr (by simpa using hgQ_ne)))
  -- Clear denominators to obtain a primitive integer polynomial dividing `polyF2Int` and `polyF2Int'`.
  obtain ⟨s, hs⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ)
    (gQ.support.image gQ.coeff)
  have hs_ne : (s : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
  have hlift : ∃ h : ℤ[X], h.map (Int.castRingHom ℚ) = C (s : ℚ) * gQ := by
    have hcoeff : ∀ n : ℕ, ∃ z : ℤ, (z : ℚ) = (s : ℚ) * gQ.coeff n := by
      intro n
      by_cases hn : n ∈ gQ.support
      · obtain ⟨z, hz⟩ := hs (gQ.coeff n) (Finset.mem_image_of_mem _ hn)
        exact ⟨z, by simpa [Algebra.smul_def] using hz⟩
      · have h0 : gQ.coeff n = 0 := notMem_support_iff.mp hn
        exact ⟨0, by simp [h0]⟩
    choose z hz using hcoeff
    refine ⟨∑ n ∈ gQ.support, monomial n (z n), ?_⟩
    ext n
    simp only [coeff_map, finsetSum_coeff, coeff_monomial, coeff_C_mul]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · exact hz n
    · have h0 : gQ.coeff n = 0 := notMem_support_iff.mp hn
      simp [h0]
  obtain ⟨h, hh⟩ := hlift
  have hh_ne : h ≠ 0 := by
    intro h0
    rw [h0, Polynomial.map_zero] at hh
    have hcs : C (s : ℚ) ≠ 0 := C_ne_zero.mpr (Int.cast_ne_zero.mpr hs_ne)
    exact (mul_ne_zero hcs hgQ_ne) hh.symm
  set gp := h.primPart
  have hgp_prim : gp.IsPrimitive := isPrimitive_primPart h
  have hgp_dvd_fQ : gp.map (Int.castRingHom ℚ) ∣ polyF2Int.map (Int.castRingHom ℚ) := by
    rw [← polyF2_eq_map_int]
    have h1 : gQ ∣ fQ := EuclideanDomain.gcd_dvd_left fQ (derivative fQ)
    have h2 : gp.map (Int.castRingHom ℚ) ∣ h.map (Int.castRingHom ℚ) := by
      have hc := eq_C_content_mul_primPart h
      refine ⟨C (h.content : ℚ), ?_⟩
      conv_lhs => rw [hc]
      rw [Polynomial.map_mul, Polynomial.map_C, mul_comm]
      rfl
    have h3 : h.map (Int.castRingHom ℚ) ∣ gQ := by
      rw [hh]
      exact ⟨C ((s : ℚ)⁻¹), by
        rw [mul_comm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hs_ne), C_1, one_mul]⟩
    exact dvd_trans h2 (dvd_trans h3 h1)
  have hgp_dvd_dfQ : gp.map (Int.castRingHom ℚ) ∣ (derivative polyF2Int).map (Int.castRingHom ℚ) := by
    rw [← derivative_map, ← polyF2_eq_map_int]
    have h1 : gQ ∣ derivative fQ := EuclideanDomain.gcd_dvd_right fQ (derivative fQ)
    have h2 : gp.map (Int.castRingHom ℚ) ∣ h.map (Int.castRingHom ℚ) := by
      have hc := eq_C_content_mul_primPart h
      refine ⟨C (h.content : ℚ), ?_⟩
      conv_lhs => rw [hc]
      rw [Polynomial.map_mul, Polynomial.map_C, mul_comm]
      rfl
    have h3 : h.map (Int.castRingHom ℚ) ∣ gQ := by
      rw [hh]
      exact ⟨C ((s : ℚ)⁻¹), by
        rw [mul_comm, ← mul_assoc, ← C_mul, inv_mul_cancel₀ (Int.cast_ne_zero.mpr hs_ne), C_1, one_mul]⟩
    exact dvd_trans h2 (dvd_trans h3 h1)
  have hgp_dvd_f : gp ∣ polyF2Int :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast gp polyF2Int hgp_prim).mpr hgp_dvd_fQ
  have hgp_dvd_df : gp ∣ derivative polyF2Int :=
    (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast gp (derivative polyF2Int) hgp_prim).mpr hgp_dvd_dfQ
  have hgp_deg : gp.natDegree = gQ.natDegree := by
    have h2 : (h.map (Int.castRingHom ℚ)).natDegree = gQ.natDegree := by
      rw [hh, natDegree_C_mul (Int.cast_ne_zero.mpr hs_ne)]
    have h3 : h.natDegree = gp.natDegree := by
      rw [← natDegree_primPart h]
    rw [← h3, ← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective h, h2]
  have hgp_lc_dvd : gp.leadingCoeff ∣ (3 ^ 7 : ℤ) := by
    rw [← polyF2Int_leadingCoeff]
    obtain ⟨q, hq⟩ := hgp_dvd_f
    refine ⟨q.leadingCoeff, ?_⟩
    rw [hq, leadingCoeff_mul]
  have hgp_lc_ne5 : (gp.leadingCoeff : ZMod 5) ≠ 0 := by
    intro h0
    obtain ⟨k, hk⟩ := hgp_lc_dvd
    have : ((3 ^ 7 : ℤ) : ZMod 5) = 0 := by
      rw [hk, Int.cast_mul, h0, zero_mul]
    exact zmod5_3pow7_int_ne this
  have hbar_deg : (gp.map (Int.castRingHom (ZMod 5))).natDegree = gp.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero (Int.castRingHom (ZMod 5)) hgp_lc_ne5
  have hbar_dvd_f : gp.map (Int.castRingHom (ZMod 5)) ∣ polyF2Int.map (Int.castRingHom (ZMod 5)) :=
    Polynomial.map_dvd _ hgp_dvd_f
  have hbar_dvd_df : gp.map (Int.castRingHom (ZMod 5)) ∣ derivative (polyF2Int.map (Int.castRingHom (ZMod 5))) := by
    rw [derivative_map]
    exact Polynomial.map_dvd _ hgp_dvd_df
  have hbar_unit : IsUnit (gp.map (Int.castRingHom (ZMod 5))) :=
    isCoprime_frob5.isUnit_of_dvd' hbar_dvd_f hbar_dvd_df
  have hbar_deg0 : (gp.map (Int.castRingHom (ZMod 5))).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit hbar_unit
  omega

/-! ### 5. General Frobenius order theorem using `IsArithFrobAt.exists_of_isInvariant` -/

noncomputable def monicScaledInt : ℤ[X] :=
  X ^ 28 + ∑ i ∈ Finset.range 28, C (polyF2Int.coeff i * (3 ^ 7 : ℤ) ^ (27 - i)) * X ^ i

lemma monicScaledInt_monic : monicScaledInt.Monic := by
  apply monic_X_pow_add
  calc
    (∑ i ∈ Finset.range 28, C (polyF2Int.coeff i * (3 ^ 7 : ℤ) ^ (27 - i)) * X ^ i).degree
      ≤ Finset.sup (Finset.range 28) (fun i => (C (polyF2Int.coeff i * (3 ^ 7 : ℤ) ^ (27 - i)) * X ^ i).degree) :=
        degree_sum_le _ _
    _ < (28 : WithBot ℕ) := by
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe 28)).mpr ?_
        intro i hi
        have hlt : i < 28 := Finset.mem_range.mp hi
        calc
          (C (polyF2Int.coeff i * (3 ^ 7 : ℤ) ^ (27 - i)) * X ^ i).degree
            ≤ (C (polyF2Int.coeff i * (3 ^ 7 : ℤ) ^ (27 - i))).degree + (X ^ i).degree := degree_mul_le _ _
          _ ≤ 0 + (i : WithBot ℕ) := add_le_add degree_C_le (by rw [degree_X_pow])
          _ = (i : WithBot ℕ) := zero_add _
          _ < (28 : WithBot ℕ) := by exact_mod_cast hlt

lemma monicScaledInt_comp_scale {R : Type*} [CommRing R] (c : R) (hc : c = (3 ^ 7 : R)) :
    (monicScaledInt.map (Int.castRingHom R)).comp (C c * X) =
    C (c ^ 27) * (polyF2Int.map (Int.castRingHom R)) := by
  have hf_sum : polyF2Int = ∑ i ∈ Finset.range 29, C (polyF2Int.coeff i) * X ^ i := by
    ext n
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    split_ifs with hn
    · rfl
    · apply coeff_eq_zero_of_natDegree_lt
      rw [polyF2Int_natDegree]
      have := Finset.mem_range.not.mp hn
      omega
  have hlc : polyF2Int.coeff 28 = 3 ^ 7 := by
    have := polyF2Int_leadingCoeff
    rwa [leadingCoeff, polyF2Int_natDegree] at this
  rw [monicScaledInt]
  conv_rhs => rw [hf_sum]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.pow_comp,
    Polynomial.X_comp, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp]
  conv_rhs => rw [Finset.sum_range_succ, hlc, mul_add, Finset.mul_sum, add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [mul_pow, ← mul_assoc, ← C_mul, ← map_pow]
    exact congrArg (fun a => C a * X ^ 28) (by rw [hc, map_pow, map_ofNat, ← pow_succ])
  · refine Finset.sum_congr rfl ?_
    intro i hi
    have hle : i ≤ 27 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow : (27 - i) + i = 27 := Nat.sub_add_cancel hle
    have h1 : (Int.castRingHom R) (polyF2Int.coeff i * (3 ^ 7) ^ (27 - i)) =
        (Int.castRingHom R) (polyF2Int.coeff i) * c ^ (27 - i) := by
      rw [map_mul, map_pow, map_pow, map_ofNat, ← hc]
    rw [h1, mul_pow, map_mul, map_pow]
    calc
      C ((Int.castRingHom R) (polyF2Int.coeff i)) * C c ^ (27 - i) * (C c ^ i * X ^ i)
        = C ((Int.castRingHom R) (polyF2Int.coeff i)) * (C c ^ (27 - i) * C c ^ i) * X ^ i := by
            ring
      _ = C ((Int.castRingHom R) (polyF2Int.coeff i)) * C c ^ 27 * X ^ i := by
            rw [← pow_add, hpow]
      _ = C (c ^ 27) * (C ((Int.castRingHom R) (polyF2Int.coeff i)) * X ^ i) := by
            rw [← map_pow]; ring

lemma monicScaledInt_eval_mul {R : Type*} [CommRing R] (α : R)
    (hα : eval₂ (Int.castRingHom R) α polyF2Int = 0) :
    eval₂ (Int.castRingHom R) ((3 ^ 7 : R) * α) monicScaledInt = 0 := by
  rw [← eval_map] at hα ⊢
  have h := congrArg (eval α) (monicScaledInt_comp_scale (3 ^ 7 : R) rfl)
  rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C, hα, mul_zero] at h
  exact h

lemma prod_X_sub_C_comp_scale {R : Type*} [CommRing R] {n : Nat} (c : R) (α : Fin n → R) :
    (∏ i : Fin n, (X - C (c * α i))).comp (C c * X) =
    C (c ^ n) * ∏ i : Fin n, (X - C (α i)) := by
  rw [Polynomial.prod_comp]
  have hterm : ∀ i : Fin n, (X - C (c * α i)).comp (C c * X) = C c * (X - C (α i)) := by
    intro i
    simp [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, map_mul, mul_sub]
  simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, ← map_pow]

lemma polyF2_splits_fin28 :
    ∃ α : Fin 28 → polyF2.SplittingField,
      Function.Injective α ∧
      polyF2.map (algebraMap ℚ polyF2.SplittingField) =
        C (3 ^ 7 : polyF2.SplittingField) * ∏ i : Fin 28, (X - C (α i)) := by
  set K := polyF2.SplittingField
  set fK := polyF2.map (algebraMap ℚ K)
  have hsp : fK.Splits := SplittingField.splits polyF2
  have hdeg : fK.natDegree = 28 := by
    rw [natDegree_map, polyF2_natDegree_eq]
  have hlc : fK.leadingCoeff = 3 ^ 7 := by
    rw [leadingCoeff_map, polyF2_leadingCoeff_eq]
    norm_num
  have hsepK : fK.Separable := polyF2_separable_proof.map
  have hcard : fK.roots.card = 28 := by
    rw [hsp.natDegree_eq_card_roots.symm, hdeg]
  have hnodup : fK.roots.Nodup := nodup_roots hsepK
  let l := fK.roots.toList
  have hlen : l.length = 28 := by
    simp [l, hcard]
  refine ⟨fun i => l.get (i.cast hlen.symm), ?_, ?_⟩
  · intro i j hij
    have hnd : l.Nodup := Multiset.coe_nodup.mp (by rw [Multiset.coe_toList]; exact hnodup)
    have := (List.nodup_iff_injective_get.mp hnd) hij
    exact Fin.ext (by simpa using congrArg Fin.val this)
  · have hprod : (fK.roots.map fun a => X - C a).prod =
        ∏ i : Fin 28, (X - C (l.get (i.cast hlen.symm))) := by
      have hcoe : (l : Multiset K) = fK.roots := Multiset.coe_toList _
      rw [← hcoe]
      change (l.map fun a => X - C a).prod = _
      rw [← Fin.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp [hlen]
      · intro n hn1 hn2
        rw [List.getElem_map, List.getElem_ofFn, List.get_eq_getElem]
        rfl
    rw [hsp.eq_prod_roots, hlc, hprod]

lemma getLastD_eq_getLast' {α : Type*} (l : List α) (d : α) (h : l ≠ []) :
    l.getLastD d = l.getLast h := by
  cases l with
  | nil => contradiction
  | cons a as =>
    induction as generalizing a with
    | nil => rfl
    | cons b bs ih => exact ih b (List.cons_ne_nil b bs)

lemma inj_of_isCoprime_deriv_split {F : Type*} [Field F] {n : Nat} {c : F} {f : F[X]} {r : Fin n → F}
    (hf : f = C c * ∏ k : Fin n, (X - C (r k)))
    (hcop : IsCoprime f (derivative f)) : Function.Injective r := by
  intro i j hij
  by_contra hne
  have hdvd_sq : (X - C (r i)) ^ 2 ∣ f := by
    rw [hf]
    have hpair : (X - C (r i)) * (X - C (r j)) ∣ ∏ k : Fin n, (X - C (r k)) := by
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      have hp := Finset.prod_dvd_prod_of_subset _ _ (fun k => X - C (r k)) hsub
      rwa [Finset.prod_pair hne] at hp
    rw [← hij, ← pow_two] at hpair
    exact dvd_mul_of_dvd_right hpair _
  obtain ⟨w, hw⟩ := hdvd_sq
  have h0 : eval (r i) f = 0 := by
    rw [hw, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_mul]
  have h1 : eval (r i) (derivative f) = 0 := by
    rw [hw, derivative_mul, derivative_pow, pow_two]
    simp
  obtain ⟨u, v, huv⟩ := hcop
  have hev := congrArg (eval (r i)) huv
  simp [h0, h1] at hev

lemma exists_order_of_frob_cert (p d : Nat) [Fact p.Prime] (hp3 : (3 ^ 7 : ZMod p) ≠ 0)
    (f u v g q : List Nat) (chain : List (List Nat))
    (hcert : checkFrobCert p d f u v g q chain = true)
    (hd_pos : 0 < d)
    (hdiv : ∀ k, k ∣ d → k < d →
      ∃ m, k ∣ m ∧ m < d ∧ ∃ a b : List Nat, checkDivWit p g (chain.getD m []) a b = true) :
    ∃ σ : polyF2.Gal, orderOf σ = d := by
  simp only [checkFrobCert, Bool.and_eq_true, beq_iff_eq] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hfp, hsep_b⟩, hfac_b⟩, hg_len⟩, hg_last_b⟩, hch_len⟩, hch_head⟩, hch_last⟩, hch_step⟩ := hcert
  have hfp_eq : polyF2Int.map (Int.castRingHom (ZMod p)) = toModPoly p f :=
    toModPoly_eq_map_int p eq2List f hfp
  have hsep_p : IsCoprime (toModPoly p f) (derivative (toModPoly p f)) := by
    have h := toModPoly_eq_of_pEqN hsep_b
    simp only [toModPoly_add, toModPoly_mul, toModPoly_deriv, toModPoly, Nat.cast_one, mul_zero,
      add_zero] at h
    exact ⟨toModPoly p u, toModPoly p v, h⟩
  have hfac_p : toModPoly p f = toModPoly p g * toModPoly p q := by
    have h := toModPoly_eq_of_pEqN hfac_b
    rw [toModPoly_mul] at h
    exact h.symm
  have hg_ne : g ≠ [] := by
    intro hnil; rw [hnil] at hg_len; simp at hg_len
  have hg_last : g.getLast hg_ne = 1 := by
    rwa [getLastD_eq_getLast' g 0 hg_ne] at hg_last_b
  have hg_monic_deg : (toModPoly p g).Monic ∧ (toModPoly p g).natDegree = d := by
    have h := toModPoly_monic_of_last_one (p := p) hg_ne hg_last
    exact ⟨h.1, by omega⟩
  -- Galois extension `K = polyF2.SplittingField` and its ring of integers `S`.
  let K := polyF2.SplittingField
  have : Polynomial.IsSplittingField ℚ K polyF2 := Polynomial.IsSplittingField.splittingField polyF2
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field polyF2_separable_proof
  have : FiniteDimensional ℚ K := Polynomial.IsSplittingField.finiteDimensional K polyF2
  let S := integralClosure ℤ K
  let : MulSemiringAction polyF2.Gal S := IsIntegralClosure.MulSemiringAction ℤ ℚ K S
  have : IsFractionRing S K := IsIntegralClosure.isFractionRing_of_finite_extension ℤ ℚ K S
  have : Algebra.IsInvariant ℤ S polyF2.Gal := Algebra.isInvariant_of_isGalois ℤ ℚ K S
  have : SMulCommClass polyF2.Gal ℤ S := by
    refine ⟨fun σ z x => ?_⟩
    rw [zsmul_eq_mul, zsmul_eq_mul, smul_mul']
    congr 1
    exact map_intCast (MulSemiringAction.toRingEquiv polyF2.Gal S σ) z
  have : Finite polyF2.Gal := by
    have hcard : Nat.card Gal(K/ℚ) = Module.finrank ℚ K := IsGalois.card_aut_eq_finrank ℚ K
    exact Nat.finite_of_card_ne_zero (by change Nat.card Gal(K/ℚ) ≠ 0; rw [hcard]; exact Module.finrank_pos.ne')
  -- Pick a maximal ideal `Q` of `S` lying over `(p) ⊆ ℤ`.
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hp_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have : P.IsMaximal := Ideal.span_singleton_prime hp_prime.ne_zero |>.mpr hp_prime |>.isMaximal
    (by
      intro hbot
      have : (p : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸ Ideal.subset_span (Set.mem_singleton _)
      exact hp_prime.ne_zero (Ideal.mem_bot.mp this))
  have : Algebra.IsIntegral ℤ S := Algebra.IsInvariant.isIntegral ℤ S polyF2.Gal
  obtain ⟨Q, hQ_max, hQ_over⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := S) P
  have : Q.IsMaximal := hQ_max
  have : Q.IsPrime := hQ_max.isPrime
  have : Q.LiesOver P := hQ_over
  -- Residue field `F := S ⧸ Q` is finite of characteristic `p`.
  let : Field (S ⧸ Q) := Ideal.Quotient.field Q
  have hP_card : Nat.card (ℤ ⧸ P) = p := by
    have e : ℤ ⧸ P ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  have : Finite (ℤ ⧸ P) := by
    have e : ℤ ⧸ P ≃+* ZMod p := Int.quotientSpanNatEquivZMod p
    exact Finite.of_equiv (ZMod p) e.symm.toEquiv
  have : Module.Finite ℤ S := IsIntegralClosure.finite ℤ ℚ K S
  have : Module.Finite ℤ (S ⧸ Q) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℤ Q).toLinearMap Ideal.Quotient.mk_surjective
  have : Finite (S ⧸ Q) := by
    have : Module.Finite (ℤ ⧸ P) (S ⧸ Q) :=
      Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ P) (S ⧸ Q)
    exact Module.finite_of_finite (ℤ ⧸ P)
  have hchar_p : CharP (S ⧸ Q) p := by
    have hp_mem_Q : (p : S) ∈ Q := by
      have : (p : ℤ) ∈ Q.under ℤ := by rw [← hQ_over.over]; exact Ideal.subset_span (Set.mem_singleton _)
      simpa [Ideal.mem_comap] using this
    have hp_zero : (p : S ⧸ Q) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
      exact hp_mem_Q
    exact (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp_zero
  let : CharP (S ⧸ Q) p := hchar_p
  -- Obtain the arithmetic Frobenius `σ ∈ polyF2.Gal` at `Q`.
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ polyF2.Gal Q
  have hQ_under_card : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← hQ_over.over, hP_card]
  have hσ_mk : ∀ x : S, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x) ^ p := by
    intro x
    have := hσ x
    rw [hQ_under_card] at this
    rw [← map_pow, Ideal.Quotient.eq]
    exact this
  -- Lift the 28 roots of `polyF2` into `S` via scaling by `3^7`.
  obtain ⟨α, hα_inj, hα_split⟩ := polyF2_splits_fin28
  have hα_root : ∀ i : Fin 28, eval₂ (Int.castRingHom K) (α i) polyF2Int = 0 := by
    intro i
    have h1 : eval (α i) (polyF2.map (algebraMap ℚ K)) = 0 := by
      rw [hα_split, eval_mul, eval_prod]
      have h0 : eval (α i) (X - C (α i)) = 0 := by simp
      rw [Finset.prod_eq_zero (Finset.mem_univ i) h0, mul_zero]
    have hmap_f : polyF2.map (algebraMap ℚ K) = polyF2Int.map (Int.castRingHom K) := by
      have hq := congrArg (Polynomial.map (algebraMap ℚ K)) polyF2_eq_map_int
      rw [Polynomial.map_map] at hq
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
        ext; simp
      rwa [hcomp] at hq
    rw [hmap_f, eval_map] at h1
    exact h1
  have hβ_int : ∀ i : Fin 28, IsIntegral ℤ ((3 ^ 7 : K) * α i) := fun i =>
    ⟨monicScaledInt, monicScaledInt_monic, monicScaledInt_eval_mul (α i) (hα_root i)⟩
  let β : Fin 28 → S := fun i => ⟨(3 ^ 7 : K) * α i, hβ_int i⟩
  let φ : S →+* S ⧸ Q := Ideal.Quotient.mk Q
  let ψ : ZMod p →+* S ⧸ Q := ZMod.castHom (dvd_refl p) (S ⧸ Q)
  have hψ_comp : ψ.comp (Int.castRingHom (ZMod p)) = Int.castRingHom (S ⧸ Q) := by
    ext; simp
  have h3_ne_F : (3 ^ 7 : S ⧸ Q) ≠ 0 := by
    have hψ_inj : Function.Injective ψ := RingHom.injective ψ
    intro h0
    apply hp3
    apply hψ_inj
    have hmap3 : ψ (3 ^ 7 : ZMod p) = (3 ^ 7 : S ⧸ Q) := by
      rw [map_pow, map_ofNat]
    rw [hmap3, map_zero]
    exact h0
  -- Show `polyF2Int.map (Int.castRingHom (S ⧸ Q))` splits with the reduced roots `r i`.
  let r : Fin 28 → S ⧸ Q := fun i => (3 ^ 7 : S ⧸ Q)⁻¹ * φ (β i)
  have hscaled_split_K :
      monicScaledInt.map (Int.castRingHom K) = ∏ i : Fin 28, (X - C ((β i : S) : K)) := by
    have h1 := monicScaledInt_comp_scale (3 ^ 7 : K) rfl
    have h2 : polyF2Int.map (Int.castRingHom K) =
        C (3 ^ 7 : K) * ∏ i : Fin 28, (X - C (α i)) := by
      have hq := congrArg (Polynomial.map (algebraMap ℚ K)) polyF2_eq_map_int
      rw [Polynomial.map_map] at hq
      have hcomp : (algebraMap ℚ K).comp (Int.castRingHom ℚ) = Int.castRingHom K := by
        ext; simp
      rw [hcomp] at hq
      rw [← hq, hα_split]
    rw [h2, ← mul_assoc, ← C_mul, show (3 ^ 7 : K) ^ 27 * 3 ^ 7 = (3 ^ 7 : K) ^ 28 by ring] at h1
    rw [← prod_X_sub_C_comp_scale (3 ^ 7 : K) α] at h1
    have h3 : (3 ^ 7 : K) ≠ 0 := by norm_num
    have hcomp_inj := congrArg (fun t => t.comp (C (3 ^ 7 : K)⁻¹ * X)) h1
    simp only [Polynomial.comp_assoc, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp,
      ← mul_assoc, ← C_mul, mul_inv_cancel₀ h3, C_1, one_mul, Polynomial.comp_X] at hcomp_inj
    simpa [β] using hcomp_inj
  have hscaled_split_S :
      monicScaledInt.map (Int.castRingHom S) = ∏ i : Fin 28, (X - C (β i)) := by
    apply Polynomial.map_injective (algebraMap S K) (FaithfulSMul.algebraMap_injective S K)
    rw [Polynomial.map_map, Polynomial.map_prod]
    have hcomp : (algebraMap S K).comp (Int.castRingHom S) = Int.castRingHom K := by
      ext; simp
    rw [hcomp]
    simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hscaled_split_K
  have hscaled_split_F :
      monicScaledInt.map (Int.castRingHom (S ⧸ Q)) = ∏ i : Fin 28, (X - C (φ (β i))) := by
    have h := congrArg (Polynomial.map φ) hscaled_split_S
    rw [Polynomial.map_map, Polynomial.map_prod] at h
    have hcomp : φ.comp (Int.castRingHom S) = Int.castRingHom (S ⧸ Q) := by
      ext; simp
    rw [hcomp] at h
    simpa [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using h
  have hf_split_F :
      polyF2Int.map (Int.castRingHom (S ⧸ Q)) =
        C (3 ^ 7 : S ⧸ Q) * ∏ i : Fin 28, (X - C (r i)) := by
    have h1 := monicScaledInt_comp_scale (3 ^ 7 : S ⧸ Q) rfl
    rw [hscaled_split_F] at h1
    have hβr : ∀ i : Fin 28, φ (β i) = (3 ^ 7 : S ⧸ Q) * r i := by
      intro i; simp [r, mul_inv_cancel_left₀ h3_ne_F]
    simp_rw [hβr] at h1
    rw [prod_X_sub_C_comp_scale (3 ^ 7 : S ⧸ Q) r] at h1
    rw [show (3 ^ 7 : S ⧸ Q) ^ 28 = (3 ^ 7 : S ⧸ Q) ^ 27 * (3 ^ 7 : S ⧸ Q) by ring,
      C_mul, mul_assoc] at h1
    have hc_ne : C ((3 ^ 7 : S ⧸ Q) ^ 27) ≠ 0 := C_ne_zero.mpr (pow_ne_zero 27 h3_ne_F)
    exact (mul_left_cancel₀ hc_ne h1).symm
  -- Distinctness of `r : Fin 28 → S ⧸ Q` from separability mod `p`.
  have hsep_F : IsCoprime (polyF2Int.map (Int.castRingHom (S ⧸ Q)))
      (derivative (polyF2Int.map (Int.castRingHom (S ⧸ Q)))) := by
    have hmap : polyF2Int.map (Int.castRingHom (S ⧸ Q)) = (toModPoly p f).map ψ := by
      rw [← hfp_eq, Polynomial.map_map, hψ_comp]
    rw [hmap, derivative_map]
    obtain ⟨ua, va, hva⟩ := hsep_p
    refine ⟨ua.map ψ, va.map ψ, ?_⟩
    have := congrArg (Polynomial.map ψ) hva
    simpa [Polynomial.map_add, Polynomial.map_mul] using this
  have hr_inj : Function.Injective r :=
    inj_of_isCoprime_deriv_split hf_split_F hsep_F
  -- Permutation `π` induced by `σ` on the 28 roots in `K`, and compatibility with Frobenius on `r`.
  have hσ_perm : ∀ i : Fin 28, ∃ j : Fin 28, σ (α i) = α j := by
    intro i
    have hrt : eval (σ (α i)) (polyF2.map (algebraMap ℚ K)) = 0 := by
      have h0 : eval (α i) (polyF2.map (algebraMap ℚ K)) = 0 := by
        rw [hα_split, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
      have hfix : (polyF2.map (algebraMap ℚ K)).map σ.toRingHom = polyF2.map (algebraMap ℚ K) := by
        rw [Polynomial.map_map]
        congr 1; ext x; exact σ.commutes x
      rw [← hfix, show σ (α i) = σ.toRingEquiv.toRingHom (α i) from rfl, eval_map_apply, h0,
        map_zero]
    rw [hα_split, eval_mul, eval_C, eval_prod, mul_eq_zero] at hrt
    have h3K : (3 ^ 7 : K) ≠ 0 := by norm_num
    rcases hrt with h | h
    · exact absurd h h3K
    · rw [Finset.prod_eq_zero_iff] at h
      obtain ⟨j, _, hj⟩ := h
      exact ⟨j, sub_eq_zero.mp (by simpa using hj)⟩
  choose πfn hπfn using hσ_perm
  have hπ_inj : Function.Injective πfn := by
    intro i j hij
    have h1 : σ (α i) = α (πfn i) := hπfn i
    have h2 : σ (α j) = α (πfn j) := hπfn j
    rw [hij] at h1
    exact hα_inj (σ.injective (h1.trans h2.symm))
  let π : Equiv.Perm (Fin 28) := Equiv.ofBijective πfn (Finite.injective_iff_bijective.mp hπ_inj)
  have hσ_α : ∀ i : Fin 28, σ (α i) = α (π i) := hπfn
  have hσ_β : ∀ i : Fin 28, σ • β i = β (π i) := by
    intro i
    apply Subtype.ext
    change algebraMap S K (σ • β i) = (3 ^ 7 : K) * α (π i)
    have hsmul : algebraMap S K (σ • β i) = σ (algebraMap S K (β i)) :=
      algebraMap_galRestrict_apply ℤ σ (β i)
    rw [hsmul]
    change σ ((3 ^ 7 : K) * α i) = (3 ^ 7 : K) * α (π i)
    rw [map_mul, map_pow, map_ofNat, hσ_α]
  have hfermat3 : (3 ^ 7 : S ⧸ Q) ^ p = 3 ^ 7 := by
    rw [← pow_mul, mul_comm, pow_mul]
    have h3 : (3 : S ⧸ Q) ^ p = 3 := by
      have h3z : (3 : ZMod p) ^ p = 3 := by
        have := FiniteField.pow_card (3 : ZMod p)
        rwa [ZMod.card] at this
      rw [← map_ofNat ψ 3, ← map_pow ψ, h3z]
    rw [h3]
  have hr_frob : ∀ i : Fin 28, r (π i) = (r i) ^ p := by
    intro i
    simp only [r]
    rw [← hσ_β i, hσ_mk (β i), mul_pow, inv_pow, hfermat3]
  have hr_frob_pow : ∀ m : Nat, ∀ i : Fin 28, r ((π ^ m) i) = (r i) ^ (p ^ m) := by
    intro m
    induction m with
    | zero => intro i; simp
    | succ m ih =>
      intro i
      rw [pow_succ', Equiv.Perm.mul_apply, hr_frob, ih, ← pow_mul, ← pow_succ]
  -- Find a root `ξ = r i₀` of `g` in `S ⧸ Q`.
  set gF := (toModPoly p g).map ψ
  have hgF_monic : gF.Monic := hg_monic_deg.1.map ψ
  have hgF_deg : gF.natDegree = d := by
    rw [natDegree_map_eq_of_injective ψ.injective, hg_monic_deg.2]
  have hgF_dvd : gF ∣ ∏ i : Fin 28, (X - C (r i)) := by
    have hd1 : gF ∣ polyF2Int.map (Int.castRingHom (S ⧸ Q)) := by
      rw [← hψ_comp, ← Polynomial.map_map, hfp_eq, hfac_p, Polynomial.map_mul]
      exact dvd_mul_right _ _
    rw [hf_split_F] at hd1
    have hu : IsUnit (C (3 ^ 7 : S ⧸ Q)) := IsUnit.map C (isUnit_iff_ne_zero.mpr h3_ne_F)
    exact (IsUnit.dvd_mul_left hu).mp hd1
  have hprod_splits : (∏ i : Fin 28, (X - C (r i))).Splits := by
    apply Splits.prod
    intro i _
    exact Splits.X_sub_C _
  have hgF_splits : gF.Splits := hprod_splits.of_dvd (by
    rw [Finset.prod_ne_zero_iff]
    intro i _; exact X_sub_C_ne_zero _) hgF_dvd
  have hgF_roots_ne : gF.roots ≠ 0 := by
    intro h0
    have hcard := hgF_splits.natDegree_eq_card_roots
    rw [h0, Multiset.card_zero, hgF_deg] at hcard
    omega
  obtain ⟨ξ, hξ_mem⟩ := Multiset.exists_mem_of_ne_zero hgF_roots_ne
  have hgF_root : eval₂ ψ ξ (toModPoly p g) = 0 := by
    rw [← eval_map]
    exact (mem_roots hgF_monic.ne_zero).mp hξ_mem
  have hprod_root : eval ξ (∏ i : Fin 28, (X - C (r i))) = 0 := by
    obtain ⟨w, hw⟩ := hgF_dvd
    rw [hw, eval_mul, eval_map, hgF_root, zero_mul]
  rw [eval_prod, Finset.prod_eq_zero_iff] at hprod_root
  obtain ⟨i₀, _, hi₀⟩ := hprod_root
  have hri₀ : r i₀ = ξ := (sub_eq_zero.mp (by simpa using hi₀)).symm
  -- Evaluate the Frobenius chain at `ξ`.
  have hchain_eval : ∀ m, m ≤ d → eval₂ ψ ξ (toModPoly p (chain.getD m [])) = ξ ^ (p ^ m) := by
    intro m
    induction m with
    | zero =>
      intro _
      have h0 : chain.getD 0 [] = [0, 1] := by
        cases chain with
        | nil => simp at hch_len
        | cons a as => simpa [List.headD] using hch_head
      rw [h0]
      simp [toModPoly]
    | succ m ih =>
      intro hm
      have hstep := List.all_eq_true.mp hch_step m (List.mem_range.mpr (by omega))
      have heq := eval_pow_eq_of_powModN p ψ ξ hg_ne hg_last hgF_root hstep
      rw [← heq, ih (by omega), ← pow_mul, ← pow_succ]
  -- `(π ^ d) i₀ = i₀`.
  have hπd : (π ^ d) i₀ = i₀ := by
    apply hr_inj
    rw [hr_frob_pow, hri₀, ← hchain_eval d le_rfl]
    have hd_eq : chain.getD d [] = [0, 1] := by
      have hne : chain ≠ [] := by intro hn; rw [hn] at hch_len; simp at hch_len
      have hgl : chain.getLast hne = [0, 1] := by
        rwa [getLastD_eq_getLast' chain [] hne] at hch_last
      rw [List.getD_eq_getElem _ _ (by omega)]
      simpa [List.getLast_eq_getElem, hch_len] using hgl
    rw [hd_eq]
    simp [toModPoly]
  -- No proper divisor `k ∣ d, k < d` fixes `i₀`.
  have hπ_prop : ∀ k, k ∣ d → k < d → (π ^ k) i₀ ≠ i₀ := by
    intro k hkd hklt heq
    obtain ⟨m, hkm, hmlt, a, b, hab⟩ := hdiv k hkd hklt
    have heq_m : (π ^ m) i₀ = i₀ := by
      have hpow : ∀ q : Nat, (π ^ (k * q)) i₀ = i₀ := by
        intro q
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, heq, ih]
      simpa [Nat.mul_div_cancel' hkm] using hpow (m / k)
    simp only [checkDivWit] at hab
    have hbez := toModPoly_eq_of_pEqN hab
    simp only [toModPoly_add, toModPoly_mul, toModPoly_sub, toModPoly, Nat.cast_zero,
      Nat.cast_one, map_zero, map_one, zero_add, mul_zero, add_zero, mul_one] at hbez
    have hev := congrArg (eval₂ ψ ξ) hbez
    have hfixed : ξ ^ (p ^ m) = ξ := by
      rw [← hri₀, ← hr_frob_pow, heq_m]
    simp only [eval₂_add, eval₂_mul, eval₂_sub, hgF_root, eval₂_X, eval₂_one, zero_add,
      hchain_eval m (le_of_lt hmlt), hfixed, sub_self, mul_zero] at hev
    exact zero_ne_one hev
  -- Hence `Function.minimalPeriod π i₀ = d`, so `d ∣ orderOf σ`.
  have hper_d : Function.IsPeriodicPt π d i₀ := hπd
  have hmin_dvd : Function.minimalPeriod π i₀ ∣ d := hper_d.minimalPeriod_dvd
  have hmin_pos : 0 < Function.minimalPeriod π i₀ := Function.minimalPeriod_pos_of_mem_periodicPts ⟨d, hd_pos, hper_d⟩
  have hmin_eq : Function.minimalPeriod π i₀ = d := by
    apply le_antisymm (Nat.le_of_dvd hd_pos hmin_dvd)
    by_contra hlt
    exact hπ_prop (Function.minimalPeriod π i₀) hmin_dvd (by omega)
      (Function.isPeriodicPt_minimalPeriod π i₀)
  have hσ_pow_α : ∀ m : Nat, ∀ i : Fin 28, (σ ^ m) (α i) = α ((π ^ m) i) := by
    intro m
    induction m with
    | zero => intro i; exact AlgEquiv.one_apply _
    | succ m ih =>
      intro i
      rw [pow_succ']
      show σ ((σ ^ m) (α i)) = α ((π ^ (m + 1)) i)
      rw [ih, hσ_α, pow_succ', Equiv.Perm.mul_apply]
  have hd_dvd_ord : d ∣ orderOf σ := by
    rw [← hmin_eq]
    have hper_ord : Function.IsPeriodicPt π (orderOf σ) i₀ := by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
      apply hα_inj
      rw [← hσ_pow_α, pow_orderOf_eq_one]
      exact AlgEquiv.one_apply _
    exact hper_ord.minimalPeriod_dvd
  have hord_pos : 0 < orderOf σ := orderOf_pos σ
  refine ⟨σ ^ (orderOf σ / d), ?_⟩
  rw [orderOf_pow' σ (Nat.div_pos (Nat.le_of_dvd hord_pos hd_dvd_ord) hd_pos).ne']
  rw [Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd_dvd_ord)]
  exact Nat.div_div_self hd_dvd_ord hord_pos.ne'

theorem exists_order_9_proof : ∃ σ : polyF2.Gal, orderOf σ = 9 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine exists_order_of_frob_cert 5 9 zmod5_3pow7_ne frob5F frob5U frob5V frob5G frob5Q frob5Chain
    check_frob5 (by decide) ?_
  intro k hkd hklt
  have hpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by decide)
  have hk_cases : k = 1 ∨ k = 3 := by interval_cases k <;> simp_all
  rcases hk_cases with rfl | rfl
  · exact ⟨3, by decide, by decide, frob5A3, frob5B3, check_frob5_d3⟩
  · exact ⟨3, by decide, by decide, frob5A3, frob5B3, check_frob5_d3⟩

/-! ### 6. Trace orthogonality at `t = 2` -/

def dV0 : Int := Int.ofNat 15544259980364064227328
def dQ0 : Int := Int.ofNat 7107572007482425344
def dH : Int := Int.ofNat 7107572007482425344
def V0Num : List Int := [Int.negSucc 791378477882028175675295297419898097683032695373823,Int.ofNat 597700310673047157103333619436589488332453126602752,Int.ofNat 6671003449375184075734113890152719783079150347485184,Int.negSucc 489436223055437096931115596026204899933208649265963007,Int.negSucc 5865178246646819616756112627773892344439946885331290111,Int.negSucc 33070659018659163588738669834032138514947470894808303615,Int.negSucc 117583634869684057217136830169331837110799045504855710719,Int.negSucc 294864600354968004044074170600383013988684006029813528575,Int.negSucc 553998750255712608807107178862997633863216387719429818879,Int.negSucc 809722292186726128307667119480850689751037909598611978751,Int.negSucc 944031153877478053725403180937228272821470602509995480831,Int.negSucc 893152741494491872597291999032589291005879865674085588991,Int.negSucc 693886124320804429534597313432227412494979698558056074495,Int.negSucc 446195988040135667934580894808960272431946157982712778495,Int.negSucc 238695480209998346474382104354114831715279699292687167359,Int.negSucc 106542734945029301486552216994960507695193731134593242111,Int.negSucc 39732577236744713436041407496196297719011002761101366847,Int.negSucc 12378626365532058015380947569901885085116459060830915263,Int.negSucc 3214811139622034616201120858926907458143106739855121631,Int.negSucc 691302993417132169277275322785976636949857177862524447,Int.negSucc 120964644587838418185949463487462413612715059684960807,Int.negSucc 16524742028929548062763316607586595798733605662474119,Int.negSucc 1592572946509623908201764234325837611141874305722923,Int.negSucc 75881410194742910221929013921829716515124176574727,Int.ofNat 3825719853190806444017335111210842485758314847854,Int.ofNat 823065974704348503855589062178737026188109207270,Int.ofNat 37242470976741738397239569766931071584288918581,Int.negSucc 222051592269189938209700634168514600242802511]
def Q0Num : List Int := [Int.ofNat 0,Int.ofNat 127936296134683656192,Int.negSucc 5677708090465389632072237210107728889616877022304002768895,Int.negSucc 131976821085310020637788631294950985777774084786011275132927,Int.negSucc 1382204226319149405687527686317253822987077886085414773260287,Int.negSucc 8551393377172410491178505969347913281559693696784029814489087,Int.negSucc 34009739965094802641848431010750512214736875823584091470626815,Int.negSucc 85764973900013368825013226618701685283132338569695689338781695,Int.negSucc 107290881556009382251792738523475613817493528750568047885975551,Int.ofNat 102910484863179048573484343843446109190108171204262876584443904,Int.ofNat 776862884871529832392436696756675809147034946503292379907997696,Int.ofNat 1619690579969777737803431244845789701398712325993811696321724416,Int.ofNat 1225749097744142305112592215905767120210039629808384602225762304,Int.negSucc 2111574720038034686627453119905947166414869373307506981919186943,Int.negSucc 7499990534201801900758968554579640867991357439145704892994498559,Int.negSucc 9305269756960013879924671095075467019553827667661201274245603327,Int.negSucc 846455613642449724249030864625423793525717653471986371799545855,Int.ofNat 16353065029866698243600118345124816067344981908140549641219700736,Int.ofNat 28018158617304815578145901124881975404801290180748797591103023104,Int.ofNat 17629405159333792963217772063136578083088209151749637164363566080,Int.negSucc 14297712418058213728102626467647251075294450189435704930017582079,Int.negSucc 44031333332903668480432780156728100016779675345841372464450884095,Int.negSucc 43780517230522411960363062931440987404024118395990902288259399423,Int.negSucc 9413153665388786740140142492713418728026075843217207639863967743,Int.ofNat 33214625194153846688990588973920927515695139655025626690822465664,Int.ofNat 51399487190503005740236553024352619155837344871027152996203973760,Int.ofNat 34346336543287819592766720255073725887989237534374662797007110464,Int.negSucc 661008735738295214130785731705923356669579060838339924322909823,Int.negSucc 27033529530233995038393826383134522524787447516532978088184176223,Int.negSucc 30993150452222612539485034846845846857915239444577978596265092511,Int.negSucc 17597207546039069731683430585635047003337351288392650839772402127,Int.negSucc 804158524575479047248133327490052415053655735027672789252251359,Int.ofNat 9086402892579577285685883373304059537185476033986810027488679608,Int.ofNat 10277882347170159676193245778981386287770125313674037809792988712,Int.ofNat 6546222473962659419618044793448827111327564559194518224146931318,Int.ofNat 2243856107583918739117120479183296707466971838592930948605006310,Int.negSucc 413253235136109869695444497292666515507276856838428412538801776,Int.negSucc 1295160889628869600745681329583412946803046585253791910973483599,Int.negSucc 1164675761880575990666069213719221599304942814845849004565936735,Int.negSucc 737926021776375482309778998931076034455475497177817089272875375,Int.negSucc 375591474681208655291651938483289985256706856458772369315752963,Int.negSucc 160963455571177404902747717399889785053277899561708822352707439,Int.negSucc 59378637078227442547747907283872711888719439026167093606414911,Int.negSucc 19073498311565632309458606066317046916403768367183120854129459,Int.negSucc 5366964406583686216015144715299598354548530025693740499092485,Int.negSucc 1326266118611277225571285331573672429016865382845358980094279,Int.negSucc 287844587823763810497347383120387600145081653555762590157679,Int.negSucc 54754813956504592903168280171696222932004325098565298874915,Int.negSucc 9091851171051638565092711885957240643227914959521683993841,Int.negSucc 1309488032715822169152777863047716330845919412340999128871,Int.negSucc 162110572113481090992062749698894109829967995583001492901,Int.negSucc 17027336360922635704003463616178017624166919456990476865,Int.negSucc 1488973707719654632106536400595792015646599087232080188,Int.negSucc 105263065666863267336168882285129844742994055418060039,Int.negSucc 5715448207888094087907899519304925277741525474525819,Int.negSucc 212927991892559303767453239488615263981419921738491,Int.negSucc 3473232081563520917465725059130788028211853754541,Int.ofNat 127099645293862910780269123469731138715394185136,Int.ofNat 9218322778555450494211221929735621420542142154,Int.ofNat 171185987912110852744006264984088822141164494,Int.negSucc 2302358804413625017432386909669402400028544,Int.negSucc 101532506753173268500091739446051486164975]
def hInt : List Int := [Int.negSucc 101532506753173268500091739446051486164975,Int.ofNat 134421357662533426569814837035833267930879,Int.negSucc 177955855044882129821211627432437378376857,Int.ofNat 235579158492890774010408695846360305994946,Int.negSucc 311847144002739945465197910820053693063983,Int.ofNat 412787683723640191075234870358535639094932,Int.negSucc 546375824418385652483250349050543579772631,Int.ofNat 723162215147296127118284019064728895166520,Int.negSucc 957104158953434155936925373881316168721343,Int.ofNat 1266664554231849754763770095773132273962608,Int.negSucc 1676264990912825095897461781710746141643551,Int.ofNat 2218207014848044386809427891406713965807904,Int.negSucc 2935212237102574486886705293925410541853695,Int.ofNat 3883780403864359388836228185331403318554944,Int.negSucc 5138628534694471434131559368745707315999615,Int.ofNat 6798558769140075689642472868605657409547136,Int.negSucc 8994214218589734157981493717592276442343423,Int.ofNat 11898329593522643511827674758730943921176320,Int.negSucc 15739278139006107171901996646579303038855679,Int.ofNat 20818973606095646781966475643907311598789120,Int.negSucc 27536525597851553548430980419508681040400383,Int.ofNat 36419495027061253633298172739592694019445760,Int.negSucc 48165188404207646094521922000424307528275967,Int.ofNat 63695211146014031445778703307085189329008640,Int.negSucc 84227531617874394974356753611959480773066751,Int.ofNat 111371669081127796319603336017438891813269504,Int.negSucc 147254415468423731215465782086721811778641919,Int.ofNat 194685871903607060024722751579828662652313600,Int.negSucc 257378709335271360529688497417974193569005567,Int.ofNat 340237690135413379654692673513366864813965312,Int.negSucc 449741932494548150715582527368999020001198079,Int.ofNat 594449581717110930503608591848616398720565248,Int.negSucc 785664025379567867705987743548773531941601279,Int.ofNat 1038313281913920930810998764797144547150725120,Int.negSucc 1372110665313614847510910090084693305124847615,Int.ofNat 1813086548177982142118467155978251375724331008,Int.negSucc 2395609678760878451937584577628474622585339903,Int.ofNat 3165054251481207434869148475888962876327854080,Int.negSucc 4181318677094839708655796549537377088431456255,Int.ofNat 5523467557350420266610586497985486369630715904,Int.negSucc 7295854754253133963335953772355605678256029695,Int.ofNat 9636199257479741384798547159392644957882810368,Int.negSucc 12726235483773446779728432599323876544401637375,Int.ofNat 16805757123543765277351022530232749283812048896,Int.negSucc 22191133727250281168812678306746386759125303295,Int.ofNat 29299721689752708035205485327567082646356885504,Int.negSucc 38682042178052483633930957573435023437053558783,Int.ofNat 51064192093253409604185590622788890172602712064,Int.negSucc 67403735377530940045159427372025576648339357695,Int.ofNat 88963350051023639276174826690439260114574639104,Int.negSucc 117407859076017866015646069435438955523123183615,Int.ofNat 154932052714271881268895381009602593379554689024,Int.negSucc 204429050767212064571142907441127044238958133247,Int.ofNat 269712031381920193897139713284917935743575261184,Int.negSucc 355806200654204774376264641515161528328261730303,Int.ofNat 469333198272392559614402024956289163141002035200,Int.negSucc 619017128265095590227736897008498312808174190591,Int.ofNat 816350594650857326524321011720744397142539370496,Int.negSucc 1076471197124776395952547437968019311605934194687,Int.ofNat 1419314803957202860732720394707757050194303123456,Int.negSucc 1871132751086135514787069387521446925099897716735,Int.ofNat 2466487469085704647770265721874603622703340453888,Int.negSucc 3250876946437280471534493752151186535974753533951]
def ZRowsD : List Int := [Int.ofNat 91044900555618040938682182088,Int.ofNat 409702052500281184224069819396,Int.ofNat 273134701666854122816046546264,Int.ofNat 409702052500281184224069819396,Int.ofNat 7168147110544919599184325560152416,Int.ofNat 3584073555272459799592162780076208,Int.ofNat 7168147110544919599184325560152416,Int.ofNat 796460790060546622131591728905824,Int.ofNat 796460790060546622131591728905824,Int.ofNat 796460790060546622131591728905824,Int.ofNat 132743465010091103688598621484304,Int.ofNat 265486930020182207377197242968608,Int.ofNat 88495643340060735792399080989536,Int.ofNat 14749273890010122632066513498256,Int.ofNat 29498547780020245264133026996512,Int.ofNat 7374636945005061316033256749128,Int.ofNat 7168147110544919599184325560152416,Int.ofNat 3584073555272459799592162780076208,Int.ofNat 7168147110544919599184325560152416,Int.ofNat 796460790060546622131591728905824,Int.ofNat 796460790060546622131591728905824,Int.ofNat 796460790060546622131591728905824,Int.ofNat 132743465010091103688598621484304,Int.ofNat 265486930020182207377197242968608,Int.ofNat 88495643340060735792399080989536,Int.ofNat 14749273890010122632066513498256,Int.ofNat 29498547780020245264133026996512,Int.ofNat 7374636945005061316033256749128]
def ZRowsInt : List (List Int) :=
[
  [Int.ofNat 124511176529146562096434091413244751,Int.ofNat 216285801379772728963026428230672008,Int.negSucc 996489320300729377632732972618567692,Int.negSucc 2293225190340850798459598907465210764,Int.ofNat 2714751497978014687566187273889041314,Int.ofNat 10160298316005675652805377072265017074,Int.negSucc 366542548594855224528493361941961255,Int.negSucc 23810056525495504347909133339960387667,Int.negSucc 15314193577017582158723656650556922657,Int.ofNat 29107718520756726389616937565329784220,Int.ofNat 40481956969354518513585342707407356414,Int.negSucc 9657747792858341460726389712709568861,Int.negSucc 49117613746824892378959922398612510377,Int.negSucc 21839297033814179019187495349710243943,Int.ofNat 26398370263375163954254636967022531306,Int.ofNat 31973575934839296650450438231584802406,Int.ofNat 3077465408128747113968248711042813731,Int.negSucc 15819146231024819132278818546687217775,Int.negSucc 11164073090596130533817475960577857656,Int.negSucc 50216811722979540035675153568272432,Int.ofNat 4130594835667408099045611260271401832,Int.ofNat 2517060900808943599808558893187792466,Int.ofNat 364247237301715135205304834040577982,Int.negSucc 383135610216454059327334833102767909,Int.negSucc 303832208257196193705458675200043384,Int.negSucc 117576964322601288638681360573915471,Int.negSucc 28746659707505608845636802721018852,Int.negSucc 4536265180863326203510074942152812,Int.negSucc 419683705251840686372944040108601,Int.negSucc 13680142633243118585513206457029,Int.ofNat 1092538806667416491264186185056,Int.ofNat 91044900555618040938682182088],
  [Int.negSucc 18292795055771477812626068724339437876,Int.negSucc 36737269932350638402439592323531440007,Int.ofNat 112544542376030297267813366905386748932,Int.ofNat 66849411481179173153358688222586529732,Int.negSucc 1901098070121789135133697510620358993702,Int.negSucc 5865793228209777947472694386810788550413,Int.negSucc 5524789106166077255057237177822596466258,Int.ofNat 6528905234697398440657198649404589748864,Int.ofNat 24886741085841502038220935978252145106646,Int.ofNat 30101785184059319855284447922619167058084,Int.ofNat 7790287229591309784586792504388197870092,Int.negSucc 32563602832281865557431979918703291334495,Int.negSucc 60290630343125961206649556487887453851359,Int.negSucc 48741196912469462332442431069776625077251,Int.negSucc 2526723887744517243107602750908509001041,Int.ofNat 43202226459656600554521911405009867204256,Int.ofNat 55853773992684559155112734507250589617221,Int.ofNat 34591903389607002353283493846662674131620,Int.ofNat 3856033422674185266598805646879523013442,Int.negSucc 14598756544404626698315598084972931158267,Int.negSucc 17011663769059414219669733176257523011608,Int.negSucc 11353425595499890838651805296460690321833,Int.negSucc 5385874181105166231687534146879862263486,Int.negSucc 1922806111074374016366383151875271625991,Int.negSucc 524910862736605814250764624660069900246,Int.negSucc 109150895966243808133020262298143120631,Int.negSucc 16954750984813397112780643796517013001,Int.negSucc 1893592570345581971914637102812019123,Int.negSucc 141984994366167118442039462257035878,Int.negSucc 6260932935618596669010059153664929,Int.negSucc 117132151011354733328277845151654,Int.ofNat 0],
  [Int.ofNat 11045492583061966068559779242492090715,Int.negSucc 2424169800057365286796224136797254711,Int.negSucc 371625181488643955399125464664171176920,Int.negSucc 1570538972098157645479446080558189277416,Int.negSucc 2780532029373697856153313233230626650573,Int.negSucc 753017636047176472754555349949375277093,Int.ofNat 7269143867900624185806901157756172370296,Int.ofNat 16731982750383205434766272534373220701356,Int.ofNat 14086586762661957529298439025877761881198,Int.negSucc 9391369505477020341372136781909908348859,Int.negSucc 38372141799107272652423512637098107769337,Int.negSucc 40532908182508874998310213979169280327429,Int.negSucc 4832533527643496265331429476160266789377,Int.ofNat 37953968108168531801242626843687476067000,Int.ofNat 48023567515540194948614624363367889187682,Int.ofNat 21550158717390136387235756519127193139694,Int.negSucc 11053702730458245598157010000957711061760,Int.negSucc 23686292487904624523385992920913548693487,Int.negSucc 16601023908136570746481793602395318860516,Int.negSucc 4600249597576381329506722244239183814468,Int.ofNat 2191654638639124669280708683586828772840,Int.ofNat 3259486154012204359702737362588474522322,Int.ofNat 2017021783243072821405525316467505405062,Int.ofNat 829430248863559841335588249166149277586,Int.ofNat 247603125057776061384254694092426404971,Int.ofNat 54801089197997337940074498236380066776,Int.ofNat 8920531542887313561774011922686879247,Int.ofNat 1034625526668202854016973312834223935,Int.ofNat 80206242771605787800578571718485566,Int.ofNat 3658024661214564722047333554634522,Int.ofNat 71434020417042901082091137760736,Int.ofNat 0],
  [Int.ofNat 1537789416384808866641748723481434678,Int.ofNat 2889421309302164037017845182551189520,Int.ofNat 471868384608371471265405103836373461,Int.ofNat 118557919119274073936464524301832916717,Int.ofNat 753990516123093459421787329907757597801,Int.ofNat 1901590369927669505495208373269670252764,Int.ofNat 1706734412554400509731052514094861265755,Int.negSucc 2656508374942762679001262567865643890435,Int.negSucc 9877542847345620331686616180612057331399,Int.negSucc 11706409684694008486397086947418083189875,Int.negSucc 896360665864734673842044592000368612369,Int.ofNat 16821353861230302451015826116576067202294,Int.ofNat 24891265674836586108538924357542020147298,Int.ofNat 13881048269997428995996506975158801436300,Int.negSucc 7055821439697231078964555402946258655263,Int.negSucc 20385235957255478585111175758687838643325,Int.negSucc 18302656498303289340694214139340650692183,Int.negSucc 7184695770638608360178156101325161898507,Int.ofNat 2548343324783065577947721790847055776971,Int.ofNat 6152030835363195939165626528016773150649,Int.ofNat 5167693408123626378780119282752174918785,Int.ofNat 2888557315752112624066044104962439089716,Int.ofNat 1199245761234940495679352403879245755049,Int.ofNat 382581518157081592733460830370402393630,Int.ofNat 94445697709180339650393872465608241436,Int.ofNat 17882080677575679180878868176914879404,Int.ofNat 2536025630275393245070766009713548891,Int.ofNat 257987861179408088812898924385068325,Int.ofNat 17428062533672850553727693609380449,Int.ofNat 671505541996529908550107685579892,Int.ofNat 9981120385790381705141138510551,Int.ofNat 0],
  [Int.negSucc 133347925271227757139544089641652241345812913748788446025220284442,Int.negSucc 409211228159760349209219462874390407424400204250059666037317695343,Int.ofNat 630379014920481868695648113712981307756937947179487722366628463970,Int.ofNat 3563604357519223316191116639562034809870038466065060706700006135334,Int.ofNat 1133355560919314927629913691047213906571923285411503211999977063653,Int.negSucc 11966195426614806011532384166147446103521787029507926008866267395633,Int.negSucc 14879219622397590511246182697998181543249371014247373400499054635258,Int.ofNat 15657422531466227423661499917133436775931067910645184680069857711880,Int.ofNat 44000416043790354215631574395773743351518848942648926599760928613930,Int.ofNat 9596482130218077692136875238613554143394962601983070175855931018400,Int.negSucc 57866384395981210573257241397567166886283498855976604028403212571335,Int.negSucc 58279898606580969188971361615026917620914544357908543313149408033379,Int.ofNat 19669913180192238281818858314901168365947484968676127095908594141052,Int.ofNat 72155386481926318045126272616480246098794388107539943022812877404964,Int.ofNat 37448087300291605003620504303974508676798323553492080924671723220714,Int.negSucc 26434239628685264028341052077678043978817847676763273392684448356827,Int.negSucc 44140951720408811087467284065682610230545675406099974054514286247960,Int.negSucc 16866046015000062974000507883607063180689961310615399896041786407747,Int.ofNat 10150909766392054665733045983120776731654883451511574471510405070720,Int.ofNat 14727235197497983979954296178660852739953401087126991194451556514134,Int.ofNat 6597656978035450158531558061436366740769384500327735221908883301551,Int.negSucc 214710744968012900121117070579574323271935222406140105764827067137,Int.negSucc 2034032655872198081448661667256330862337542228148770059518847208802,Int.negSucc 1377449024329711552254822299010586618955409060325305806174361495851,Int.negSucc 549039664520828730545801206205439049751428682871070159886039081204,Int.negSucc 150123342134649435124828717133122765447471339553806171013135110451,Int.negSucc 29098655158416520963401965010805483710039225973383840586294863275,Int.negSucc 3952834328209243366079293360729823861006279439560111195870920385,Int.negSucc 358415636914513626472046095712751168504892544181828975970209506,Int.negSucc 19434794290452794018100597705656413650983749121988388982456585,Int.negSucc 473349947099319297234283589492394957175868282374311389147302,Int.ofNat 0],
  [Int.negSucc 75808372399009371687168806172892155760451209768571885625419723717,Int.negSucc 232636875704714645818264017837294708436454368108676839047856232255,Int.ofNat 358370452777774844934197763937899809242689229865405669915783987277,Int.ofNat 2025909893581478291674336937801006106601517047381944877726095986397,Int.ofNat 644311047890240139156729919740854453648435299480069990824696350157,Int.negSucc 6802789544598774639006974464172476697341141707233864653691616177947,Int.negSucc 8458836583792912970656360699406484658775711441350444461867106016372,Int.ofNat 8901273683640007563534825918608305951605885202553176134920243080812,Int.ofNat 25014275089305982945361940906814962474074176920037359447050684606544,Int.ofNat 5455581653302696288714884866957838828276379586446161973714570176396,Int.negSucc 32897131687619992510765055958962535421220171726246479164352506619373,Int.negSucc 33132195966328482177192824253225807419567352186566360897579124132113,Int.ofNat 11182384698868433575598724253442708915598541604676799220602835115558,Int.ofNat 41020454968438329084703402824200949804058455974240824741749643487520,Int.ofNat 21289316434624134948796578466062008476600725273468598286025788085288,Int.negSucc 15027882389895647652487897919266350723106993777350028810026071357429,Int.negSucc 25094198867576583754343413006383637928157721611820407896702507898839,Int.negSucc 9588397621893989734558897349220431894400269467987563609382293088727,Int.ofNat 5770781312661202487599817366730012615031398543823001685644685641235,Int.ofNat 8372444793138918012353708970330882884711844315947801964538030899369,Int.ofNat 3750781442884730776442235391919563154518447396997921091379139469129,Int.negSucc 122055450450557168574715740204449519227589984659107206499498206903,Int.negSucc 1156344710560104169224713270521087118168868187302731241987537665570,Int.negSucc 783079013810714255061913863325280872036461892726806575267786337593,Int.negSucc 312128906978002768322118913189721950478173559580336202312011783599,Int.negSucc 85345101448259771700772318260087783234257000407035718679532620147,Int.negSucc 16542583808444899561830976540623391163668680254472585203697826928,Int.negSucc 2247186195946658299520307971896515048105089920366127502142318754,Int.negSucc 203759277270712853910899823005929281096262393670680745187409526,Int.negSucc 11048679236992879251003322965622527288435028567619199927918959,Int.negSucc 269099380077337938143068453496964244545920646188993191282260,Int.ofNat 0],
  [Int.negSucc 39072537774041713451882084406096633764453849406607067709594479576,Int.negSucc 119903870525001765593266514224958606716800499727922145319478997391,Int.ofNat 184708029559909136615852318274821341074297686939830027997493268740,Int.ofNat 1044176881429709197586341853317012750696504107062845155780264249600,Int.ofNat 332083413274787770669418905931582922449018074186779559731710322993,Int.negSucc 3506239259663971534383540658306976752535447534096440897296770635061,Int.negSucc 4359777001745067989628309936445593878492331354831455158237858500770,Int.ofNat 4587841772389947008808750422000099942261486393868493082690943051936,Int.ofNat 12892668013621762512694427686686859287147693516504056216938150798662,Int.ofNat 2811848514406211074614039341977282334662872066212932610394168823824,Int.negSucc 16955630348534601329583811917954589871966536707357277575775799302931,Int.negSucc 17076767069871518988311786111934229612469577018552314442757871441663,Int.ofNat 5763561078035981373941519296854870638301715789488547912544730588648,Int.ofNat 21142504709988225681685460069503763568388524274866381241770692280228,Int.ofNat 10972822621652445853643181943068859851044526768966547256853284849622,Int.negSucc 7745551379396192402602942663331556792807801482542322344779100706735,Int.negSucc 12933889942789810329816740565017217014442719944786556274752808243686,Int.negSucc 4942013779041967208093188339221003678318872404626343750848260545547,Int.ofNat 2974313176635507924840940713622122210675694041865821871638231465546,Int.ofNat 4315260732482913287225240868414766567999466731761055880447875225584,Int.ofNat 1933206764005757215035029731973842723214978711560594789855791110415,Int.negSucc 62901339962600060629806373068092344426522553530899132317723597837,Int.negSucc 595989929889691931825806062658803570779429630370978358465091674166,Int.negSucc 403606745040255038956599075898985430551156547902805550739419543583,Int.negSucc 160874510483041066402435565180067741235591173270543459800115386570,Int.negSucc 43987779622905783926621774589337601664824081933767998724910547299,Int.negSucc 8526226809440948651306869410373657201692459702662014040546850761,Int.negSucc 1158224197912813762215284820890812248110441095530071404587565151,Int.negSucc 105019745455539503610055420026761581696191590112288745617109886,Int.negSucc 5694608699128755169175212838510892999394066136353963233437453,Int.negSucc 138696697315891068763628096104834029728467225522522443148702,Int.ofNat 0],
  [Int.negSucc 13421504567246936754171185622220011128064201166980114439496963924,Int.negSucc 41263630667230302013606635015849582902808883343718544358966626871,Int.ofNat 62933571758581394743137206703783420616566143092166607861608262669,Int.ofNat 357004823297763171388626443648408919834997598949608859076022215821,Int.ofNat 111043755068114778609114504474097140003161023258545818800690614084,Int.negSucc 1205137392444239264808557217375858579133692988643418368817406211669,Int.negSucc 1486316441471314766151220022727632540691403946831328896281895955809,Int.ofNat 1602871049608829620502112749539905459502583760379515151192847462292,Int.ofNat 4446485302398991071549884417332160611529290012972906569805779561942,Int.ofNat 933505822440866931788256477914067654753081739324236147825738968172,Int.negSucc 5903695656302426208624178908448321262667434749783423900084121376893,Int.negSucc 5919935284399513576380406910758664697741783323540370060666626465345,Int.ofNat 2017221912056846540605670556379750906315756011426296586710732991570,Int.ofNat 7365336035865454638794206631546347123990692453082026303108461528136,Int.ofNat 3846454662720488800559005892563006236946258349948048028065691043650,Int.negSucc 2663205539886460545712360228678182830579419433405481687576893450693,Int.negSucc 4500031757852466284904506309531929398498001685169328710308512698932,Int.negSucc 1752608868299304427046796620326074930471577623575139144659207287607,Int.ofNat 999073106342957744713756130083951526834311605584645538219384657021,Int.ofNat 1486477833630560744642886782443116297903554408498868417705035348409,Int.ofNat 677088998144211941174449925217722248949179325741581025839023223338,Int.negSucc 11165041652829760922333684606423461130109876995631230916493352693,Int.negSucc 199285551734695877763147461699330614481891864417691697690526178143,Int.negSucc 136545735524586706611404208117450192307016525434575064142003203049,Int.negSucc 54641133156080365113365621225481264042683086958659518469784888216,Int.negSucc 14967970113593353611525955443139880692642115529818031379604760503,Int.negSucc 2903898253604394546850343841674138565359090833870789785481857614,Int.negSucc 394613984422826820714896335958907788801465861387654298830322938,Int.negSucc 35778897191621114121738875826630615127105009926250485418395719,Int.negSucc 1939205291859484330808689825073661790970950455583702301151989,Int.negSucc 47186663565444213989802149166115481973954573193138214218809,Int.ofNat 0],
  [Int.negSucc 12740752827969300945791381112314792032055837911177642781369377628,Int.negSucc 39185051863254089785735369482446233884795984446724264487461509039,Int.ofNat 59644926257656950847303126186252288883134511078856166764180533256,Int.ofNat 338582959268297710857378286997080259463656486333540133110219585508,Int.ofNat 104842593996903751616760313581857952365669471471593776321971893377,Int.negSucc 1144150014233466354480548546620366901769676666977753643248793963757,Int.negSucc 1408810052156185289162644311532314235981401546868419223649149601162,Int.ofNat 1526633528227953383687375058448415761581145521591064325370576989616,Int.ofNat 4224304658238031557875812404649127822667173991155426225886136600350,Int.ofNat 880074879936958061979627086709379447868527511380600873972022764536,Int.negSucc 5619173980033179883055835283166805520096570144701391532073673845995,Int.negSucc 5629822521876425152084694227638065396877027792562256516164372212623,Int.ofNat 1921938996157758905707683296464794365204068489113082612976138045736,Int.ofNat 7011082998784317615998122691831072890250201244928879104974831915460,Int.ofNat 3665877425108299168132520174979431100171729741766156629641712134646,Int.negSucc 2528612078477074603058227861460831405254408907728992873780399066959,Int.negSucc 4282536189909129813041691718014149062161381154428822745277524245122,Int.negSucc 1674052714801941259492394591030395522690281109214176967353672522355,Int.ofNat 944150552909534434397750003426447132536265390147032300732498096182,Int.ofNat 1411866945922149752632398575948410020357085801668130075264073294700,Int.ofNat 645194457166683795840056960267822307124555103634543536536042256847,Int.negSucc 8636674557410125252584863176662979963245499096911124327635692381,Int.negSucc 188155697646927870692859194493435622890652801906024304635108564622,Int.negSucc 129226510353652141425450293804634128538777890307148618532890482791,Int.negSucc 51753250669541239661715910277335948729935853612693962401299580222,Int.negSucc 14182110365810409573530759131142089782174156439297851572564942531,Int.negSucc 2751934634389104277939767604081301518241954001506925054122248421,Int.negSucc 373990220131037961195261849471088628727021163342601976371054435,Int.negSucc 33908607593833355972318029471190655049952597680854834330423398,Int.negSucc 1837670244862901530456539857184422450529077953086071923560437,Int.negSucc 44707631618533768304618510872211554505120490707133365902734,Int.ofNat 0],
  [Int.negSucc 3137622400786346243403950313335766710750553811165221911754930014,Int.negSucc 9650966601849176098007248880709936796355213481172247383094567903,Int.ofNat 14681855814287591119330199801665897138899882457711996015750240296,Int.ofNat 83359892563196906814679632383550843333765189225752941362094059828,Int.ofNat 25779773075173707273348053543326744732772409034373483957454147027,Int.negSucc 281775577392216616408492864404016165054039582658951263104563958233,Int.negSucc 346795945082390125096403456073004464128181845110027681888218094856,Int.ofNat 376309991435467649422970800254951637020517580015798341187404260768,Int.ofNat 1040537635746367765723920873445883544281685255028609132722785048802,Int.ofNat 216311188598672981464876701372687427244752020324393508964492398104,Int.negSucc 1384849929454847548724712275370294254004372526794903111214717823315,Int.negSucc 1387141639465885251675274672509518876089198150374053789413129885967,Int.ofNat 473797243204207064400534803138467213978419375544396728536722838424,Int.ofNat 1727936184869186643933562496244575041668232503875782455714871501476,Int.ofNat 903790347147883841370077279144645094708161439814478208931471797138,Int.negSucc 622746574864554061786032174121772663333299663592653954985331672239,Int.negSucc 1055391459485263102263298605755903235848091786089412523359376352528,Int.negSucc 412980382220865011006360541843339111873550511127493113675550441451,Int.ofNat 232218098833524013010617258582464896658723342630513749873646994818,Int.ofNat 347750158314460432993493511732448178386656728259340864486270889052,Int.ofNat 159059671928094750327360088399239280542647354569109048964826965909,Int.negSucc 1990834285456154054687745227166727932244576619879380599780667553,Int.negSucc 46265591930214136808588933779122682352807012484988293590746540676,Int.negSucc 31796885608866875086457691538142679044366577259794499914126118583,Int.negSucc 12737023431013038960194605328075002293123597221700234990657297596,Int.negSucc 3490730842194931390612424789610313857654822382089910402387882787,Int.negSucc 677385430799683681003002741299865271212390965589448234153702865,Int.negSucc 92059105014090277379229828572623012580802334743395878323449555,Int.negSucc 8346705951514859892201559747922989980981387175433938628656124,Int.negSucc 452336541748139190399531001670529162423086850387157444308737,Int.negSucc 11004055528672176330727929744784438706753210180941261482036,Int.ofNat 0],
  [Int.negSucc 710605898992675628483559338471065410755289785227716393846831311,Int.negSucc 2196517039117994030254835548697175004322117580021672364228139519,Int.ofNat 3252616283076685079087438913374664738944587184366554844627984745,Int.ofNat 18643360991076147634869174243633887431737321870899362188206517297,Int.ofNat 5411468416656583445581638653637743948450625376043512206808253019,Int.negSucc 63920135765546268428157926745053719240441253635480152564667462775,Int.negSucc 76951206207779959809437016162184767600676127330319887780493407978,Int.ofNat 89026320309584365797797477046082744270536438867443768666803882788,Int.ofNat 238174518672498595330250828889437691833130964217969394166295680896,Int.ofNat 44423514432102040028513956953699840233109438687982741402329824268,Int.negSucc 324840177705458683995721190802796644953291771349258751679666507669,Int.negSucc 321780232712247213536658299504146754550332638872950091438285286037,Int.ofNat 112584650282031207494497000125806820477048659425151903276679120834,Int.ofNat 405848703384783533197866464011058990149750655262716812479028389480,Int.ofNat 215589556725154005780703305909697249318107960359045235285392121552,Int.negSucc 141404482615994159620650980469437520121515915846579804851126222321,Int.negSucc 247094916599251532875352671208512780247889829678221776686899495905,Int.negSucc 101292619388089501685870074369736318294267312428506907876818090611,Int.ofNat 49402871706454206396959676505806827318739374590601835205780382955,Int.ofNat 79347265495728795046356585194015420558943546463835083427538819993,Int.ofNat 37861597719813755952586506320008685444251409530241345461660554147,Int.ofNat 1022145908861261932109966621307525543883083565409568706380081492,Int.negSucc 9711003330292702749022246075841046420782164487000560201829781740,Int.negSucc 6905920671700453456208673883488287850670306948365164658557364617,Int.negSucc 2797262146929689125327946513473714147528744289144207278429061105,Int.negSucc 770556442436142969880960055930792745720878470521404729230932479,Int.negSucc 149904125356703054662559588693575271570386640918279202212982620,Int.negSucc 20392638569309142590170864742345246843437470375857987352830642,Int.negSucc 1848656816524144728709433803940907975307180220374865032769720,Int.negSucc 100060295233718185718073933390786502424737688184020033520887,Int.negSucc 2427878312680556669453569919038469716706964483358533215626,Int.ofNat 0],
  [Int.negSucc 1062718742454369197787277185409230788578369705024443555683560286,Int.negSucc 3292919311939222893723491865425076427543848262466673493160653223,Int.ofNat 4810449932831634358729517264974926039327538020095778892950139053,Int.ofNat 27706088198016406904452957889301832332648621251266638832185513981,Int.ofNat 7775610508974575281515371229593690190878574158082718610052676302,Int.negSucc 95670402242543327022981775297198258551569547698038614837163468721,Int.negSucc 113899537430496324855084941530398494438225103301918178841239469311,Int.ofNat 135962791398475721552106832291522226644546980173156403491635157172,Int.ofNat 358060544738046535212861604434518667451760120581984810913918808930,Int.ofNat 63043456746941571207455547602299388363089069405640438706294383988,Int.negSucc 494122830935381265936793767250874909913084740072526638092659795749,Int.negSucc 486887860427824166187483353877207161215545965993170801104335823713,Int.ofNat 172293637143635442750974200038190271889408725157673494486397615698,Int.ofNat 617728448088460213865203594338963835855776307455842334194549808624,Int.ofNat 330513991205067982950264368229645368777184094921007094276306697614,Int.negSucc 211743367224940954770482717025393248492876797462353877313641415093,Int.negSucc 375528851707052288460052557618987081382013019590659746892300908194,Int.negSucc 157249945660412751153045353978422545323677479306999497213934642599,Int.ofNat 71512932392991648621322029181664735791114509740035212573872389737,Int.ofNat 119102342125839664850791110729955922175190430138046374491635172953,Int.ofNat 57987795929826306403829240186364207258914898527166644488964915760,Int.ofNat 2622934561623093424237217788957386288081012563508977246955870726,Int.negSucc 13952971496372031578340777097512575239269801229470421442545919237,Int.negSucc 10108420714232625036983166229651014808577074384484582529004122617,Int.negSucc 4118401161430187752309467955012080909421570972828097316640825886,Int.negSucc 1137501879091153286408272770061386063294137000693847084255596159,Int.negSucc 221576037647832754862623770896191933541816039743861138265444474,Int.negSucc 30158039116183195180097738304483632423666558160298195681794554,Int.negSucc 2733709375437489013717199816848578201221341882512689020456805,Int.negSucc 147869844675777332038076152259162493478957067836303909802129,Int.negSucc 3583142784487637799106778793212598803207989756619514784911,Int.ofNat 0],
  [Int.negSucc 81090949016963773739138158527199102453733168178682448965800854,Int.negSucc 251487291984436933251389408083643369968544444502589819488186815,Int.ofNat 365578385994138344285186170289061300738501316238179765945311444,Int.ofNat 2109290798677861667398975153848172216669340463705586166319666288,Int.ofNat 584579637315360018254018166650942865613147082985255005519893023,Int.negSucc 7302272766168968988953152188470101470364748085320789651827013225,Int.negSucc 8658572879160931037862984786200959408047769122729238422834027140,Int.ofNat 10452422504248976796896978086338526115523730400482860958147322976,Int.ofNat 27373328274115275455863748398461175339124993434818238777162931466,Int.ofNat 4717101854668118682947618777803411776586602169490098373184896952,Int.negSucc 37933325316777083926294440105931536838245897058815312870515440835,Int.negSucc 37308025234853583794941756350398154973111361123024114937663498239,Int.ofNat 13254928495371323827951638935578187798645872120246941513550537104,Int.ofNat 47432737081555280444896075034272091361644467336445587590067068132,Int.ofNat 25442970416015476915102392945330025993460786854254430073898514458,Int.negSucc 16164593307946102278022649349790157575759574439574238743478226335,Int.negSucc 28819946630534245312798784138764170038564619847913531960327796656,Int.negSucc 12157799247068942612994932250913214067784760484757759510201382603,Int.ofNat 5391538784775932387466074222380728526711291327953704837273778582,Int.ofNat 9100181012223910218994196280593179771086968932404747085036046400,Int.ofNat 4462377552351009042391918747890449022257410397214215197323634617,Int.ofNat 230285308210391548128076895678494549975960165516554449689436238,Int.negSucc 1048985534627677570654369031995007625524287849942615276739503400,Int.negSucc 765280103837005432980300414473226368635829586540918286073139071,Int.negSucc 312466790005194738473390932916774371337268473772941648227971044,Int.negSucc 86387609804041422336852991658904990243621663081433180503058019,Int.negSucc 16835587322256908062494478794319336046436869701415591383622573,Int.negSucc 2291867031538685449758366124620565824542983580962982119078751,Int.negSucc 207742968309214830795418401997637020917114622191571628591000,Int.negSucc 11234443964216135402443087627013634910043656556945043531905,Int.negSucc 272096440152959708955553615519750959929411219938103086296,Int.ofNat 0],
  [Int.negSucc 10094653236236025018086490636053841415330048114427849162539541,Int.negSucc 31886275303700486810844595159502358738919619532882385823367287,Int.ofNat 41607325920109188818983000122166961619419703994140771817756449,Int.ofNat 249882386011907784017462585831084115318348379735173320477253189,Int.ofNat 49790175333181774501297358006812739648495119380386871840372837,Int.negSucc 914614761778745106970164763758586623989757661187799553791686267,Int.negSucc 992269321880910253623232042867809473255757445023805870367775668,Int.ofNat 1505637146463351925283557794199230922551495494025357742805655204,Int.ofNat 3542877178236159785516751378605018350421706816732370538313728724,Int.ofNat 341508759150970359160865067114641117279003348098847432583885060,Int.negSucc 5324811347787512778056889692268765948296189464968649156206174785,Int.negSucc 5054406044415258661927751491045997020751014851989789672504444009,Int.ofNat 1934108255541516893075261961460100422426240201321787429967746562,Int.ofNat 6685273387899624887265169844201852461164033754865910771631345152,Int.ofNat 3753778087831762258475530395004997254981092780202419805290760452,Int.negSucc 2031910677825250497538750153208551538056999243143115490994331229,Int.negSucc 4021930140838554582109595890093490905950282795566049234196709219,Int.negSucc 1931079886805988214998768348597719245859348369339693471380600835,Int.ofNat 499539319241907360604988237039693382490757174622142225293171579,Int.ofNat 1164540233365691780058276364776893960939625102926782304667886737,Int.ofNat 654395009776713268343600990481267243885432343087768267490275569,Int.ofNat 107926972951712019678373824583323979168539287895913092165699648,Int.negSucc 89303727297472813103322176526982502434491792136225286553870458,Int.negSucc 79371554723539999360919820214136259156205601446083491806388705,Int.negSucc 34194666449395973413552072249048202602582116300394685633403083,Int.negSucc 9676805212735214174887131798721272691242446630778675838123391,Int.negSucc 1906969118414419645354665952306207501269497489525077061440904,Int.negSucc 260727126571607139764730227273119447441210593610914131854298,Int.negSucc 23617735186082203107784035595500062550949966594724625419942,Int.negSucc 1270249298243266302096563858061505862159504587245612080459,Int.negSucc 30412517777321154974356580043331801658974136236151002084,Int.ofNat 0],
  [Int.negSucc 10617809369810985608325895807431049374099190600579182396804509,Int.negSucc 34168926600770650247432460344330052212141546116604692467595847,Int.ofNat 39522438327949370762716701245132214171980356536504418363147317,Int.ofNat 249034876529925755609995677026330054199770013629951862858867537,Int.ofNat 27390676785259279628235875994659574716612576975471634351005457,Int.negSucc 968087585432682350626322792633831017880196813834421348445680235,Int.negSucc 950652567212484000386632608058374741475403889545364329528062784,Int.ofNat 1805906406128855084965021607813135416618391726338041606761596500,Int.ofNat 3873543394381079016925274387735928570066457087397161958023294548,Int.ofNat 92140995766847487795263338916197320140732412531678857584356300,Int.negSucc 6255831605312280018417331360789326613921126681079239130241740609,Int.negSucc 5762105036864872862033525286706113915929695911033543574680234305,Int.ofNat 2343103061672206681958461088752239406329377787362572007494149618,Int.ofNat 7880193087627203119623534132187909071730461872694474519838969860,Int.ofNat 4585811379155628524965558194607128883031857552548281130701353656,Int.negSucc 2158574328566768299636049633233367454415988846102706322194291653,Int.negSucc 4702389753462104541476862762548954154746247037166719513233331907,Int.negSucc 2485080429102984157433296979051793651866085659653108945289018627,Int.ofNat 338874404040206345534042745183045279057415067489661574147374363,Int.ofNat 1259347948556291568290305120026331837740746412111218933402811333,Int.ofNat 795801726192855478982817312004004666219515915075858469287713117,Int.ofNat 199672048308691117640721867269958745839793942614552847874892372,Int.negSucc 49062656154124257597603041674308365326977972494407565503157618,Int.negSucc 66208146703068775431921788187581113299952600689361658544018017,Int.negSucc 30854953231379977233910070753793033073397908807715726762219651,Int.negSucc 9007442452649007525255802227551709777216027910978781411836931,Int.negSucc 1800563092041430253558834022093982210045075690759702885221788,Int.negSucc 247525379359458055830441124259446246320157556854236930771758,Int.negSucc 22403442760494622016556381275904431628919635194873700434354,Int.negSucc 1196652072348206432041514645798511974445354892000420526531,Int.negSucc 28228359802863505468836468468642130395591871243107343140,Int.ofNat 0],
  [Int.negSucc 528234121688000474710483837557949156512870971904408807767498,Int.negSucc 1716418584515251440793545469085493104473801518856923435949727,Int.ofNat 1855041932497750769430460169255410561699289457940603194363558,Int.ofNat 12027703194320732609910043247601407975087074177047424394642178,Int.ofNat 707777567990102567437717260301910322205247172041197227788025,Int.negSucc 48321396754951862467028616894758909901277113042561268401865529,Int.negSucc 44855510949069895219936304816862463394754199054637817644368982,Int.ofNat 95670026039937193846290421706200871810325081621900383205130620,Int.ofNat 196563500698528695850861422615819556885502582928744410601842352,Int.negSucc 2417745534025590221146724645394716039454906445798280449258013,Int.negSucc 328400404994089639432111994136232919673720681747016421140956713,Int.negSucc 298350140136830878344048611093336865566512722885670945603148819,Int.ofNat 124663770600239344080648671971228465443494459584393521404073870,Int.ofNat 414282343422008514015211721730340792777936933993609659021950832,Int.ofNat 244856627916410106379457556704991706226127822339654982212635634,Int.negSucc 107948670410772342133858948623061700746535739139115782753516523,Int.negSucc 246318187478789910697995584453805576075919480223117358822036434,Int.negSucc 135532903460759458488699023823511114678548724198305556360623929,Int.ofNat 11968015870140453266065821143582634658457212237171140776638410,Int.ofNat 63555659983755609280921490977334207404534246922272003294824954,Int.ofNat 42409157082668160678534623772931340049803234792273827151509983,Int.ofNat 12192311598937106932497358859074398421898925967612019043413688,Int.negSucc 1264510334243060098956337383169246835550225798300826317330452,Int.negSucc 2840892481729216350556888419847021762792825501787198444858363,Int.negSucc 1401009879267404374240402301339585404820851519403042332111442,Int.negSucc 417421907617108915604267786712977384521414201395971328031283,Int.negSucc 84197020794449949673968383549045025160488977590160583597623,Int.negSucc 11613980868817687847586204276736230961520155930344916386437,Int.negSucc 1050642624206207302324914751265981616452642120166461104658,Int.negSucc 55877838151628123708051299182180575742854005755332675177,Int.negSucc 1305772360838055163522069350402132203795654942529439378,Int.ofNat 0],
  [Int.ofNat 133347925271227757139191593800608619183026121442754039375662624587,Int.ofNat 409211228159760349207561358625729192221082408185581966950344558448,Int.negSucc 630379014920481868694014633909677720391424916352217648194915300961,Int.negSucc 3563604357519223316175528528099324224954482332577518618357855947237,Int.negSucc 1133355560919314927623778383718836744883429830143988305276722168276,Int.ofNat 11966195426614806011472380289970978629579981788219408434857403341906,Int.ofNat 14879219622397590511180361426869700936277272828022508560023050171467,Int.negSucc 15657422531466227423550300827476515086176368593655753137190233603975,Int.negSucc 44000416043790354215413135153849977423439016777985674961438315840137,Int.negSucc 9596482130218077692196832407318450389222354046109009101867948082079,Int.ofNat 57866384395981210572880777346474761031487653616522655548334533818952,Int.ofNat 58279898606580969188816238240253342865583262215384341605567050168996,Int.negSucc 19669913180192238281482467254339350486951334398676453988829204080827,Int.negSucc 72155386481926318044767831646538230652707876427891052170486719097571,Int.negSucc 37448087300291605003696753689809046839865795285562387754695291732937,Int.ofNat 26434239628685264028023994380341387269980245315535766356709142549020,Int.ofNat 44140951720408811087329522427187574310846554719026875204560807725865,Int.ofNat 16866046015000062974102896034958193697190509414767476890613747833988,Int.negSucc 10150909766392054665602744923240652067994697202232201835176127776223,Int.negSucc 14727235197497983979922876548908710834952117329861738909888374671445,Int.negSucc 6597656978035450158563297647511202496867813464321207879290073749054,Int.ofNat 214710744968012900091939839152136284882970045117500540107271177122,Int.ofNat 2034032655872198081440627288402193077090395382175073392474616438003,Int.ofNat 1377449024329711552257274425025081368131457808916157398254661038380,Int.ofNat 549039664520828730548921790874197973433001442429228016341940813253,Int.ofNat 150123342134649435126245279141378902176358135289807324038328581620,Int.ofNat 29098655158416520963795469229227134367585816069515196687210730636,Int.ofNat 3952834328209243366151585595373419794253369288681109876640044482,Int.ofNat 358415636914513626480699272043804909126927599305711986203094771,Int.ofNat 19434794290452794018716940167819860744542346856689792645289002,Int.ofNat 473349947099319297254215220530664482910324417647845932982199,Int.ofNat 0],
  [Int.ofNat 75808372399009371687403585410904889765228880396629527350795094062,Int.ofNat 232636875704714645819368373876700004845189016233996923631789389760,Int.negSucc 358370452777774844935285757931302835951600540971597935775459866508,Int.negSucc 2025909893581478291684719182237736462640654090562268292524702334588,Int.negSucc 644311047890240139160816107631338612373249176113029450962793957844,Int.ofNat 6802789544598774639046939247152220025805095590068201215308677380492,Int.ofNat 8458836583792912970700199701778233285924130240086621572951963498061,Int.negSucc 8901273683640007563608888683307360703528823514340746021411093811563,Int.negSucc 25014275089305982945507428837491432544522333220581952512875868707327,Int.negSucc 5455581653302696288674950906843829804294708091281293914651530858731,Int.ofNat 32897131687619992511015794146421726717856017262952433236529262153358,Int.ofNat 33132195966328482177296141642422462522542609587891849041073609066034,Int.negSucc 11182384698868433575822772528055869174356922984474669403822754409093,Int.negSucc 41020454968438329084942137159070946003958792327839141051312065593375,Int.negSucc 21289316434624134948745793832732727360882429706974899326697994062359,Int.ofNat 15027882389895647652699069589473089331754612228342310922241909504086,Int.ofNat 25094198867576583754435167369334876573782008666224341472552471810704,Int.ofNat 9588397621893989734490703313517513171261877191746446602664757406424,Int.negSucc 5770781312661202487686602613483699530673758003498944941624676725826,Int.negSucc 8372444793138918012374635689012510789469297862505895399881719566376,Int.negSucc 3750781442884730776421095714678398689883277486315759974207513104864,Int.ofNat 122055450450557168594148859314898370495938669537750527440095538664,Int.ofNat 1156344710560104169230064483788041726859469835544215520549720080283,Int.ofNat 783079013810714255060280664570584623781379445805338270886771189690,Int.ofNat 312128906978002768320040487687420728521993844450028025776370920232,Int.ofNat 85345101448259771699828833762906287916782342269341602868326747444,Int.ofNat 16542583808444899561568887370179543524389714939651086131046192161,Int.ofNat 2247186195946658299472158472056151560196778318873380884880006691,Int.ofNat 203759277270712853905136458271519056270758971461095472321322703,Int.ofNat 11048679236992879250592813622553315239659981879409207357775520,Int.ofNat 269099380077337938129793158119077101058776222974166382493645,Int.ofNat 0],
  [Int.ofNat 39072537774041713451256589464893533243082325977046068353114547577,Int.ofNat 119903870525001765590324361493323922542369056242499704132916372880,Int.negSucc 184708029559909136612953658388769217323384558683266656162199626307,Int.negSucc 1044176881429709197558682132421830137373703638850738726245274404543,Int.negSucc 332083413274787770658533114370943338205122667410151940537004588048,Int.ofNat 3506239259663971534277068911747185705540431487248361307102718399734,Int.ofNat 4359777001745067989511517676760674630446634495996142868268449875267,Int.negSucc 4587841772389947008611436684855497485049961890909327431942001320095,Int.negSucc 12892668013621762512306829119248450655884577615103594536843057244421,Int.negSucc 2811848514406211074720429649623603492877670242474379630820292395151,Int.ofNat 16955630348534601328915812176755702552848629031723779524106352006612,Int.ofNat 17076767069871518988036535300143824918403940349567177572131061105920,Int.negSucc 5763561078035981373344624816496910711958042658747446005276485906983,Int.negSucc 21142504709988225681049439737316246457491944678217509867878513865187,Int.negSucc 10972822621652445853778478558350621604319222453064417364026464660181,Int.ofNat 7745551379396192402040352875326131025029197782013386950038545003952,Int.ofNat 12933889942789810329572293944048373603166547517553971759565307932295,Int.ofNat 4942013779041967208274866146716784368786050811642700528414350547404,Int.negSucc 2974313176635507924609732799341420381734921328886677657884283037577,Int.negSucc 4315260732482913287169488914429978026104935235824849783640918929583,Int.negSucc 1933206764005757215091348644007930885407453548987556856039571865838,Int.ofNat 62901339962600060578033796836963001947075649227658304066038914062,Int.ofNat 595989929889691931811549623677848808994477977753768210845235588311,Int.ofNat 403606745040255038960950126100695444264600912705821584514919102368,Int.ofNat 160874510483041066407972785133303361700796122776826840672005209003,Int.ofNat 43987779622905783929135354927315609552327429815118490371634386532,Int.ofNat 8526226809440948652005114007930875072435803069896640251376404234,Int.ofNat 1158224197912813762343562393973072114214813927635779594280908960,Int.ofNat 105019745455539503625409912974153055863561656426554062410095455,Int.ofNat 5694608699128755170268874091167545864710698494709020842321166,Int.ofNat 138696697315891068798995596645343393707387788718099296957247,Int.ofNat 0],
  [Int.ofNat 13421504567246936754172765205446707485605656657294074375906839173,Int.ofNat 41263630667230302013614078186126964293661412541389991583193743800,Int.negSucc 62933571758581394743144515829240780412414146237997405851102913852,Int.negSucc 357004823297763171388696411293894271500454331681090269261282311740,Int.negSucc 111043755068114778609142133094046943111002417752804011261896342019,Int.ofNat 1205137392444239264808826523406960729523373221959880974233693274870,Int.ofNat 1486316441471314766151515669644744750170905148820356677167238173122,Int.negSucc 1602871049608829620502611770317361121985375959208587434753062375123,Int.negSucc 4446485302398991071550865182938585622123265687925137099605822375349,Int.negSucc 933505822440866931787987560603563910037354812474383354082955231019,Int.ofNat 5903695656302426208625868950468271557336841580706356852370341758238,Int.ofNat 5919935284399513576381103422536635823683956032018160911762026671266,Int.negSucc 2017221912056846540607180637130649691043091860874754045602030439601,Int.negSucc 7365336035865454638795815681864555570591528345097984361358396877767,Int.negSucc 3846454662720488800558663528252562689820482293855945577642886085473,Int.ofNat 2663205539886460545713783469760243018420285270754174163022308063462,Int.ofNat 4500031757852466284905124577913318513134993547138808968430651208165,Int.ofNat 1752608868299304427046336950358824206365002404044200136769381302328,Int.negSucc 999073106342957744714340968080575777279957880393996473064849626092,Int.negSucc 1486477833630560744643027745381450883866514953391774791868266953128,Int.negSucc 677088998144211941174307442221320067608379915809274164497524317129,Int.ofNat 11165041652829760922464629753043935218987856445305358848484570902,Int.ofNat 199285551734695877763183508355488168348047897602834848167704970144,Int.ofNat 136545735524586706611393198366591326419926653511991982353366132938,Int.ofNat 54641133156080365113351616468822696187596597255559962893285612873,Int.ofNat 14967970113593353611519598986116123488767243878385907685053473336,Int.ofNat 2903898253604394546848578272989334883607711038764901744521267039,Int.ofNat 394613984422826820714572005556313419017346706054016198288511691,Int.ofNat 35778897191621114121700057692979606362639916927257403567749384,Int.ofNat 1939205291859484330805925140858486236661775379906550721097110,Int.ofNat 47186663565444213989712750419484882322879048962297696956762,Int.ofNat 0],
  [Int.ofNat 12740752827969300945789276291947224546590590108423394648607842357,Int.ofNat 39185051863254089785725452363894740262778785157811877127802808304,Int.negSucc 59644926257656950847293385719208732386256913469949200157202240783,Int.negSucc 338582959268297710857285062994959160320482241257559829471840308075,Int.negSucc 104842593996903751616723509511893703293671823986010286990786644784,Int.ofNat 1144150014233466354480189724152958016536656732401302050294401329086,Int.ofNat 1408810052156185289162250414902988895061649304905278657761522154187,Int.negSucc 1526633528227953383686710157031595588997416621909125811095439462095,Int.negSucc 4224304658238031557874505674417630922736850148466597811505358968429,Int.negSucc 880074879936958061979985418602745727293048213140528576178179525847,Int.ofNat 5619173980033179883053583517472287566000560272396008566965149553820,Int.ofNat 5629822521876425152083766246446221453091805520648121994565445133536,Int.negSucc 1921938996157758905705671289495920959326397714707656651729901029943,Int.negSucc 7011082998784317615995978849754162024406937958699634546366545737987,Int.negSucc 3665877425108299168132976348370650755205450596062247077063921098981,Int.ofNat 2528612078477074603056331569959566738507030229534661657008169747072,Int.ofNat 4282536189909129813040867958307316593652543454600850601581712184571,Int.ofNat 1674052714801941259493007047526856189805477043190376708147366559732,Int.negSucc 944150552909534434396970778683552165861577412417481327626709222045,Int.negSucc 1411866945922149752632210760621775455417472810543665027273728184531,Int.negSucc 645194457166683795840246801909615238622449687943156382668476012814,Int.ofNat 8636674557410125252410394351498909328436910681353564040726647918,Int.ofNat 188155697646927870692811166544393342727525004939393092713591655999,Int.ofNat 129226510353652141425464962985782487684983317256453457129508274488,Int.ofNat 51753250669541239661734569990937377325291124513923831582797827031,Int.ofNat 14182110365810409573539228385043859033699805012760928490606472452,Int.ofNat 2751934634389104277942120026200178123794859298782069931599943710,Int.ofNat 373990220131037961195693983920724818875036730002962159333309148,Int.ofNat 33908607593833355972369750417884532960182205097751010368170711,Int.ofNat 1837670244862901530460223503520916728029456440802071288632006,Int.ofNat 44707631618533768304737625307448327715562133632373889149583,Int.ofNat 0],
  [Int.ofNat 3137622400786346243406755020976930119741005360323308798740257391,Int.ofNat 9650966601849176098020462300077695349410800509559329199280385376,Int.negSucc 14681855814287591119343180331341987090932959527253274244619464327,Int.negSucc 83359892563196906814803843440194225477822530965905189303169689107,Int.negSucc 25779773075173707273397080874713844732486965280573553038294240898,Int.ofNat 281775577392216616408970960403212076881348203751851901663675377722,Int.ofNat 346795945082390125096928256187779461270678632317562506909508879257,Int.negSucc 376309991435467649423856726862984605598820003256831178903595937695,Int.negSucc 1040537635746367765725661914205723475883482408722962400758541743617,Int.negSucc 216311188598672981464399222804840914868784677823444761896706430231,Int.ofNat 1384849929454847548727712481204908284780588467735486330284424235412,Int.ofNat 1387141639465885251676511052066773238524802881697906036447416479824,Int.negSucc 473797243204207064403215582044790468891665262948552275332031853015,Int.negSucc 1727936184869186643936418888632486387672327429882388664247934522979,Int.negSucc 903790347147883841369469459519484560612060191275285932248002227953,Int.ofNat 622746574864554061788558758007411698492866177341509750285288714736,Int.ofNat 1055391459485263102264396158442574079625869049441675519883650513665,Int.ofNat 412980382220865011005544510580583992268961197008122953002933126444,Int.negSucc 232218098833524013011655483866252832482984896986832512725242037761,Int.negSucc 347750158314460432993743752293414673122383012618672024206144983739,Int.negSucc 159059671928094750327107145711559007103561732570986654155305352676,Int.ofNat 1990834285456154054920204989914519133537991453793495621205931266,Int.ofNat 46265591930214136808652925511927139741999747516993841666211251797,Int.ofNat 31796885608866875086438146483596767414330747616968350953858749560,Int.ofNat 12737023431013038960169743336551677892223741433585562021406134061,Int.ofNat 3490730842194931390601140443481544966536512832890013096631141988,Int.ofNat 677385430799683680999868395816542950387900898317060568876667090,Int.ofNat 92059105014090277378654056115022404678089993684872620277321844,Int.ofNat 8346705951514859892132647112923166664131785436958191008216013,Int.ofNat 452336541748139190394622932074360512920536106416783630196194,Int.ofNat 11004055528672176330569222200714171958071801716492292038725,Int.ofNat 0],
  [Int.ofNat 710605898992675628483549013223839003492898438113728318730577428,Int.ofNat 2196517039117994030254786427523546670514596853809150904446816800,Int.negSucc 3252616283076685079087391560437132561294688664794565703927870700,Int.negSucc 18643360991076147634868712775123201928859138262007253268092004820,Int.negSucc 5411468416656583445581452832171319966931954716026177824650923562,Int.ofNat 63920135765546268428156151678713780588889801714650452064438955888,Int.ofNat 76951206207779959809435057405987266877158991199187958540818117331,Int.negSucc 89026320309584365797794191321542687028388059767532083861858421427,Int.negSucc 238174518672498595330244347029384544217144202586696475062567436087,Int.negSucc 44423514432102040028515717342731432720265299227835460866496972475,Int.ofNat 324840177705458683995710032917476586816764235597054685002215409390,Int.ofNat 321780232712247213536653687015630717793308864735034493554491817886,Int.negSucc 112584650282031207494487037690129189097811394804699422098679033737,Int.negSucc 405848703384783533197855835616643285972267858722042262312787085863,Int.negSucc 215589556725154005780705559239238067736370777133702369820863383031,Int.ofNat 141404482615994159620641585996210392707958492471476672935498617706,Int.ofNat 247094916599251532875348587873947133532650546705271281636951141414,Int.ofNat 101292619388089501685873107146612801953239312074657619836723891444,Int.negSucc 49402871706454206396955816674606638415515207340021541875213272654,Int.negSucc 79347265495728795046355654780273140802248388355927656923184400716,Int.negSucc 37861597719813755952587446488570599585784128696629488578994852746,Int.negSucc 1022145908861261932110830591132128309091907209021490528024532283,Int.ofNat 9711003330292702749022008293115467242173262474197522511020769581,Int.ofNat 6905920671700453456208746535418131233964932773526707695580084210,Int.ofNat 2797262146929689125328038897765077521734736137742193541656225126,Int.ofNat 770556442436142969881001980145747663439539124594211028393495840,Int.ofNat 149904125356703054662571231807643232843422629334611779280729385,Int.ofNat 20392638569309142590173003241424923629895114338321793205235503,Int.ofNat 1848656816524144728709689717943401777250344583620935882326617,Int.ofNat 100060295233718185718092157396457522817926328104972332260176,Int.ofNat 2427878312680556669454159128334246742935248281895080643251,Int.ofNat 0],
  [Int.ofNat 1062718742454369197787304705177090068983063667028401534141050343,Int.ofNat 3292919311939222893723622715527408226658806209279389844787215272,Int.negSucc 4810449932831634358729643532536412547078983851002703894248798364,Int.negSucc 27706088198016406904454187196296333559858323851478781434122094220,Int.negSucc 7775610508974575281515865762175134524610515127248558844327942085,Int.ofNat 95670402242543327022986504011708800251672451200774115859334600802,Int.ofNat 113899537430496324855090158418953378666193476320668725445906717384,Int.negSucc 135962791398475721552115585566900844875217185100966467627472061811,Int.negSucc 358060544738046535212878870057443822855992823612488423734162021585,Int.negSucc 63043456746941571207450857415160314621658315914632759793329799539,Int.ofNat 494122830935381265936823489435211612345067620738507010394596545958,Int.ofNat 486887860427824166187495640634246631897857812641537354987779895042,Int.negSucc 172293637143635442751000737762919648318964502577623089259249122417,Int.negSucc 617728448088460213865231907259711153339992184098258928547101826063,Int.negSucc 330513991205067982950258366985073395839048896264581717213981573949,Int.ofNat 211743367224940954770507742711712134659267139230629639467988178966,Int.ofNat 375528851707052288460063436467234588943362010559949860409504415227,Int.ofNat 157249945660412751153037275695415549794588576574152752838744613384,Int.negSucc 71512932392991648621332311877782124659808014979877793896513414440,Int.negSucc 119102342125839664850793589923222490264817917903546594527267626792,Int.negSucc 57987795929826306403826735787178816019986754343745341750652823063,Int.negSucc 2622934561623093424234916054107177368720330111375221190525987605,Int.ofNat 13952971496372031578341410679146250743176329064519688559484818830,Int.ofNat 10108420714232625036982972717623507521263917829966531065250705050,Int.ofNat 4118401161430187752309221830347574513645759913448829046315804951,Int.ofNat 1137501879091153286408161070674463348921397274002343867122699168,Int.ofNat 221576037647832754862592748455151802539777243114619285518335963,Int.ofNat 30158039116183195180092040148700062774073031165454769454216299,Int.ofNat 2733709375437489013716517891851524840794853460863398556537646,Int.ofNat 147869844675777332038027589526454384857772376840216105450370,Int.ofNat 3583142784487637799105208628474374454503282280630083317944,Int.ofNat 0],
  [Int.ofNat 81090949016963773739125935425995704631068021892175506116675111,Int.ofNat 251487291984436933251331322084164870452721776463064394825511488,Int.negSucc 365578385994138344285130062881226838621912386189732518548808643,Int.negSucc 2109290798677861667398429435299450173772133211216863220366297567,Int.negSucc 584579637315360018253798836543024512033899183121798690386194686,Int.ofNat 7302272766168968988951052962062680814852473367580158071185861450,Int.ofNat 8658572879160931037860669332258670085315892349135918899414954885,Int.negSucc 10452422504248976796893092165087275400032244516572435065310635807,Int.negSucc 27373328274115275455856084410509680427094709998118341486205865577,Int.negSucc 4717101854668118682949701056028181058090666428950866065910916791,Int.ofNat 37933325316777083926281246398892769021649167687541673830253096036,Int.ofNat 37308025234853583794936302075767732687799062164695085339769442464,Int.negSucc 13254928495371323827939858922568141000000237947064315375905872175,Int.negSucc 47432737081555280444883506304018976426496398489643785006228080419,Int.negSucc 25442970416015476915105056277001483429071022244072442367495887673,Int.ofNat 16164593307946102278011540068986254465685158384886482778320830656,Int.ofNat 28819946630534245312793954174630777539199061387210132756899747649,Int.ofNat 12157799247068942612998517992146768061863491439726422688782808396,Int.negSucc 5391538784775932387461509302139502418975561093250929693901268229,Int.negSucc 9100181012223910218993095399737326463912286597934792719364564911,Int.negSucc 4462377552351009042393030440016814669312494676832904200543946680,Int.negSucc 230285308210391548129098775013825121939847069847106438445854701,Int.ofNat 1048985534627677570654087701538240244430481250288150159683186377,Int.ofNat 765280103837005432980386305822378197306562466613698174576325024,Int.ofNat 312466790005194738473500202425145873241335832482619519340975605,Int.ofNat 86387609804041422336902585192344167064311339697576491768494052,Int.ofNat 16835587322256908062508253178797926745852821622412413147885822,Int.ofNat 2291867031538685449760896295216011921557485153788690370593776,Int.ofNat 207742968309214830795721211944915412380577088082774314533817,Int.ofNat 11234443964216135402464652854426713306332895686670323269026,Int.ofNat 272096440152959708956250905068836272797988099810414449305,Int.ofNat 0],
  [Int.ofNat 10094653236236025018086534861927370890627320543074423034688154,Int.ofNat 31886275303700486810844816373794009938417737141523078372264760,Int.negSucc 41607325920109188818983194270800824800356588216499775526912264,Int.negSucc 249882386011907784017464658866109242914665637494374320776654876,Int.negSucc 49790175333181774501298264282751779022221944316196950227235216,Int.ofNat 914614761778745106970172722229410821652898721224775046831667796,Int.ofNat 992269321880910253623241000532654920081278179576246175732138153,Int.negSucc 1505637146463351925283572494078858041490218548733517452350127363,Int.negSucc 3542877178236159785516780718595842987725393570737439778849921707,Int.negSucc 341508759150970359160857260563535279609344868994393253843541699,Int.ofNat 5324811347787512778056940036007169520774987730798015605589000578,Int.ofNat 5054406044415258661927772295124439720224255331909563367600487162,Int.negSucc 1934108255541516893075306917914047101670398442526767863771516049,Int.negSucc 6685273387899624887265217632777168085829953668838732564958147663,Int.negSucc 3753778087831762258475520064077055599369566305250080584794810267,Int.ofNat 2031910677825250497538792422198672665990612341993149225440483790,Int.ofNat 4021930140838554582109614065658582102768471461575104609332999472,Int.ofNat 1931079886805988214998754608859627384623564249187841545175394708,Int.negSucc 499539319241907360605005517867953085430995998514287315102785098,Int.negSucc 1164540233365691780058280451356978818298122862186441528100375336,Int.negSucc 654395009776713268343596747203978181032410881993937557758535508,Int.negSucc 107926972951712019678369970407452043373584894486536975409114119,Int.ofNat 89303727297472813103323223438251753239353053234039556662390863,Int.ofNat 79371554723539999360919489947191634501806280660177594430347794,Int.ofNat 34194666449395973413551660165565138276417952594132787045498600,Int.ofNat 9676805212735214174886945869237995724304564880267672292837232,Int.ofNat 1906969118414419645354614533506195522864859523655433081957097,Int.ofNat 260727126571607139764720818233263775777998104099380272215587,Int.ofNat 23617735186082203107782913559431729654853043452987920858363,Int.ofNat 1270249298243266302096484227325496812412719951909229169252,Int.ofNat 30412517777321154974354014036778043077795372234422392841,Int.ofNat 0],
  [Int.ofNat 10617809369810985608325776577038814142149824250787007741169966,Int.ofNat 34168926600770650247431864248904143033812416383913229345742024,Int.negSucc 39522438327949370762716177302769995705832326043254330983334356,Int.negSucc 249034876529925755609990090219027403387304566656719354967360240,Int.negSucc 27390676785259279628233437692964579949427423690682311817462656,Int.ofNat 968087585432682350626301341134033419122281186416413175683364556,Int.ofNat 950652567212484000386608477802422565917563073882358276239046673,Int.negSucc 1805906406128855084964981974152315652423799889798984413509606099,Int.negSucc 3873543394381079016925195326081813285948719798405351509504939955,Int.negSucc 92140995766847487795284416697486591172688726619025600503313611,Int.ofNat 6255831605312280018417195670500466846287793705300372181000410434,Int.ofNat 5762105036864872862033469261759721767699778368243963703826473986,Int.negSucc 2343103061672206681958339885227253708276691591205088182121012657,Int.negSucc 7880193087627203119623405352014551046170627045901313204054381379,Int.negSucc 4585811379155628524965586083475673512715602416757448249159559703,Int.ofNat 2158574328566768299635935693981924493598544578299296538142191366,Int.ofNat 4702389753462104541476813794495585025165812686047626865475609588,Int.ofNat 2485080429102984157433334031935127485799666634492349348677034948,Int.negSucc 338874404040206345533996165052960832204792065609790244078006106,Int.negSucc 1259347948556291568290294112096486650397027724320727862478834020,Int.negSucc 795801726192855478982828754358775004393743280410959970857613996,Int.negSucc 199672048308691117640732256805488065874590767806252651583645043,Int.ofNat 49062656154124257597600220551734304780055360709347651847656899,Int.ofNat 66208146703068775431922679068207547200452345524849929956762018,Int.ofNat 30854953231379977233911181773448016154488025579339445764030964,Int.ofNat 9007442452649007525256303459048872567940512602600732561436228,Int.ofNat 1800563092041430253558972629572802915986977168244038296910877,Int.ofNat 247525379359458055830466486735162502501499847049278052365839,Int.ofNat 22403442760494622016559405666245635116349847474420456397123,Int.ofNat 1196652072348206432041729279513992235645333216724300213028,Int.ofNat 28228359802863505468843384578339913140624540364723175093,Int.ofNat 0],
  [Int.ofNat 528234121688000474710524095616761012871056007290484475089147,Int.ofNat 1716418584515251440793746474242062990097213490100331514529728,Int.negSucc 1855041932497750769430637310752389804994728220758358684881413,Int.negSucc 12027703194320732609911927197966108158301692842013990673579089,Int.negSucc 707777567990102567438537518175354333178446223796632016283864,Int.ofNat 48321396754951862467035850930978810733748045744507462848787738,Int.ofNat 44855510949069895219944436428256499834214190278188715910923255,Int.negSucc 95670026039937193846303788639046274586299165533544610019546427,Int.negSucc 196563500698528695850888072732951475454289145819270157693461903,Int.ofNat 2417745534025590221153839142499827666189277577218503987905566,Int.ofNat 328400404994089639432157736941373373169825583389518564651614378,Int.ofNat 298350140136830878344067488619345180513990643673258560752433844,Int.negSucc 124663770600239344080689533737952059584458222255579374113167853,Int.negSucc 414282343422008514015255128066413938544346608947988376063618351,Int.negSucc 244856627916410106379448150899599550586599174337642363835017009,Int.ofNat 107948670410772342133897355104141350631821392969078166387282252,Int.ofNat 246318187478789910698012087878415453523131146087480972335219843,Int.ofNat 135532903460759458488686533385284330676695452310393914070135770,Int.negSucc 11968015870140453266081521165993360412281044446137126876270313,Int.negSucc 63555659983755609280925200734794942801547193363311953172847625,Int.negSucc 42409157082668160678530766975252478009981861897094689093595870,Int.negSucc 12192311598937106932493857187111227434632986315447703297747735,Int.ofNat 1264510334243060098957288147138799711811353536166455540868469,Int.ofNat 2840892481729216350556588146427974690348400039695600081418140,Int.ofNat 1401009879267404374240027860758300741585967467363520229607235,Int.ofNat 417421907617108915604098865409384805444659861849911075194068,Int.ofNat 84197020794449949673921672491231919331833033710373826117016,Int.ofNat 11613980868817687847577657314218227689246061626713804368438,Int.ofNat 1050642624206207302323895585905018292033038900983929899123,Int.ofNat 55877838151628123707978973813807914244139130431879285450,Int.ofNat 1305772360838055163519738901747742300292927594953692275,Int.ofNat 0]
]

-- Verify `V0Num * D^2 - Q0Num * eq2 = dH * eq2'` in pure `List Int`.
theorem check_trace_bezout :
    pEqZ (pSubZ (pMulZ V0Num (pPowZ polyDList 2)) (pMulZ Q0Num eq2List))
      (pScaleZ dH (pDerivZ eq2List)) = true := by
  decide +kernel

-- Step function for the pure-integer moment recurrence `r_{m+1} = X * r_m - h_m * eq2`.
def checkMomentsAux : List Int → List Int → Bool
  | _, [] => true
  | r, hm :: hs =>
    (r.getD 27 0 == hm * 2187) &&
    checkMomentsAux (pTrimZ (pSubZ (0 :: r) (pScaleZ hm eq2List))) hs

theorem check_moments : checkMomentsAux (pTrimZ V0Num) hInt = true := by
  decide +kernel

-- Compute `row * H` then dot with `ZRowsInt[j]` to verify all 784 pairings in pure `List Int`.
def dotZ : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotZ as bs

def matVecHZ (row : List Int) : Nat → List Int
  | 0 => []
  | k + 1 =>
    let idx := 31 - k
    dotZ row ((hInt.drop idx).take 32) :: matVecHZ row k

def forceListInt (k : List Int → Bool) : List Int → List Int → Bool
  | [], acc => k acc.reverse
  | Int.ofNat n :: xs, acc =>
    if Nat.ble 0 n then forceListInt k xs (Int.ofNat n :: acc) else false
  | Int.negSucc n :: xs, acc =>
    if Nat.ble 0 n then forceListInt k xs (Int.negSucc n :: acc) else false

lemma forceListInt_eq (k : List Int → Bool) (xs acc : List Int) :
    forceListInt k xs acc = k (acc.reverse ++ xs) := by
  induction xs generalizing acc with
  | nil => simp [forceListInt]
  | cons x xs ih =>
    cases x with
    | ofNat n =>
      have h0 : Nat.ble 0 n = true := Nat.ble_eq.mpr (Nat.zero_le n)
      simp [forceListInt, h0, ih]
    | negSucc n =>
      have h0 : Nat.ble 0 n = true := Nat.ble_eq.mpr (Nat.zero_le n)
      simp [forceListInt, h0, ih]

def checkPairingsRowBody (i : Nat) (di : Int) (hr : List Int) : Bool :=
  (List.finRange 28).all fun j =>
    let dj := ZRowsD.getD j.val 0
    let target := if i == j.val then (if i < 16 then dH * di * dj else -(dH * di * dj)) else 0
    dotZ hr (ZRowsInt.getD j.val []) == target

def checkPairingsRow (i : Nat) (row : List Int) (di : Int) : Bool :=
  forceListInt (checkPairingsRowBody i di) (matVecHZ row 32) []

lemma checkPairingsRow_eq (i : Nat) (row : List Int) (di : Int) :
    checkPairingsRow i row di = checkPairingsRowBody i di (matVecHZ row 32) := by
  simp [checkPairingsRow, forceListInt_eq]

def checkPairingsChunk (start : Nat) : Bool :=
  (List.range 7).all fun t =>
    let idx := start + t
    checkPairingsRow idx (ZRowsInt.getD idx []) (ZRowsD.getD idx 0)

theorem check_pairings_c0 : checkPairingsChunk 0 = true := by
  decide +kernel

theorem check_pairings_c1 : checkPairingsChunk 7 = true := by
  decide +kernel

theorem check_pairings_c2 : checkPairingsChunk 14 = true := by
  decide +kernel

theorem check_pairings_c3 : checkPairingsChunk 21 = true := by
  decide +kernel

lemma check_pairings_row_of_fin (i : Fin 28) :
    checkPairingsRowBody i.val (ZRowsD.getD i.val 0) (matVecHZ (ZRowsInt.getD i.val []) 32) = true := by
  have hchunk : ∀ s, checkPairingsChunk s = true → ∀ t < 7,
      checkPairingsRow (s + t) (ZRowsInt.getD (s + t) []) (ZRowsD.getD (s + t) 0) = true := by
    intro s hs t ht
    simp only [checkPairingsChunk, List.all_eq_true] at hs
    exact hs t (List.mem_range.mpr ht)
  have hi : checkPairingsRow i.val (ZRowsInt.getD i.val []) (ZRowsD.getD i.val 0) = true := by
    by_cases h0 : i.val < 7
    · simpa using hchunk 0 check_pairings_c0 i.val h0
    · by_cases h1 : i.val < 14
      · have := hchunk 7 check_pairings_c1 (i.val - 7) (by omega)
        rwa [show 7 + (i.val - 7) = i.val by omega] at this
      · by_cases h2 : i.val < 21
        · have := hchunk 14 check_pairings_c2 (i.val - 14) (by omega)
          rwa [show 14 + (i.val - 14) = i.val by omega] at this
        · have := hchunk 21 check_pairings_c3 (i.val - 21) (by omega)
          rwa [show 21 + (i.val - 21) = i.val by omega] at this
  rwa [checkPairingsRow_eq] at hi

theorem check_denoms_pos : (0 < dH) && (ZRowsD.all fun d => 0 < d) && (ZRowsD.length == 28) &&
    (ZRowsInt.length == 28) && (ZRowsInt.all fun r => r.length == 32) && (hInt.length == 63) = true := by
  decide +kernel

noncomputable def polyV0 : ℚ[X] :=
  C ((dV0 : ℚ)⁻¹) * (toIntPoly V0Num).map (Int.castRingHom ℚ)

noncomputable def polyQ0 : ℚ[X] :=
  C ((dQ0 : ℚ)⁻¹) * (toIntPoly Q0Num).map (Int.castRingHom ℚ)

noncomputable def basisPolyDef (i : Fin 28) : ℚ[X] :=
  C ((ZRowsD.getD i.val 1 : ℚ)⁻¹) * (toIntPoly (ZRowsInt.getD i.val [])).map (Int.castRingHom ℚ)

lemma trace_bezout_rat :
    polyV0 * (polyD ℚ) ^ 2 - polyQ0 * polyF2Monic = derivative polyF2Monic := by
  have hz := toIntPoly_eq_of_pEqZ check_trace_bezout
  simp only [toIntPoly_sub, toIntPoly_mul, toIntPoly_pow, toIntPoly_scale, toIntPoly_deriv] at hz
  have hq := congrArg (Polynomial.map (Int.castRingHom ℚ)) hz
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C] at hq
  rw [← polyD_rat_eq_map_int, ← derivative_map] at hq
  change (toIntPoly V0Num).map (Int.castRingHom ℚ) * (polyD ℚ) ^ 2 -
    (toIntPoly Q0Num).map (Int.castRingHom ℚ) * polyF2Int.map (Int.castRingHom ℚ) =
    C (dH : ℚ) * derivative (polyF2Int.map (Int.castRingHom ℚ)) at hq
  rw [← polyF2_eq_map_int] at hq
  have hdH_ne : (dH : ℚ) ≠ 0 := by
    have : (0 : Int) < dH := by decide +kernel
    exact Int.cast_ne_zero.mpr this.ne'
  have hV0_eq : dV0 = dH * 2187 := by decide +kernel
  have hQ0_eq : dQ0 = dH := by decide +kernel
  rw [polyV0, polyQ0, polyF2Monic, hV0_eq, hQ0_eq, derivative_C_mul]
  have h2187 : (3 ^ 7 : ℚ) = (2187 : ℚ) := by norm_num
  rw [h2187]
  have hmul := congrArg (fun t => C ((dH : ℚ)⁻¹ * (2187 : ℚ)⁻¹) * t) hq
  simp only [mul_sub, ← mul_assoc] at hmul
  have hcancel : ∀ x y : ℚ, x ≠ 0 → C (x⁻¹ * y⁻¹) * C x = C y⁻¹ := by
    intro x y hx
    rw [← C_mul]
    exact congrArg C (by
      have : x⁻¹ * y⁻¹ * x = y⁻¹ := by
        rw [mul_comm x⁻¹, mul_assoc, inv_mul_cancel₀ hx, mul_one]
      exact this)
  rw [hcancel (dH : ℚ) 2187 hdH_ne] at hmul
  rw [Int.cast_mul, show ((2187 : ℤ) : ℚ) = 2187 by norm_num]
  rw [mul_inv_rev, C_mul]
  have hswap : C ((2187 : ℚ)⁻¹) * C ((dH : ℚ)⁻¹) = C ((dH : ℚ)⁻¹ * (2187 : ℚ)⁻¹) := by
    rw [← C_mul, mul_comm]
  have hQswap : C ((dH : ℚ)⁻¹) * (toIntPoly Q0Num).map (Int.castRingHom ℚ) * C ((2187 : ℚ)⁻¹) =
      C ((dH : ℚ)⁻¹ * (2187 : ℚ)⁻¹) * (toIntPoly Q0Num).map (Int.castRingHom ℚ) := by
    rw [mul_right_comm, ← C_mul]
  rw [hswap, ← mul_assoc, hQswap]
  linear_combination hmul

theorem polyD_eval_ne_zero_proof {F : Type*} [Field F] [Algebra ℚ F] (α : F)
    (hα : aeval α polyF2 = 0) : aeval α (polyD ℚ) ≠ 0 := by
  intro hD0
  have h0 : aeval α polyF2Monic = 0 := by
    simp [polyF2Monic, hα]
  have hbez := congrArg (aeval α) trace_bezout_rat
  simp only [map_sub, map_mul, map_pow, hD0, h0, zero_pow (by decide : 2 ≠ 0), mul_zero,
    sub_zero] at hbez
  have hd_zero : aeval α (derivative polyF2Monic) = 0 := hbez.symm
  have hsepM : polyF2Monic.Separable := by
    have h3 : (3 ^ 7 : ℚ)⁻¹ ≠ 0 := by norm_num
    obtain ⟨u, v, huv⟩ := polyF2_separable_proof
    refine ⟨C (3 ^ 7 : ℚ) * u, C (3 ^ 7 : ℚ) * v, ?_⟩
    rw [polyF2Monic, derivative_C_mul]
    have hmul : C (3 ^ 7 : ℚ) * C ((3 ^ 7 : ℚ)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by norm_num), C_1]
    calc
      C (3 ^ 7 : ℚ) * u * (C ((3 ^ 7 : ℚ)⁻¹) * polyF2) +
          C (3 ^ 7 : ℚ) * v * (C ((3 ^ 7 : ℚ)⁻¹) * derivative polyF2)
        = (C (3 ^ 7 : ℚ) * C ((3 ^ 7 : ℚ)⁻¹)) * (u * polyF2 + v * derivative polyF2) := by ring
      _ = 1 := by rw [hmul, huv, one_mul]
  obtain ⟨u, v, huv⟩ := hsepM
  have hev := congrArg (aeval α) huv
  simp [h0, hd_zero] at hev

-- Euler-Lagrange trace formula over any field `F`.
lemma euler_lagrange_trace {F : Type*} [Field F] {n : Nat} (hn : 0 < n)
    (α : Fin n → F) (hα : Function.Injective α)
    (U : F[X]) (hU : U.natDegree < n) :
    ∑ k : Fin n, U.eval (α k) / (derivative (∏ j : Fin n, (X - C (α j)))).eval (α k) =
      U.coeff (n - 1) := by
  classical
  let f : F[X] := ∏ j : Fin n, (X - C (α j))
  let g : Fin n → F[X] := fun k => ∏ j ∈ Finset.univ.erase k, (X - C (α j))
  have hf_eq : ∀ k : Fin n, f = (X - C (α k)) * g k := by
    intro k
    exact (Finset.mul_prod_erase Finset.univ (fun j => X - C (α j)) (Finset.mem_univ k)).symm
  have hderiv_eval : ∀ k : Fin n, (derivative f).eval (α k) = (g k).eval (α k) := by
    intro k
    rw [hf_eq k, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  have hg_eval_ne : ∀ k : Fin n, (g k).eval (α k) ≠ 0 := by
    intro k
    rw [eval_prod, Finset.prod_ne_zero_iff]
    intro j hj
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    intro heq
    exact (Finset.ne_of_mem_erase hj) (hα heq.symm)
  have hg_eval_other : ∀ k j : Fin n, j ≠ k → (g k).eval (α j) = 0 := by
    intro k j hjk
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩) (by simp)
  have hg_monic : ∀ k : Fin n, (g k).Monic := fun k =>
    monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)
  have hg_deg : ∀ k : Fin n, (g k).natDegree = n - 1 := by
    intro k
    rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C _)]
    simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
  let L : F[X] := ∑ k : Fin n, C (U.eval (α k) / (g k).eval (α k)) * g k
  have hL_deg : L.natDegree ≤ n - 1 := by
    calc
      L.natDegree ≤ Finset.univ.sup (fun k => (C (U.eval (α k) / (g k).eval (α k)) * g k).natDegree) :=
        natDegree_sum_le _ _
      _ ≤ n - 1 := by
        refine Finset.sup_le ?_
        intro k _
        calc
          (C (U.eval (α k) / (g k).eval (α k)) * g k).natDegree ≤ (g k).natDegree :=
            natDegree_C_mul_le _ _
          _ = n - 1 := hg_deg k
  have hL_eq_U : L = U := by
    by_contra hne
    have hdiff_ne : L - U ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_deg : (L - U).natDegree < n := by
      have h1 := natDegree_sub_le L U
      omega
    have hcard_le : (Finset.univ.image α).card ≤ (L - U).roots.card := by
      refine le_trans (Finset.card_le_card ?_) (Multiset.toFinset_card_le _)
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hdiff_ne, IsRoot.def, eval_sub]
      have hLj : L.eval (α j) = U.eval (α j) := by
        rw [eval_finsetSum]
        rw [Finset.sum_eq_single j]
        · rw [eval_mul, eval_C, div_mul_cancel₀ _ (hg_eval_ne j)]
        · intro k _ hkj
          rw [eval_mul, hg_eval_other k j hkj.symm, mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hLj, sub_self]
    have hcard_img : (Finset.univ.image α).card = n := by
      rw [Finset.card_image_of_injective _ hα, Finset.card_fin]
    have hroots_le : (L - U).roots.card ≤ (L - U).natDegree := card_roots' _
    omega
  calc
    ∑ k : Fin n, U.eval (α k) / (derivative f).eval (α k)
      = ∑ k : Fin n, (U.eval (α k) / (g k).eval (α k)) * (g k).coeff (n - 1) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [hderiv_eval k]
          have hc : (g k).coeff (n - 1) = 1 := by
            rw [← hg_deg k]; exact (hg_monic k).leadingCoeff
          rw [hc, mul_one]
    _ = L.coeff (n - 1) := by
          rw [finsetSum_coeff]
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [coeff_C_mul]
    _ = U.coeff (n - 1) := by rw [hL_eq_U]

lemma moment_sum_eq {F : Type*} [Field F] [Algebra ℚ F]
    (α : Fin 28 → F) (hα_inj : Function.Injective α)
    (hα_root : ∀ k, aeval (α k) polyF2 = 0)
    (m : Nat) (hm : m < 63) :
    ∑ k : Fin 28, (α k) ^ m / (aeval (α k) (polyD ℚ)) ^ 2 =
      ((hInt.getD m 0 : ℚ) / (dH : ℚ) : F) := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  set fF : F[X] := polyF2Monic.map (algebraMap ℚ F)
  have hfF_monic : fF.Monic := by
    apply Monic.map
    rw [polyF2Monic, Monic, leadingCoeff_mul, leadingCoeff_C, polyF2_leadingCoeff_eq]
    norm_num
  have hfF_deg : fF.natDegree = 28 := by
    rw [natDegree_map, polyF2Monic, natDegree_C_mul (by norm_num), polyF2_natDegree_eq]
  have hfF_eq : fF = ∏ k : Fin 28, (X - C (α k)) := by
    have hdvd : ∏ k : Fin 28, (X - C (α k)) ∣ fF := by
      have hpair : ∀ k ∈ (Finset.univ : Finset (Fin 28)), (X - C (α k)) ∣ fF := by
        intro k _
        rw [dvd_iff_isRoot, IsRoot.def, eval_map]
        have h0 := hα_root k
        rw [aeval_def] at h0
        simp [polyF2Monic, h0]
      exact Finset.prod_dvd_of_coprime
        (fun i _ j _ hij => isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun h => hij (hα_inj h))))) hpair
    have hp_mon : (∏ k : Fin 28, (X - C (α k))).Monic :=
      monic_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)
    have hp_deg : (∏ k : Fin 28, (X - C (α k))).natDegree = 28 := by
      rw [natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)]
      simp
    obtain ⟨w, hw⟩ := hdvd
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, mul_zero] at hw; exact hfF_monic.ne_zero hw
    have hw_deg : w.natDegree = 0 := by
      have h := congrArg natDegree hw
      rw [hfF_deg, natDegree_mul hp_mon.ne_zero hw_ne, hp_deg] at h
      omega
    have hw_lc : w.leadingCoeff = 1 := by
      have h := congrArg leadingCoeff hw
      rw [hfF_monic.leadingCoeff, leadingCoeff_mul, hp_mon.leadingCoeff, one_mul] at h
      exact h.symm
    have hw1 : w = 1 := by
      rw [eq_C_of_natDegree_eq_zero hw_deg] at hw_lc ⊢
      simp [leadingCoeff_C] at hw_lc
      simp [hw_lc]
    rw [hw, hw1, mul_one]
  -- Define the integer recurrence sequence `rSeq`.
  have hrec : ∀ (r : List Int) (hs : List Int),
      checkMomentsAux r hs = true →
      (toIntPoly r).natDegree ≤ 27 →
      ∀ t (ht : t < hs.length),
        let R := C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly r).map (Int.castRingHom ℚ)
        let RF := R.map (algebraMap ℚ F)
        ∑ k : Fin 28, (α k) ^ t * RF.eval (α k) / (derivative fF).eval (α k) =
          (((hs.getD t 0 : ℚ) / (dH : ℚ) : ℚ) : F) := by
    intro r hs
    induction hs generalizing r with
    | nil => intro _ _ t ht; simp at ht
    | cons hm hs ih =>
      intro hok hrdeg t ht
      simp only [checkMomentsAux, Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hc27, hrest⟩ := hok
      set R := C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly r).map (Int.castRingHom ℚ)
      set RF := R.map (algebraMap ℚ F)
      have hR_deg : RF.natDegree < 28 := by
        calc
          RF.natDegree ≤ R.natDegree := natDegree_map_le
          _ ≤ ((toIntPoly r).map (Int.castRingHom ℚ)).natDegree := natDegree_C_mul_le _ _
          _ ≤ (toIntPoly r).natDegree := natDegree_map_le
          _ < 28 := by omega
      cases t with
      | zero =>
        simp only [pow_zero, one_mul, List.getD_cons_zero]
        rw [hfF_eq, euler_lagrange_trace (by decide : 0 < 28) α hα_inj RF hR_deg]
        rw [show (28 - 1 : Nat) = 27 from rfl]
        simp only [RF, R, coeff_map, coeff_C_mul, toIntPoly_coeff]
        rw [hc27]
        have hdH_ne : (dH : ℚ) ≠ 0 := by
          have : (0 : Int) < dH := by decide +kernel
          exact Int.cast_ne_zero.mpr this.ne'
        have hqeq : ((dH * 2187 : ℤ) : ℚ)⁻¹ * ((Int.castRingHom ℚ) (hm * 2187)) =
            (hm : ℚ) / (dH : ℚ) := by
          simp only [eq_intCast, Int.cast_mul, show ((2187 : ℤ) : ℚ) = 2187 by norm_num]
          field_simp [hdH_ne]
        rw [← eq_ratCast (algebraMap ℚ F)]
        exact congrArg (algebraMap ℚ F) hqeq
      | succ t' =>
        let r' := pTrimZ (pSubZ (0 :: r) (pScaleZ hm eq2List))
        have hr'_eq : toIntPoly r' = X * toIntPoly r - C hm * polyF2Int := by
          simp only [r', toIntPoly_trim, toIntPoly_sub, toIntPoly_scale, toIntPoly, map_zero,
            zero_add, polyF2Int]
        have hr'_deg : (toIntPoly r').natDegree ≤ 27 := by
          have hle28 : (toIntPoly r').natDegree ≤ 28 := by
            rw [hr'_eq]
            have h1 := natDegree_sub_le (X * toIntPoly r) (C hm * polyF2Int)
            have h2 : (X * toIntPoly r).natDegree ≤ (toIntPoly r).natDegree + 1 := by
              simpa [add_comm] using natDegree_mul_le (p := X) (q := toIntPoly r)
            have h3 : (C hm * polyF2Int).natDegree ≤ 28 := by
              calc
                (C hm * polyF2Int).natDegree ≤ polyF2Int.natDegree := natDegree_C_mul_le _ _
                _ = 28 := polyF2Int_natDegree
            omega
          have hc28 : (toIntPoly r').coeff 28 = 0 := by
            rw [hr'_eq, coeff_sub, coeff_X_mul, coeff_C_mul, toIntPoly_coeff, hc27]
            have h28 : polyF2Int.coeff 28 = 2187 := by
              have := polyF2Int_leadingCoeff
              rw [leadingCoeff, polyF2Int_natDegree] at this
              omega
            rw [h28]; ring
          by_contra hgt
          have heq28 : (toIntPoly r').natDegree = 28 := by omega
          have hne : (toIntPoly r').leadingCoeff ≠ 0 := by
            intro h0
            have hzr : toIntPoly r' = 0 := leadingCoeff_eq_zero.mp h0
            rw [hzr, natDegree_zero] at heq28; omega
          rw [leadingCoeff, heq28] at hne
          exact hne hc28
        have hsum_eq :
            ∑ k : Fin 28, (α k) ^ (t' + 1) * RF.eval (α k) / (derivative fF).eval (α k) =
            ∑ k : Fin 28, (α k) ^ t' *
              ((C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly r').map (Int.castRingHom ℚ)).map (algebraMap ℚ F)).eval (α k) /
              (derivative fF).eval (α k) := by
          refine Finset.sum_congr rfl ?_
          intro k _
          have hr'_eval :
              ((C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly r').map (Int.castRingHom ℚ)).map (algebraMap ℚ F)).eval (α k) =
              α k * RF.eval (α k) := by
            rw [hr'_eq]
            simp only [RF, R, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_X,
              Polynomial.map_C, eval_mul, eval_C, eval_sub, eval_X]
            have h0 : eval (α k) ((polyF2Int.map (Int.castRingHom ℚ)).map (algebraMap ℚ F)) = 0 := by
              rw [← polyF2_eq_map_int, eval_map]; exact hα_root k
            rw [h0, mul_zero, sub_zero]
            ring
          rw [hr'_eval, pow_succ]
          ring
        dsimp only
        rw [hsum_eq]
        have := ih r' hrest hr'_deg t' (by simpa using ht)
        simpa [List.getD_cons_succ] using this
  have hV0_deg : (toIntPoly (pTrimZ V0Num)).natDegree ≤ 27 := by
    rw [toIntPoly_trim]
    have h := toIntPoly_natDegree_lt V0Num
    rcases h with h | h
    · have hl : V0Num.length = 28 := by decide +kernel
      omega
    · rw [h, natDegree_zero]; omega
  have hres := hrec (pTrimZ V0Num) hInt check_moments hV0_deg m (by
    have hl : hInt.length = 63 := by decide +kernel
    omega)
  have hR0_eval : ∀ k : Fin 28,
      ((C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly (pTrimZ V0Num)).map (Int.castRingHom ℚ)).map (algebraMap ℚ F)).eval (α k) /
        (derivative fF).eval (α k) =
      1 / (aeval (α k) (polyD ℚ)) ^ 2 := by
    intro k
    rw [toIntPoly_trim]
    have hV0_eq : dV0 = dH * 2187 := by decide +kernel
    have hR0_eq : C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly V0Num).map (Int.castRingHom ℚ) = polyV0 := by
      rw [polyV0, hV0_eq]
    rw [hR0_eq]
    have hbez := congrArg (aeval (α k)) trace_bezout_rat
    have h0 : aeval (α k) polyF2Monic = 0 := by simp [polyF2Monic, hα_root k]
    simp only [map_sub, map_mul, map_pow, h0, mul_zero, sub_zero] at hbez
    have hDne := polyD_eval_ne_zero_proof (α k) (hα_root k)
    have hD2ne : (aeval (α k) (polyD ℚ)) ^ 2 ≠ 0 := pow_ne_zero 2 hDne
    have hderiv_eq : (derivative fF).eval (α k) = aeval (α k) (derivative polyF2Monic) := by
      rw [show fF = polyF2Monic.map (algebraMap ℚ F) from rfl, derivative_map, eval_map]; rfl
    have hderiv_ne : (derivative fF).eval (α k) ≠ 0 := by
      rw [hfF_eq]
      rw [show (∏ j : Fin 28, (X - C (α j))) = (X - C (α k)) * ∏ j ∈ Finset.univ.erase k, (X - C (α j))
        from (Finset.mul_prod_erase Finset.univ (fun j => X - C (α j)) (Finset.mem_univ k)).symm]
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod,
        Finset.prod_ne_zero_iff]
      intro j hj
      rw [eval_sub, eval_X, eval_C, sub_ne_zero]
      exact fun h => (Finset.ne_of_mem_erase hj) (hα_inj h.symm)
    rw [eval_map, ← aeval_def]
    rw [div_eq_div_iff hderiv_ne hD2ne, one_mul, hderiv_eq, hbez]
  calc
    ∑ k : Fin 28, (α k) ^ m / (aeval (α k) (polyD ℚ)) ^ 2
      = ∑ k : Fin 28, (α k) ^ m * (1 / (aeval (α k) (polyD ℚ)) ^ 2) := by
          refine Finset.sum_congr rfl (fun k _ => by ring)
    _ = ∑ k : Fin 28, (α k) ^ m *
          (((C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly (pTrimZ V0Num)).map (Int.castRingHom ℚ)).map (algebraMap ℚ F)).eval (α k) /
          (derivative fF).eval (α k)) := by
          refine Finset.sum_congr rfl (fun k _ => by rw [hR0_eval k])
    _ = ∑ k : Fin 28, (α k) ^ m *
          ((C (((dH * 2187 : ℤ) : ℚ)⁻¹) * (toIntPoly (pTrimZ V0Num)).map (Int.castRingHom ℚ)).map (algebraMap ℚ F)).eval (α k) /
          (derivative fF).eval (α k) := by
          refine Finset.sum_congr rfl (fun k _ => by ring)
    _ = ((hInt.getD m 0 : ℚ) / (dH : ℚ) : F) := by
          dsimp only at hres
          rw [hres, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]

lemma dotZ_eq_sum (xs ys : List Int) (n : Nat) (hx : xs.length = n) (hy : ys.length = n) :
    dotZ xs ys = ∑ a : Fin n, xs.getD a.val 0 * ys.getD a.val 0 := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => cases ys with
      | nil => simp [dotZ]
      | cons _ _ => simp at hy
    | cons _ _ => simp at hx
  | succ n ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        rw [Fin.sum_univ_succ]
        simp only [dotZ, Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        congr 1
        exact ih xs ys (by simpa using hx) (by simpa using hy)

lemma matVecHZ_getD (row : List Int) (hrow : row.length = 32) (hh : hInt.length = 63)
    (b : Nat) (hb : b < 32) :
    (matVecHZ row 32).getD b 0 =
      ∑ a : Fin 32, row.getD a.val 0 * hInt.getD (a.val + b) 0 := by
  have haux : ∀ k j, j < k → k ≤ 32 →
      (matVecHZ row k).getD j 0 =
        dotZ row ((hInt.drop (32 - k + j)).take 32) := by
    intro k
    induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj hk
      cases j with
      | zero =>
        simp only [matVecHZ, List.getD_cons_zero]
        have hidx : 31 - k = 32 - (k + 1) + 0 := by omega
        rw [hidx]
      | succ j' =>
        simp only [matVecHZ, List.getD_cons_succ]
        rw [ih j' (by omega) (by omega)]
        have hidx : 32 - k + j' = 32 - (k + 1) + (j' + 1) := by omega
        rw [hidx]
  have h1 := haux 32 b hb le_rfl
  rw [show 32 - 32 + b = b by omega] at h1
  rw [h1]
  have hslice_len : ((hInt.drop b).take 32).length = 32 := by
    simp [hh]; omega
  rw [dotZ_eq_sum row ((hInt.drop b).take 32) 32 hrow hslice_len]
  refine Finset.sum_congr rfl ?_
  intro a _
  congr 1
  have ha : a.val < 32 := a.isLt
  have hlt1 : a.val < ((hInt.drop b).take 32).length := by omega
  have hlt2 : b + a.val < hInt.length := by omega
  rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ (show a.val + b < hInt.length by omega)]
  simp [add_comm]

theorem trace_orthogonality_proof {F : Type*} [Field F] [Algebra ℚ F]
    (α : Fin 28 → F) (hα_inj : Function.Injective α)
    (hα_root : ∀ k, aeval (α k) polyF2 = 0)
    (i j : Fin 28) :
    (∑ k : Fin 28,
      (aeval (α k) (basisPolyDef i) / aeval (α k) (polyD ℚ)) *
      (aeval (α k) (basisPolyDef j) / aeval (α k) (polyD ℚ))) =
    if i = j then (diagJ i : F) else 0 := by
  have : CharZero F := charZero_of_injective_ringHom (algebraMap ℚ F).injective
  have hdp := check_denoms_pos
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hdp
  obtain ⟨⟨⟨⟨⟨hdH_pos, hZD_pos⟩, hZD_len⟩, hZI_len⟩, hZI_rlen⟩, hh_len⟩ := hdp
  have hrow_len : ∀ t : Fin 28, (ZRowsInt.getD t.val []).length = 32 := by
    intro t
    have ht : t.val < ZRowsInt.length := by omega
    rw [List.getD_eq_getElem _ _ ht]
    exact hZI_rlen _ (List.getElem_mem ht)
  have hdi_pos : ∀ t : Fin 28, 0 < ZRowsD.getD t.val 0 := by
    intro t
    have ht : t.val < ZRowsD.length := by omega
    rw [List.getD_eq_getElem _ _ ht]
    exact hZD_pos _ (List.getElem_mem ht)
  have hgetD_eq : ∀ t : Fin 28, ZRowsD.getD t.val 1 = ZRowsD.getD t.val 0 := by
    intro t
    have ht : t.val < ZRowsD.length := by omega
    rw [List.getD_eq_getElem _ _ ht, List.getD_eq_getElem _ _ ht]
  have haeval_row : ∀ (t : Fin 28) (k : Fin 28),
      aeval (α k) ((toIntPoly (ZRowsInt.getD t.val [])).map (Int.castRingHom ℚ)) =
        ∑ a : Fin 32, (((ZRowsInt.getD t.val []).getD a.val 0 : ℤ) : F) * (α k) ^ a.val := by
    intro t k
    have hpoly_sum : (toIntPoly (ZRowsInt.getD t.val [])).map (Int.castRingHom ℚ) =
        ∑ a : Fin 32, C (((ZRowsInt.getD t.val []).getD a.val 0 : ℤ) : ℚ) * X ^ a.val := by
      ext n
      simp only [coeff_map, toIntPoly_coeff, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
        mul_ite, mul_one, mul_zero]
      by_cases hn : n < 32
      · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin 32)]
        · simp
        · intro b _ hb
          have : n ≠ b.val := fun h => hb (Fin.ext h.symm)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ (⟨n, hn⟩ : Fin 32)) h
      · rw [Finset.sum_eq_zero]
        · have h0 : (ZRowsInt.getD t.val []).getD n 0 = 0 :=
            List.getD_eq_default _ _ (by rw [hrow_len t]; omega)
          rw [h0]
          simp
        · intro b _
          have : n ≠ b.val := by omega
          simp [this]
    rw [hpoly_sum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro a _
    simp
  have hpair_int :
      ∑ b : Fin 32, (∑ a : Fin 32, (ZRowsInt.getD i.val []).getD a.val 0 * hInt.getD (a.val + b.val) 0) *
        (ZRowsInt.getD j.val []).getD b.val 0 =
      if i = j then (if i.val < 16 then dH * ZRowsD.getD i.val 0 * ZRowsD.getD j.val 0
        else -(dH * ZRowsD.getD i.val 0 * ZRowsD.getD j.val 0)) else 0 := by
    have hi := check_pairings_row_of_fin i
    simp only [checkPairingsRowBody, List.all_eq_true, beq_iff_eq] at hi
    have hij := hi j (List.mem_finRange j)
    have hhr_len : (matVecHZ (ZRowsInt.getD i.val []) 32).length = 32 := by
      have : ∀ k, (matVecHZ (ZRowsInt.getD i.val []) k).length = k := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [matVecHZ, List.length_cons, ih]
      exact this 32
    rw [dotZ_eq_sum _ _ 32 hhr_len (hrow_len j)] at hij
    have hsum_eq :
        ∑ b : Fin 32, (matVecHZ (ZRowsInt.getD i.val []) 32).getD b.val 0 *
          (ZRowsInt.getD j.val []).getD b.val 0 =
        ∑ b : Fin 32, (∑ a : Fin 32, (ZRowsInt.getD i.val []).getD a.val 0 * hInt.getD (a.val + b.val) 0) *
          (ZRowsInt.getD j.val []).getD b.val 0 := by
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [matVecHZ_getD _ (hrow_len i) hh_len b.val b.isLt]
    rw [hsum_eq] at hij
    by_cases h : i = j
    · subst h; simp at hij ⊢; exact hij
    · have hv : i.val ≠ j.val := fun heq => h (Fin.ext heq)
      simp [h, hv] at hij ⊢; exact hij
  -- Expand the sum over roots into the bilinear form in the moments `h_m`.
  have hsum_expand :
      ∑ k : Fin 28,
        (aeval (α k) (basisPolyDef i) / aeval (α k) (polyD ℚ)) *
        (aeval (α k) (basisPolyDef j) / aeval (α k) (polyD ℚ)) =
      (((ZRowsD.getD i.val 0 : ℚ)⁻¹ * (ZRowsD.getD j.val 0 : ℚ)⁻¹ * (dH : ℚ)⁻¹ : ℚ) : F) *
        ((∑ b : Fin 32,
          (∑ a : Fin 32, (ZRowsInt.getD i.val []).getD a.val 0 * hInt.getD (a.val + b.val) 0) *
          (ZRowsInt.getD j.val []).getD b.val 0 : ℤ) : F) := by
    simp only [basisPolyDef, hgetD_eq, map_mul, aeval_C, map_inv₀, map_intCast, haeval_row]
    calc
      ∑ k : Fin 28,
          (((ZRowsD.getD i.val 0 : F)⁻¹ * ∑ a : Fin 32, ((ZRowsInt.getD i.val []).getD a.val 0 : F) * α k ^ a.val) / aeval (α k) (polyD ℚ)) *
          (((ZRowsD.getD j.val 0 : F)⁻¹ * ∑ b : Fin 32, ((ZRowsInt.getD j.val []).getD b.val 0 : F) * α k ^ b.val) / aeval (α k) (polyD ℚ))
        = ((ZRowsD.getD i.val 0 : F)⁻¹ * (ZRowsD.getD j.val 0 : F)⁻¹) *
            ∑ k : Fin 28, ∑ b : Fin 32, ∑ a : Fin 32,
              (((ZRowsInt.getD i.val []).getD a.val 0 : F) * ((ZRowsInt.getD j.val []).getD b.val 0 : F)) *
                ((α k) ^ (a.val + b.val) / (aeval (α k) (polyD ℚ)) ^ 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro k _
            rw [show ((ZRowsD.getD i.val 0 : F)⁻¹ * ∑ a : Fin 32, ((ZRowsInt.getD i.val []).getD a.val 0 : F) * α k ^ a.val) / aeval (α k) (polyD ℚ) *
                (((ZRowsD.getD j.val 0 : F)⁻¹ * ∑ b : Fin 32, ((ZRowsInt.getD j.val []).getD b.val 0 : F) * α k ^ b.val) / aeval (α k) (polyD ℚ)) =
                ((ZRowsD.getD i.val 0 : F)⁻¹ * (ZRowsD.getD j.val 0 : F)⁻¹) *
                (((∑ a : Fin 32, ((ZRowsInt.getD i.val []).getD a.val 0 : F) * α k ^ a.val) *
                  (∑ b : Fin 32, ((ZRowsInt.getD j.val []).getD b.val 0 : F) * α k ^ b.val)) /
                  (aeval (α k) (polyD ℚ)) ^ 2) by ring]
            congr 1
            rw [Finset.sum_mul_sum, Finset.sum_div]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro b _
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [pow_add]
            ring
      _ = ((ZRowsD.getD i.val 0 : F)⁻¹ * (ZRowsD.getD j.val 0 : F)⁻¹) *
            ∑ b : Fin 32, ∑ a : Fin 32,
              (((ZRowsInt.getD i.val []).getD a.val 0 : F) * ((ZRowsInt.getD j.val []).getD b.val 0 : F)) *
                (∑ k : Fin 28, (α k) ^ (a.val + b.val) / (aeval (α k) (polyD ℚ)) ^ 2) := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro b _
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [Finset.mul_sum]
      _ = ((ZRowsD.getD i.val 0 : F)⁻¹ * (ZRowsD.getD j.val 0 : F)⁻¹) *
            ∑ b : Fin 32, ∑ a : Fin 32,
              (((ZRowsInt.getD i.val []).getD a.val 0 : F) * ((ZRowsInt.getD j.val []).getD b.val 0 : F)) *
                (((hInt.getD (a.val + b.val) 0 : ℚ) / (dH : ℚ) : F)) := by
            congr 1
            refine Finset.sum_congr rfl ?_
            intro b _
            refine Finset.sum_congr rfl ?_
            intro a _
            rw [moment_sum_eq α hα_inj hα_root (a.val + b.val) (by omega)]
      _ = (((ZRowsD.getD i.val 0 : ℚ)⁻¹ * (ZRowsD.getD j.val 0 : ℚ)⁻¹ * (dH : ℚ)⁻¹ : ℚ) : F) *
            ((∑ b : Fin 32,
              (∑ a : Fin 32, (ZRowsInt.getD i.val []).getD a.val 0 * hInt.getD (a.val + b.val) 0) *
              (ZRowsInt.getD j.val []).getD b.val 0 : ℤ) : F) := by
            push_cast
            rw [Finset.mul_sum]
            have htot :
                ∑ b : Fin 32,
                  (∑ a : Fin 32, ((ZRowsInt.getD i.val []).getD a.val 0 : F) *
                    ((ZRowsInt.getD j.val []).getD b.val 0 : F) *
                    (((hInt.getD (a.val + b.val) 0 : ℤ) : F) / (dH : F))) =
                (dH : F)⁻¹ *
                  ∑ b : Fin 32,
                    ((∑ a : Fin 32, ((ZRowsInt.getD i.val []).getD a.val 0 : F) *
                      ((hInt.getD (a.val + b.val) 0 : ℤ) : F)) *
                    ((ZRowsInt.getD j.val []).getD b.val 0 : F)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [div_eq_mul_inv]
              ring
            rw [← Finset.mul_sum, htot]
            ring
  rw [hsum_expand, hpair_int]
  have hdH_ne : (dH : F) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  have hdi_ne : (ZRowsD.getD i.val 0 : F) ≠ 0 := Int.cast_ne_zero.mpr (hdi_pos i).ne'
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, diagJ]
    by_cases h16 : i.val < 16
    · simp only [h16, ↓reduceIte, Rat.cast_one]
      push_cast
      field_simp [hdH_ne, hdi_ne]
    · simp only [h16, ↓reduceIte, Rat.cast_neg, Rat.cast_one]
      push_cast
      field_simp [hdH_ne, hdi_ne]
  · simp [hij]

theorem exists_order_10_proof : ∃ σ : polyF2.Gal, orderOf σ = 10 := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  refine exists_order_of_frob_cert 23 10 zmod23_3pow7_ne frob23F frob23U frob23V frob23G frob23Q frob23Chain
    check_frob23 (by decide) ?_
  intro k hkd hklt
  have hpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by decide)
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 5 := by interval_cases k <;> simp_all
  rcases hk_cases with rfl | rfl | rfl
  · exact ⟨2, by decide, by decide, frob23A2, frob23B2, check_frob23_d2⟩
  · exact ⟨2, by decide, by decide, frob23A2, frob23B2, check_frob23_d2⟩
  · exact ⟨5, by decide, by decide, frob23A5, frob23B5, check_frob23_d5⟩

theorem exists_order_7_proof : ∃ σ : polyF2.Gal, orderOf σ = 7 := by
  have : Fact (Nat.Prime 43) := ⟨by decide⟩
  refine exists_order_of_frob_cert 43 7 zmod43_3pow7_ne frob43F frob43U frob43V frob43G frob43Q frob43Chain
    check_frob43 (by decide) ?_
  intro k hkd hklt
  have hpos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by decide)
  have hk1 : k = 1 := by interval_cases k <;> simp_all
  subst hk1
  exact ⟨1, by decide, by decide, frob43A1, frob43B1, check_frob43_d1⟩

end Mo275684.Mod3

namespace Mo275684

noncomputable def mod3Out : Mod3Out where
  polyF2_separable := Mod3.polyF2_separable_proof
  polyF2_natDegree := Mod3.polyF2_natDegree_eq
  polyF2_leadingCoeff := Mod3.polyF2_leadingCoeff_eq
  exists_order_9 := Mod3.exists_order_9_proof
  exists_order_10 := Mod3.exists_order_10_proof
  exists_order_7 := Mod3.exists_order_7_proof
  basisPoly := Mod3.basisPolyDef
  polyD_eval_ne_zero := Mod3.polyD_eval_ne_zero_proof
  trace_orthogonality := Mod3.trace_orthogonality_proof

end Mo275684

/-! ===== MOD1 ===== -/

/-!
# Module 1 (`Mod1_SympGroup`) for `mo-275684`
Proves:
1. `M ≃* Sp₆(𝔽₂)` via the 63 symplectic transvections conjugate to `permB` inside `M`.
2. Any subgroup of `Sp₆(𝔽₂)` containing elements of orders `9`, `10`, `7` equals `⊤`.
3. The normalizer of `M` in `S₂₈` equals `M`.
4. `permA` is a product of evenly many distinct transpositions.
-/
namespace Mo275684.Mod1
open Matrix Polynomial Submodule Finset
open scoped Matrix

/-! ### 1. Symplectic space `V₆ = 𝔽₂⁶`, alternating form `ω`, and transvections -/
abbrev F2 := ZMod 2
abbrev Ix := Fin 3 ⊕ Fin 3
abbrev V6 := Ix → F2
abbrev J6 : Matrix Ix Ix F2 := Matrix.J (Fin 3) F2
abbrev SpG := Matrix.symplecticGroup (Fin 3) F2
abbrev Sp6 := OMA.S_mo_275684.Sp6F2
abbrev SubV := Submodule F2 V6
abbrev P28 := Equiv.Perm (Fin 28)
lemma f2_add (x : F2) : x + x = 0 := by revert x; decide
lemma f2_neg (x : F2) : -x = x := by revert x; decide
lemma f2_cases (x : F2) : x = 0 ∨ x = 1 := by revert x; decide
lemma f2_one {x : F2} (hx : x ≠ 0) : x = 1 :=
  (f2_cases x).resolve_left hx
lemma f2_eq_iff {x y : F2} : x = y ↔ (x = 0 ↔ y = 0) := by revert x y; decide
lemma f2_add0 {a b : F2} (h : a + b = 0) : a = b := by
  have := add_eq_zero_iff_eq_neg.mp h; rwa [f2_neg] at this
lemma v6_add_self (x : V6) : x + x = 0 := funext fun _ => f2_add _
lemma v6_neg (x : V6) : -x = x := funext fun _ => f2_neg _
lemma v6_add_eq_zero {a b : V6} (h : a + b = 0) : a = b :=
  funext fun i => f2_add0 (congrFun h i)
lemma v6_eq_add_of_add_eq {a b c : V6} (h : a + b = c) : a = b + c := by
  funext i
  have hi : (a + b) i = c i := congrFun h i
  have h1 := congrArg (· + b i) hi
  simp only [Pi.add_apply] at h1 ⊢
  rw [add_assoc, f2_add, add_zero] at h1
  rw [h1, add_comm]
/-- The canonical symplectic form `ω(u, v) = uᵀ J v` on `V₆`. -/
def omega (u v : V6) : F2 := dotProduct u (J6 *ᵥ v)
lemma J6_mulVec_inl (v : V6) (i : Fin 3) : (J6 *ᵥ v) (Sum.inl i) = v (Sum.inr i) := by
  simp [J6, Matrix.J, mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type,
    Matrix.one_apply]
lemma J6_mulVec_inr (v : V6) (i : Fin 3) : (J6 *ᵥ v) (Sum.inr i) = v (Sum.inl i) := by
  simp [J6, Matrix.J, mulVec, dotProduct, Matrix.fromBlocks, Fintype.sum_sum_type,
    Matrix.one_apply]
lemma omega_eq_sum (u v : V6) :
    omega u v = ∑ i : Fin 3, (u (Sum.inl i) * v (Sum.inr i) + u (Sum.inr i) * v (Sum.inl i)) := by
  simp [omega, dotProduct, Fintype.sum_sum_type, J6_mulVec_inl, J6_mulVec_inr, sum_add_distrib]
lemma om_symm (u v : V6) : omega u v = omega v u := by
  simp only [omega_eq_sum]; exact sum_congr rfl fun _ _ => by ring
lemma om_self (u : V6) : omega u u = 0 := by
  simp only [omega_eq_sum]
  exact sum_eq_zero fun i _ => by rw [mul_comm (u (Sum.inr i)), f2_add]
lemma om_add_l (u₁ u₂ v : V6) : omega (u₁ + u₂) v = omega u₁ v + omega u₂ v := by
  simp [omega, add_dotProduct]
lemma om_add_r (u v₁ v₂ : V6) : omega u (v₁ + v₂) = omega u v₁ + omega u v₂ := by
  simp [omega, mulVec_add, dotProduct_add]
lemma om_smul_l (c : F2) (u v : V6) : omega (c • u) v = c * omega u v := by
  simp [omega, smul_dotProduct]
lemma om_smul_r (c : F2) (u v : V6) : omega u (c • v) = c * omega u v := by
  simp [omega, mulVec_smul, dotProduct_smul]
lemma om_zero_l (v : V6) : omega 0 v = 0 := by simp [omega]
lemma om_zero_r (u : V6) : omega u 0 = 0 := by simp [omega]
lemma om_sl (i : Fin 3) (v : V6) : omega (Pi.single (Sum.inl i) 1) v = v (Sum.inr i) := by
  simp [omega, J6_mulVec_inl]
lemma om_sr (i : Fin 3) (v : V6) : omega (Pi.single (Sum.inr i) 1) v = v (Sum.inl i) := by
  simp [omega, J6_mulVec_inr]
lemma om_rsl (v : V6) (i : Fin 3) : omega v (Pi.single (Sum.inl i) 1) = v (Sum.inr i) := by
  rw [om_symm, om_sl]
lemma om_rsr (v : V6) (i : Fin 3) : omega v (Pi.single (Sum.inr i) 1) = v (Sum.inl i) := by
  rw [om_symm, om_sr]
lemma om_nd {u : V6} (h : ∀ v : V6, omega u v = 0) : u = 0 := by
  funext k; cases k with
  | inl i => rw [← om_rsr u i]; exact h _
  | inr i => rw [← om_rsl u i]; exact h _
lemma exists_omega_eq_one {u : V6} (hu : u ≠ 0) : ∃ v : V6, omega u v = 1 := by
  by_contra h; push Not at h
  exact hu (om_nd fun v => (f2_cases (omega u v)).resolve_right (h v))
lemma mem_sp6_of_preserves_omega {M : Matrix Ix Ix (F2)}
    (h : ∀ u v : V6, omega (M *ᵥ u) (M *ᵥ v) = omega u v) :
    M ∈ SpG := by
  rw [SymplecticGroup.mem_iff']; ext i j
  have hij := h (Pi.single i 1) (Pi.single j 1)
  have hl : (Mᵀ * J6 * M) i j = omega (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1) := by
    calc (Mᵀ * J6 * M) i j
        = dotProduct (Pi.single i 1) ((Mᵀ * J6 * M) *ᵥ Pi.single j 1) := by
            simp [mulVec_single, single_dotProduct]
      _ = dotProduct (Pi.single i 1) (Mᵀ *ᵥ (J6 *ᵥ (M *ᵥ Pi.single j 1))) := by
            rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
      _ = omega (M *ᵥ Pi.single i 1) (M *ᵥ Pi.single j 1) := by
            rw [dotProduct_comm, mulVec_transpose, ← dotProduct_mulVec, dotProduct_comm]; rfl
  have hr : J6 i j = omega (Pi.single i 1) (Pi.single j 1) := by
    simp [omega, mulVec_single, single_dotProduct]
  change (Mᵀ * J6 * M) i j = J6 i j
  rw [hl, hr, hij]
lemma om_mv (A : Sp6) (u v : V6) : omega (A.val *ᵥ u) (A.val *ᵥ v) = omega u v := by
  have hA : A.valᵀ * J6 * A.val = J6 := SymplecticGroup.mem_iff'.mp A.2
  calc omega (A.val *ᵥ u) (A.val *ᵥ v)
      = dotProduct (J6 *ᵥ (A.val *ᵥ v)) (A.val *ᵥ u) := dotProduct_comm _ _
    _ = dotProduct (A.valᵀ *ᵥ (J6 *ᵥ (A.val *ᵥ v))) u := by
          rw [dotProduct_mulVec, ← mulVec_transpose]
    _ = dotProduct u ((A.valᵀ * J6 * A.val) *ᵥ v) := by
          rw [dotProduct_comm, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = omega u v := by rw [hA]; rfl
lemma sp6_ext {A B : Sp6} (h : ∀ v : V6, A.val *ᵥ v = B.val *ᵥ v) : A = B := by
  apply Subtype.ext; ext i j
  simpa [mulVec_single] using congrFun (h (Pi.single j 1)) i
lemma mul_mv (A B : Sp6) (v : V6) : (A * B).val *ᵥ v = A.val *ᵥ (B.val *ᵥ v) :=
  (mulVec_mulVec v A.val B.val).symm
lemma inv_mv (A : Sp6) (v : V6) : A.val *ᵥ (A⁻¹.val *ᵥ v) = v := by
  rw [← mul_mv, mul_inv_cancel]; simp
lemma mv_inv (A : Sp6) (v : V6) : A⁻¹.val *ᵥ (A.val *ᵥ v) = v := by
  rw [← mul_mv, inv_mul_cancel]; simp
lemma mv_ne (A : Sp6) {v : V6} (hv : v ≠ 0) : A.val *ᵥ v ≠ 0 := fun h => hv <| by
  rw [← mv_inv A v, h, mulVec_zero]
/-- The symplectic transvection matrix `v ↦ v + ω(v, w) • w`. -/
def transvMat (w : V6) : Matrix Ix Ix (F2) :=
  fun i j => (1 : Matrix Ix Ix (F2)) i j + w i * (J6 *ᵥ w) j
lemma transvMat_mulVec (w v : V6) : transvMat w *ᵥ v = v + omega v w • w := by
  ext i
  change ∑ j : Ix, ((1 : Matrix Ix Ix (F2)) i j + w i * (J6 *ᵥ w) j) * v j =
    v i + omega v w * w i
  simp_rw [add_mul]; rw [sum_add_distrib]
  have h1 : ∑ j : Ix, (1 : Matrix Ix Ix (F2)) i j * v j = v i := by simp [Matrix.one_apply]
  have h2 : ∑ j : Ix, w i * (J6 *ᵥ w) j * v j = omega v w * w i := by
    calc ∑ j : Ix, w i * (J6 *ᵥ w) j * v j
        = w i * ∑ j : Ix, v j * (J6 *ᵥ w) j := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
      _ = omega v w * w i := by rw [mul_comm]; rfl
  rw [h1, h2]
lemma transvMat_mem_sp6 (w : V6) : transvMat w ∈ SpG := by
  refine mem_sp6_of_preserves_omega fun u v => ?_
  rw [transvMat_mulVec, transvMat_mulVec, om_add_l, om_add_r, om_add_r,
      om_smul_l, om_smul_r, om_smul_r, om_smul_l, om_self,
      mul_zero, mul_zero, add_zero, om_symm w v, add_assoc, mul_comm (omega v w),
      f2_add, add_zero]
def transv (w : V6) : Sp6 := ⟨transvMat w, transvMat_mem_sp6 w⟩
lemma transv_mulVec (w v : V6) : (transv w).val *ᵥ v = v + omega v w • w := transvMat_mulVec w v
lemma transv_zero : transv 0 = 1 := sp6_ext fun v => by simp [transv_mulVec]
lemma transv_sq (w : V6) : transv w * transv w = 1 := sp6_ext fun v => by
  rw [mul_mv, transv_mulVec, transv_mulVec, om_add_l, om_smul_l, om_self,
      mul_zero, add_zero, add_assoc, ← add_smul, f2_add, zero_smul, add_zero]; simp
lemma transv_ne_one {w : V6} (hw : w ≠ 0) : transv w ≠ 1 := fun h => by
  obtain ⟨v, hv⟩ := exists_omega_eq_one hw
  have h1 : (transv w).val *ᵥ v = (1 : Sp6).val *ᵥ v := congrArg (fun A : Sp6 => A.val *ᵥ v) h
  rw [transv_mulVec, om_symm v w, hv, one_smul, OneMemClass.coe_one, one_mulVec] at h1
  exact hw (add_left_cancel (a := v) (by simpa using h1))
lemma transv_inj {u v : V6} (hu : u ≠ 0) (h : transv u = transv v) : u = v := by
  obtain ⟨x, hx⟩ := exists_omega_eq_one hu
  have h1 : (transv u).val *ᵥ x = (transv v).val *ᵥ x := congrArg (fun A : Sp6 => A.val *ᵥ x) h
  rw [transv_mulVec, transv_mulVec] at h1
  have hs : omega x u • u = omega x v • v := add_left_cancel h1
  rw [om_symm x u, hx, one_smul] at hs
  have hxv : omega x v = 1 := f2_one fun h0 => by
    rw [h0, zero_smul] at hs; exact hu hs
  rwa [hxv, one_smul] at hs
lemma conj_transv (A : Sp6) (w : V6) : A * transv w * A⁻¹ = transv (A.val *ᵥ w) := sp6_ext fun v => by
  rw [mul_mv, mul_mv, transv_mulVec, mulVec_add, mulVec_smul,
      inv_mv, transv_mulVec]
  have ho : omega (A⁻¹.val *ᵥ v) w = omega v (A.val *ᵥ w) := by
    have h1 := om_mv A (A⁻¹.val *ᵥ v) w
    rw [inv_mv] at h1
    exact h1.symm
  rw [ho]
lemma transv_comm_iff {u v : V6} (hu : u ≠ 0) (hv : v ≠ 0) :
    Commute (transv u) (transv v) ↔ omega u v = 0 := by
  constructor
  · intro hc
    have hconj : transv u * transv v * (transv u)⁻¹ = transv v := by
      rw [hc.eq, mul_inv_cancel_right]
    rw [conj_transv, transv_mulVec] at hconj
    have heq := transv_inj (by rw [← transv_mulVec]; exact mv_ne _ hv) hconj
    have hsm : omega v u • u = 0 := add_left_cancel (a := v) (by simpa using heq)
    rw [om_symm] at hsm; by_contra hne
    rw [f2_one hne, one_smul] at hsm; exact hu hsm
  · intro ho
    show transv u * transv v = transv v * transv u
    refine sp6_ext fun x => ?_
    rw [mul_mv, mul_mv, transv_mulVec, transv_mulVec, transv_mulVec, transv_mulVec,
        om_add_l, om_add_l, om_smul_l, om_smul_l,
        om_symm v u, ho, mul_zero, add_zero, mul_zero, add_zero,
        add_assoc, add_assoc, add_comm (omega x v • v)]

/-! ### 2. Symplectic orthogonality, transvection transitivity, and generation of `Sp₆(𝔽₂)` -/
def orth (W : SubV) : SubV where
  carrier := {v | ∀ w ∈ W, omega v w = 0}
  add_mem' ha hb w hw := by rw [om_add_l, ha w hw, hb w hw, add_zero]
  zero_mem' w _ := om_zero_l w
  smul_mem' c _ hv w hw := by rw [om_smul_l, hv w hw, mul_zero]
def omegaDualMap : V6 →ₗ[F2] (V6 →ₗ[F2] F2) where
  toFun u :=
    { toFun := fun v => omega u v
      map_add' := fun v₁ v₂ => om_add_r u v₁ v₂
      map_smul' := fun c v => by simp [om_smul_r] }
  map_add' u₁ u₂ := LinearMap.ext fun v => om_add_l u₁ u₂ v
  map_smul' c u := LinearMap.ext fun v => by simp [om_smul_l]
lemma omegaDualMap_bijective : Function.Bijective omegaDualMap := by
  have hinj : Function.Injective omegaDualMap := fun u₁ u₂ h => v6_add_eq_zero <| om_nd fun v => by
    rw [om_add_l, show omega u₁ v = omega u₂ v from congrArg (fun f => f v) h, f2_add]
  have hcard : Module.finrank F2 V6 = Module.finrank F2 (V6 →ₗ[F2] F2) := by
    simp [Subspace.dual_finrank_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hcard).mp hinj⟩
lemma finrank_V6 : Module.finrank F2 V6 = 6 := by simp [V6, Ix]
lemma card_V6 : Fintype.card V6 = 64 := by simp [V6, Ix]
lemma dim_orth (W : SubV) :
    Module.finrank F2 W + Module.finrank F2 (orth W) = 6 := by
  let φ : V6 →ₗ[F2] Module.Dual (F2) W := W.subtype.dualMap.comp omegaDualMap
  have hker : LinearMap.ker φ = orth W := by
    ext v; simp [φ, orth, omegaDualMap, LinearMap.ext_iff]
  have hsurj : Function.Surjective φ := by
    obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
    intro f
    obtain ⟨v, hv⟩ := omegaDualMap_bijective.2 (f.comp (projectionOnto W U hU))
    refine ⟨v, LinearMap.ext fun ⟨w, hw⟩ => ?_⟩
    have := congrArg (fun k => k w) hv
    change omega v w = f (projectionOnto W U hU w) at this
    rwa [projectionOnto_apply_left hU ⟨w, hw⟩] at this
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Subspace.dual_finrank_eq, hker, finrank_V6] at hrn
  exact hrn
lemma card_submodule (W : SubV) :
    Nat.card W = 2 ^ Module.finrank F2 W := by
  classical
  rw [Nat.card_eq_fintype_card]
  simpa using Module.card_eq_pow_finrank (K := F2) (V := W)
def tGrp (W : SubV) : Subgroup Sp6 :=
  Subgroup.closure {A : Sp6 | ∃ w ∈ W, w ≠ 0 ∧ A = transv w}
lemma tv_mem_tGrp {W : SubV} {w : V6} (hw : w ∈ W) :
    transv w ∈ tGrp W := by
  by_cases h0 : w = 0
  · rw [h0, transv_zero]; exact Subgroup.one_mem _
  · exact Subgroup.subset_closure ⟨w, hw, h0, rfl⟩
lemma tGrp_fix {W : SubV} {g : Sp6}
    (hg : g ∈ tGrp W) {x : V6} (hx : x ∈ orth W) : g.val *ᵥ x = x := by
  induction hg using Subgroup.closure_induction with
  | mem A hA => rcases hA with ⟨w, hw, _, rfl⟩; rw [transv_mulVec, hx w hw, zero_smul, add_zero]
  | one => simp
  | mul A B _ _ hA hB => rw [mul_mv, hB, hA]
  | inv A _ hA =>
    have := congrArg (fun v => A⁻¹.val *ᵥ v) hA
    rw [mv_inv] at this; exact this.symm
lemma transv_maps_of_omega_one {u v : V6} (h : omega u v = 1) :
    (transv (u + v)).val *ᵥ u = v := by
  rw [transv_mulVec, om_add_r, om_self, zero_add, h, one_smul,
      ← add_assoc, v6_add_self, zero_add]
lemma tGrp_map_vec {W : SubV}
    (hnd : ∀ x ∈ W, (∀ y ∈ W, omega x y = 0) → x = 0)
    {u v : V6} (hu : u ∈ W) (hv : v ∈ W) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    ∃ g ∈ tGrp W, g.val *ᵥ u = v := by
  by_cases huv : u = v
  · exact ⟨1, Subgroup.one_mem _, by simp [huv]⟩
  rcases f2_cases (omega u v) with h0 | h1
  · have hex_one : ∀ x ∈ W, x ≠ 0 → ∃ y ∈ W, omega x y = 1 := fun x hx hx0 => by
      by_contra h; push Not at h
      exact hx0 (hnd x hx fun y hy => (f2_cases _).resolve_right (h y hy))
    obtain ⟨a, haW, hau⟩ := hex_one u hu hu0
    obtain ⟨b, hbW, hbv⟩ := hex_one v hv hv0
    have hw : ∃ w ∈ W, omega u w = 1 ∧ omega v w = 1 := by
      rcases f2_cases (omega v a) with hva0 | hva1
      · rcases f2_cases (omega u b) with hub0 | hub1
        · exact ⟨a + b, W.add_mem haW hbW,
            by rw [om_add_r, hau, hub0, add_zero],
            by rw [om_add_r, hva0, hbv, zero_add]⟩
        · exact ⟨b, hbW, hub1, hbv⟩
      · exact ⟨a, haW, hau, hva1⟩
    obtain ⟨w, hwW, huw, hvw⟩ := hw
    refine ⟨transv (v + w) * transv (u + w),
      Subgroup.mul_mem _ (tv_mem_tGrp (W.add_mem hv hwW))
        (tv_mem_tGrp (W.add_mem hu hwW)), ?_⟩
    rw [mul_mv, transv_maps_of_omega_one huw, add_comm v w,
        transv_maps_of_omega_one (by rw [om_symm, hvw])]
  · exact ⟨transv (u + v), tv_mem_tGrp (W.add_mem hu hv),
      transv_maps_of_omega_one h1⟩
lemma tGrp_map_pair {W : SubV}
    (hnd : ∀ x ∈ W, (∀ y ∈ W, omega x y = 0) → x = 0)
    {u₁ v₁ u₂ v₂ : V6} (hu₁ : u₁ ∈ W) (hv₁ : v₁ ∈ W) (hu₂ : u₂ ∈ W) (hv₂ : v₂ ∈ W)
    (hp₁ : omega u₁ v₁ = 1) (hp₂ : omega u₂ v₂ = 1) :
    ∃ g ∈ tGrp W, g.val *ᵥ u₁ = u₂ ∧ g.val *ᵥ v₁ = v₂ := by
  have hu₁0 : u₁ ≠ 0 := fun h => by rw [h, om_zero_l] at hp₁; exact zero_ne_one hp₁
  have hu₂0 : u₂ ≠ 0 := fun h => by rw [h, om_zero_l] at hp₂; exact zero_ne_one hp₂
  obtain ⟨g₁, hg₁, hgu⟩ := tGrp_map_vec hnd hu₁ hu₂ hu₁0 hu₂0
  have hv₁' : g₁.val *ᵥ v₁ ∈ W := by
    have hpres : ∀ g ∈ tGrp W, ∀ x ∈ W, g.val *ᵥ x ∈ W := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem A hA =>
        rcases hA with ⟨w, hw, _, rfl⟩
        intro x hx; rw [transv_mulVec]; exact W.add_mem hx (W.smul_mem _ hw)
      | one => intro x hx; simpa using hx
      | mul A B _ _ hA hB => intro x hx; rw [mul_mv]; exact hA _ (hB _ hx)
      | inv A _ hA =>
        intro x hx
        obtain ⟨k, hkpos, hkeq⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite A)
        have hinv : A⁻¹ = A ^ (k - 1) := inv_eq_of_mul_eq_one_right
          (by rw [← pow_succ', Nat.sub_add_cancel hkpos, hkeq])
        rw [hinv]
        have hpow : ∀ n : ℕ, (A ^ n).val *ᵥ x ∈ W := fun n => by
          induction n with
          | zero => simpa using hx
          | succ n ih => rw [pow_succ', mul_mv]; exact hA _ ih
        exact hpow (k - 1)
    exact hpres g₁ hg₁ v₁ hv₁
  let v₁' : V6 := g₁.val *ᵥ v₁
  have hp₁' : omega u₂ v₁' = 1 := by rw [← hgu, om_mv, hp₁]
  suffices ∃ h ∈ tGrp W, h.val *ᵥ u₂ = u₂ ∧ h.val *ᵥ v₁' = v₂ by
    obtain ⟨h, hh, hhu, hhv⟩ := this
    exact ⟨h * g₁, Subgroup.mul_mem _ hh hg₁,
      by rw [mul_mv, hgu, hhu], by rw [mul_mv, hhv]⟩
  by_cases hvv : v₁' = v₂
  · exact ⟨1, Subgroup.one_mem _, by simp, by simp [hvv]⟩
  rcases f2_cases (omega v₁' v₂) with h0 | h1
  · refine ⟨transv ((v₁' + u₂) + v₂) * transv u₂,
      Subgroup.mul_mem _ (tv_mem_tGrp (W.add_mem (W.add_mem hv₁' hu₂) hv₂))
        (tv_mem_tGrp hu₂), ?_, ?_⟩
    · rw [mul_mv, transv_mulVec u₂, om_self, zero_smul, add_zero,
          transv_mulVec, om_add_r, om_add_r, hp₁', om_self, hp₂,
          add_zero, f2_add, zero_smul, add_zero]
    · rw [mul_mv, transv_mulVec u₂, om_symm v₁' u₂, hp₁', one_smul]
      exact transv_maps_of_omega_one (by rw [om_add_l, h0, hp₂, zero_add])
  · refine ⟨transv (v₁' + v₂), tv_mem_tGrp (W.add_mem hv₁' hv₂), ?_,
      transv_maps_of_omega_one h1⟩
    rw [transv_mulVec, om_add_r, hp₁', hp₂, f2_add, zero_smul, add_zero]
def eVec (i : Fin 3) : V6 := Pi.single (Sum.inl i) 1
def fVec (i : Fin 3) : V6 := Pi.single (Sum.inr i) 1
lemma omega_eVec_fVec (i j : Fin 3) : omega (eVec i) (fVec j) = if i = j then 1 else 0 := by
  simp [eVec, fVec, om_sl, Pi.single_apply]
lemma omega_eVec_eVec (i j : Fin 3) : omega (eVec i) (eVec j) = 0 := by
  simp [eVec, om_sl]
lemma omega_fVec_fVec (i j : Fin 3) : omega (fVec i) (fVec j) = 0 := by
  simp [fVec, om_sr]
def tailSubspace (k : ℕ) : SubV :=
  orth (Submodule.span F2 {v : V6 | ∃ j : Fin 3, j.val < k ∧ (v = eVec j ∨ v = fVec j)})
lemma mem_tailSubspace_iff (k : ℕ) (v : V6) :
    v ∈ tailSubspace k ↔ ∀ j : Fin 3, j.val < k → v (Sum.inl j) = 0 ∧ v (Sum.inr j) = 0 := by
  constructor
  · intro hv j hj
    refine ⟨?_, ?_⟩
    · rw [← om_rsr v j]; exact hv (fVec j) (subset_span ⟨j, hj, Or.inr rfl⟩)
    · rw [← om_rsl v j]; exact hv (eVec j) (subset_span ⟨j, hj, Or.inl rfl⟩)
  · intro hv w hw
    refine span_induction ?_ (om_zero_r v)
      (fun _ _ _ _ ha hb => by rw [om_add_r, ha, hb, add_zero])
      (fun _ _ _ ha => by rw [om_smul_r, ha, mul_zero]) hw
    rintro _ ⟨j, hj, rfl | rfl⟩
    · rw [eVec, om_rsl]; exact (hv j hj).2
    · rw [fVec, om_rsr]; exact (hv j hj).1
lemma tailSubspace_nondeg (k : ℕ) :
    ∀ x ∈ tailSubspace k, (∀ y ∈ tailSubspace k, omega x y = 0) → x = 0 := by
  intro x hx h0; rw [mem_tailSubspace_iff] at hx; funext s; cases s with
  | inl j =>
    by_cases hj : j.val < k
    · exact (hx j hj).1
    · have hf : fVec j ∈ tailSubspace k := (mem_tailSubspace_iff k _).2 fun i hi => by
        have hij : i ≠ j := fun h => hj (h ▸ hi); simp [fVec, hij]
      rw [← om_rsr x j]; exact h0 (fVec j) hf
  | inr j =>
    by_cases hj : j.val < k
    · exact (hx j hj).2
    · have he : eVec j ∈ tailSubspace k := (mem_tailSubspace_iff k _).2 fun i hi => by
        have hij : i ≠ j := fun h => hj (h ▸ hi); simp [eVec, hij]
      rw [← om_rsl x j]; exact h0 (eVec j) he
lemma tGrp_tail_le (k : ℕ) : tGrp (tailSubspace k) ≤ tGrp ⊤ :=
  Subgroup.closure_mono fun _ ⟨w, _, hw0, h⟩ => ⟨w, trivial, hw0, h⟩
lemma om_span0 {s₁ s₂ : Set V6} (h : ∀ a ∈ s₁, ∀ b ∈ s₂, omega a b = 0) :
    ∀ x ∈ Submodule.span F2 s₁, ∀ y ∈ Submodule.span F2 s₂, omega x y = 0 := by
  intro x hx y hy
  refine span_induction (p := fun z _ => omega z y = 0) ?_ (om_zero_l y)
    (fun _ _ _ _ h₁ h₂ => by rw [om_add_l, h₁, h₂, add_zero])
    (fun _ _ _ h₁ => by rw [om_smul_l, h₁, mul_zero]) hx
  intro a ha
  refine span_induction (p := fun z _ => omega a z = 0) ?_ (om_zero_r a)
    (fun _ _ _ _ h₁ h₂ => by rw [om_add_r, h₁, h₂, add_zero])
    (fun _ _ _ h₁ => by rw [om_smul_r, h₁, mul_zero]) hy
  exact fun b hb => h a ha b hb
lemma sp6_map_next_pair {m : ℕ} {j : Fin 3} (hj : j.val = m) {u v : V6}
    (hu : u ∈ tailSubspace m) (hv : v ∈ tailSubspace m) (huv : omega u v = 1) :
    ∃ g ∈ tGrp (tailSubspace m), g.val *ᵥ u = eVec j ∧ g.val *ᵥ v = fVec j ∧
      ∀ i : Fin 3, i.val < m → g.val *ᵥ eVec i = eVec i ∧ g.val *ᵥ fVec i = fVec i := by
  have he : eVec j ∈ tailSubspace m := (mem_tailSubspace_iff _ _).2 fun i hi => by
    simp [eVec, show i ≠ j from fun h => by subst h; omega]
  have hf : fVec j ∈ tailSubspace m := (mem_tailSubspace_iff _ _).2 fun i hi => by
    simp [fVec, show i ≠ j from fun h => by subst h; omega]
  obtain ⟨g, hg, hgu, hgv⟩ := tGrp_map_pair (tailSubspace_nondeg m)
    hu hv he hf huv (by rw [omega_eVec_fVec, if_pos rfl])
  refine ⟨g, hg, hgu, hgv, fun i hi => ⟨?_, ?_⟩⟩
  · exact tGrp_fix hg fun w hw => by
      rw [eVec, om_sl]; exact ((mem_tailSubspace_iff _ _).1 hw i hi).2
  · exact tGrp_fix hg fun w hw => by
      rw [fVec, om_sr]; exact ((mem_tailSubspace_iff _ _).1 hw i hi).1
lemma mem_tail_of_omega_ef {m : ℕ} {x : V6}
    (h : ∀ j : Fin 3, j.val < m → omega x (fVec j) = 0 ∧ omega x (eVec j) = 0) :
    x ∈ tailSubspace m := (mem_tailSubspace_iff m x).2 fun j hj =>
  ⟨by rw [← om_rsr x j]; exact (h j hj).1,
   by rw [← om_rsl x j]; exact (h j hj).2⟩
/-- The 63 symplectic transvections generate `Sp₆(𝔽₂)`. -/
theorem closure_transv_eq_top : tGrp ⊤ = ⊤ := by
  rw [eq_top_iff]; intro A _
  have hpair : ∀ (k : Fin 3) (B : Sp6),
      (∀ j : Fin 3, j.val < k.val → B.val *ᵥ eVec j = eVec j ∧ B.val *ᵥ fVec j = fVec j) →
      ∃ g ∈ tGrp ⊤,
        ∀ j : Fin 3, j.val ≤ k.val → (g * B).val *ᵥ eVec j = eVec j ∧ (g * B).val *ᵥ fVec j = fVec j := by
    intro k B hB
    have heB : B.val *ᵥ eVec k ∈ tailSubspace k.val := mem_tail_of_omega_ef fun j hj =>
      ⟨by rw [← (hB j hj).2, om_mv, omega_eVec_fVec, if_neg (by omega)],
       by rw [← (hB j hj).1, om_mv, omega_eVec_eVec]⟩
    have hfB : B.val *ᵥ fVec k ∈ tailSubspace k.val := mem_tail_of_omega_ef fun j hj =>
      ⟨by rw [← (hB j hj).2, om_mv, omega_fVec_fVec],
       by rw [← (hB j hj).1, om_mv, om_symm, omega_eVec_fVec, if_neg (by omega)]⟩
    obtain ⟨g, hg, hge, hgf, hfix⟩ := sp6_map_next_pair rfl heB hfB
      (by rw [om_mv, omega_eVec_fVec, if_pos rfl])
    refine ⟨g, tGrp_tail_le k.val hg, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hlt | heq
    · obtain ⟨hBe, hBf⟩ := hB j hlt
      exact ⟨by rw [mul_mv, hBe, (hfix j hlt).1], by rw [mul_mv, hBf, (hfix j hlt).2]⟩
    · have hjk : j = k := Fin.ext heq; subst hjk; exact ⟨by rw [mul_mv, hge], by rw [mul_mv, hgf]⟩
  obtain ⟨g₀, hg₀, h0⟩ := hpair 0 A fun _ hj => (Nat.not_lt_zero _ hj).elim
  obtain ⟨g₁, hg₁, h1⟩ := hpair 1 (g₀ * A) fun j hj => h0 j (by omega)
  obtain ⟨g₂, hg₂, h2⟩ := hpair 2 (g₁ * (g₀ * A)) fun j hj => h1 j (by omega)
  have hid : g₂ * (g₁ * (g₀ * A)) = 1 := sp6_ext fun v => by
    have hv : v = ∑ s : Ix, v s • Pi.single s 1 := by ext t; simp [Pi.single_apply]
    conv_lhs => rw [hv]; rw [mulVec_sum]
    have hfix : ∀ s : Ix, (g₂ * (g₁ * (g₀ * A))).val *ᵥ Pi.single s 1 = Pi.single s 1 := by
      rintro (j | j) <;> [exact (h2 j (by omega)).1; exact (h2 j (by omega)).2]
    simp_rw [mulVec_smul, hfix]; rw [OneMemClass.coe_one, one_mulVec, ← hv]
  have hAeq : A = (g₂ * g₁ * g₀)⁻¹ := eq_inv_of_mul_eq_one_right (by simpa [mul_assoc] using hid)
  rw [hAeq]; exact Subgroup.inv_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ hg₂ hg₁) hg₀)

/-! ### 3. Generating `Sp₆(𝔽₂)` from elements of orders `9`, `10`, `7` -/
noncomputable abbrev p4 : F2[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
noncomputable def mEv (M : Matrix Ix Ix (F2)) (p : (F2)[X]) : Matrix Ix Ix (F2) :=
  Polynomial.aeval M p
lemma mEv_mul (M : Matrix Ix Ix (F2)) (p q : (F2)[X]) (v : V6) :
    mEv M (p * q) *ᵥ v = mEv M p *ᵥ (mEv M q *ᵥ v) := by
  simp only [mEv, map_mul, mulVec_mulVec]
lemma mEv_add (M : Matrix Ix Ix (F2)) (p q : (F2)[X]) (v : V6) :
    mEv M (p + q) *ᵥ v = mEv M p *ᵥ v + mEv M q *ᵥ v := by
  simp only [mEv, map_add, add_mulVec]
lemma mEv_Xp (M : Matrix Ix Ix (F2)) (n : ℕ) : mEv M (X ^ n) = M ^ n := by
  simp only [mEv, map_pow, aeval_X]
lemma mEv_X (M : Matrix Ix Ix (F2)) : mEv M X = M := by simp only [mEv, aeval_X]
lemma mEv_1 (M : Matrix Ix Ix (F2)) : mEv M 1 = 1 := by simp only [mEv, map_one]
lemma mEv_0 (M : Matrix Ix Ix (F2)) : mEv M 0 = 0 := by simp only [mEv, map_zero]
lemma mEv_C (M : Matrix Ix Ix (F2)) (c : F2) (p : (F2)[X]) (v : V6) :
    mEv M (C c * p) *ᵥ v = c • (mEv M p *ᵥ v) := by
  simp only [mEv, map_mul, aeval_C, ← Algebra.smul_def, smul_mulVec]
lemma p2_zero : (2 : (F2)[X]) = 0 := by
  rw [← map_ofNat C 2, show (2 : F2) = 0 by decide, map_zero]
lemma p4_zero : (4 : (F2)[X]) = 0 := by
  rw [show (4 : (F2)[X]) = 2 * 2 by norm_num, p2_zero, zero_mul]
/-- Factoring helper for proving irreducibility of monic polynomials over `𝔽₂`. -/
lemma zmod2_irred_aux {p : (F2)[X]} (hmonic : p.Monic) (hdpos : 1 ≤ p.natDegree)
    (hno : ∀ q : (F2)[X], q.Monic → 1 ≤ q.natDegree → 2 * q.natDegree ≤ p.natDegree →
      q.coeff 0 = 1 → q.eval 1 ≠ 0 → ∀ r : (F2)[X], r.Monic → p ≠ q * r)
    (hp0 : p.eval 0 = 1) (hp1 : p.eval 1 = 1) : Irreducible p := by
  refine ⟨fun hu => by have := natDegree_eq_zero_of_isUnit hu; omega, fun a b hab => ?_⟩
  by_contra hboth; push Not at hboth
  have ha0 : a ≠ 0 := fun h => by rw [h, zero_mul] at hab; exact hmonic.ne_zero hab
  have hb0 : b ≠ 0 := fun h => by rw [h, mul_zero] at hab; exact hmonic.ne_zero hab
  have hdeg_pos : ∀ f : (F2)[X], f ≠ 0 → ¬ IsUnit f → 1 ≤ f.natDegree := fun f hf hnu => by
    by_contra h0; push Not at h0
    have hconst : f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero (by omega)
    have hc1 : f.coeff 0 = 1 := f2_one fun h => hf (by rw [hconst, h, map_zero])
    exact hnu (by rw [hconst, hc1, map_one]; exact isUnit_one)
  have ha1 := hdeg_pos a ha0 hboth.1
  have hb1 := hdeg_pos b hb0 hboth.2
  have hda : a.natDegree + b.natDegree = p.natDegree := by
    rw [← natDegree_mul ha0 hb0, ← hab]
  have hsmall : ∃ q r : (F2)[X], q.Monic ∧ r.Monic ∧ 1 ≤ q.natDegree ∧
      2 * q.natDegree ≤ p.natDegree ∧ p = q * r := by
    have hmon : ∀ f : (F2)[X], f ≠ 0 → f.Monic := fun f hf =>
      f2_one (leadingCoeff_ne_zero.mpr hf)
    by_cases h : 2 * a.natDegree ≤ p.natDegree
    · exact ⟨a, b, hmon a ha0, hmon b hb0, ha1, h, hab⟩
    · exact ⟨b, a, hmon b hb0, hmon a ha0, hb1, by omega, hab.trans (mul_comm a b)⟩
  obtain ⟨q, r, hqm, hrm, hq1, hq2, hpr⟩ := hsmall
  have hq0 : q.coeff 0 = 1 := f2_one fun h0 => by
    have := congrArg (Polynomial.eval 0) hpr
    rw [hp0, eval_mul, ← coeff_zero_eq_eval_zero, h0, zero_mul] at this
    exact one_ne_zero this
  have hq_ev1 : q.eval 1 ≠ 0 := fun h0 => by
    have := congrArg (Polynomial.eval 1) hpr
    rw [hp1, eval_mul, h0, zero_mul] at this; exact one_ne_zero this
  exact hno q hqm hq1 hq2 hq0 hq_ev1 r hrm hpr
lemma zmod2_monic_deg_le3 (q : (F2)[X]) (hqm : q.Monic) (hq1 : 1 ≤ q.natDegree)
    (hq3 : q.natDegree ≤ 3) (hq0 : q.coeff 0 = 1) (hq_ev1 : q.eval 1 ≠ 0) :
    q = X ^ 2 + X + 1 ∨ q = X ^ 3 + X + 1 ∨ q = X ^ 3 + X ^ 2 + 1 := by
  have hs := as_sum_range_C_mul_X_pow q
  have hlc : q.coeff q.natDegree = 1 := hqm
  interval_cases hd : q.natDegree
  · exfalso; apply hq_ev1
    rw [hs, sum_range_succ, sum_range_one, hq0, hlc]; simp; exact f2_add 1
  · left
    have h1 : q.coeff 1 = 1 := f2_one fun hc0 => by
      apply hq_ev1
      rw [hs, sum_range_succ, sum_range_succ, sum_range_one,
          hq0, hc0, hlc]; simp; exact f2_add 1
    rw [hs, sum_range_succ, sum_range_succ, sum_range_one,
        hq0, h1, hlc]; simp; ring
  · have hsum_ne : q.coeff 1 + q.coeff 2 ≠ 0 := fun hc => by
      apply hq_ev1
      rw [hs, sum_range_succ, sum_range_succ, sum_range_succ,
          sum_range_one, hq0, hlc]
      simp only [map_one, one_mul, eval_add, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one]
      rw [show (1 : F2) + q.coeff 1 + q.coeff 2 + 1 = (q.coeff 1 + q.coeff 2) + (1 + 1) by ring,
          hc, f2_add, add_zero]
    rw [hs, sum_range_succ, sum_range_succ, sum_range_succ,
        sum_range_one, hq0, hlc]
    rcases f2_cases (q.coeff 1) with h1 | h1 <;>
      rcases f2_cases (q.coeff 2) with h2 | h2
    · exact (hsum_ne (by rw [h1, h2, add_zero])).elim
    · right; right; rw [h1, h2]; simp; ring
    · right; left; rw [h1, h2]; simp; ring
    · exact (hsum_ne (by rw [h1, h2, f2_add])).elim
lemma poly_zmod2_irred_6 : Irreducible (X ^ 6 + X ^ 3 + 1 : (F2)[X]) := by
  have hd : (X ^ 6 + X ^ 3 + 1 : (F2)[X]).natDegree = 6 := by compute_degree!
  refine zmod2_irred_aux (by monicity!) (by omega) ?_ (by simp)
    (by simp; exact (f2_add 1).symm ▸ by decide)
  intro q hqm hq1 hq2 hq0 hq_ev1 r hrm hpr
  have hdr : r.natDegree = 6 - q.natDegree := by
    have := natDegree_mul hqm.ne_zero hrm.ne_zero; rw [← hpr, hd] at this; omega
  have heq : ∀ n : ℕ, (X ^ 6 + X ^ 3 + 1 : (F2)[X]).coeff n =
      ∑ i ∈ Finset.range (n + 1), q.coeff i * r.coeff (n - i) := fun n => by
    rw [hpr, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rcases zmod2_monic_deg_le3 q hqm hq1 (by omega) hq0 hq_ev1 with rfl | rfl | rfl
  · have hr4 : r.coeff 4 = 1 := (show r.natDegree = 4 by rw [hdr, show (X ^ 2 + X + 1 : F2[X]).natDegree = 2 by compute_degree!]) ▸ hrm
    have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3; have h4 := heq 4
    simp [sum_range_succ, coeff_X_pow, coeff_X, coeff_one, hr4] at h0 h1 h2 h3 h4
    exact (by decide : ∀ a b c d : F2, ¬(1=a ∧ 0=b+a ∧ 0=c+b+a ∧ 1=d+c+b ∧ 0=1+d+c)) _ _ _ _ ⟨h0, h1, h2, h3, h4⟩
  · have hrdeg : r.natDegree = 3 := by rw [hdr, show (X ^ 3 + X + 1 : F2[X]).natDegree = 3 by compute_degree!]
    have hr3 : r.coeff 3 = 1 := hrdeg ▸ hrm
    have hr4 : r.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hr5 : r.coeff 5 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3; have h5 := heq 5
    simp [sum_range_succ, coeff_X_pow, coeff_X, coeff_one, hr3, hr4, hr5] at h0 h1 h2 h3 h5
    exact (by decide : ∀ a b c : F2, ¬(1=a ∧ 0=b+a ∧ 0=c+b ∧ 1=1+c+a ∧ 0=c)) _ _ _ ⟨h0, h1, h2, h3, h5⟩
  · have hrdeg : r.natDegree = 3 := by rw [hdr, show (X ^ 3 + X ^ 2 + 1 : F2[X]).natDegree = 3 by compute_degree!]
    have hr3 : r.coeff 3 = 1 := hrdeg ▸ hrm
    have hr4 : r.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h0 := heq 0; have h1 := heq 1; have h2 := heq 2; have h3 := heq 3; have h4 := heq 4
    simp [sum_range_succ, coeff_X_pow, coeff_one, hr3, hr4] at h0 h1 h2 h3 h4
    exact (by decide : ∀ a b c : F2, ¬(1=a ∧ 0=b ∧ 0=c+a ∧ 1=1+b+a ∧ 0=c+b)) _ _ _ ⟨h0, h1, h2, h3, h4⟩
lemma poly_zmod2_irred_3a : Irreducible (X ^ 3 + X + 1 : (F2)[X]) := by
  have hd : (X ^ 3 + X + 1 : (F2)[X]).natDegree = 3 := by compute_degree!
  refine zmod2_irred_aux (by monicity!) (by omega) ?_ (by simp) (by simp; decide)
  intro q hqm hq1 hq2 hq0 hq_ev1 _ _ _
  have hqdeg : q.natDegree = 1 := by omega
  rcases zmod2_monic_deg_le3 q hqm hq1 (by omega) hq0 hq_ev1 with rfl | rfl | rfl
  · have : (X ^ 2 + X + 1 : (F2)[X]).natDegree = 2 := by compute_degree!
    omega
  · have : (X ^ 3 + X + 1 : (F2)[X]).natDegree = 3 := by compute_degree!
    omega
  · have : (X ^ 3 + X ^ 2 + 1 : (F2)[X]).natDegree = 3 := by compute_degree!
    omega
lemma poly_zmod2_irred_4 : Irreducible (p4 : (F2)[X]) := by
  have hd : (p4 : (F2)[X]).natDegree = 4 := by unfold p4; compute_degree!
  refine zmod2_irred_aux (by unfold p4; monicity!) (by omega) ?_ (by simp [p4]) (by simp [p4]; decide)
  intro q hqm hq1 hq2 hq0 hq_ev1 r hrm hpr
  rcases zmod2_monic_deg_le3 q hqm hq1 (by omega) hq0 hq_ev1 with rfl | rfl | rfl
  · have hqdeg : (X ^ 2 + X + 1 : (F2)[X]).natDegree = 2 := by compute_degree!
    have hr2 : r.coeff 2 = 1 := by
      have hrdeg : r.natDegree = 2 := by
        have := natDegree_mul hqm.ne_zero hrm.ne_zero; rw [← hpr, hd, hqdeg] at this; omega
      exact (congrArg r.coeff hrdeg.symm).trans hrm
    have heq : ∀ n : ℕ, (p4 : (F2)[X]).coeff n =
        ∑ i ∈ Finset.range (n + 1), (X ^ 2 + X + 1 : (F2)[X]).coeff i * r.coeff (n - i) := fun n => by
      rw [hpr, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h0 := heq 0; have h1 := heq 1; have h2 := heq 2
    simp [sum_range_succ, coeff_X_pow, coeff_X, coeff_one, hr2] at h0 h1 h2
    have : ∀ c0 c1 : F2, ¬(1 = c0 ∧ 1 = c1 + c0 ∧ 1 = 1 + c1 + c0) := by decide
    exact this _ _ ⟨h0, h1, h2⟩
  · have : (X ^ 3 + X + 1 : (F2)[X]).natDegree = 3 := by compute_degree!
    omega
  · have : (X ^ 3 + X ^ 2 + 1 : (F2)[X]).natDegree = 3 := by compute_degree!
    omega
lemma matEval_ne_zero_of_irred {M : Matrix Ix Ix (F2)} {p q : (F2)[X]} {u : V6}
    (hp : Irreducible p) (hpu : mEv M p *ᵥ u = 0) (hu : u ≠ 0)
    (hq0 : q ≠ 0) (hqd : q.natDegree < p.natDegree) : mEv M q *ᵥ u ≠ 0 := by
  intro hqu
  obtain ⟨a, b, hab⟩ := hp.coprime_iff_not_dvd.mpr fun hdvd => by
    have := natDegree_le_of_dvd hdvd hq0; omega
  apply hu
  calc u = mEv M 1 *ᵥ u := by simp [mEv_1]
    _ = mEv M (a * p + b * q) *ᵥ u := by rw [hab]
    _ = mEv M a *ᵥ (mEv M p *ᵥ u) + mEv M b *ᵥ (mEv M q *ᵥ u) := by
          rw [mEv_add, mEv_mul, mEv_mul]
    _ = 0 := by rw [hpu, hqu, mulVec_zero, mulVec_zero, add_zero]
lemma linearIndep_krylov {M : Matrix Ix Ix (F2)} {p : (F2)[X]} {u : V6}
    (hp : Irreducible p) (hpu : mEv M p *ᵥ u = 0) (hu : u ≠ 0) :
    LinearIndependent F2 (fun k : Fin p.natDegree => (M ^ k.val) *ᵥ u) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  set q : (F2)[X] := ∑ k : Fin p.natDegree, C (c k) * X ^ k.val
  have hqev : mEv M q *ᵥ u = 0 := by
    have : mEv M q = ∑ k : Fin p.natDegree, c k • M ^ k.val := by
      simp [q, mEv, map_sum, map_mul, map_pow, Algebra.smul_def]
    rw [this, sum_mulVec]; simpa [smul_mulVec] using hc
  have hq0 : q = 0 := by
    by_contra hne
    have hdpos : 0 < p.natDegree := Nat.pos_of_ne_zero fun h0 => hne <|
      sum_eq_zero fun k _ => (Nat.not_lt_zero k.val (h0 ▸ k.isLt)).elim
    have hqd : q.natDegree < p.natDegree :=
      (natDegree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff hdpos).mpr fun k _ =>
        (natDegree_C_mul_X_pow_le _ _).trans_lt k.isLt
    exact matEval_ne_zero_of_irred hp hpu hu hne hqd hqev
  intro k
  have hk := congrArg (fun f : (F2)[X] => f.coeff k.val) hq0
  rw [finsetSum_coeff, coeff_zero] at hk
  rw [sum_eq_single k (fun j _ hjk => by
        simp [show k.val ≠ j.val from fun h => hjk (Fin.ext h.symm)])
      (by simp)] at hk
  simpa [coeff_C_mul_X_pow] using hk
lemma order9_pow3_no_fix {g : Sp6} (hg : orderOf g = 9) {v : V6} (hv : v ≠ 0) :
    (g ^ 3).val *ᵥ v ≠ v := by
  intro hfix
  set p6 : (F2)[X] := X ^ 6 + X ^ 3 + 1
  have hdeg6 : p6.natDegree = 6 := by change (X ^ 6 + X ^ 3 + 1 : (F2)[X]).natDegree = 6; compute_degree!
  have hg9 : g.val ^ 9 = 1 := congrArg Subtype.val (hg ▸ pow_orderOf_eq_one g)
  have hg3_ne : g.val ^ 3 ≠ 1 := fun h1 => by
    have hd := orderOf_dvd_of_pow_eq_one (Subtype.ext h1 : g ^ 3 = 1); rw [hg] at hd; omega
  have hbez : X ^ 3 * (X ^ 3 + 1) + p6 = 1 := by
    change X ^ 3 * (X ^ 3 + 1) + (X ^ 6 + X ^ 3 + 1) = (1 : (F2)[X])
    ring_nf; simp [p2_zero]
  have hprod : p6 * (X ^ 3 + 1) = X ^ 9 + 1 := by
    change (X ^ 6 + X ^ 3 + 1) * (X ^ 3 + 1) = (X ^ 9 + 1 : (F2)[X])
    ring_nf; simp [p2_zero]
  have hvanish : ∀ x : V6, mEv g.val (X ^ 9 + 1) *ᵥ x = 0 := fun x => by
    rw [mEv_add, mEv_Xp, mEv_1, hg9, one_mulVec, v6_add_self]
  have hex : ∃ x : V6, mEv g.val (X ^ 3 + 1) *ᵥ x ≠ 0 := by
    by_contra h; push Not at h; apply hg3_ne; ext i j
    have hj := h (Pi.single j 1)
    rw [mEv_add, mEv_Xp, mEv_1, one_mulVec] at hj
    have he := congrFun (v6_add_eq_zero hj) i
    simpa [mulVec_single, Matrix.one_apply, Pi.single_apply] using he
  obtain ⟨x, hx⟩ := hex
  let u : V6 := mEv g.val (X ^ 3) *ᵥ (mEv g.val (X ^ 3 + 1) *ᵥ x)
  have hu_ne : u ≠ 0 := fun h0 => hx <| by
    have hinv : g.val ^ 6 *ᵥ u = 0 := by rw [h0, mulVec_zero]
    rw [show u = g.val ^ 3 *ᵥ (mEv g.val (X ^ 3 + 1) *ᵥ x) by rw [← mEv_Xp],
        mulVec_mulVec, ← pow_add, show 6 + 3 = 9 by decide, hg9, one_mulVec] at hinv
    exact hinv
  have hpu : mEv g.val p6 *ᵥ u = 0 := by
    change mEv g.val p6 *ᵥ (mEv g.val (X ^ 3) *ᵥ (mEv g.val (X ^ 3 + 1) *ᵥ x)) = 0
    rw [← mEv_mul, ← mEv_mul,
        show p6 * X ^ 3 * (X ^ 3 + 1) = X ^ 3 * (p6 * (X ^ 3 + 1)) by ring,
        hprod, mEv_mul, hvanish, mulVec_zero]
  have hli := linearIndep_krylov poly_zmod2_irred_6 hpu hu_ne
  have hspan : Submodule.span F2 (Set.range fun k : Fin p6.natDegree => (g.val ^ k.val) *ᵥ u) = ⊤ :=
    eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hdeg6, finrank_V6])
  have hvp6 : mEv g.val p6 *ᵥ v = 0 := by
    refine span_induction (p := fun y _ => mEv g.val p6 *ᵥ y = 0) ?_ (mulVec_zero _)
      (fun _ _ _ _ ha hb => by rw [mulVec_add, ha, hb, add_zero])
      (fun _ _ _ ha => by rw [mulVec_smul, ha, smul_zero]) (hspan ▸ mem_top : v ∈ _)
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [← mEv_Xp, ← mEv_mul, mul_comm p6, mEv_mul, hpu, mulVec_zero]
  have hv3 : mEv g.val (X ^ 3 + 1) *ᵥ v = 0 := by
    rw [mEv_add, mEv_Xp, mEv_1, one_mulVec,
        show g.val ^ 3 = (g ^ 3).val from (SubmonoidClass.coe_pow g 3).symm, hfix, v6_add_self]
  exact hv <| by
    calc v = mEv g.val 1 *ᵥ v := by simp [mEv_1]
      _ = mEv g.val (X ^ 3 * (X ^ 3 + 1) + p6) *ᵥ v := by rw [hbez]
      _ = mEv g.val (X ^ 3) *ᵥ (mEv g.val (X ^ 3 + 1) *ᵥ v) + mEv g.val p6 *ᵥ v := by
            rw [mEv_add, mEv_mul]
      _ = 0 := by rw [hv3, hvp6, mulVec_zero, add_zero]
lemma order7_no_fix {g : Sp6} (hg : orderOf g = 7) {v : V6} (hv : v ≠ 0) : g.val *ᵥ v ≠ v := by
  intro hfix
  set p1 : (F2)[X] := X + 1
  set p2 : (F2)[X] := X ^ 3 + X + 1
  set p3 : (F2)[X] := X ^ 3 + X ^ 2 + 1
  have hprod : p1 * p2 * p3 = X ^ 7 + 1 := by
    change (X + 1) * (X ^ 3 + X + 1) * (X ^ 3 + X ^ 2 + 1) = (X ^ 7 + 1 : (F2)[X])
    ring_nf; simp [p2_zero, p4_zero]
  have hstep : ∀ (h : Sp6), orderOf h = 7 → h.val *ᵥ v = v →
      (∃ u : V6, u ≠ 0 ∧ mEv h.val p2 *ᵥ u = 0) → False := by
    intro h _ hv_h ⟨u, hu0, hpu⟩
    have hu_eq : h.val ^ 3 *ᵥ u + h.val *ᵥ u + u = 0 := by
      simpa [p2, mEv_add, mEv_Xp, mEv_X, mEv_1, one_mulVec] using hpu
    have h3 : h.val ^ 3 *ᵥ u = h.val *ᵥ u + u := v6_add_eq_zero (by rwa [add_assoc] at hu_eq)
    have hm12 : h.val *ᵥ (h.val *ᵥ u) = h.val ^ 2 *ᵥ u := by rw [mulVec_mulVec, sq]
    have hm13 : h.val *ᵥ (h.val ^ 2 *ᵥ u) = h.val ^ 3 *ᵥ u := by rw [mulVec_mulVec, ← pow_succ']
    have ho02_01 : omega u (h.val ^ 2 *ᵥ u) = omega u (h.val *ᵥ u) := by
      have h1 := om_mv h u (h.val ^ 2 *ᵥ u)
      rw [hm13, h3, om_add_r, om_self, zero_add, om_symm (h.val *ᵥ u) u] at h1; exact h1.symm
    have ho12_01 : omega (h.val *ᵥ u) (h.val ^ 2 *ᵥ u) = omega u (h.val *ᵥ u) := by
      have := om_mv h u (h.val *ᵥ u); rwa [hm12] at this
    have ho01 : omega u (h.val *ᵥ u) = 0 := by
      have h1 := om_mv h (h.val *ᵥ u) (h.val ^ 2 *ᵥ u)
      rw [hm12, hm13, h3, om_add_r, om_symm (h.val ^ 2 *ᵥ u) (h.val *ᵥ u),
          ho12_01, om_symm (h.val ^ 2 *ᵥ u) u, ho02_01] at h1
      rwa [f2_add, eq_comm] at h1
    have ho02 : omega u (h.val ^ 2 *ᵥ u) = 0 := ho02_01.trans ho01
    have ho12 : omega (h.val *ᵥ u) (h.val ^ 2 *ᵥ u) = 0 := ho12_01.trans ho01
    have hvo1 : omega v (h.val *ᵥ u) = omega v u := by have := om_mv h v u; rwa [hv_h] at this
    have hvo2 : omega v (h.val ^ 2 *ᵥ u) = omega v u := by have := om_mv h v (h.val *ᵥ u); rwa [hv_h, hm12, hvo1] at this
    have hvo3 : omega v (h.val ^ 3 *ᵥ u) = omega v u := by have := om_mv h v (h.val ^ 2 *ᵥ u); rwa [hv_h, hm13, hvo2] at this
    have hvo0 : omega v u = 0 := by
      have h0 : omega v (h.val ^ 3 *ᵥ u + h.val *ᵥ u + u) = 0 := by rw [hu_eq, om_zero_r]
      rwa [om_add_r, om_add_r, hvo3, hvo1, f2_add, zero_add] at h0
    have hvo1' := hvo1.trans hvo0; have hvo2' := hvo2.trans hvo0
    let vecs3 : Fin 3 → V6 := fun k => (h.val ^ k.val) *ᵥ u
    have hdeg2 : p2.natDegree = 3 := by change (X ^ 3 + X + 1 : (F2)[X]).natDegree = 3; compute_degree!
    have hli3 : LinearIndependent F2 vecs3 :=
      (linearIndep_krylov poly_zmod2_irred_3a hpu hu0).comp (Fin.cast hdeg2.symm) (Fin.cast_injective _)
    let vecs4 : Fin 4 → V6 := Fin.cons v vecs3
    have hli4 : LinearIndependent F2 vecs4 := Fintype.linearIndependent_iff.mpr fun c hc => by
      rw [Fin.sum_univ_succ] at hc; simp only [vecs4, Fin.cons_zero, Fin.cons_succ] at hc
      set q : (F2)[X] := ∑ k : Fin 3, C (c k.succ) * X ^ k.val
      have hqeq : mEv h.val q *ᵥ u = ∑ k : Fin 3, c k.succ • vecs3 k := by
        rw [show mEv h.val q = ∑ k : Fin 3, c k.succ • h.val ^ k.val by
          simp [q, mEv, map_sum, map_mul, map_pow, Algebra.smul_def], sum_mulVec]; simp [smul_mulVec, vecs3]
      have hqv : mEv h.val (p1 * q) *ᵥ u = 0 := by
        have hp1c : mEv h.val p1 *ᵥ (c 0 • v + ∑ k : Fin 3, c k.succ • vecs3 k) = 0 := by rw [hc, mulVec_zero]
        have hkill : mEv h.val p1 *ᵥ v = 0 := by rw [mEv_add, mEv_X, mEv_1, one_mulVec, hv_h, v6_add_self]
        rwa [mulVec_add, mulVec_smul, hkill, smul_zero, zero_add, ← hqeq, ← mEv_mul] at hp1c
      have hbez21 : p2 + (X ^ 2 + X) * p1 = 1 := by
        change (X ^ 3 + X + 1) + (X ^ 2 + X) * (X + 1) = (1 : (F2)[X]); ring_nf; simp [p2_zero]
      have hqu0 : mEv h.val q *ᵥ u = 0 := by
        calc mEv h.val q *ᵥ u = mEv h.val (p2 + (X ^ 2 + X) * p1) *ᵥ (mEv h.val q *ᵥ u) := by
                rw [hbez21, mEv_1, one_mulVec]
          _ = mEv h.val q *ᵥ (mEv h.val p2 *ᵥ u) + mEv h.val (X ^ 2 + X) *ᵥ (mEv h.val (p1 * q) *ᵥ u) := by
                rw [mEv_add, mEv_mul, ← mEv_mul h.val p2 q,
                    mul_comm p2 q, mEv_mul h.val q p2, mEv_mul h.val p1 q]
          _ = 0 := by rw [hpu, hqv, mulVec_zero, mulVec_zero, add_zero]
      have hq0 : q = 0 := by
        by_contra hne
        have hqd : q.natDegree < (X ^ 3 + X + 1 : (F2)[X]).natDegree := by
          rw [show (X ^ 3 + X + 1 : (F2)[X]).natDegree = 3 by compute_degree!]
          exact (natDegree_sum_le _ _).trans_lt <| (Finset.sup_lt_iff (by decide)).mpr fun k _ =>
            (natDegree_C_mul_X_pow_le _ _).trans_lt k.isLt
        exact matEval_ne_zero_of_irred poly_zmod2_irred_3a hpu hu0 hne hqd hqu0
      have hcsucc : ∀ k : Fin 3, c k.succ = 0 := fun k => by
        have hk := congrArg (fun f : (F2)[X] => f.coeff k.val) hq0
        rw [finsetSum_coeff, coeff_zero,
            sum_eq_single k (fun j _ hjk => by simp [show k.val ≠ j.val from fun e => hjk (Fin.ext e.symm)]) (by simp)] at hk
        simpa [coeff_C_mul_X_pow] using hk
      have hc0 : c 0 = 0 := by
        simp only [hcsucc, zero_smul, sum_const_zero, add_zero] at hc
        by_contra hne; rw [f2_one hne, one_smul] at hc; exact hv hc
      exact Fin.cases hc0 hcsucc
    let U := Submodule.span F2 (Set.range vecs3)
    let W := Submodule.span F2 (Set.range vecs4)
    have hUW : U ≤ orth W := fun x hx y hy => om_span0 (by
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · fin_cases i <;> simp [vecs3, vecs4, om_symm _ v, hvo0, hvo1', hvo2']
      · rw [show vecs4 j'.succ = vecs3 j' from rfl]
        fin_cases i <;> fin_cases j' <;>
          simp [vecs3, om_self, ho01, ho02, ho12, om_symm (h.val *ᵥ u) u,
            om_symm (h.val ^ 2 *ᵥ u) u, om_symm (h.val ^ 2 *ᵥ u) (h.val *ᵥ u)]) x hx y hy
    have hle : 3 ≤ Module.finrank F2 (orth W) := by
      have := finrank_mono hUW
      rwa [finrank_span_eq_card hli3, Fintype.card_fin] at this
    have hdimW : Module.finrank F2 W = 4 := by
      rw [finrank_span_eq_card hli4, Fintype.card_fin]
    have := dim_orth W; omega
  have hg7 : g.val ^ 7 = 1 := congrArg Subtype.val (hg ▸ pow_orderOf_eq_one g)
  have hg_ne1 : g.val ≠ 1 := fun h => by
    have : g = 1 := Subtype.ext h; rw [this, orderOf_one] at hg; omega
  have hex : ∃ x : V6, mEv g.val p1 *ᵥ x ≠ 0 := by
    by_contra h; push Not at h; apply hg_ne1; ext i j
    have hj := h (Pi.single j 1)
    rw [mEv_add, mEv_X, mEv_1, one_mulVec] at hj
    have he := congrFun (v6_add_eq_zero hj) i
    simpa [mulVec_single, Matrix.one_apply, Pi.single_apply] using he
  obtain ⟨x, hx⟩ := hex
  let y : V6 := mEv g.val p1 *ᵥ x
  have hpy : mEv g.val p2 *ᵥ (mEv g.val p3 *ᵥ y) = 0 := by
    rw [← mEv_mul, ← mEv_mul,
        show p2 * p3 * p1 = p1 * p2 * p3 by ring, hprod,
        mEv_add, mEv_Xp, mEv_1, hg7, one_mulVec, v6_add_self]
  by_cases h3y : mEv g.val p3 *ᵥ y = 0
  · refine hstep g⁻¹ (by rw [orderOf_inv, hg])
      (by have := congrArg (fun w => g⁻¹.val *ᵥ w) hfix; rw [mv_inv] at this; exact this.symm)
      ⟨y, hx, ?_⟩
    have hg3 : g.val ^ 3 * g⁻¹.val ^ 3 = 1 := by
      rw [← SubmonoidClass.coe_pow, ← SubmonoidClass.coe_pow, ← Submonoid.coe_mul]
      exact congrArg Subtype.val (show g ^ 3 * g⁻¹ ^ 3 = 1 by simp [inv_pow])
    have hg2 : g.val ^ 3 * g⁻¹.val = g.val ^ 2 := by
      rw [← SubmonoidClass.coe_pow, ← Submonoid.coe_mul, ← SubmonoidClass.coe_pow]
      exact congrArg Subtype.val
        (show g ^ 3 * g⁻¹ = g ^ 2 by rw [show g ^ 3 = g ^ 2 * g by rw [pow_succ], mul_inv_cancel_right])
    have hinv3 : g⁻¹.val ^ 3 * g.val ^ 3 = 1 := by
      rw [← SubmonoidClass.coe_pow, ← SubmonoidClass.coe_pow, ← Submonoid.coe_mul]
      exact congrArg Subtype.val (show g⁻¹ ^ 3 * g ^ 3 = 1 by simp [inv_pow])
    have hmul : g.val ^ 3 *ᵥ (mEv g⁻¹.val p2 *ᵥ y) = mEv g.val p3 *ᵥ y := by
      have h1 : g.val ^ 3 *ᵥ (g⁻¹.val ^ 3 *ᵥ y) = y := by rw [mulVec_mulVec, hg3, one_mulVec]
      have h2 : g.val ^ 3 *ᵥ (g⁻¹.val *ᵥ y) = g.val ^ 2 *ᵥ y := by rw [mulVec_mulVec, hg2]
      rw [mEv_add, mEv_add, mEv_Xp, mEv_X, mEv_1, one_mulVec,
          mulVec_add, mulVec_add, h1, h2,
          mEv_add, mEv_add, mEv_Xp, mEv_Xp, mEv_1, one_mulVec]
      abel
    have := congrArg (fun w => g⁻¹.val ^ 3 *ᵥ w) (hmul.trans h3y)
    rw [mulVec_zero, mulVec_mulVec, hinv3, one_mulVec] at this
    exact this
  · exact hstep g hg hfix ⟨mEv g.val p3 *ᵥ y, h3y, hpy⟩
lemma p4_natDegree : (p4 : (F2)[X]).natDegree = 4 := by unfold p4; compute_degree!
lemma p1_natDegree : (X + 1 : (F2)[X]).natDegree = 1 := by compute_degree!
lemma krylov_poly_of_span {M : Matrix Ix Ix (F2)} {d : ℕ} (hd : 0 < d) {w y : V6}
    (hy : y ∈ Submodule.span F2 (Set.range fun k : Fin d => (M ^ k.val) *ᵥ w)) :
    ∃ q : (F2)[X], q.natDegree < d ∧ mEv M q *ᵥ w = y := by
  refine span_induction ?_ ⟨0, by simp [hd], by simp [mEv_0]⟩
    (fun _ _ _ _ ⟨q₁, hq₁, he₁⟩ ⟨q₂, hq₂, he₂⟩ =>
      ⟨q₁ + q₂, (natDegree_add_le _ _).trans_lt (max_lt hq₁ hq₂),
        by rw [mEv_add, he₁, he₂]⟩)
    (fun c _ _ ⟨q₁, hq₁, he₁⟩ =>
      ⟨C c * q₁, (natDegree_C_mul_le _ _).trans_lt hq₁,
        by rw [mEv_C, he₁]⟩) hy
  rintro _ ⟨k, rfl⟩; exact ⟨X ^ k.val, by rw [natDegree_X_pow]; exact k.isLt, by rw [mEv_Xp]⟩
lemma krylov_p4_eq_ker {M : Matrix Ix Ix (F2)} {u : V6}
    (huU : mEv M (p4) *ᵥ u = 0) (hu0 : u ≠ 0) :
    Submodule.span F2 (Set.range fun k : Fin 4 => (M ^ k.val) *ᵥ u) =
      LinearMap.ker (mEv M (p4)).mulVecLin := by
  have hdeg4 : p4.natDegree = 4 := p4_natDegree
  have hli : LinearIndependent F2 (fun k : Fin 4 => (M ^ k.val) *ᵥ u) :=
    (linearIndep_krylov poly_zmod2_irred_4 huU hu0).comp (Fin.cast hdeg4.symm) (Fin.cast_injective _)
  let Ku := Submodule.span F2 (Set.range fun k : Fin 4 => (M ^ k.val) *ᵥ u)
  let U := LinearMap.ker (mEv M p4).mulVecLin
  have hKu_le_U : Ku ≤ U := span_le.mpr <| by
    rintro _ ⟨k, rfl⟩; change mEv M p4 *ᵥ (M ^ k.val *ᵥ u) = 0
    rw [← mEv_Xp, ← mEv_mul, mul_comm p4, mEv_mul, huU, mulVec_zero]
  by_contra hne
  obtain ⟨v, hvU, hvnot⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hKu_le_U hne)
  have hv0 : v ≠ 0 := fun h0 => hvnot (h0 ▸ Ku.zero_mem)
  have hli2 : LinearIndependent F2 (fun k : Fin 4 => (M ^ k.val) *ᵥ v) :=
    (linearIndep_krylov poly_zmod2_irred_4 hvU hv0).comp (Fin.cast hdeg4.symm) (Fin.cast_injective _)
  let Kv := Submodule.span F2 (Set.range fun k : Fin 4 => (M ^ k.val) *ᵥ v)
  have hdisj : Disjoint Ku Kv := disjoint_def.mpr fun z hz1 hz2 => by
    by_contra hz0
    obtain ⟨q₁, _, hq₁z⟩ := krylov_poly_of_span (by decide) hz1
    obtain ⟨q₂, hq₂, hq₂z⟩ := krylov_poly_of_span (by decide) hz2
    have hq₂ne : q₂ ≠ 0 := fun h0 => hz0 (by rw [← hq₂z, h0, mEv_0, zero_mulVec])
    obtain ⟨a, b, hab⟩ := poly_zmod2_irred_4.coprime_iff_not_dvd.mpr fun hd => by
      have := natDegree_le_of_dvd hd hq₂ne; rw [p4_natDegree] at this; omega
    have hveq : v = mEv M (b * q₁) *ᵥ u := by
      calc v = mEv M (a * p4 + b * q₂) *ᵥ v := by rw [hab, mEv_1, one_mulVec]
        _ = mEv M a *ᵥ (mEv M p4 *ᵥ v) + mEv M b *ᵥ (mEv M q₂ *ᵥ v) := by
              rw [mEv_add, mEv_mul, mEv_mul]
        _ = mEv M (b * q₁) *ᵥ u := by
              rw [show mEv M p4 *ᵥ v = 0 from hvU, mulVec_zero, zero_add, hq₂z, ← hq₁z, ← mEv_mul]
    have hKu_mul : ∀ y ∈ Ku, M *ᵥ y ∈ Ku := fun y hy => by
      refine span_induction ?_ (by rw [mulVec_zero]; exact Ku.zero_mem)
        (fun _ _ _ _ h₁ h₂ => by rw [mulVec_add]; exact Ku.add_mem h₁ h₂)
        (fun _ _ _ h₁ => by rw [mulVec_smul]; exact Ku.smul_mem _ h₁) hy
      rintro _ ⟨k, rfl⟩; rw [mulVec_mulVec, ← pow_succ']
      by_cases hk : k.val + 1 < 4
      · exact subset_span ⟨⟨k.val + 1, hk⟩, rfl⟩
      · have hk3 : k.val = 3 := by omega
        rw [hk3]
        have hp4u : M ^ 4 *ᵥ u = M ^ 3 *ᵥ u + M ^ 2 *ᵥ u + M *ᵥ u + u := v6_add_eq_zero <| by
          have e : mEv M p4 *ᵥ u = 0 := huU
          simp only [p4, mEv_add, mEv_Xp, mEv_X, mEv_1, one_mulVec] at e
          simpa [add_assoc] using e
        rw [hp4u]
        have hm : ∀ m : ℕ, m < 4 → M ^ m *ᵥ u ∈ Ku := fun m hm => subset_span ⟨⟨m, hm⟩, rfl⟩
        exact Ku.add_mem (Ku.add_mem (Ku.add_mem (hm 3 (by decide)) (hm 2 (by decide)))
          (by simpa using hm 1 (by decide))) (by simpa using hm 0 (by decide))
    have hpow_in : ∀ n : ℕ, M ^ n *ᵥ u ∈ Ku := fun n => by
      induction n with
      | zero => simpa using (subset_span ⟨⟨0, by decide⟩, rfl⟩ : (M ^ 0) *ᵥ u ∈ Ku)
      | succ n ih => rw [pow_succ', ← mulVec_mulVec]; exact hKu_mul _ ih
    exact hvnot <| hveq ▸ Polynomial.induction_on' (b * q₁)
      (fun _ _ h₁ h₂ => by rw [mEv_add]; exact Ku.add_mem h₁ h₂)
      (fun n c => by
        rw [show mEv M (monomial n c) = c • M ^ n by simp [mEv, aeval_monomial, Algebra.smul_def], smul_mulVec]
        exact Ku.smul_mem c (hpow_in n))
  have hsup := finrank_sup_add_finrank_inf_eq Ku Kv
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_eq_card hli, finrank_span_eq_card hli2, Fintype.card_fin] at hsup
  have := finrank_V6 ▸ finrank_le (Ku ⊔ Kv); omega
lemma comm_matEval {T H : Matrix Ix Ix (F2)} (hcomm : T * H = H * T) (p : (F2)[X]) (v : V6) :
    T *ᵥ (mEv H p *ᵥ v) = mEv H p *ᵥ (T *ᵥ v) := by
  have hpow : ∀ n : ℕ, T * H ^ n = H ^ n * T := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc]
  have hmat : T * mEv H p = mEv H p * T := Polynomial.induction_on' p
    (fun a b ha hb => by
      rw [show mEv H (a + b) = mEv H a + mEv H b from map_add _ a b, Matrix.mul_add, Matrix.add_mul, ha, hb])
    (fun n c => by
      rw [show mEv H (monomial n c) = c • H ^ n by simp [mEv, aeval_monomial, Algebra.smul_def],
          Matrix.mul_smul, Matrix.smul_mul, hpow])
  rw [mulVec_mulVec, hmat, ← mulVec_mulVec]
lemma order10_id_on_U {h t : Sp6} (ht2 : t * t = 1) (hht : t * h = h * t) {u : V6}
    (huU : mEv h.val (p4) *ᵥ u = 0) (hu0 : u ≠ 0) :
    ∀ x ∈ LinearMap.ker (mEv h.val (p4)).mulVecLin, t.val *ᵥ x = x := by
  have hKu := krylov_p4_eq_ker huU hu0
  have hcomm : t.val * h.val = h.val * t.val := congrArg Subtype.val hht
  have htU : t.val *ᵥ u ∈ Submodule.span F2 (Set.range fun k : Fin 4 => (h.val ^ k.val) *ᵥ u) := by
    rw [hKu]; change mEv h.val p4 *ᵥ (t.val *ᵥ u) = 0
    rw [← comm_matEval hcomm, show mEv h.val p4 *ᵥ u = 0 from huU, mulVec_zero]
  obtain ⟨q, hqd, hqu⟩ := krylov_poly_of_span (by decide) htU
  have ht_u : t.val *ᵥ u = u := by
    have hq2 : mEv h.val ((q + 1) * (q + 1)) *ᵥ u = 0 := by
      have hsq : (q + 1) * (q + 1) = q * q + 1 := by ring_nf; simp [p2_zero]
      rw [hsq, mEv_add, mEv_mul, hqu, ← comm_matEval hcomm, hqu,
          ← mul_mv, ht2, mEv_1, OneMemClass.coe_one, one_mulVec, v6_add_self]
    have hq1_0 : mEv h.val (q + 1) *ᵥ u = 0 := by
      by_contra hne
      have hd1 : (q + 1).natDegree < p4.natDegree := by
        rw [p4_natDegree]; have := natDegree_add_le q 1; simp only [natDegree_one] at this; omega
      exact matEval_ne_zero_of_irred poly_zmod2_irred_4
        (by rw [← mEv_mul, mul_comm p4, mEv_mul, show mEv h.val p4 *ᵥ u = 0 from huU, mulVec_zero])
        hne (fun h0 => hne (by rw [h0, mEv_0, zero_mulVec])) hd1
        (by rw [← mEv_mul]; exact hq2)
    rw [mEv_add, mEv_1, one_mulVec, hqu] at hq1_0
    exact v6_add_eq_zero hq1_0
  intro x hx; rw [← hKu] at hx
  refine span_induction (p := fun y _ => t.val *ᵥ y = y) ?_ (mulVec_zero _)
    (fun _ _ _ _ ha hb => by rw [mulVec_add, ha, hb])
    (fun _ _ _ ha => by rw [mulVec_smul, ha]) hx
  rintro _ ⟨k, rfl⟩; dsimp only; rw [← mEv_Xp, comm_matEval hcomm, ht_u]
lemma order10_transv_from_WU {h t : Sp6} (ht2 : t * t = 1) (ht_ne1 : t ≠ 1) (hht : t * h = h * t)
    {W U : SubV} (hWdef : W = LinearMap.ker (mEv h.val (X + 1)).mulVecLin)
    (hUdef : U = LinearMap.ker (mEv h.val (p4)).mulVecLin)
    (hWU_sup : W ⊔ U = ⊤) (hdimW : Module.finrank F2 W = 2)
    (ht_on_U : ∀ x ∈ U, t.val *ᵥ x = x) : ∃ e : V6, e ≠ 0 ∧ t = transv e := by
  have hcomm : t.val * h.val = h.val * t.val := congrArg Subtype.val hht
  obtain ⟨w₀, hw₀W, htw₀⟩ : ∃ w₀ ∈ W, t.val *ᵥ w₀ ≠ w₀ := by
    by_contra hnone; push Not at hnone; exact ht_ne1 <| sp6_ext fun v => by
      obtain ⟨w, hw, x, hx, rfl⟩ := mem_sup.mp (hWU_sup ▸ mem_top : v ∈ W ⊔ U)
      rw [mulVec_add, hnone w hw, ht_on_U x hx, OneMemClass.coe_one, one_mulVec]
  let e : V6 := t.val *ᵥ w₀ + w₀
  have he0 : e ≠ 0 := fun h0 => htw₀ (v6_add_eq_zero h0)
  have hw₀0 : mEv h.val (X + 1) *ᵥ w₀ = 0 := by rw [hWdef] at hw₀W; exact hw₀W
  have heW : e ∈ W := W.add_mem (by
    rw [hWdef]; change mEv h.val (X + 1) *ᵥ (t.val *ᵥ w₀) = 0
    rw [← comm_matEval hcomm, hw₀0, mulVec_zero]) hw₀W
  have hte : t.val *ᵥ e = e := by
    simp only [e, mulVec_add, ← mul_mv, ht2, OneMemClass.coe_one, one_mulVec]; exact add_comm _ _
  have hli_ew : LinearIndependent F2 ![e, w₀] := Fintype.linearIndependent_iff.mpr fun c hc => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1; rw [f2_one h1, one_smul] at hc
      have hweq : w₀ = c 0 • e := v6_add_eq_zero (by rwa [add_comm] at hc)
      exact htw₀ (by rw [hweq, mulVec_smul, hte])
    have hc0 : c 0 = 0 := by
      rw [hc1, zero_smul, add_zero] at hc
      by_contra h0; rw [f2_one h0, one_smul] at hc; exact he0 hc
    intro j; fin_cases j <;> assumption
  have hW_span : Submodule.span F2 (Set.range ![e, w₀]) = W :=
    eq_of_le_of_finrank_eq
      (span_le.mpr (by rintro _ ⟨j, rfl⟩; fin_cases j <;> assumption))
      (by rw [finrank_span_eq_card hli_ew, Fintype.card_fin, hdimW])
  have ho_eU : ∀ x ∈ U, omega e x = 0 := by
    have he0' : mEv h.val (X + 1) *ᵥ e = 0 := by rw [hWdef] at heW; exact heW
    have hhe : h.val *ᵥ e = e := v6_add_eq_zero (by
      simpa [mEv_add, mEv_X, mEv_1, one_mulVec] using he0')
    intro x hx
    have hpow : ∀ n : ℕ, omega e (h.val ^ n *ᵥ x) = omega e x := fun n => by
      induction n with
      | zero => simp
      | succ n ih => have := om_mv h e (h.val ^ n *ᵥ x); rw [hhe, mulVec_mulVec, ← pow_succ'] at this; exact this.trans ih
    have hpow1 : omega e (h.val *ᵥ x) = omega e x := by simpa using hpow 1
    have hx0 : mEv h.val (p4) *ᵥ x = 0 := by rw [hUdef] at hx; exact hx
    have h0 : omega e (mEv h.val (p4) *ᵥ x) = 0 := by rw [hx0, om_zero_r]
    simp only [mEv_add, mEv_Xp, mEv_X, mEv_1, one_mulVec, om_add_r, hpow, hpow1] at h0
    have h5 : ∀ a : F2, a + a + a + a + a = a := by decide
    rwa [h5] at h0
  have ho_ew : omega e w₀ = 1 := by
    by_contra hne
    have h0 : omega e w₀ = 0 := (f2_cases _).resolve_right hne
    exact he0 <| om_nd fun v => by
      obtain ⟨w, hw, x, hx, rfl⟩ := mem_sup.mp (hWU_sup ▸ mem_top : v ∈ W ⊔ U)
      rw [om_add_r, ho_eU x hx, add_zero]
      refine span_induction (p := fun y _ => omega e y = 0) ?_ (om_zero_r e)
        (fun _ _ _ _ ha hb => by rw [om_add_r, ha, hb, add_zero])
        (fun _ _ _ ha => by rw [om_smul_r, ha, mul_zero]) (hW_span.symm ▸ hw)
      rintro _ ⟨j, rfl⟩; fin_cases j <;> [exact om_self e; exact h0]
  refine ⟨e, he0, sp6_ext fun v => ?_⟩
  obtain ⟨w, hw, x, hx, rfl⟩ := mem_sup.mp (hWU_sup ▸ mem_top : v ∈ W ⊔ U)
  rw [mulVec_add, ht_on_U x hx, transv_mulVec, om_add_l, om_symm x e, ho_eU x hx, add_zero]
  suffices t.val *ᵥ w = w + omega w e • e by rw [this]; abel
  refine span_induction (p := fun y _ => t.val *ᵥ y = y + omega y e • e) ?_
    (by simp [om_zero_l])
    (fun _ _ _ _ ha hb => by rw [mulVec_add, ha, hb, om_add_l, add_smul]; abel)
    (fun _ _ _ ha => by rw [mulVec_smul, ha, om_smul_l, smul_add, smul_smul]) (hW_span.symm ▸ hw)
  rintro _ ⟨j, rfl⟩; fin_cases j
  · dsimp only [Matrix.cons_val_zero]; simp [hte, om_self]
  · change t.val *ᵥ w₀ = w₀ + omega w₀ e • e; rw [om_symm w₀ e, ho_ew, one_smul]
    simp only [e, add_comm (t.val *ᵥ w₀) w₀, ← add_assoc, v6_add_self, zero_add]
lemma order10_exists_transv {g : Sp6} (hg : orderOf g = 10) :
    ∃ e : V6, e ≠ 0 ∧ g ^ 5 = transv e := by
  let h : Sp6 := g ^ 2; let t : Sp6 := g ^ 5
  have hg10 : g ^ 10 = 1 := hg ▸ pow_orderOf_eq_one g
  have hh5 : h ^ 5 = 1 := by change (g ^ 2) ^ 5 = 1; rw [← pow_mul]; exact hg10
  have hh_ne1 : h ≠ 1 := fun h1 => by have := orderOf_dvd_of_pow_eq_one h1; rw [hg] at this; omega
  have ht2 : t * t = 1 := by change g ^ 5 * g ^ 5 = 1; rw [← pow_add]; exact hg10
  have ht_ne1 : t ≠ 1 := fun h1 => by have := orderOf_dvd_of_pow_eq_one h1; rw [hg] at this; omega
  have hht : t * h = h * t := by change g ^ 5 * g ^ 2 = g ^ 2 * g ^ 5; rw [← pow_add, ← pow_add]
  set p1 : (F2)[X] := X + 1
  have hprod : p1 * p4 = X ^ 5 + 1 := by
    change (X + 1) * (p4) = (X ^ 5 + 1 : (F2)[X])
    ring_nf; simp [p2_zero]
  have hbez : p4 + p1 * (X ^ 3 + X) = 1 := by
    change (p4) + (X + 1) * (X ^ 3 + X) = (1 : (F2)[X])
    ring_nf; simp [p2_zero]
  let W := LinearMap.ker (mEv h.val p1).mulVecLin
  let U := LinearMap.ker (mEv h.val p4).mulVecLin
  have hWU_disj : Disjoint W U := disjoint_def.mpr fun x hxW hxU => by
    calc x = mEv h.val (p4 + (X ^ 3 + X) * p1) *ᵥ x := by
            rw [mul_comm (X ^ 3 + X) p1, hbez, mEv_1, one_mulVec]
      _ = mEv h.val p4 *ᵥ x + mEv h.val (X ^ 3 + X) *ᵥ (mEv h.val p1 *ᵥ x) := by
            rw [mEv_add, mEv_mul]
      _ = 0 := by rw [show mEv h.val p4 *ᵥ x = 0 from hxU, show mEv h.val p1 *ᵥ x = 0 from hxW, mulVec_zero, add_zero]
  have hWU_sup : W ⊔ U = ⊤ := eq_top_iff.mpr fun x _ => by
    have hh5m : h.val ^ 5 = 1 := congrArg Subtype.val hh5
    have hmW : mEv h.val p4 *ᵥ x ∈ W := by
      change mEv h.val p1 *ᵥ (mEv h.val p4 *ᵥ x) = 0
      rw [← mEv_mul, hprod, mEv_add, mEv_Xp, mEv_1, hh5m, one_mulVec, v6_add_self]
    have hmU : mEv h.val p1 *ᵥ (mEv h.val (X ^ 3 + X) *ᵥ x) ∈ U := by
      change mEv h.val p4 *ᵥ (mEv h.val p1 *ᵥ (mEv h.val (X ^ 3 + X) *ᵥ x)) = 0
      rw [← mEv_mul, mul_comm p4 p1, hprod, mEv_add, mEv_Xp, mEv_1, hh5m, one_mulVec, v6_add_self]
    have hs : mEv h.val p4 *ᵥ x + mEv h.val p1 *ᵥ (mEv h.val (X ^ 3 + X) *ᵥ x) = x := by
      rw [← mEv_mul, ← mEv_add, hbez, mEv_1, one_mulVec]
    rw [← hs]; exact add_mem_sup hmW hmU
  obtain ⟨u, huU, hu0⟩ : ∃ u ∈ U, u ≠ 0 := by
    by_contra hnone; push Not at hnone
    have hUbot : U = ⊥ := eq_bot_iff.mpr hnone
    exact hh_ne1 <| sp6_ext fun v => by
      have hvW : mEv h.val p1 *ᵥ v = 0 :=
        show v ∈ W by simpa [hUbot] using (hWU_sup ▸ mem_top : v ∈ W ⊔ U)
      rw [mEv_add, mEv_X, mEv_1, one_mulVec] at hvW
      rw [OneMemClass.coe_one, one_mulVec]; exact v6_add_eq_zero hvW
  have hliU : LinearIndependent F2 (fun k : Fin 4 => (h.val ^ k.val) *ᵥ u) :=
    (linearIndep_krylov poly_zmod2_irred_4 huU hu0).comp (Fin.cast p4_natDegree.symm) (Fin.cast_injective _)
  have hKuU : Submodule.span F2 (Set.range fun k : Fin 4 => (h.val ^ k.val) *ᵥ u) = U :=
    krylov_p4_eq_ker huU hu0
  have hdimU : Module.finrank F2 U = 4 := by
    rw [← hKuU, finrank_span_eq_card hliU, Fintype.card_fin]
  have hdimW : Module.finrank F2 W = 2 := by
    have := finrank_sup_add_finrank_inf_eq W U
    rw [hWU_sup, finrank_top, hWU_disj.eq_bot, finrank_bot, add_zero, finrank_V6, hdimU] at this; omega
  exact order10_transv_from_WU ht2 ht_ne1 hht rfl rfl hWU_sup hdimW (order10_id_on_U ht2 hht huU hu0)
theorem sp6f2_eq_top_of_orders (H : Subgroup Sp6)
    (h9 : ∃ g ∈ H, orderOf g = 9)
    (h10 : ∃ g ∈ H, orderOf g = 10)
    (h7 : ∃ g ∈ H, orderOf g = 7) : H = ⊤ := by
  obtain ⟨g₉, hg₉, ho₉⟩ := h9
  obtain ⟨g₁₀, hg₁₀, ho₁₀⟩ := h10
  obtain ⟨g₇, hg₇, ho₇⟩ := h7
  have htrans : ∀ u v : V6, u ≠ 0 → v ≠ 0 → ∃ k ∈ H, k.val *ᵥ u = v := by
    intro u v hu hv
    classical
    let O : Finset V6 := Finset.univ.filter fun w => ∃ k ∈ H, k.val *ᵥ u = w
    have hO_sub : O ⊆ Finset.univ.erase 0 := fun w hw => by
      obtain ⟨k, _, rfl⟩ := (mem_filter.mp hw).2
      exact mem_erase.mpr ⟨mv_ne k hu, mem_univ _⟩
    have hO_ne : O.Nonempty := ⟨u, mem_filter.mpr ⟨mem_univ _, 1, H.one_mem, by simp⟩⟩
    have hdvd_card : ∀ (g : Sp6) (d : ℕ), g ∈ H → 0 < d → g ^ d = 1 →
        (∀ w ∈ O, ∀ r : ℕ, 0 < r → r < d → (g ^ r).val *ᵥ w ≠ w) → d ∣ O.card := by
      intro g d hg hdpos hgd hfree
      let orb (w : V6) : Finset V6 := (Finset.range d).image fun r => (g ^ r).val *ᵥ w
      have horb_sub : ∀ w ∈ O, orb w ⊆ O := fun w hw z hz => by
        obtain ⟨r, _, rfl⟩ := mem_image.mp hz
        obtain ⟨k, hk, rfl⟩ := (mem_filter.mp hw).2
        exact mem_filter.mpr ⟨mem_univ _, g ^ r * k, H.mul_mem (H.pow_mem hg r) hk,
          mul_mv _ _ _⟩
      have horb_card : ∀ w ∈ O, (orb w).card = d := fun w hw => by
        rw [card_image_of_injOn]
        · exact card_range d
        · intro r₁ hr₁ r₂ hr₂ heq
          dsimp only at heq
          simp only [mem_coe, mem_range] at hr₁ hr₂
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · exact hfree _ (horb_sub w hw (mem_image.mpr ⟨r₁, mem_range.mpr hr₁, rfl⟩))
              (r₂ - r₁) (by omega) (by omega) (by rw [← mul_mv, ← pow_add, Nat.sub_add_cancel hlt.le, heq])
          · exact hfree _ (horb_sub w hw (mem_image.mpr ⟨r₂, mem_range.mpr hr₂, rfl⟩))
              (r₁ - r₂) (by omega) (by omega) (by rw [← mul_mv, ← pow_add, Nat.sub_add_cancel hgt.le, ← heq])
      have hpow_mod : ∀ m : ℕ, g ^ (m % d) = g ^ m := fun m => by
        conv_rhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hgd, one_pow, one_mul]
      have hrel : ∀ (a b : V6) (r₁ r₂ : ℕ), (g ^ r₁).val *ᵥ a = (g ^ r₂).val *ᵥ b → orb a ⊆ orb b := by
        intro a b r₁ r₂ hab y hy
        obtain ⟨s, _, rfl⟩ := mem_image.mp hy
        refine mem_image.mpr ⟨(s + (d - r₁ % d) + r₂) % d, mem_range.mpr (Nat.mod_lt _ hdpos), ?_⟩
        rw [hpow_mod, pow_add, mul_mv, ← hab, ← mul_mv, ← hpow_mod r₁, ← pow_add,
            add_assoc, Nat.sub_add_cancel (Nat.mod_lt r₁ hdpos).le, pow_add, hgd, mul_one]
      let orbs := O.image orb
      have hOeq : O = orbs.biUnion id := by
        ext z; simp only [orbs, mem_biUnion, mem_image, id_eq]
        exact ⟨fun hz => ⟨orb z, ⟨z, hz, rfl⟩, mem_image.mpr ⟨0, mem_range.mpr hdpos, by simp⟩⟩,
          fun ⟨_, ⟨w, hw, rfl⟩, hz⟩ => horb_sub w hw hz⟩
      rw [hOeq, card_biUnion]
      · exact dvd_sum fun S hS => by
          obtain ⟨w, hw, rfl⟩ := mem_image.mp hS; dsimp only [id_eq]; rw [horb_card w hw]
      · intro S₁ hS₁ S₂ hS₂ hne
        obtain ⟨w₁, _, rfl⟩ := mem_image.mp hS₁
        obtain ⟨w₂, _, rfl⟩ := mem_image.mp hS₂
        by_contra hnd; obtain ⟨z, hz₁, hz₂⟩ := not_disjoint_iff.mp hnd
        obtain ⟨r₁, _, rfl⟩ := mem_image.mp hz₁
        obtain ⟨r₂, _, heq⟩ := mem_image.mp hz₂
        exact hne (Subset.antisymm (hrel w₁ w₂ r₁ r₂ heq.symm) (hrel w₂ w₁ r₂ r₁ heq))
    have hpow_mod : ∀ (g : Sp6) (d m : ℕ), g ^ d = 1 → g ^ (m % d) = g ^ m := fun g d m hgd => by
      conv_rhs => rw [← Nat.div_add_mod m d, pow_add, pow_mul, hgd, one_pow, one_mul]
    have hpow_fix : ∀ (g : Sp6) (w : V6) (r m : ℕ), (g ^ r).val *ᵥ w = w → (g ^ (r * m)).val *ᵥ w = w :=
      fun g w r m hfix => by induction m with | zero => simp | succ m ih => rw [Nat.mul_succ, pow_add, mul_mv, hfix, ih]
    have h9dvd : 9 ∣ O.card := hdvd_card g₉ 9 hg₉ (by decide) (by rw [← ho₉]; exact pow_orderOf_eq_one g₉)
      fun w hw r hr0 hr9 hfix => by
        have hw0 : w ≠ 0 := (mem_erase.mp (hO_sub hw)).1
        have hg9 : g₉ ^ 9 = 1 := by rw [← ho₉]; exact pow_orderOf_eq_one g₉
        have ⟨m, hm⟩ : ∃ m : ℕ, (r * m) % 9 = 3 ∨ (r * m) % 9 = 6 := by
          interval_cases r <;> (first | exact ⟨1, Or.inl (by decide)⟩ | exact ⟨1, Or.inr (by decide)⟩ | exact ⟨3, Or.inl (by decide)⟩ | exact ⟨3, Or.inr (by decide)⟩)
        have hfm := hpow_fix g₉ w r m hfix; rw [← hpow_mod g₉ 9 _ hg9] at hfm
        rcases hm with hm3 | hm6
        · rw [hm3] at hfm; exact order9_pow3_no_fix ho₉ hw0 hfm
        · rw [hm6] at hfm
          have := congrArg (fun x => (g₉ ^ 3).val *ᵥ x) hfm
          rw [← mul_mv, ← pow_add, show 3 + 6 = 9 by decide, hg9] at this
          exact order9_pow3_no_fix ho₉ hw0 (by simpa using this.symm)
    have h7dvd : 7 ∣ O.card := hdvd_card g₇ 7 hg₇ (by decide) (by rw [← ho₇]; exact pow_orderOf_eq_one g₇)
      fun w hw r hr0 hr7 hfix => by
        have hw0 : w ≠ 0 := (mem_erase.mp (hO_sub hw)).1
        have hg7 : g₇ ^ 7 = 1 := by rw [← ho₇]; exact pow_orderOf_eq_one g₇
        obtain ⟨m, hm⟩ : ∃ m : ℕ, (r * m) % 7 = 1 := by
          interval_cases r <;> (first | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩ | exact ⟨4, by decide⟩ | exact ⟨5, by decide⟩ | exact ⟨6, by decide⟩)
        have hfm := hpow_fix g₇ w r m hfix; rw [← hpow_mod g₇ 7 _ hg7, hm, pow_one] at hfm
        exact order7_no_fix ho₇ hw0 hfm
    have h63dvd : 63 ∣ O.card := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h9dvd h7dvd
    have hge63 : 63 ≤ O.card := Nat.le_of_dvd hO_ne.card_pos h63dvd
    have hOeq : O = Finset.univ.erase 0 := Finset.eq_of_subset_of_card_le hO_sub (by
      rw [card_erase_of_mem (mem_univ _), card_univ, card_V6]; omega)
    have hvO : v ∈ O := hOeq ▸ mem_erase.mpr ⟨hv, mem_univ _⟩
    exact (mem_filter.mp hvO).2
  obtain ⟨e, he0, hte⟩ := order10_exists_transv ho₁₀
  have htH : transv e ∈ H := hte ▸ H.pow_mem hg₁₀ 5
  have hT_le : tGrp ⊤ ≤ H := by
    rw [tGrp, Subgroup.closure_le]; rintro _ ⟨w, _, hw0, rfl⟩
    obtain ⟨k, hk, hkw⟩ := htrans e w he0 hw0
    rw [← hkw, ← conj_transv]; exact H.mul_mem (H.mul_mem hk htH) (H.inv_mem hk)
  exact top_unique (closure_transv_eq_top ▸ hT_le)

/-! ### 4. Involution conjugacy classes in `Sp₆(𝔽₂)` -/
def IsTotIso (W : SubV) : Prop := W ≤ orth W
lemma isTotIso_range_involution {A : Sp6} (hA2 : A * A = 1) :
    IsTotIso (LinearMap.range (A.val + 1).mulVecLin) := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
  have hu : (A.val + 1).mulVecLin u = A.val *ᵥ u + u := by
    change (A.val + 1) *ᵥ u = _; rw [add_mulVec, one_mulVec]
  have hv : (A.val + 1).mulVecLin v = A.val *ᵥ v + v := by
    change (A.val + 1) *ᵥ v = _; rw [add_mulVec, one_mulVec]
  rw [hu, hv]
  have hAA : A.val *ᵥ (A.val *ᵥ u) = u := by
    have h1 : (A * A).val *ᵥ u = (1 : Sp6).val *ᵥ u := congrArg (fun M : Sp6 => M.val *ᵥ u) hA2
    rw [mul_mv, OneMemClass.coe_one, one_mulVec] at h1; exact h1
  have h1 : omega (A.val *ᵥ u) v = omega u (A.val *ᵥ v) := by
    have h2 := om_mv A (A.val *ᵥ u) v
    rw [hAA] at h2; exact h2.symm
  rw [om_add_l, om_add_r, om_add_r, om_mv, h1]
  ring_nf; rw [show (2 : F2) = 0 by decide]; simp
lemma eq_transv_of_involution_finrank_one {A : Sp6} (hA2 : A * A = 1) (hA1 : A ≠ 1)
    (hr : Module.finrank F2 (LinearMap.range (A.val + 1).mulVecLin) = 1) :
    ∃ w : V6, w ≠ 0 ∧ A = transv w := by
  let R := LinearMap.range (A.val + 1).mulVecLin
  have hR_ne : R ≠ ⊥ := fun hb => by
    have h0 : Module.finrank F2 R = 0 := by rw [hb, finrank_bot]
    exact absurd (h0.symm.trans hr) (by decide)
  obtain ⟨w, hwR, hw0⟩ := exists_mem_ne_zero_of_ne_bot hR_ne
  have hspan_eq : Submodule.span F2 {w} = R :=
    eq_of_le_of_finrank_eq (span_le.mpr (Set.singleton_subset_iff.mpr hwR))
      (by rw [finrank_span_singleton hw0]; exact hr.symm)
  have hR_iso : IsTotIso R := isTotIso_range_involution hA2
  have hex_phi : ∀ v : V6, ∃ c : F2, c • w = (A.val + 1) *ᵥ v := fun v => by
    have hv : (A.val + 1) *ᵥ v ∈ Submodule.span F2 {w} := by
      rw [hspan_eq]; exact ⟨v, rfl⟩
    exact mem_span_singleton.mp hv
  choose φ hφ using hex_phi
  have hφ_eq_smul : ∀ (a b : F2), a • w = b • w → a = b := fun a b hab => by
    by_contra hne
    rcases f2_cases a with rfl | rfl <;> rcases f2_cases b with rfl | rfl
    · exact hne rfl
    · exact hw0 (by simpa using hab.symm)
    · exact hw0 (by simpa using hab)
    · exact hne rfl
  let φL : V6 →ₗ[F2] F2 :=
    { toFun := φ
      map_add' := fun u v => hφ_eq_smul _ _ (by rw [hφ, add_smul, hφ, hφ, mulVec_add])
      map_smul' := fun c v => hφ_eq_smul _ _ (by rw [hφ, RingHom.id_apply, smul_eq_mul, mul_smul, hφ, mulVec_smul]) }
  obtain ⟨u, hu⟩ := omegaDualMap_bijective.2 φL
  have hA_eq : ∀ v : V6, A.val *ᵥ v = v + omega v u • w := fun v => by
    have h1 : A.val *ᵥ v + v = omega v u • w := by
      have : φ v = omega v u := by rw [om_symm]; exact (congrArg (fun f => f v) hu).symm
      rw [← this, hφ v, add_mulVec, one_mulVec]
    rw [v6_eq_add_of_add_eq h1]
  have hu0 : u ≠ 0 := fun h0 => hA1 <| sp6_ext fun v => by
    rw [hA_eq v, h0, om_zero_r, zero_smul, add_zero, OneMemClass.coe_one, one_mulVec]
  obtain ⟨v₁, hv₁⟩ := exists_omega_eq_one hw0
  have heq_om : ∀ v₂ : V6, omega v₂ u = omega v₁ u * omega v₂ w := fun v₂ => by
    have h := om_mv A v₁ v₂
    rw [hA_eq v₁, hA_eq v₂, om_add_l, om_add_r, om_add_r,
        om_smul_l, om_smul_r, om_smul_r, om_smul_l,
        hR_iso hwR w hwR, mul_zero, mul_zero, add_zero] at h
    have hs : omega v₂ u * omega v₁ w + omega v₁ u * omega w v₂ = 0 :=
      add_left_cancel (a := omega v₁ v₂) (by simpa [add_assoc] using h)
    rw [om_symm v₁ w, hv₁, mul_one, om_symm w v₂] at hs
    exact f2_add0 hs
  have hc : omega v₁ u = 1 := f2_one fun h0 =>
    hu0 (om_nd fun v₂ => by rw [om_symm, heq_om v₂, h0, zero_mul])
  have huw : u = w := v6_add_eq_zero <| om_nd fun v₂ => by
    rw [om_add_l, om_symm u v₂, heq_om v₂, hc, one_mul, om_symm w v₂, f2_add]
  exact ⟨w, hw0, sp6_ext fun v => by rw [hA_eq v, huw, transv_mulVec]⟩
lemma extend_totIso_to_symp {k : ℕ} (u : Fin k → V6)
    (hli : LinearIndependent F2 u) (hiso : ∀ i j : Fin k, omega (u i) (u j) = 0) :
    ∃ v : Fin k → V6,
      (∀ i j : Fin k, omega (u i) (v j) = if i = j then 1 else 0) ∧
      (∀ i j : Fin k, omega (v i) (v j) = 0) := by
  have hsurj : ∀ b : Fin k → F2, ∃ x : V6, ∀ i : Fin k, omega (u i) x = b i := by
    let U := Submodule.span F2 (Set.range u)
    let bu := Module.Basis.span hli
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    intro b
    obtain ⟨x, hx⟩ := omegaDualMap_bijective.2 ((bu.constr (F2) b).comp (projectionOnto U U' hU'))
    refine ⟨x, fun i => ?_⟩
    rw [om_symm]
    have huU : u i ∈ U := subset_span ⟨i, rfl⟩
    have hxi := congrArg (fun g => g (u i)) hx
    change omega x (u i) = bu.constr (F2) b (projectionOnto U U' hU' (u i)) at hxi
    rw [projectionOnto_apply_left hU' ⟨u i, huU⟩, ← Module.Basis.span_apply hli i,
        Module.Basis.constr_basis] at hxi
    exact hxi
  choose v0 hv0 using fun j : Fin k => hsurj (Pi.single j 1)
  have hv0' : ∀ i j : Fin k, omega (u i) (v0 j) = if i = j then 1 else 0 := fun i j => by
    simpa [Pi.single_apply] using hv0 j i
  let v : Fin k → V6 := fun j =>
    v0 j + ∑ i : Fin k, if i.val < j.val then omega (v0 i) (v0 j) • u i else 0
  have hsum_orth : ∀ (w : V6) (f : Fin k → V6), omega w (∑ i : Fin k, f i) = ∑ i : Fin k, omega w (f i) :=
    fun w f => by change omegaDualMap w (∑ i, f i) = _; rw [map_sum]; rfl
  refine ⟨v, fun i j => ?_, fun i j => ?_⟩
  · rw [om_add_r, hv0', hsum_orth,
        sum_eq_zero fun l _ => by split_ifs <;> simp only [om_smul_r, om_zero_r, hiso, mul_zero],
        add_zero]
  · have hlt : ∀ a b : Fin k, a.val < b.val → omega (v a) (v b) = 0 := fun a b hab => by
      have ht1 : omega (v0 a) (∑ i : Fin k, if i.val < b.val then omega (v0 i) (v0 b) • u i else 0) =
          omega (v0 a) (v0 b) := by
        rw [hsum_orth, sum_eq_single a
          (fun i _ hia => by
            split_ifs
            · rw [om_smul_r, om_symm (v0 a), hv0', if_neg hia, mul_zero]
            · exact om_zero_r _)
          (by simp), if_pos hab, om_smul_r, om_symm (v0 a) (u a), hv0', if_pos rfl, mul_one]
      have ht2 : omega (∑ i : Fin k, if i.val < a.val then omega (v0 i) (v0 a) • u i else 0) (v0 b) = 0 := by
        rw [om_symm, hsum_orth]
        exact sum_eq_zero fun i _ => by
          split_ifs with hia
          · rw [om_smul_r, om_symm (v0 b), hv0', if_neg (show i ≠ b from fun h => by omega), mul_zero]
          · exact om_zero_r _
      have ht3 : omega (∑ i : Fin k, if i.val < a.val then omega (v0 i) (v0 a) • u i else 0)
          (∑ l : Fin k, if l.val < b.val then omega (v0 l) (v0 b) • u l else 0) = 0 := by
        rw [om_symm, hsum_orth]
        refine sum_eq_zero fun i _ => ?_
        split_ifs with hia
        · rw [om_smul_r, om_symm _ (u i), hsum_orth,
              sum_eq_zero fun l _ => by
                split_ifs
                · rw [om_smul_r, hiso, mul_zero]
                · exact om_zero_r _, mul_zero]
        · exact om_zero_r _
      simp only [v, om_add_l, om_add_r, ht1, ht2, ht3, add_zero, f2_add]
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact hlt i j h
    · rw [Fin.ext h, om_self]
    · rw [om_symm]; exact hlt j i h
lemma sp6_trans_totIso {k : ℕ} (hk : k ≤ 3) {W₁ W₂ : SubV}
    (h1 : IsTotIso W₁) (hd1 : Module.finrank F2 W₁ = k)
    (h2 : IsTotIso W₂) (hd2 : Module.finrank F2 W₂ = k) :
    ∃ g : Sp6, W₁.map g.val.mulVecLin = W₂ := by
  suffices ∀ W : SubV, IsTotIso W → Module.finrank F2 W = k →
      ∃ g : Sp6, W.map g.val.mulVecLin =
        Submodule.span F2 (Set.range fun i : Fin k => eVec ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) by
    obtain ⟨g₁, hg₁⟩ := this W₁ h1 hd1
    obtain ⟨g₂, hg₂⟩ := this W₂ h2 hd2
    refine ⟨g₂⁻¹ * g₁, ?_⟩
    ext v; simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx1 : g₁.val *ᵥ x ∈ W₂.map g₂.val.mulVecLin := by
        rw [hg₂, ← hg₁]; exact ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hyeq⟩ := hx1
      have : (g₂⁻¹ * g₁).val *ᵥ x = y := by
        rw [mul_mv, show g₁.val *ᵥ x = g₂.val *ᵥ y from hyeq.symm, mv_inv]
      exact this ▸ hy
    · intro hv
      have hgv : g₂.val *ᵥ v ∈ W₁.map g₁.val.mulVecLin := by
        rw [hg₁, ← hg₂]; exact ⟨v, hv, rfl⟩
      obtain ⟨x, hx, hxeq⟩ := hgv
      refine ⟨x, hx, ?_⟩
      rw [mul_mv, show g₁.val *ᵥ x = g₂.val *ᵥ v from hxeq, mv_inv]
  intro W hW hdW
  let b := (Module.finBasis (F2) W).reindex (finCongr hdW)
  let u : Fin k → V6 := fun i => (b i).1
  have hli : LinearIndependent F2 u := b.linearIndependent.map' W.subtype W.ker_subtype
  have hiso : ∀ i j : Fin k, omega (u i) (u j) = 0 := fun i j => hW (b i).2 (b j).1 (b j).2
  obtain ⟨v, huv, hvv⟩ := extend_totIso_to_symp u hli hiso
  have hstep : ∀ m : ℕ, m ≤ k → ∃ g : Sp6, ∀ i : Fin k, i.val < m →
      g.val *ᵥ u i = eVec ⟨i.val, by omega⟩ ∧ g.val *ᵥ v i = fVec ⟨i.val, by omega⟩ := fun m hm => by
    induction m with
    | zero => exact ⟨1, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ m ih =>
      obtain ⟨g, hg⟩ := ih (by omega)
      let idx : Fin k := ⟨m, by omega⟩
      let idx3 : Fin 3 := ⟨m, by omega⟩
      have hu_tail : g.val *ᵥ u idx ∈ tailSubspace m := mem_tail_of_omega_ef fun j hj => by
        obtain ⟨hge, hgf⟩ := hg ⟨j.val, by omega⟩ hj
        exact ⟨by rw [← hgf, om_mv, huv, if_neg (fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega)],
               by rw [← hge, om_mv, hiso]⟩
      have hv_tail : g.val *ᵥ v idx ∈ tailSubspace m := mem_tail_of_omega_ef fun j hj => by
        obtain ⟨hge, hgf⟩ := hg ⟨j.val, by omega⟩ hj
        exact ⟨by rw [← hgf, om_mv, hvv],
               by rw [← hge, om_mv, om_symm, huv, if_neg (fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega)]⟩
      obtain ⟨h, _, hhe, hhf, hfix⟩ := sp6_map_next_pair (j := idx3) rfl hu_tail hv_tail
        (by rw [om_mv, huv, if_pos rfl])
      refine ⟨h * g, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
      · obtain ⟨hge, hgf⟩ := hg i hlt
        exact ⟨by rw [mul_mv, hge, (hfix ⟨i.val, by omega⟩ hlt).1],
               by rw [mul_mv, hgf, (hfix ⟨i.val, by omega⟩ hlt).2]⟩
      · have hiidx : i = idx := Fin.ext heq; subst hiidx
        exact ⟨by rw [mul_mv, hhe], by rw [mul_mv, hhf]⟩
  obtain ⟨g, hg⟩ := hstep k le_rfl
  have hW_eq : W = Submodule.span F2 (Set.range u) := le_antisymm
    (fun x hx => by
      have hx_eq : x = ∑ i : Fin k, b.repr ⟨x, hx⟩ i • u i := by
        have hsum := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩).symm
        rw [Submodule.coe_sum] at hsum
        exact hsum
      rw [hx_eq]; exact Submodule.sum_mem _ fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩))
    (span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (b i).2))
  refine ⟨g, ?_⟩
  rw [hW_eq, map_span, ← Set.range_comp]; congr 1; ext x
  simp only [Set.mem_range, Function.comp_apply]
  exact exists_congr fun i => by change g.val *ᵥ u i = x ↔ _; rw [(hg i i.isLt).1]
lemma card_orth_ne (S : SubV) (hS : IsTotIso S) :
    Nat.card {w : V6 // w ∈ orth S ∧ w ∉ S} =
      2 ^ (6 - Module.finrank F2 S) - 2 ^ Module.finrank F2 S := by
  classical
  have hbij : (orth S : Type) ≃ {w : V6 // w ∈ orth S ∧ w ∉ S} ⊕ S :=
    { toFun := fun x => if h : x.1 ∈ S then Sum.inr ⟨x.1, h⟩ else Sum.inl ⟨x.1, x.2, h⟩
      invFun := fun s => match s with | Sum.inl y => ⟨y.1, y.2.1⟩ | Sum.inr y => ⟨y.1, hS y.2⟩
      left_inv := fun x => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by cases s with | inl y => simp [y.2.2] | inr y => simp [y.2] }
  have hsum : Nat.card (orth S) = Nat.card {w : V6 // w ∈ orth S ∧ w ∉ S} + Nat.card S := by
    rw [Nat.card_congr hbij, Nat.card_sum]
  rw [card_submodule, card_submodule] at hsum
  have := dim_orth S
  rw [show Module.finrank F2 (orth S) = 6 - Module.finrank F2 S by omega] at hsum; omega
lemma isTotIso_span_pair {a b : V6} (ho : omega a b = 0) : IsTotIso (Submodule.span F2 {a, b}) := by
  have ho' : omega b a = 0 := by rw [om_symm]; exact ho
  intro x hx y hy; refine om_span0 (fun u hu v hv => ?_) x hx y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl
  · rcases hv with rfl | rfl
    · exact om_self _
    · exact ho
  · rcases hv with rfl | rfl
    · exact ho'
    · exact om_self _
lemma card_totIso_gt_63 (r : ℕ) (hr : r = 2 ∨ r = 3) :
    63 < Nat.card {W : SubV // IsTotIso W ∧ Module.finrank F2 W = r} := by
  classical
  have hli2 : ∀ {a b : V6}, a ≠ 0 → b ≠ 0 → a ≠ b → LinearIndependent F2 ![a, b] :=
    fun ha hb hab => Fintype.linearIndependent_iff.mpr fun c hc => by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      rcases f2_cases (c 0) with h0 | h0 <;> rcases f2_cases (c 1) with h1 | h1
      · intro i; fin_cases i <;> assumption
      · exact (hb (by simpa [h0, h1] using hc)).elim
      · exact (ha (by simpa [h0, h1] using hc)).elim
      · exact (hab (v6_add_eq_zero (by simpa [h0, h1] using hc))).elim
  have hcard1 : Nat.card {u : V6 // u ≠ 0} = 63 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card {u : V6 // u ≠ 0} = (Finset.univ.erase (0 : V6)).card by
      simp [Fintype.card_subtype, filter_ne'], card_erase_of_mem (mem_univ _),
      card_univ, card_V6]
  let P2T := {p : V6 × V6 // p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧ omega p.1 p.2 = 0}
  have hcard2 : Nat.card P2T = 63 * 30 := by
    let e : P2T ≃ Σ u : {u : V6 // u ≠ 0},
        {w : V6 // w ∈ orth (Submodule.span F2 {u.1}) ∧ w ∉ Submodule.span F2 {u.1}} :=
      { toFun := fun p => ⟨⟨p.1.1, p.2.1⟩, ⟨p.1.2,
          fun x hx => by obtain ⟨c, rfl⟩ := mem_span_singleton.mp hx; rw [om_smul_r, om_symm, p.2.2.2.2, mul_zero],
          fun hm => by
            obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
            rcases f2_cases c with rfl | rfl
            · exact p.2.2.1 (by simpa using hc.symm)
            · exact p.2.2.2.1 (by simpa using hc)⟩⟩
        invFun := fun s => ⟨(s.1.1, s.2.1), s.1.2,
          fun h0 => s.2.2.2 (by dsimp only at h0; rw [h0]; exact zero_mem _),
          fun he => s.2.2.2 (by dsimp only at he; rw [← he]; exact subset_span rfl),
          by rw [om_symm]; exact s.2.2.1 s.1.1 (subset_span rfl)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    have hfib : ∀ u : {u : V6 // u ≠ 0},
        Nat.card {w : V6 // w ∈ orth (Submodule.span F2 {u.1}) ∧ w ∉ Submodule.span F2 {u.1}} = 30 :=
      fun u => by
        rw [card_orth_ne _ (fun x hx y hy => om_span0
          (by rintro _ rfl _ rfl; exact om_self _) x hx y hy), finrank_span_singleton u.2]; norm_num
    simp_rw [hfib, sum_const, smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, hcard1]
  let TT := {u : Fin r → V6 // LinearIndependent F2 u ∧ ∀ i j, omega (u i) (u j) = 0}
  let ST := {W : SubV // IsTotIso W ∧ Module.finrank F2 W = r}
  let f : TT → ST := fun u => ⟨Submodule.span F2 (Set.range u.1),
    ⟨fun x hx y hy => om_span0 (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact u.2.2 i j) x hx y hy,
     by rw [finrank_span_eq_card u.2.1, Fintype.card_fin]⟩⟩
  have hfiber : ∀ W : ST, Nat.card {u : TT // f u = W} ≤ (2 ^ r - 1).descFactorial r := fun W => by
    have hcardE : Fintype.card {a : W.1 // a ≠ 0} = 2 ^ r - 1 := by
      rw [show Fintype.card {a : W.1 // a ≠ 0} = (Finset.univ.erase (0 : W.1)).card by
            simp [Fintype.card_subtype, filter_ne'],
          card_erase_of_mem (mem_univ _), card_univ,
          ← Nat.card_eq_fintype_card, card_submodule, W.2.2]
    let emb : {u : TT // f u = W} → (Fin r ↪ {a : W.1 // a ≠ 0}) := fun u =>
      ⟨fun i => ⟨⟨u.1.1 i, by rw [← congrArg Subtype.val u.2]; exact subset_span ⟨i, rfl⟩⟩,
          fun h => u.1.2.1.ne_zero i (congrArg Subtype.val h)⟩,
       fun _ _ h => u.1.2.1.injective (congrArg (fun x => x.1.1) h)⟩
    have hemb : Function.Injective emb := fun _ _ h => Subtype.ext <| Subtype.ext <| funext fun i =>
      congrArg (fun e : Fin r ↪ {a : W.1 // a ≠ 0} => (e i).1.1) h
    exact (Nat.card_le_card_of_injective emb hemb).trans_eq
      (by rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin, hcardE])
  have hbound : Nat.card TT ≤ Nat.card ST * (2 ^ r - 1).descFactorial r := by
    let e : TT ≃ Σ W : ST, {u : TT // f u = W} :=
      { toFun := fun u => ⟨f u, ⟨u, rfl⟩⟩, invFun := fun s => s.2.1,
        left_inv := fun _ => rfl, right_inv := fun ⟨_, ⟨_, h⟩⟩ => by subst h; rfl }
    rw [Nat.card_congr e, Nat.card_sigma]
    exact (sum_le_sum fun W _ => hfiber W).trans_eq (by simp [Nat.card_eq_fintype_card])
  rcases hr with rfl | rfl
  · have hTcard : Nat.card TT = 63 * 30 := hcard2 ▸ Nat.card_congr
      { toFun := fun u => ⟨(u.1 0, u.1 1), u.2.1.ne_zero 0, u.2.1.ne_zero 1,
          fun h => (by decide : (0 : Fin 2) ≠ 1) (u.2.1.injective h), u.2.2 0 1⟩
        invFun := fun p => ⟨![p.1.1, p.1.2], hli2 p.2.1 p.2.2.1 p.2.2.2.1,
          fun i j => by fin_cases i <;> fin_cases j <;> simp [om_self, p.2.2.2.2, om_symm p.1.2 p.1.1]⟩
        left_inv := fun _ => Subtype.ext <| funext fun i => by fin_cases i <;> rfl
        right_inv := fun _ => rfl }
    have h1 : 63 * 30 ≤ Nat.card ST * 6 := by
      rwa [hTcard, show Nat.descFactorial (2 ^ 2 - 1) 2 = 6 by decide] at hbound
    change 63 < Nat.card ST; omega
  · have hTcard : Nat.card TT = 63 * 30 * 12 := by
      let e : TT ≃ Σ p : P2T,
          {w : V6 // w ∈ orth (Submodule.span F2 {p.1.1, p.1.2}) ∧
            w ∉ Submodule.span F2 {p.1.1, p.1.2}} :=
        { toFun := fun u => ⟨⟨(u.1 0, u.1 1), u.2.1.ne_zero 0, u.2.1.ne_zero 1,
              fun h => (by decide : (0 : Fin 3) ≠ 1) (u.2.1.injective h), u.2.2 0 1⟩,
            ⟨u.1 2, fun w hw => om_span0 (by
                rintro _ rfl b hb; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
                rcases hb with rfl | rfl <;> [exact u.2.2 2 0; exact u.2.2 2 1])
              (u.1 2) (subset_span rfl) w hw,
             fun hmem => by
                have hrng : Set.range (fun i : Fin 2 => u.1 i.castSucc) = {u.1 0, u.1 1} := by
                  ext x; simp [Fin.exists_fin_two, eq_comm]
                obtain ⟨c, hc⟩ := (mem_span_range_iff_exists_fun (F2)).mp (hrng.symm ▸ hmem)
                have h0 := Fintype.linearIndependent_iff.mp u.2.1 ![c 0, c 1, 1] (by
                  simp only [Fin.sum_univ_three, Fin.sum_univ_two, Matrix.cons_val_zero,
                    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, one_smul] at hc ⊢
                  rw [show c 0 • u.1 0 + c 1 • u.1 1 = u.1 2 from hc, v6_add_self])
                exact one_ne_zero (h0 2)⟩⟩
          invFun := fun s => ⟨![s.1.1.1, s.1.1.2, s.2.1], Fintype.linearIndependent_iff.mpr fun d hd => by
              simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hd
              have hd2 : d 2 = 0 := by
                by_contra hne; rw [f2_one hne, one_smul] at hd
                exact s.2.2.2 (v6_add_eq_zero (by rwa [add_comm] at hd) ▸ Submodule.add_mem _
                  (Submodule.smul_mem _ _ (subset_span (Or.inl rfl)))
                  (Submodule.smul_mem _ _ (subset_span (Or.inr rfl))))
              rw [hd2, zero_smul, add_zero] at hd
              have h12 := Fintype.linearIndependent_iff.mp (hli2 s.1.2.1 s.1.2.2.1 s.1.2.2.2.1) ![d 0, d 1]
                (by simpa [Fin.sum_univ_two] using hd)
              intro i; fin_cases i <;> [exact h12 0; exact h12 1; exact hd2],
            fun i j => by
              have hca := s.2.2.1 s.1.1.1 (subset_span (Or.inl rfl))
              have hcb := s.2.2.1 s.1.1.2 (subset_span (Or.inr rfl))
              fin_cases i <;> fin_cases j <;>
                simp [om_self, s.1.2.2.2.2, om_symm s.1.1.2 s.1.1.1, hca, hcb,
                  om_symm s.1.1.1 s.2.1, om_symm s.1.1.2 s.2.1]⟩
          left_inv := fun _ => Subtype.ext <| funext fun i => by fin_cases i <;> rfl
          right_inv := fun _ => rfl }
      rw [Nat.card_congr e, Nat.card_sigma]
      have hfib : ∀ p : P2T, Nat.card {w : V6 // w ∈ orth (Submodule.span F2 {p.1.1, p.1.2}) ∧
          w ∉ Submodule.span F2 {p.1.1, p.1.2}} = 12 := fun ⟨⟨a, b⟩, ha, hb, hab, ho⟩ => by
        have hrng : Set.range ![a, b] = {a, b} := by ext x; simp [eq_comm, or_comm]
        have hdim : Module.finrank F2 (Submodule.span F2 {a, b}) = 2 := by
          rw [← hrng, finrank_span_eq_card (hli2 ha hb hab), Fintype.card_fin]
        rw [card_orth_ne _ (isTotIso_span_pair ho), hdim]; norm_num
      simp_rw [hfib, sum_const, smul_eq_mul, card_univ, ← Nat.card_eq_fintype_card, hcard2]
    have h1 : 63 * 30 * 12 ≤ Nat.card ST * 210 := by
      rwa [hTcard, show Nat.descFactorial (2 ^ 3 - 1) 3 = 210 by decide] at hbound
    change 63 < Nat.card ST; omega

/-! ### 5. Packed permutation data for the 63 transvections in `M` -/
def tagNats : List Nat := [0xd6f19bdab49ca11291ac5a928399ee18801,0xde820ba674aca307b9a71aac8618a458b38,0xde80145ab29d2307b8cc589373b4a41ab19,0xdeb38bd8e66363073e535a928ad08518820,0xdeb3852eb49ca30215acb5c62399cf4a020,0x84738159943cb5b7b9b55a12a998a41dc20,0x8c338b8ead99b7a7ba8c4a9683c8a4b0820,0xbe978ddab49be22935ccca928398a40c060,0xddf2bd5ab4994507b88cc292839a4d04423,0xda078bdaa59c9507b9ac0c53a39286c8960,0x46b23bdaaf9ca2aa19ac0413b3b8a4c082b,0xdab36be2b49b9106c9ec5e811398a418829,0x56ad8be6b4992287b8ac5ec30399b218920,0x16b29802a49ca377b9ac5ab08394d41ec36,0xd8938886ae9caf0351ac5ab283bca41eac0,0xce37a5aa959ca307b9acbd92831ca418820,0xc675bbdab494e307b98d5a843398a442420,0x83381dab3a4a307b9a65a5483b0a4b8b7a,0x738b8a549d6307b8ec4292b698a41db5b,0xdeb38bd8c79c8017b9ac5a909a54a410e11,0xdeb38b5eb46b0207ba7252d28398a418a30,0xdea11ba2ac34b197b9b4129363cca41ac20,0xdea304d9b499f387baac58ee8918a450820,0x5eaf8cdab42c9307b9a4daa2039a6c18828,0xdaf37c5ab47ca299b1aed2a01398a418900,0x1eb280c4b49cad07b9ac5a93821aa7d8ae0,0xd8d18041f49ca36a9dac5a939718a4d0837,0xddb2abeab424a237b9a55e1283999380440,0xb6958beeb47487064daf5e528398a488022,0xda458bd8949ca2b7b9ac80348298f51e42a,0x4eb22bd9d49c9703d5ac88768798a41e140,0xdeb38bd6ca488af839ac5d26839a241c820,0xdeb3835ab49c9e58b9033a92d5de0460820,0x713386cd34b4a307eeec5aaa63a0ba18820,0x23b38bdaa29aa307e9ab64928198bb3d020,0xdeb38b9eb49c88e7c04959988b28b11b420,0xdeb38a59771a1c47c5acaa932398b098820,0x79738932a89de30db9b65a8f449b4418820,0x2bf38bd8745ca30d394c9b52838b64a9820,0xd9b27bdab49c232139a05a924c68a81bc2c,0x368f8bdab49c6507a1a15a92ecec4419580,0x6eb2c75ab19ca907df78595280194418827,0xdb59825ab09ca3453b595bd28098b7188e0,0xdd335bdb1a04a2d78a0c5a925399041b833,0xa6ab8bdb3b0c9b043a2c5a92f398a219260,0x96b337d814c6cd0bb9ac591283c4aa18835,0xdca782d834cea267a9ac5b9283c2e418aa0,0xdeb38bd1569ca30784685d52c398a0689c4,0xdeb383dab412630781ac32a48baca11cc8e,0xde9c4bdaa954a307e56c6ce87418b818820,0xde88e648549da307e1b75a92838cb935420,0xdeb38b9ab440e300b9ac59d3355804909e5,0xdeb38adaeb9ca3003922a29a8398241b0af,0xde9e5bd9149ae30cb9aa930d53a70418820,0xde8af9b6a3bca30c3acc5a92811b24a1c20,0xd9f26bdab48ca7078c2c5a8a8d6124709a0,0x3e8d8bdab484a334b80c5a9e8de4a32082d,0xdb1b8b96349cab07af3a72928382c418826,0x66b2dbbe149ca35b3b1b22928384ab188c0,0xdd734bdb58985901b9b15a888398a978a40,0xaea98bdb799822c7a5b05a9c83986428832,0xdce58b92a0d64f05b9ac7a928898b618834,0x9eb32bbaa1de2277d9ac2a9288196418a80]
def bfsParentList : List Nat := [
  0, 52, 39, 22, 9, 33, 62, 0, 7, 10, 40, 21, 10, 14, 61, 37,
  58, 18, 13, 48, 43, 3, 24, 24, 57, 26, 14, 28, 44, 30, 23, 36,
  55, 15, 12, 49, 46, 6, 25, 40, 56, 16, 41, 44, 45, 46, 26, 2,
  29, 53, 42, 19, 8, 32, 59, 1, 55, 54, 57, 60, 7, 62, 60
]
def bfsDepthList : List Nat := [
  0, 4, 9, 8, 10, 8, 4, 1, 2, 9, 8, 10, 9, 6, 5, 6,
  7, 8, 7, 11, 11, 9, 7, 7, 6, 7, 6, 11, 10, 9, 8, 9,
  6, 7, 10, 9, 8, 5, 8, 8, 7, 8, 9, 10, 9, 8, 7, 10,
  10, 8, 10, 12, 3, 7, 4, 5, 6, 5, 6, 3, 2, 4, 3
]
def bfsIsBList : List Bool := [
  false, false, false, false, false, false, false, false, true, true, false, false,
  false, true, false, false, false, false, false, false, false, false, false, true,
  false, true, false, true, false, true, false, false, false, false, false, false,
  false, false, false, true, false, false, true, true, false, true, false, false,
  false, false, false, false, false, false, false, false, true, false, true, true,
  false, true, false
]
def permANat : Nat := 0xdddcdaea768d1f2cc198490ea3216228061
def permBNat : Nat := 0xd6f19bdab49ca11291ac5a928399ee18801
def matABits : Nat := 63060233480
def matBBits : Nat := 34630287497
def unpack (n : Nat) (x : Fin 28) : Fin 28 := Fin.ofNat 28 ((n / 32 ^ x.val) % 32)
def tagFun (i : Fin 63) (x : Fin 28) : Fin 28 := unpack (tagNats.getD i.val 0) x
def ixBit : Ix → Nat | Sum.inl k => k.val | Sum.inr k => k.val + 3
def idxToVec (i : Fin 63) : V6 := fun s => ((((i.val + 1) / 2 ^ ixBit s) % 2 : Nat) : F2)
def vecToNat (v : V6) : Nat :=
  (v (Sum.inl 0)).val + 2 * (v (Sum.inl 1)).val + 4 * (v (Sum.inl 2)).val +
  8 * (v (Sum.inr 0)).val + 16 * (v (Sum.inr 1)).val + 32 * (v (Sum.inr 2)).val
def vecToIdx (v : V6) : Fin 63 := Fin.ofNat 63 (vecToNat v - 1)
def matFromBits (bits : Nat) : Matrix Ix Ix (F2) :=
  fun r c => (((bits / 2 ^ (6 * ixBit r + ixBit c)) % 2 : Nat) : F2)
def matA_M : Matrix Ix Ix (F2) := matFromBits matABits
def matB_M : Matrix Ix Ix (F2) := matFromBits matBBits
def matMulVecNat (bits n : Nat) : Nat :=
  let dot (r : Nat) : Nat :=
    ((bits / 2 ^ (6 * r + 0)) % 2) * (n % 2) +
    ((bits / 2 ^ (6 * r + 1)) % 2) * ((n / 2) % 2) +
    ((bits / 2 ^ (6 * r + 2)) % 2) * ((n / 4) % 2) +
    ((bits / 2 ^ (6 * r + 3)) % 2) * ((n / 8) % 2) +
    ((bits / 2 ^ (6 * r + 4)) % 2) * ((n / 16) % 2) +
    ((bits / 2 ^ (6 * r + 5)) % 2) * ((n / 32) % 2)
  (dot 0 % 2) + 2 * (dot 1 % 2) + 4 * (dot 2 % 2) +
  8 * (dot 3 % 2) + 16 * (dot 4 % 2) + 32 * (dot 5 % 2)
def idxA (i : Fin 63) : Fin 63 := Fin.ofNat 63 (matMulVecNat matABits (i.val + 1) - 1)
def idxB (i : Fin 63) : Fin 63 := Fin.ofNat 63 (matMulVecNat matBBits (i.val + 1) - 1)
theorem tagFun_invol : ∀ (i : Fin 63) (x : Fin 28), tagFun i (tagFun i x) = x := by decide +kernel
theorem tagFun_zero_eq_permB : ∀ x : Fin 28, tagFun 0 x = permB x := by decide +kernel
theorem permA_eq_unpack : ∀ x : Fin 28, unpack permANat x = permA x := by decide +kernel
theorem permB_eq_unpack : ∀ x : Fin 28, unpack permBNat x = permB x := by decide +kernel
theorem permA_conj_tagFun : ∀ (i : Fin 63) (x : Fin 28),
    unpack permANat (tagFun i x) = tagFun (idxA i) (unpack permANat x) := by decide +kernel
theorem permB_conj_tagFun : ∀ (i : Fin 63) (x : Fin 28),
    unpack permBNat (tagFun i x) = tagFun (idxB i) (unpack permBNat x) := by decide +kernel
theorem bfs_check : ∀ i : Fin 63, i.val ≠ 0 →
    let p := bfsParentList.getD i.val 0
    let d := bfsDepthList.getD i.val 0
    p < 63 ∧ bfsDepthList.getD p 0 < d ∧
    (if bfsIsBList.getD i.val false then idxB (Fin.ofNat 63 p) = i else idxA (Fin.ofNat 63 p) = i) := by
  decide +kernel
theorem tagKey_injective : Function.Injective (fun i : Fin 63 => ((tagFun i 0).val, (tagFun i 1).val, (tagFun i 2).val, (tagFun i 6).val, (tagFun i 7).val)) := by decide +kernel
theorem fpKey_injective : Function.Injective (fun x : Fin 28 => (decide (tagFun 0 x = x), decide (tagFun 1 x = x), decide (tagFun 3 x = x), decide (tagFun 7 x = x), decide (tagFun 15 x = x), decide (tagFun 31 x = x))) := by decide +kernel
lemma zmod2_cast_mod2 (n : Nat) : ((n % 2 : Nat) : F2) = (n : F2) := by
  exact ZMod.natCast_mod n 2
lemma matBits_mem_sp6 (bits : Nat)
    (h1 : ∀ r c : Fin 6,
      (∑ k : Fin 6, (∑ l : Fin 6,
        (((bits / 2 ^ (6 * r.val + l.val)) % 2 : Nat) *
         (if (l.val + 3) % 6 = k.val then 1 else 0))) *
        ((bits / 2 ^ (6 * c.val + k.val)) % 2 : Nat)) % 2 =
      (if (r.val + 3) % 6 = c.val then 1 else 0)) :
    matFromBits bits ∈ SpG := by
  rw [SymplecticGroup.mem_iff]; ext r c
  let ixOf : Ix → Fin 6 | Sum.inl k => ⟨k.val, by omega⟩ | Sum.inr k => ⟨k.val + 3, by omega⟩
  let finToIx : Fin 6 → Ix
    | ⟨0, _⟩ => Sum.inl 0 | ⟨1, _⟩ => Sum.inl 1 | ⟨2, _⟩ => Sum.inl 2
    | ⟨3, _⟩ => Sum.inr 0 | ⟨4, _⟩ => Sum.inr 1 | ⟨5, _⟩ => Sum.inr 2
  have hinv1 : ∀ k : Fin 6, ixOf (finToIx k) = k := by intro k; fin_cases k <;> rfl
  have hinv2 : ∀ a : Ix, finToIx (ixOf a) = a := by rintro (k | k) <;> fin_cases k <;> rfl
  have hbit_eq : ∀ a : Ix, ixBit a = (ixOf a).val := by rintro (k | k) <;> rfl
  have hsum : ∀ g : Ix → F2, ∑ k : Ix, g k = ∑ k : Fin 6, g (finToIx k) := fun g =>
    (Equiv.sum_comp ⟨finToIx, ixOf, hinv1, hinv2⟩ g).symm
  have hJ : ∀ a b : Ix, J6 a b = if ((ixOf a).val + 3) % 6 = (ixOf b).val then (1 : F2) else 0 := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [J6, Matrix.J, Matrix.fromBlocks, ixOf]
  have hcast : ∀ a b : Fin 6,
      (∑ k : Fin 6, (∑ l : Fin 6,
        (((bits / 2 ^ (6 * a.val + l.val)) % 2 : Nat) : F2) *
         (if (l.val + 3) % 6 = k.val then (1 : F2) else 0)) *
        (((bits / 2 ^ (6 * b.val + k.val)) % 2 : Nat) : F2)) =
      (if (a.val + 3) % 6 = b.val then (1 : F2) else 0) := fun a b => by
    have hc := congrArg (fun n : Nat => (n : F2)) (h1 a b)
    rw [zmod2_cast_mod2, Nat.cast_sum] at hc
    refine (Eq.trans ?_ hc).trans (by split_ifs <;> simp)
    refine sum_congr rfl fun k _ => ?_
    rw [Nat.cast_mul, Nat.cast_sum]
    congr 1; refine sum_congr rfl fun l _ => ?_
    rw [Nat.cast_mul]; congr 1; split_ifs <;> simp
  rw [Matrix.mul_apply]
  have hrw : ∑ k : Ix, (matFromBits bits * J (Fin 3) (F2)) r k * (matFromBits bits)ᵀ k c =
      ∑ k : Fin 6, (∑ l : Fin 6,
        (((bits / 2 ^ (6 * (ixOf r).val + l.val)) % 2 : Nat) : F2) *
         (if (l.val + 3) % 6 = k.val then (1 : F2) else 0)) *
        (((bits / 2 ^ (6 * (ixOf c).val + k.val)) % 2 : Nat) : F2) := by
    rw [hsum]; refine sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, hsum, Matrix.transpose_apply, matFromBits, hbit_eq, hbit_eq, hinv1]
    congr 1; refine sum_congr rfl fun l _ => ?_
    rw [matFromBits, show J (Fin 3) (F2) = J6 from rfl, hJ, hbit_eq, hbit_eq, hinv1, hinv1]
  rw [hrw, show J (Fin 3) (F2) = J6 from rfl, hJ]; exact hcast (ixOf r) (ixOf c)
theorem matA_mem_sp6 : matA_M ∈ SpG :=
  matBits_mem_sp6 matABits (by decide +kernel)
theorem matB_mem_sp6 : matB_M ∈ SpG :=
  matBits_mem_sp6 matBBits (by decide +kernel)
def matA : Sp6 := ⟨matA_M, matA_mem_sp6⟩
def matB : Sp6 := ⟨matB_M, matB_mem_sp6⟩
lemma zmod2_nat_mod2_val (n : Nat) : ((n : F2)).val = n % 2 := ZMod.val_natCast 2 n
lemma matFromBits_mulVec_bits (bits : Nat) (i : Fin 63) :
    vecToNat (matFromBits bits *ᵥ idxToVec i) = matMulVecNat bits (i.val + 1) := by
  unfold vecToNat matMulVecNat
  have hentry : ∀ r : Ix,
      (matFromBits bits *ᵥ idxToVec i) r =
        ((((bits / 2 ^ (6 * ixBit r + 0)) % 2) * ((i.val + 1) % 2) +
          ((bits / 2 ^ (6 * ixBit r + 1)) % 2) * (((i.val + 1) / 2) % 2) +
          ((bits / 2 ^ (6 * ixBit r + 2)) % 2) * (((i.val + 1) / 4) % 2) +
          ((bits / 2 ^ (6 * ixBit r + 3)) % 2) * (((i.val + 1) / 8) % 2) +
          ((bits / 2 ^ (6 * ixBit r + 4)) % 2) * (((i.val + 1) / 16) % 2) +
          ((bits / 2 ^ (6 * ixBit r + 5)) % 2) * (((i.val + 1) / 32) % 2) : Nat) : F2) := by
    intro r
    change ∑ c : Ix, (((bits / 2 ^ (6 * ixBit r + ixBit c)) % 2 : Nat) : F2) *
      ((((i.val + 1) / 2 ^ ixBit c) % 2 : Nat) : F2) = _
    rw [Fintype.sum_sum_type, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [ixBit, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, Nat.div_one,
      Nat.reduceAdd, Nat.reducePow, ← Nat.cast_mul, ← Nat.cast_add, add_assoc]
  simp only [hentry, zmod2_nat_mod2_val, ixBit, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd]
theorem matA_mulVec_bits : ∀ i : Fin 63,
    vecToNat (matA.val *ᵥ idxToVec i) = matMulVecNat matABits (i.val + 1) :=
  matFromBits_mulVec_bits matABits
theorem matB_mulVec_bits : ∀ i : Fin 63,
    vecToNat (matB.val *ᵥ idxToVec i) = matMulVecNat matBBits (i.val + 1) :=
  matFromBits_mulVec_bits matBBits
theorem matA_mulVec_ne_zero : ∀ i : Fin 63, matMulVecNat matABits (i.val + 1) ≠ 0 := by decide +kernel
theorem matB_mulVec_ne_zero : ∀ i : Fin 63, matMulVecNat matBBits (i.val + 1) ≠ 0 := by decide +kernel
theorem matB_eq_transv0 : matB = transv (idxToVec 0) := by
  have h1 : ∀ t : Ix, idxToVec 0 t = if t = Sum.inl 0 then 1 else 0 := by
    rintro (k | k) <;> fin_cases k <;> simp [idxToVec, ixBit]
  have hnat : ∀ r c : Fin 6,
      (matBBits / 2 ^ (6 * r.val + c.val)) % 2 =
        ((if r.val = c.val then 1 else 0) + (if r.val = 0 ∧ c.val = 3 then 1 else 0)) % 2 := by
    decide +kernel
  have hmat : ∀ r c : Ix, matB_M r c = transvMat (idxToVec 0) r c := by
    intro r c
    have ho : ∀ t : Ix, (J6 *ᵥ idxToVec 0) t = if t = Sum.inr 0 then 1 else 0 := by
      rintro (k | k) <;> fin_cases k <;> simp [J6_mulVec_inl, J6_mulVec_inr, h1]
    let ixOf : Ix → Fin 6 | Sum.inl k => ⟨k.val, by omega⟩ | Sum.inr k => ⟨k.val + 3, by omega⟩
    have hc := congrArg (fun n : Nat => (n : F2)) (hnat (ixOf r) (ixOf c))
    rw [zmod2_cast_mod2, zmod2_cast_mod2, Nat.cast_add] at hc
    change (((matBBits / 2 ^ (6 * ixBit r + ixBit c)) % 2 : Nat) : F2) = _
    rw [show ixBit r = (ixOf r).val by cases r <;> rfl, show ixBit c = (ixOf c).val by cases c <;> rfl,
        zmod2_cast_mod2, hc, transvMat, h1, ho, Matrix.one_apply]
    congr 1
    · by_cases hrc : r = c
      · subst hrc; simp
      · have hne : (ixOf r).val ≠ (ixOf c).val := by
          cases r <;> cases c <;> intro h <;> apply hrc <;>
            first | (congr 1; ext; dsimp [ixOf] at h; omega) | (dsimp [ixOf] at h; omega)
        simp [hrc, hne]
    · cases r with
      | inl i => cases c with
        | inl j => simp [ixOf]; intro _; omega
        | inr j => fin_cases i <;> fin_cases j <;> simp [ixOf]
      | inr i => cases c with
        | inl j => simp [ixOf]
        | inr j => simp [ixOf]
  exact Subtype.ext (Matrix.ext hmat)
def tags (i : Fin 63) : P28 :=
  { toFun := tagFun i, invFun := tagFun i, left_inv := tagFun_invol i, right_inv := tagFun_invol i }
lemma tags_zero : tags 0 = permB := Equiv.ext tagFun_zero_eq_permB
lemma tags_sq (i : Fin 63) : tags i * tags i = 1 := Equiv.ext (tagFun_invol i)
lemma tags_injective : Function.Injective tags := fun i j h => tagKey_injective <| by
  have : ∀ x, tagFun i x = tagFun j x := fun x => congrArg (fun p : P28 => p x) h
  simp only [this]
lemma vecToNat_lt (v : V6) : vecToNat v < 64 := by
  unfold vecToNat
  have h0 := ZMod.val_lt (v (Sum.inl 0)); have h1 := ZMod.val_lt (v (Sum.inl 1))
  have h2 := ZMod.val_lt (v (Sum.inl 2)); have h3 := ZMod.val_lt (v (Sum.inr 0))
  have h4 := ZMod.val_lt (v (Sum.inr 1)); have h5 := ZMod.val_lt (v (Sum.inr 2))
  omega
lemma vecToNat_eq_zero_iff (v : V6) : vecToNat v = 0 ↔ v = 0 := by
  unfold vecToNat
  constructor
  · intro h; funext s
    have hv : ∀ x : F2, x.val = 0 → x = 0 := fun x hx =>
      (f2_cases x).resolve_right fun h1 => by rw [h1] at hx; revert hx; decide
    cases s with
    | inl i => fin_cases i <;> exact hv _ (by dsimp; omega)
    | inr i => fin_cases i <;> exact hv _ (by dsimp; omega)
  · rintro rfl; simp
lemma vecToNat_idxToVec (i : Fin 63) : vecToNat (idxToVec i) = i.val + 1 := by
  unfold vecToNat
  have hb : ∀ s : Ix, (idxToVec i s).val = ((i.val + 1) / 2 ^ ixBit s) % 2 := fun s => by
    change ((((i.val + 1) / 2 ^ ixBit s) % 2 : Nat) : F2).val = _
    rw [zmod2_nat_mod2_val, Nat.mod_mod]
  simp only [hb, ixBit, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceAdd, Nat.reducePow,
    pow_zero, pow_one, Nat.div_one]
  have := i.isLt; omega
lemma idxToVec_ne_zero (i : Fin 63) : idxToVec i ≠ 0 := fun h => by
  have := vecToNat_idxToVec i; rw [h, (vecToNat_eq_zero_iff 0).mpr rfl] at this; omega
lemma idxToVec_vecToIdx {v : V6} (hv : v ≠ 0) : idxToVec (vecToIdx v) = v := by
  have hpos : 0 < vecToNat v := Nat.pos_of_ne_zero fun h => hv ((vecToNat_eq_zero_iff v).mp h)
  have hidx : (vecToIdx v).val + 1 = vecToNat v := by
    simp only [vecToIdx, Fin.val_ofNat, Nat.mod_eq_of_lt (show vecToNat v - 1 < 63 by have := vecToNat_lt v; omega)]; omega
  have h0 := ZMod.val_lt (v (Sum.inl 0)); have h1 := ZMod.val_lt (v (Sum.inl 1))
  have h2 := ZMod.val_lt (v (Sum.inl 2)); have h3 := ZMod.val_lt (v (Sum.inr 0))
  have h4 := ZMod.val_lt (v (Sum.inr 1)); have h5 := ZMod.val_lt (v (Sum.inr 2))
  have hval : ∀ a : F2, (a.val : F2) = a := by decide
  funext s; rw [← hval (v s)]
  have hsub : ((vecToIdx v).val + 1) / 2 ^ ixBit s % 2 = (v s).val := by
    rw [hidx]; unfold vecToNat
    cases s with
    | inl i => match i with
      | ⟨0, _⟩ => change _ / 2 ^ 0 % 2 = (v (Sum.inl 0)).val; norm_num; omega
      | ⟨1, _⟩ => change _ / 2 ^ 1 % 2 = (v (Sum.inl 1)).val; norm_num; omega
      | ⟨2, _⟩ => change _ / 2 ^ 2 % 2 = (v (Sum.inl 2)).val; norm_num; omega
    | inr i => match i with
      | ⟨0, _⟩ => change _ / 2 ^ 3 % 2 = (v (Sum.inr 0)).val; norm_num; omega
      | ⟨1, _⟩ => change _ / 2 ^ 4 % 2 = (v (Sum.inr 1)).val; norm_num; omega
      | ⟨2, _⟩ => change _ / 2 ^ 5 % 2 = (v (Sum.inr 2)).val; norm_num; omega
  change ((((vecToIdx v).val + 1) / 2 ^ ixBit s % 2 : Nat) : F2) = ((v s).val : F2)
  exact congrArg (fun n : Nat => (n : F2)) hsub
lemma vecToIdx_idxToVec (i : Fin 63) : vecToIdx (idxToVec i) = i := by
  ext; simp only [vecToIdx, vecToNat_idxToVec, Fin.val_ofNat, Nat.add_sub_cancel, Nat.mod_eq_of_lt i.isLt]
lemma matA_mulVec_idxToVec (i : Fin 63) : matA.val *ᵥ idxToVec i = idxToVec (idxA i) := by
  rw [← idxToVec_vecToIdx (mv_ne matA (idxToVec_ne_zero i))]
  congr 1; ext; simp only [vecToIdx, matA_mulVec_bits, idxA, Fin.val_ofNat]
lemma matB_mulVec_idxToVec (i : Fin 63) : matB.val *ᵥ idxToVec i = idxToVec (idxB i) := by
  rw [← idxToVec_vecToIdx (mv_ne matB (idxToVec_ne_zero i))]
  congr 1; ext; simp only [vecToIdx, matB_mulVec_bits, idxB, Fin.val_ofNat]
lemma permA_conj_tags (i : Fin 63) : permA * tags i * permA⁻¹ = tags (idxA i) := by
  have h : permA * tags i = tags (idxA i) * permA := Equiv.ext fun x => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change permA (tagFun i x) = tagFun (idxA i) (permA x)
    rw [← permA_eq_unpack, ← permA_eq_unpack]; exact permA_conj_tagFun i x
  rw [h, mul_inv_cancel_right]
lemma permB_conj_tags (i : Fin 63) : permB * tags i * permB⁻¹ = tags (idxB i) := by
  have h : permB * tags i = tags (idxB i) * permB := Equiv.ext fun x => by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change permB (tagFun i x) = tagFun (idxB i) (permB x)
    rw [← permB_eq_unpack, ← permB_eq_unpack]; exact permB_conj_tagFun i x
  rw [h, mul_inv_cancel_right]

/-! ### 6. Isomorphism `M ≃* Sp₆(𝔽₂)` -/
lemma exists_sp6_of_mem_M {g : P28} (hg : g ∈ M) :
    ∃ A : Sp6, ∀ i : Fin 63, g * tags i * g⁻¹ = tags (vecToIdx (A.val *ᵥ idxToVec i)) := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨matA, fun i => by rw [permA_conj_tags, matA_mulVec_idxToVec, vecToIdx_idxToVec]⟩
    · exact ⟨matB, fun i => by rw [permB_conj_tags, matB_mulVec_idxToVec, vecToIdx_idxToVec]⟩
  | one => exact ⟨1, fun i => by simp [vecToIdx_idxToVec]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨A, hA⟩ := hx; obtain ⟨B, hB⟩ := hy
    exact ⟨A * B, fun i => by
      have hg : x * y * tags i * (x * y)⁻¹ = x * (y * tags i * y⁻¹) * x⁻¹ := by group
      rw [hg, hB i, hA, idxToVec_vecToIdx (mv_ne B (idxToVec_ne_zero i)), mul_mv]⟩
  | inv x _ hx =>
    obtain ⟨A, hA⟩ := hx
    exact ⟨A⁻¹, fun i => by
      have hxj : x * tags (vecToIdx (A⁻¹.val *ᵥ idxToVec i)) * x⁻¹ = tags i := by
        rw [hA, idxToVec_vecToIdx (mv_ne A⁻¹ (idxToVec_ne_zero i)),
            inv_mv, vecToIdx_idxToVec]
      simpa [mul_assoc] using (congrArg (fun p => x⁻¹ * p * x) hxj).symm⟩
lemma sp6_of_mem_M_unique {g : P28} {A B : Sp6}
    (hA : ∀ i : Fin 63, g * tags i * g⁻¹ = tags (vecToIdx (A.val *ᵥ idxToVec i)))
    (hB : ∀ i : Fin 63, g * tags i * g⁻¹ = tags (vecToIdx (B.val *ᵥ idxToVec i))) : A = B :=
  sp6_ext fun v => by
    by_cases hv : v = 0
    · simp [hv]
    have := congrArg idxToVec (tags_injective ((hA (vecToIdx v)).symm.trans (hB (vecToIdx v))))
    rwa [idxToVec_vecToIdx (mv_ne A (idxToVec_ne_zero _)),
         idxToVec_vecToIdx (mv_ne B (idxToVec_ne_zero _)),
         idxToVec_vecToIdx hv] at this
noncomputable def toSp6Hom : M →* Sp6 where
  toFun g := Classical.choose (exists_sp6_of_mem_M g.2)
  map_one' := sp6_of_mem_M_unique (Classical.choose_spec (exists_sp6_of_mem_M M.one_mem))
    (fun i => by simp [vecToIdx_idxToVec])
  map_mul' g h := sp6_of_mem_M_unique
    (Classical.choose_spec (exists_sp6_of_mem_M (M.mul_mem g.2 h.2))) fun i => by
      have hg := Classical.choose_spec (exists_sp6_of_mem_M g.2)
      have hh := Classical.choose_spec (exists_sp6_of_mem_M h.2)
      change (g.1 * h.1) * tags i * (g.1 * h.1)⁻¹ = _
      have hgr : (g.1 * h.1) * tags i * (g.1 * h.1)⁻¹ = g.1 * (h.1 * tags i * h.1⁻¹) * g.1⁻¹ := by group
      rw [hgr, hh i, hg,
          idxToVec_vecToIdx (mv_ne _ (idxToVec_ne_zero i)), mul_mv]
lemma toSp6Hom_spec (g : M) (i : Fin 63) :
    g.1 * tags i * g.1⁻¹ = tags (vecToIdx ((toSp6Hom g).val *ᵥ idxToVec i)) :=
  Classical.choose_spec (exists_sp6_of_mem_M g.2) i
lemma tags_mem_and_image (i : Fin 63) :
    ∃ h : tags i ∈ M, toSp6Hom ⟨tags i, h⟩ = transv (idxToVec i) := by
  have hBimg : toSp6Hom ⟨permB, permB_mem_M⟩ = matB :=
    sp6_of_mem_M_unique (toSp6Hom_spec ⟨permB, permB_mem_M⟩)
      (fun k => by rw [permB_conj_tags, matB_mulVec_idxToVec, vecToIdx_idxToVec])
  have hAimg : toSp6Hom ⟨permA, permA_mem_M⟩ = matA :=
    sp6_of_mem_M_unique (toSp6Hom_spec ⟨permA, permA_mem_M⟩)
      (fun k => by rw [permA_conj_tags, matA_mulVec_idxToVec, vecToIdx_idxToVec])
  have hstep : ∀ {g : M} {A : Sp6} {f : Fin 63 → Fin 63} {p j : Fin 63},
      toSp6Hom g = A → (∀ k, g.1 * tags k * g.1⁻¹ = tags (f k)) →
      (∀ k, A.val *ᵥ idxToVec k = idxToVec (f k)) → f p = j →
      (∃ h : tags p ∈ M, toSp6Hom ⟨tags p, h⟩ = transv (idxToVec p)) →
      ∃ h : tags j ∈ M, toSp6Hom ⟨tags j, h⟩ = transv (idxToVec j) :=
    fun {g A f p j} hg hconj hmat hfp ⟨hpM, hpImg⟩ => by
      have hjM : tags j ∈ M := by rw [← hfp, ← hconj]; exact M.mul_mem (M.mul_mem g.2 hpM) (M.inv_mem g.2)
      refine ⟨hjM, ?_⟩
      rw [show (⟨tags j, hjM⟩ : M) = g * ⟨tags p, hpM⟩ * g⁻¹ from
        Subtype.ext (by change tags j = g.1 * tags p * g.1⁻¹; rw [hconj, hfp]),
        map_mul, map_mul, map_inv, hg, hpImg, conj_transv, hmat, hfp]
  have haux : ∀ d : ℕ, ∀ i : Fin 63, bfsDepthList.getD i.val 0 = d →
      ∃ h : tags i ∈ M, toSp6Hom ⟨tags i, h⟩ = transv (idxToVec i) := fun d => by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i hd
      by_cases hi0 : i.val = 0
      · have hi0' : i = 0 := Fin.ext hi0; subst hi0'
        exact ⟨tags_zero.symm ▸ permB_mem_M, by
          rw [show (⟨tags 0, _⟩ : M) = ⟨permB, permB_mem_M⟩ from Subtype.ext tags_zero, hBimg, matB_eq_transv0]⟩
      · obtain ⟨hp63, hdp, heq⟩ := bfs_check i hi0
        let p : Fin 63 := Fin.ofNat 63 (bfsParentList.getD i.val 0)
        have hprev := ih (bfsDepthList.getD p.val 0) (by rw [show p.val = _ from Nat.mod_eq_of_lt hp63, ← hd]; exact hdp) p rfl
        by_cases hB : bfsIsBList.getD i.val false = true
        · rw [if_pos hB] at heq; exact hstep hBimg permB_conj_tags matB_mulVec_idxToVec heq hprev
        · rw [if_neg hB] at heq; exact hstep hAimg permA_conj_tags matA_mulVec_idxToVec heq hprev
  exact haux (bfsDepthList.getD i.val 0) i rfl
lemma toSp6Hom_tags (i : Fin 63) : toSp6Hom ⟨tags i, (tags_mem_and_image i).1⟩ = transv (idxToVec i) :=
  (tags_mem_and_image i).2
lemma tags_mem_M (i : Fin 63) : tags i ∈ M := (tags_mem_and_image i).1
lemma eq_one_of_comm_tags {τ : P28}
    (h : ∀ i : Fin 63, τ * tags i * τ⁻¹ = tags i) : τ = 1 := by
  ext x
  have hfp : ∀ i : Fin 63, (tagFun i (τ x) = τ x) ↔ (tagFun i x = x) := fun i => by
    have hi : τ (tags i x) = tags i (τ x) := by
      have := congrArg (fun p : P28 => p (τ x)) (h i)
      simpa using this
    exact ⟨fun h1 => τ.injective (hi.trans h1), fun h1 => hi.symm.trans (congrArg τ h1)⟩
  exact congrArg Fin.val (fpKey_injective (by simp only [hfp, Equiv.Perm.one_apply]; rfl))
lemma toSp6Hom_injective : Function.Injective toSp6Hom :=
  (injective_iff_map_eq_one toSp6Hom).mpr fun g hg => Subtype.ext <| eq_one_of_comm_tags fun i => by
    rw [toSp6Hom_spec g i, hg]; simp [vecToIdx_idxToVec]
lemma toSp6Hom_surjective : Function.Surjective toSp6Hom := by
  rw [← MonoidHom.range_eq_top]; refine top_unique ?_; rw [← closure_transv_eq_top, tGrp, Subgroup.closure_le]
  rintro _ ⟨w, _, hw0, rfl⟩
  exact ⟨⟨tags (vecToIdx w), tags_mem_M _⟩, by rw [toSp6Hom_tags, idxToVec_vecToIdx hw0]⟩
noncomputable def equivSp6F2 : M ≃* Sp6 :=
  MulEquiv.ofBijective toSp6Hom ⟨toSp6Hom_injective, toSp6Hom_surjective⟩

/-! ### 7. Normalizer of `M` in `S₂₈` equals `M` -/
theorem normalizer_M_eq_M (τ : P28) (hτ : ∀ g ∈ M, τ * g * τ⁻¹ ∈ M) : τ ∈ M := by
  have hconj_eq : ∀ a b : P28, τ * a * τ⁻¹ = τ * b * τ⁻¹ → a = b := fun a b h => by
    have h' := congrArg (fun p => τ⁻¹ * p * τ) h
    have ha : τ⁻¹ * (τ * a * τ⁻¹) * τ = a := by group
    have hb : τ⁻¹ * (τ * b * τ⁻¹) * τ = b := by group
    rwa [ha, hb] at h'
  have hτ_bij : Function.Bijective (fun g : M => (⟨τ * g.1 * τ⁻¹, hτ g.1 g.2⟩ : M)) :=
    Finite.injective_iff_bijective.mp fun _ _ hab => Subtype.ext (hconj_eq _ _ (congrArg Subtype.val hab))
  have hmaps_tag : ∀ i : Fin 63, ∃ j : Fin 63, τ * tags i * τ⁻¹ = tags j := fun i => by
    let gi : M := ⟨tags i, tags_mem_M i⟩
    let ti : M := ⟨τ * tags i * τ⁻¹, hτ (tags i) (tags_mem_M i)⟩
    let Ai : Sp6 := equivSp6F2 ti
    have hAi2 : Ai * Ai = 1 := by
      rw [← map_mul, show ti * ti = 1 from Subtype.ext (by
        change (τ * tags i * τ⁻¹) * (τ * tags i * τ⁻¹) = 1
        rw [show (τ * tags i * τ⁻¹) * (τ * tags i * τ⁻¹) = τ * (tags i * tags i) * τ⁻¹ by group, tags_sq i]
        group), map_one]
    have hAi1 : Ai ≠ 1 := fun h1 => by
      have htag1 : tags i = 1 := hconj_eq _ _ (by
        have := congrArg Subtype.val (equivSp6F2.injective (h1.trans (map_one equivSp6F2).symm))
        rw [OneMemClass.coe_one] at this; exact this.trans (by group))
      have h := toSp6Hom_tags i; change equivSp6F2 gi = _ at h
      rw [show gi = 1 from Subtype.ext htag1, map_one] at h
      exact transv_ne_one (idxToVec_ne_zero i) h.symm
    have hclass_le : Nat.card {B : Sp6 // ∃ g : Sp6, g * Ai * g⁻¹ = B} ≤ 63 := by
      let φ : Fin 63 → {B : Sp6 // ∃ g : Sp6, g * Ai * g⁻¹ = B} := fun j =>
        ⟨equivSp6F2 ⟨τ * tags j * τ⁻¹, hτ (tags j) (tags_mem_M j)⟩, by
          obtain ⟨k, _, hk⟩ := tGrp_map_vec (W := ⊤)
            (fun x _ hx => om_nd fun y => hx y trivial) trivial trivial
            (idxToVec_ne_zero i) (idxToVec_ne_zero j)
          let m : M := equivSp6F2.symm k
          have hmval : m.1 * tags i * m.1⁻¹ = tags j := by
            have heq : equivSp6F2 (m * gi * m⁻¹) = equivSp6F2 ⟨tags j, tags_mem_M j⟩ := by
              rw [map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
              show k * toSp6Hom gi * k⁻¹ = toSp6Hom ⟨tags j, tags_mem_M j⟩
              rw [toSp6Hom_tags, toSp6Hom_tags, conj_transv, hk]
            exact congrArg Subtype.val (equivSp6F2.injective heq)
          refine ⟨equivSp6F2 ⟨τ * m.1 * τ⁻¹, hτ m.1 m.2⟩, ?_⟩
          rw [← map_inv, ← map_mul, ← map_mul]; congr 1; apply Subtype.ext
          change (τ * m.1 * τ⁻¹) * (τ * tags i * τ⁻¹) * (τ * m.1 * τ⁻¹)⁻¹ = τ * tags j * τ⁻¹
          rw [show (τ * m.1 * τ⁻¹) * (τ * tags i * τ⁻¹) * (τ * m.1 * τ⁻¹)⁻¹ =
            τ * (m.1 * tags i * m.1⁻¹) * τ⁻¹ by group, hmval]⟩
      have hsurj : Function.Surjective φ := fun ⟨_, g, rfl⟩ => by
        obtain ⟨m', hm'⟩ := hτ_bij.2 (equivSp6F2.symm g)
        refine ⟨vecToIdx ((equivSp6F2 m').val *ᵥ idxToVec i), Subtype.ext ?_⟩
        have hsub : (⟨τ * tags (vecToIdx ((equivSp6F2 m').val *ᵥ idxToVec i)) * τ⁻¹,
              hτ _ (tags_mem_M _)⟩ : M) = equivSp6F2.symm g * ti * (equivSp6F2.symm g)⁻¹ := Subtype.ext (by
          dsimp only; rw [show equivSp6F2 m' = toSp6Hom m' from rfl, ← toSp6Hom_spec m' i,
            Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ← congrArg Subtype.val hm']
          change τ * (m'.1 * tags i * m'.1⁻¹) * τ⁻¹ = (τ * m'.1 * τ⁻¹) * (τ * tags i * τ⁻¹) * (τ * m'.1 * τ⁻¹)⁻¹
          group)
        show equivSp6F2 ⟨τ * tags (vecToIdx ((equivSp6F2 m').val *ᵥ idxToVec i)) * τ⁻¹, _⟩ = g * Ai * g⁻¹
        rw [hsub, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
      exact (Nat.card_le_card_of_surjective φ hsurj).trans (by simp)
    let R := LinearMap.range (Ai.val + 1).mulVecLin
    have hR_iso : IsTotIso R := isTotIso_range_involution hAi2
    have hR_le3 : Module.finrank F2 R ≤ 3 := by
      have h1 : Module.finrank F2 R ≤ Module.finrank F2 (orth R) := finrank_mono hR_iso
      have h2 : Module.finrank F2 R + Module.finrank F2 (orth R) = 6 := dim_orth R
      linarith
    have hR_ge1 : 1 ≤ Module.finrank F2 R := by
      by_contra h0; push Not at h0
      have hbot : R = ⊥ := finrank_eq_zero.mp (by linarith)
      exact hAi1 <| sp6_ext fun v => by
        have hv : (Ai.val + 1) *ᵥ v = 0 := by have : (Ai.val + 1) *ᵥ v ∈ R := ⟨v, rfl⟩; rwa [hbot] at this
        rw [add_mulVec, one_mulVec] at hv; rw [OneMemClass.coe_one, one_mulVec]; exact v6_add_eq_zero hv
    have hr1 : Module.finrank F2 R = 1 := by
      by_contra hne1
      have hrange_eq : ∀ g : Sp6, LinearMap.range ((g * Ai * g⁻¹).val + 1).mulVecLin = R.map g.val.mulVecLin := fun g => by
        ext x; simp only [LinearMap.mem_range, Submodule.mem_map, R]
        exact ⟨fun ⟨v, hv⟩ => ⟨(Ai.val + 1) *ᵥ (g⁻¹.val *ᵥ v), ⟨g⁻¹.val *ᵥ v, rfl⟩, by
            rw [← hv]; change g.val *ᵥ ((Ai.val + 1) *ᵥ (g⁻¹.val *ᵥ v)) = ((g * Ai * g⁻¹).val + 1) *ᵥ v
            rw [add_mulVec, one_mulVec, mulVec_add, inv_mv, add_mulVec, one_mulVec, mul_mv, mul_mv]⟩,
          fun ⟨_, ⟨v, rfl⟩, hv⟩ => ⟨g.val *ᵥ v, by
            rw [← hv]; change ((g * Ai * g⁻¹).val + 1) *ᵥ (g.val *ᵥ v) = g.val *ᵥ ((Ai.val + 1) *ᵥ v)
            rw [add_mulVec, one_mulVec, mul_mv, mul_mv, mv_inv, add_mulVec, one_mulVec, mulVec_add]⟩⟩
      let ψ : {B : Sp6 // ∃ g : Sp6, g * Ai * g⁻¹ = B} →
          {W : SubV // IsTotIso W ∧ Module.finrank F2 W = Module.finrank F2 R} :=
        fun B => ⟨LinearMap.range (B.1.val + 1).mulVecLin, by
          obtain ⟨g, hg⟩ := B.2; rw [← hg, hrange_eq g]
          have hginj : Function.Injective g.val.mulVecLin := fun a b h => by
            have := congrArg (fun v => g⁻¹.val *ᵥ v) h
            change g⁻¹.val *ᵥ (g.val *ᵥ a) = g⁻¹.val *ᵥ (g.val *ᵥ b) at this
            rwa [mv_inv, mv_inv] at this
          refine ⟨?_, (equivMapOfInjective g.val.mulVecLin hginj R).finrank_eq.symm⟩
          rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
          change omega (g.val *ᵥ a) (g.val *ᵥ b) = 0; rw [om_mv]; exact hR_iso ha b hb⟩
      have hsurj_ψ : Function.Surjective ψ := fun ⟨W, hWiso, hWd⟩ => by
        obtain ⟨g, hg⟩ := sp6_trans_totIso hR_le3 hR_iso rfl hWiso hWd
        exact ⟨⟨g * Ai * g⁻¹, ⟨g, rfl⟩⟩, Subtype.ext ((hrange_eq g).trans hg)⟩
      have := card_totIso_gt_63 (Module.finrank F2 R) (by omega)
      have := Nat.card_le_card_of_surjective ψ hsurj_ψ; omega
    obtain ⟨w, hw0, hAw⟩ := eq_transv_of_involution_finrank_one hAi2 hAi1 hr1
    exact ⟨vecToIdx w, congrArg Subtype.val <| equivSp6F2.injective <| by
      show Ai = toSp6Hom ⟨tags (vecToIdx w), tags_mem_M _⟩
      rw [hAw, toSp6Hom_tags, idxToVec_vecToIdx hw0]⟩
  choose σ hσ using hmaps_tag
  have hσ_surj : Function.Surjective σ := Finite.injective_iff_surjective.mp fun i j hij =>
    tags_injective (hconj_eq _ _ ((hσ i).trans (hij ▸ (hσ j).symm)))
  let f : V6 → V6 := fun v => if v = 0 then 0 else idxToVec (σ (vecToIdx v))
  have hf_zero : f 0 = 0 := if_pos rfl
  have hf_idx : ∀ i : Fin 63, f (idxToVec i) = idxToVec (σ i) := fun i => by
    simp [f, idxToVec_ne_zero i, vecToIdx_idxToVec]
  have hf_surj : Function.Surjective f := fun v => by
    by_cases hv : v = 0
    · exact ⟨0, hv ▸ hf_zero⟩
    · obtain ⟨i, hi⟩ := hσ_surj (vecToIdx v); exact ⟨idxToVec i, by rw [hf_idx, hi, idxToVec_vecToIdx hv]⟩
  have hf_omega : ∀ u v : V6, omega (f u) (f v) = omega u v := fun u v => by
    by_cases hu : u = 0; · simp [hu, hf_zero, om_zero_l]
    by_cases hv : v = 0; · simp [hv, hf_zero, om_zero_r]
    let iu := vecToIdx u; let iv := vecToIdx v
    rw [← idxToVec_vecToIdx hu, ← idxToVec_vecToIdx hv, hf_idx, hf_idx, f2_eq_iff,
        ← transv_comm_iff (idxToVec_ne_zero (σ iu)) (idxToVec_ne_zero (σ iv)),
        ← transv_comm_iff (idxToVec_ne_zero iu) (idxToVec_ne_zero iv),
        ← toSp6Hom_tags (σ iu), ← toSp6Hom_tags (σ iv), ← toSp6Hom_tags iu, ← toSp6Hom_tags iv]
    have hci : ∀ a b : M, Commute (toSp6Hom a) (toSp6Hom b) ↔ Commute a.1 b.1 := fun a b =>
      ⟨fun hc => by
          have : toSp6Hom (a * b) = toSp6Hom (b * a) := by rw [map_mul, map_mul, hc.eq]
          exact congrArg Subtype.val (toSp6Hom_injective this),
       fun hc => by rw [Commute, SemiconjBy, ← map_mul, ← map_mul]; congr 1; exact Subtype.ext hc.eq⟩
    rw [hci, hci]; show Commute (tags (σ iu)) (tags (σ iv)) ↔ Commute (tags iu) (tags iv)
    rw [← hσ iu, ← hσ iv]
    exact ⟨fun hc => hconj_eq _ _ (by
        rw [show τ * (tags iu * tags iv) * τ⁻¹ = (τ * tags iu * τ⁻¹) * (τ * tags iv * τ⁻¹) by group, hc.eq]; group),
      fun hc => show (τ * tags iu * τ⁻¹) * (τ * tags iv * τ⁻¹) = (τ * tags iv * τ⁻¹) * (τ * tags iu * τ⁻¹) by
        rw [show (τ * tags iu * τ⁻¹) * (τ * tags iv * τ⁻¹) = τ * (tags iu * tags iv) * τ⁻¹ by group, hc.eq]; group⟩
  have hf_add : ∀ u v : V6, f (u + v) = f u + f v := fun u v => v6_add_eq_zero <| om_nd fun y => by
    obtain ⟨x, rfl⟩ := hf_surj y
    rw [om_add_l, om_add_l, hf_omega u x, hf_omega v x, hf_omega (u + v) x, om_add_l, f2_add]
  let fL : V6 →ₗ[F2] V6 :=
    { toFun := f, map_add' := hf_add, map_smul' := fun c _ => by rcases f2_cases c with rfl | rfl <;> simp [hf_zero] }
  let Bmat : Matrix Ix Ix (F2) := fun r c => fL (Pi.single c 1) r
  have hB_mulVec : ∀ v : V6, Bmat *ᵥ v = f v := fun v => by
    have hv : v = ∑ c : Ix, v c • Pi.single c 1 := by ext t; simp [Pi.single_apply]
    change Bmat *ᵥ v = fL v; conv_rhs => rw [hv]; rw [map_sum]
    ext r; simp [Bmat, mulVec, dotProduct, mul_comm]
  let m : M := equivSp6F2.symm ⟨Bmat, mem_sp6_of_preserves_omega fun u v => by rw [hB_mulVec, hB_mulVec, hf_omega]⟩
  have hτ_eq : m.1⁻¹ * τ = 1 := eq_one_of_comm_tags fun i => by
    have hm_conj : m.1 * tags i * m.1⁻¹ = tags (σ i) := by
      have := toSp6Hom_spec m i
      change m.1 * tags i * m.1⁻¹ = tags (vecToIdx ((equivSp6F2 m).val *ᵥ idxToVec i)) at this
      rw [this, MulEquiv.apply_symm_apply]; change tags (vecToIdx (Bmat *ᵥ idxToVec i)) = tags (σ i)
      rw [hB_mulVec, hf_idx, vecToIdx_idxToVec]
    calc (m.1⁻¹ * τ) * tags i * (m.1⁻¹ * τ)⁻¹ = m.1⁻¹ * (τ * tags i * τ⁻¹) * m.1 := by group
      _ = m.1⁻¹ * (m.1 * tags i * m.1⁻¹) * m.1 := by rw [hσ i, hm_conj]
      _ = tags i := by group
  exact (eq_of_inv_mul_eq_one hτ_eq).symm ▸ m.2

/-! ### 8. Even swap factorization of `permA` -/
theorem permA_even_swaps :
    ∃ l : List (Fin 28 × Fin 28),
      Even l.length ∧ (∀ p ∈ l, p.1 ≠ p.2) ∧ (l.map fun p => Equiv.swap p.1 p.2).prod = permA :=
  ⟨permASwaps, ⟨12, rfl⟩, by decide +kernel, rfl⟩
end Mo275684.Mod1
namespace Mo275684
/-- Exported proof of `Mod1Out`. -/
noncomputable def mod1Out : Mod1Out where
  equivSp6F2 := Mod1.equivSp6F2
  sp6f2_eq_top_of_orders := Mod1.sp6f2_eq_top_of_orders
  normalizer_M_eq_M := Mod1.normalizer_M_eq_M
  permA_even_swaps := Mod1.permA_even_swaps
end Mo275684

/-! ===== MOD4 ===== -/

namespace Mo275684.Mod4

open Polynomial CliffordAlgebra Finset IntermediateField Subgroup
open scoped Polynomial Matrix Classical

/-! ### Part 1: `galEquivM : polyF2.Gal ≃* M` -/
private theorem polyF2_ne_zero (m3 : Mod3Out) : polyF2 ≠ 0 := fun h => by
  have := m3.polyF2_natDegree; rw [h, natDegree_zero] at this; omega

private theorem root_numbering_splittingField (m2 : Mod2Out) (m3 : Mod3Out) :
    ∃ αK : Fin 28 → polyF2.SplittingField, Function.Injective αK ∧
      (∀ k, aeval (αK k) polyF2 = 0) ∧
      (∀ x : polyF2.SplittingField, aeval x polyF2 = 0 → ∃ k, αK k = x) ∧
      (∃ embC : polyF2.SplittingField →ₐ[ℚ] ℂ, ∀ k, embC (αK k) = m2.rootsAt2 k) := by
  let K : Type := polyF2.SplittingField
  have hf0 := polyF2_ne_zero m3
  let embC : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let fEmb : K → ℂ := fun x => embC x
  let fK : K[X] := polyF2.map (algebraMap ℚ K)
  let fC : ℂ[X] := polyF2.map (algebraMap ℚ ℂ)
  have hfC0 : fC ≠ 0 := map_ne_zero hf0
  let SK : Finset K := fK.roots.toFinset
  let SC : Finset ℂ := univ.image m2.rootsAt2
  let TC : Finset ℂ := fC.roots.toFinset
  have hsplits : fK.Splits := SplittingField.splits polyF2
  have hSK : SK.card = 28 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots m3.polyF2_separable.map),
      hsplits.natDegree_eq_card_roots.symm, natDegree_map, m3.polyF2_natDegree]
  have hSC : SC.card = 28 := by rw [card_image_of_injective _ m2.rootsAt2_injective, card_fin]
  have hTC : TC.card ≤ 28 := (Multiset.toFinset_card_le _).trans
    ((card_roots' fC).trans_eq (by rw [natDegree_map, m3.polyF2_natDegree]))
  have hEq1 : SK.image fEmb = TC := eq_of_subset_of_card_le (fun z hz => by
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hz
    have ha' : aeval a polyF2 = 0 := by
      have h := (mem_roots (map_ne_zero hf0)).mp (Multiset.mem_toFinset.mp ha)
      rwa [IsRoot, ← eval₂_eq_eval_map] at h
    exact Multiset.mem_toFinset.mpr ((mem_roots hfC0).mpr (by
      rw [IsRoot, ← eval₂_eq_eval_map]
      change aeval (embC a) polyF2 = 0
      rw [aeval_algHom_apply embC a polyF2, ha', map_zero])))
    (by rw [card_image_of_injective _ (show Function.Injective fEmb from embC.injective), hSK]; omega)
  have hEq2 : SC = TC := eq_of_subset_of_card_le (fun z hz => by
    obtain ⟨k, _, rfl⟩ := mem_image.mp hz
    exact Multiset.mem_toFinset.mpr ((mem_roots hfC0).mpr (by
      rw [IsRoot, ← eval₂_eq_eval_map]; exact m2.rootsAt2_eval k))) (by omega)
  have hex : ∀ k : Fin 28, ∃ a : K, embC a = m2.rootsAt2 k := fun k => by
    have hk : m2.rootsAt2 k ∈ SK.image fEmb := by
      rw [hEq1, ← hEq2]; exact Finset.mem_image_of_mem _ (mem_univ k)
    obtain ⟨a, _, ha⟩ := mem_image.mp hk; exact ⟨a, ha⟩
  let αK : Fin 28 → K := fun k => Classical.choose (hex k)
  have hαemb : ∀ k, embC (αK k) = m2.rootsAt2 k := fun k => Classical.choose_spec (hex k)
  refine ⟨αK, fun i j hij => m2.rootsAt2_injective (by rw [← hαemb i, ← hαemb j, hij]),
    fun k => embC.injective (by
      have h1 := aeval_algHom_apply embC (αK k) polyF2
      rw [hαemb k, m2.rootsAt2_eval k] at h1; exact h1.symm.trans (map_zero embC).symm),
    fun x hx => by
      have hxC : embC x ∈ TC := Multiset.mem_toFinset.mpr ((mem_roots hfC0).mpr (by
        rw [IsRoot, ← eval₂_eq_eval_map]
        change aeval (embC x) polyF2 = 0
        rw [aeval_algHom_apply embC x polyF2, hx, map_zero]))
      obtain ⟨k, _, hk⟩ := mem_image.mp (hEq2 ▸ hxC)
      exact ⟨k, embC.injective (show embC (αK k) = embC x by rw [hαemb k, hk])⟩, embC, hαemb⟩

private theorem build_galEquivM (m1 : Mod1Out) (m2 : Mod2Out) (m3 : Mod3Out) :
    ∃ (αK : Fin 28 → polyF2.SplittingField) (galEquivM : polyF2.Gal ≃* M),
      Function.Injective αK ∧ (∀ k, aeval (αK k) polyF2 = 0) ∧
      (∀ x : polyF2.SplittingField, aeval x polyF2 = 0 → ∃ k, αK k = x) ∧
      (∀ (σ : polyF2.Gal) k, σ (αK k) = αK ((galEquivM σ : Equiv.Perm (Fin 28)) k)) := by
  let K : Type := polyF2.SplittingField
  obtain ⟨αK, hαinj, hαeval, hαsurj, embC, hαemb⟩ := root_numbering_splittingField m2 m3
  have map_mv : ∀ {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]
      (φ : A →ₐ[ℚ] B) (f : Fin 28 → A) (I : MvPolynomial (Fin 28) ℚ),
      φ (MvPolynomial.aeval f I) = MvPolynomial.aeval (fun k => φ (f k)) I := fun φ f I => by
    induction I using MvPolynomial.induction_on with
    | C _ => simp [φ.commutes] | add _ _ hp hq => simp [map_add, hp, hq] | mul_X _ _ hp => simp [map_mul, hp]
  have hex : ∀ (σ : polyF2.Gal) k, ∃ j, αK j = σ (αK k) := fun σ k => hαsurj _ (by
    have h1 := aeval_algHom_apply σ.toAlgHom (αK k) polyF2; rwa [hαeval k, map_zero] at h1)
  let ρFun : polyF2.Gal → Fin 28 → Fin 28 := fun σ k => Classical.choose (hex σ k)
  have hρ_spec : ∀ σ k, σ (αK k) = αK (ρFun σ k) := fun σ k => (Classical.choose_spec (hex σ k)).symm
  let ρPerm : polyF2.Gal →* Equiv.Perm (Fin 28) :=
    { toFun := fun σ =>
        { toFun := ρFun σ, invFun := ρFun σ⁻¹
          left_inv := fun k => hαinj (by rw [← hρ_spec σ⁻¹, ← hρ_spec σ]; exact σ.symm_apply_apply _)
          right_inv := fun k => hαinj (by rw [← hρ_spec σ, ← hρ_spec σ⁻¹]; exact σ.apply_symm_apply _) }
      map_one' := by ext k; exact congrArg Fin.val (hαinj (by change αK (ρFun 1 k) = αK k; rw [← hρ_spec 1 k]; rfl))
      map_mul' := fun σ τ => by
        ext k; exact congrArg Fin.val (hαinj (by
          change αK (ρFun (σ * τ) k) = αK (ρFun σ (ρFun τ k))
          rw [← hρ_spec (σ * τ) k, ← hρ_spec σ (ρFun τ k), ← hρ_spec τ k]; rfl)) }
  have hρ_inj : Function.Injective ρPerm := fun σ τ hστ => by
    have hsub : Set.EqOn (σ.toAlgHom : K →ₐ[ℚ] K) τ.toAlgHom (polyF2.rootSet K) := fun y hy => by
      obtain ⟨k, rfl⟩ := hαsurj y (mem_rootSet.mp hy).2
      change σ (αK k) = τ (αK k); rw [hρ_spec σ k, hρ_spec τ k]
      exact congrArg αK (congrArg (fun p : Equiv.Perm (Fin 28) => p k) hστ)
    exact AlgEquiv.ext fun x =>
      AlgHom.congr_fun (AlgHom.ext_of_adjoin_eq_top (SplittingField.adjoin_rootSet polyF2) hsub) x
  have hρ_mem : ∀ σ : polyF2.Gal, ρPerm σ ∈ M := fun σ =>
    m2.gal_perm_mem_M m1.normalizer_M_eq_M _ fun I hI => by
      obtain ⟨q, hq⟩ := m2.mvPoly_invariant_at2_mem_rat m1.normalizer_M_eq_M I hI
      have hα_rat : MvPolynomial.aeval αK I = algebraMap ℚ K q := embC.injective
        (show embC (MvPolynomial.aeval αK I) = embC (algebraMap ℚ K q) by
          rw [map_mv embC αK I, show (fun k => embC (αK k)) = m2.rootsAt2 from funext hαemb, hq, embC.commutes]; rfl)
      have hσ_eq : MvPolynomial.aeval (αK ∘ ρPerm σ) I = MvPolynomial.aeval αK I := by
        have hcomp : αK ∘ ρPerm σ = fun k => σ.toAlgHom (αK k) := funext fun k => (hρ_spec σ k).symm
        calc MvPolynomial.aeval (αK ∘ ρPerm σ) I
            = MvPolynomial.aeval (fun k => σ.toAlgHom (αK k)) I := congrArg (fun f => MvPolynomial.aeval f I) hcomp
          _ = σ.toAlgHom (MvPolynomial.aeval αK I) := (map_mv σ.toAlgHom αK I).symm
          _ = algebraMap ℚ K q := by rw [hα_rat]; exact σ.commutes q
          _ = MvPolynomial.aeval αK I := hα_rat.symm
      have heq := congrArg embC hσ_eq; rw [map_mv embC _ I, map_mv embC _ I] at heq
      simpa [Function.comp_def, hαemb] using heq
  let ρM : polyF2.Gal →* M := ρPerm.codRestrict M hρ_mem
  let ρS : polyF2.Gal →* OMA.S_mo_275684.Sp6F2 := m1.equivSp6F2.toMonoidHom.comp ρM
  have hρM_inj : Function.Injective ρM := fun _ _ h => hρ_inj (congrArg Subtype.val h)
  have hρS_inj : Function.Injective ρS := m1.equivSp6F2.injective.comp hρM_inj
  have htop : ρS.range = ⊤ := by
    apply m1.sp6f2_eq_top_of_orders
    · obtain ⟨σ, hσ⟩ := m3.exists_order_9; exact ⟨ρS σ, ⟨σ, rfl⟩, (orderOf_injective ρS hρS_inj σ).trans hσ⟩
    · obtain ⟨σ, hσ⟩ := m3.exists_order_10; exact ⟨ρS σ, ⟨σ, rfl⟩, (orderOf_injective ρS hρS_inj σ).trans hσ⟩
    · obtain ⟨σ, hσ⟩ := m3.exists_order_7; exact ⟨ρS σ, ⟨σ, rfl⟩, (orderOf_injective ρS hρS_inj σ).trans hσ⟩
  exact ⟨αK, MulEquiv.ofBijective ρM ⟨hρM_inj, fun g => by
    obtain ⟨σ, hσ⟩ : m1.equivSp6F2 g ∈ ρS.range := by rw [htop]; trivial
    exact ⟨σ, m1.equivSp6F2.injective hσ⟩⟩, hαinj, hαeval, hαsurj, hρ_spec⟩

/-! ### Part 2: Clifford algebra `Cl(Q28 F)` and explicit spin elements -/
abbrev Vec28 (F : Type*) [Field F] := Fin 28 → F
abbrev Mat28 (F : Type*) := Matrix (Fin 28) (Fin 28) F
noncomputable def Q28 (F : Type*) [Field F] : QuadraticForm F (Vec28 F) :=
  QuadraticMap.weightedSumSquares F (fun _ : Fin 28 => (1 : F))
noncomputable abbrev Cl (F : Type*) [Field F] := CliffordAlgebra (Q28 F)
noncomputable abbrev SG (F : Type*) [Field F] := spinGroup (Q28 F)
noncomputable def e (F : Type*) [Field F] (k : Fin 28) : Cl F :=
  ι (Q28 F) (Pi.single k 1)
theorem Q28_apply {F : Type*} [Field F] (v : Vec28 F) : Q28 F v = ∑ k : Fin 28, v k * v k := by
  simp [Q28, QuadraticMap.weightedSumSquares_apply]
theorem Q28_single {F : Type*} [Field F] (k : Fin 28) : Q28 F (Pi.single k (1 : F)) = 1 := by
  rw [Q28_apply, sum_eq_single k (fun _ _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
theorem Q28_single_pm_single {F : Type*} [Field F] {a b : Fin 28} (hab : a ≠ b) (s : F) (hs : s * s = 1) :
    Q28 F (Pi.single a (1 : F) + s • Pi.single b 1) = 2 := by
  rw [Q28_apply, ← add_sum_erase _ _ (mem_univ a),
    ← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm, mem_univ b⟩),
    sum_eq_zero (fun x hx => by
      simp [Pi.single_eq_of_ne (mem_erase.mp (mem_erase.mp hx).2).1,
        Pi.single_eq_of_ne (mem_erase.mp hx).1]), add_zero]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm, mul_zero, add_zero, zero_add, mul_one, hs]; norm_num
@[simp] theorem e_mul_self (F : Type*) [Field F] (k : Fin 28) : e F k * e F k = 1 := by
  unfold e; rw [ι_sq_scalar, Q28_single, map_one]
theorem e_anticomm {F : Type*} [Field F] {a b : Fin 28} (hab : a ≠ b) :
    e F a * e F b = -(e F b * e F a) := by
  have hsum : (e F a + e F b) * (e F a + e F b) = 2 := by
    have hQ := Q28_single_pm_single (F := F) hab 1 (by norm_num); rw [one_smul] at hQ
    unfold e; rw [← map_add, ι_sq_scalar, hQ, map_ofNat]
  have hexp : (e F a + e F b) * (e F a + e F b) =
      e F a * e F a + e F a * e F b + e F b * e F a + e F b * e F b := by noncomm_ring
  rw [hexp, e_mul_self, e_mul_self] at hsum
  apply eq_neg_of_add_eq_zero_left; apply add_right_cancel (b := (1 : Cl F) + 1)
  calc e F a * e F b + e F b * e F a + (1 + 1) = 1 + e F a * e F b + e F b * e F a + 1 := by abel
    _ = 2 := hsum
    _ = 0 + (1 + 1) := by norm_num
theorem star_e (F : Type*) [Field F] (k : Fin 28) : star (e F k) = -(e F k) := by
  simp [e, star_def, involute_ι, reverse_ι]
theorem ι_eq_sum_e {F : Type*} [Field F] (v : Vec28 F) : ι (Q28 F) v = ∑ k : Fin 28, v k • e F k := by
  have hv : v = ∑ k : Fin 28, v k • Pi.single k (1 : F) := by ext j; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul]; rfl
private theorem neg_one_pow_comm {A : Type*} [Ring A] (n : ℕ) (a : A) :
    a * (-1 : A) ^ n = (-1 : A) ^ n * a := by
  induction n with | zero => simp | succ n ih => simp [pow_succ, ih]
private theorem mul_prod_anticomm {A : Type*} [Ring A] (x : A) : ∀ {l : List A},
    (∀ y ∈ l, x * y = -(y * x)) → l.prod * x = (-1 : A) ^ l.length * (x * l.prod)
  | [], _ => by simp
  | y :: ys, h => by
    calc (y :: ys).prod * x = y * (ys.prod * x) := by simp [mul_assoc]
      _ = y * ((-1 : A) ^ ys.length * (x * ys.prod)) := by rw [mul_prod_anticomm x fun z hz => h z (by simp [hz])]
      _ = (-1 : A) ^ ys.length * ((y * x) * ys.prod) := by simp only [← mul_assoc, neg_one_pow_comm]
      _ = (-1 : A) ^ ys.length * (-(x * y) * ys.prod) := by rw [h y (by simp), neg_neg]
      _ = (-1 : A) ^ (y :: ys).length * (x * (y :: ys).prod) := by simp [pow_succ, mul_assoc]
private theorem anticomm_list_prod_sq {A : Type*} [Ring A] (c : A) (hc : ∀ x : A, c * x = x * c) :
    ∀ {l : List A}, (∀ x ∈ l, x * x = c) → l.Pairwise (fun x y => x * y = -(y * x)) →
      l.prod * l.prod = (-1 : A) ^ (l.length * (l.length - 1) / 2) * c ^ l.length
  | [], _, _ => by simp
  | x :: xs, hsq, hp => by
    rw [List.pairwise_cons] at hp
    have ih := anticomm_list_prod_sq c hc (l := xs) (fun y hy => hsq y (by simp [hy])) hp.2
    have hlen : (xs.length + 1) * xs.length / 2 = xs.length + xs.length * (xs.length - 1) / 2 := by
      cases xs with
      | nil => simp
      | cons _ zs =>
        simp only [List.length_cons, Nat.add_sub_cancel]
        rw [show (zs.length + 2) * (zs.length + 1) = 2 * (zs.length + 1) + (zs.length + 1) * zs.length by ring,
          Nat.mul_add_div (by decide)]
    calc (x :: xs).prod * (x :: xs).prod = x * (xs.prod * x) * xs.prod := by simp [mul_assoc]
      _ = x * ((-1 : A) ^ xs.length * (x * xs.prod)) * xs.prod := by rw [mul_prod_anticomm x hp.1]
      _ = (-1 : A) ^ xs.length * ((x * x) * (xs.prod * xs.prod)) := by
          rw [← mul_assoc x, neg_one_pow_comm, mul_assoc ((-1 : A) ^ xs.length),
            mul_assoc ((-1 : A) ^ xs.length), mul_assoc x, mul_assoc x, ← mul_assoc x x]
      _ = (-1 : A) ^ xs.length * (c * ((-1 : A) ^ (xs.length * (xs.length - 1) / 2) * c ^ xs.length)) := by
          rw [hsq x (by simp), ih]
      _ = (-1 : A) ^ (xs.length + xs.length * (xs.length - 1) / 2) * c ^ (xs.length + 1) := by
          rw [← mul_assoc c, hc, mul_assoc ((-1 : A) ^ (xs.length * (xs.length - 1) / 2)),
            ← mul_assoc ((-1 : A) ^ xs.length), ← pow_add, pow_succ']
      _ = (-1 : A) ^ ((x :: xs).length * ((x :: xs).length - 1) / 2) * c ^ (x :: xs).length := by
          simp only [List.length_cons, Nat.add_sub_cancel, hlen]
theorem pair_mem_spinGroup {F : Type*} [Field F] (x y : Vec28 F) {c : F}
    (hx : Q28 F x = c) (hy : Q28 F y = c) (hc : c ≠ 0) :
    c⁻¹ • (ι (Q28 F) x * ι (Q28 F) y) ∈ SG F := by
  have mkU : ∀ (v : Vec28 F) {d : F}, Q28 F v = d → d ≠ 0 →
      ∃ u : (Cl F)ˣ, (u : Cl F) = ι (Q28 F) v ∧
        u ∈ lipschitzGroup (Q28 F) := fun v {d} hQ hd =>
    ⟨⟨ι (Q28 F) v, d⁻¹ • ι (Q28 F) v,
      by rw [mul_smul_comm, ι_sq_scalar, hQ, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hd, map_one],
      by rw [smul_mul_assoc, ι_sq_scalar, hQ, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hd, map_one]⟩,
      rfl, subset_closure ⟨v, rfl⟩⟩
  obtain ⟨ux', hux', hux'L⟩ := mkU (c⁻¹ • x)
    (by rw [QuadraticMap.map_smul, hx, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hc, mul_one]) (inv_ne_zero hc)
  obtain ⟨uy, huy, huyL⟩ := mkU y hy hc
  have hval : c⁻¹ • (ι (Q28 F) x * ι (Q28 F) y) = (ux' * uy : (Cl F)ˣ) := by
    simp only [Units.val_mul, hux', huy, map_smul, smul_mul_assoc]
  have hstar : star (c⁻¹ • (ι (Q28 F) x * ι (Q28 F) y)) = c⁻¹ • (ι (Q28 F) y * ι (Q28 F) x) := by
    simp [star_def, involute_ι, reverse_ι]
  have hinv : ∀ a b : Vec28 F, Q28 F a = c → Q28 F b = c →
      c⁻¹ • (ι (Q28 F) a * ι (Q28 F) b) * (c⁻¹ • (ι (Q28 F) b * ι (Q28 F) a)) = 1 := fun a b ha hb => by
    rw [smul_mul_smul_comm]
    have hm : (ι (Q28 F) a * ι (Q28 F) b) * (ι (Q28 F) b * ι (Q28 F) a) = algebraMap F _ (c * c) := by
      calc _ = ι (Q28 F) a * (ι (Q28 F) b * ι (Q28 F) b) * ι (Q28 F) a := by simp only [mul_assoc]
        _ = algebraMap F _ c * (ι (Q28 F) a * ι (Q28 F) a) := by
            rw [ι_sq_scalar, hb, mul_assoc, Algebra.commutes, ← mul_assoc, Algebra.commutes]
        _ = algebraMap F _ (c * c) := by rw [ι_sq_scalar, ha, ← map_mul]
    rw [hm, Algebra.smul_def, ← map_mul, show c⁻¹ * c⁻¹ * (c * c) = 1 by field_simp, map_one]
  refine ⟨⟨⟨ux' * uy, Subgroup.mul_mem _ hux'L huyL, hval.symm⟩,
    by rw [hstar]; exact hinv y x hy hx, by rw [hstar]; exact hinv x y hx hy⟩, ?_⟩
  change c⁻¹ • (ι (Q28 F) x * ι (Q28 F) y) ∈ evenOdd (Q28 F) 0
  rw [show c⁻¹ • (ι (Q28 F) x * ι (Q28 F) y) = ι (Q28 F) (c⁻¹ • x) * ι (Q28 F) y by rw [map_smul, smul_mul_assoc]]
  exact ι_mul_ι_mem_evenOdd_zero _ _ _
private theorem e_prod_comm_nodup {F : Type*} [Field F] (k : Fin 28) :
    ∀ (js : List (Fin 28)), js.Nodup → (js.map (e F)).prod * e F k =
      (if k ∈ js then (-1 : Cl F) ^ (js.length - 1)
       else (-1 : Cl F) ^ js.length) * (e F k * (js.map (e F)).prod)
  | [], _ => by simp
  | j :: js, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.prod_cons, List.mem_cons, List.length_cons, Nat.add_sub_cancel]
    rw [mul_assoc, e_prod_comm_nodup k js hnd.2]
    by_cases hjk : j = k
    · subst hjk; simp only [true_or, ↓reduceIte, hnd.1, ← mul_assoc, neg_one_pow_comm]
    · simp only [Ne.symm hjk, false_or]
      by_cases hmem : k ∈ js
      · simp only [hmem, ↓reduceIte]
        rw [← mul_assoc (e F j), neg_one_pow_comm, mul_assoc ((-1 : _) ^ _),
          ← mul_assoc (e F j), e_anticomm hjk, neg_mul, mul_neg]
        have hpos := List.length_pos_of_mem hmem
        have hpow : -((-1 : Cl F) ^ (js.length - 1)) = (-1) ^ js.length := by
          conv_rhs => rw [show js.length = (js.length - 1) + 1 by omega, pow_succ]; simp
        rw [← hpow]; simp [mul_assoc]
      · simp only [hmem, ↓reduceIte]
        rw [← mul_assoc (e F j), neg_one_pow_comm, mul_assoc ((-1 : _) ^ _),
          ← mul_assoc (e F j), e_anticomm hjk, neg_mul, mul_neg]; simp [pow_succ, mul_assoc]
noncomputable def signTwist (F : Type*) [Field F] : Cl F :=
  (([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List (Fin 28)).map (e F)).prod
theorem signTwist_sq (F : Type*) [Field F] : signTwist F * signTwist F = 1 := by
  let idx : List (Fin 28) := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
  have h := anticomm_list_prod_sq (1 : Cl F) (fun _ => by simp) (l := idx.map (e F))
    (fun _ hx => by obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact e_mul_self F k)
    (List.pairwise_map.mpr (List.Pairwise.imp (fun h => e_anticomm h) (by decide : idx.Pairwise (· ≠ ·))))
  change (idx.map (e F)).prod * (idx.map (e F)).prod = 1; rw [h]; norm_num [idx]
theorem signTwist_mem_spinGroup (F : Type*) [Field F] : signTwist F ∈ SG F := by
  have hp : ∀ a b : Fin 28, e F a * e F b ∈ SG F := fun a b => by
    simpa [e] using pair_mem_spinGroup (F := F) (Pi.single a 1) (Pi.single b 1) (Q28_single a) (Q28_single b) one_ne_zero
  rw [show signTwist F = (e F 16 * e F 17) * (e F 18 * e F 19) * (e F 20 * e F 21) *
      (e F 22 * e F 23) * (e F 24 * e F 25) * (e F 26 * e F 27) by simp [signTwist, mul_assoc]]
  exact mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (hp 16 17) (hp 18 19)) (hp 20 21))
    (hp 22 23)) (hp 24 25)) (hp 26 27)
theorem signTwist_conj_e (F : Type*) [Field F] (k : Fin 28) :
    signTwist F * e F k * star (signTwist F) = if k.val < 16 then e F k else -(e F k) := by
  have hstar : star (signTwist F) = signTwist F := by
    have h1 : star (signTwist F) = star (signTwist F) * (signTwist F * signTwist F) := by rw [signTwist_sq F, mul_one]
    rwa [← mul_assoc, pinGroup.star_mul_self_of_mem (signTwist_mem_spinGroup F).1, one_mul] at h1
  let idx : List (Fin 28) := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
  rw [hstar, show signTwist F = (idx.map (e F)).prod from rfl, e_prod_comm_nodup k idx (by decide)]
  have hmem : k ∈ idx ↔ ¬ k.val < 16 := (by decide : ∀ x : Fin 28,
    x ∈ ([16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List (Fin 28)) ↔ ¬ x.val < 16) k
  rw [show idx.length = 12 from rfl]
  by_cases hlt : k.val < 16
  · simp only [show k ∉ idx from fun h => hmem.mp h hlt, hlt, ↓reduceIte]
    norm_num; rw [mul_assoc, show (idx.map (e F)).prod = signTwist F from rfl, signTwist_sq F, mul_one]
  · simp only [hmem.mpr hlt, hlt, ↓reduceIte]
    norm_num; rw [mul_assoc, show (idx.map (e F)).prod = signTwist F from rfl, signTwist_sq F, mul_one]
noncomputable def transGen (F : Type*) [Field F] (a b : Fin 28) : Cl F := e F a - e F b
theorem transGen_eq_ι {F : Type*} [Field F] (a b : Fin 28) :
    transGen F a b = ι (Q28 F) (Pi.single a 1 - Pi.single b 1) := by simp [transGen, e, map_sub]
theorem Q28_single_sub_single {F : Type*} [Field F] {a b : Fin 28} (hab : a ≠ b) :
    Q28 F (Pi.single a (1 : F) - Pi.single b 1) = 2 := by
  simpa [neg_one_smul, ← sub_eq_add_neg] using Q28_single_pm_single (F := F) hab (-1) (by norm_num)
theorem transGen_sq {F : Type*} [Field F] {a b : Fin 28} (hab : a ≠ b) :
    transGen F a b * transGen F a b = 2 := by
  rw [transGen_eq_ι, ι_sq_scalar, Q28_single_sub_single hab, map_ofNat]
theorem transGen_anticomm {F : Type*} [Field F] {a b c d : Fin 28}
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    transGen F a b * transGen F c d = -(transGen F c d * transGen F a b) := by
  unfold transGen; rw [sub_mul, mul_sub, mul_sub, sub_mul, mul_sub, mul_sub,
    e_anticomm hac, e_anticomm had, e_anticomm hbc, e_anticomm hbd]; abel
theorem transGen_conj_e {F : Type*} [Field F] [CharZero F] {a b : Fin 28} (hab : a ≠ b) (k : Fin 28) :
    (2 : F)⁻¹ • (transGen F a b * e F k * star (transGen F a b)) = e F (Equiv.swap a b k) := by
  rw [show star (transGen F a b) = -(transGen F a b) by simp [transGen, star_e]; abel, mul_neg, smul_neg]
  have hneg2 : ∀ z : Cl F, -((2 : F)⁻¹ • (-(2 * z))) = z := fun z => by
    rw [smul_neg, neg_neg, show (2 : Cl F) = algebraMap F _ 2 by rw [map_ofNat],
      Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : F) ≠ 0), map_one, one_mul]
  by_cases hka : k = a
  · subst hka; rw [Equiv.swap_apply_left, show transGen F k b * e F k * transGen F k b = -(2 * e F b) by
      unfold transGen; rw [sub_mul, e_mul_self, sub_mul, one_mul, mul_sub, mul_assoc, e_anticomm hab.symm,
        neg_mul, e_mul_self, mul_one, mul_assoc (e F k), e_mul_self, mul_one,
        show (2 : Cl F) = 1 + 1 by norm_num, add_mul, one_mul]; abel, hneg2]
  · by_cases hkb : k = b
    · subst hkb; rw [Equiv.swap_apply_right, show transGen F a k * e F k * transGen F a k = -(2 * e F a) by
        unfold transGen; rw [sub_mul, e_mul_self, sub_mul, one_mul, mul_sub, mul_assoc, e_anticomm hka,
          mul_neg, ← mul_assoc, e_mul_self, one_mul, mul_assoc, e_mul_self, mul_one,
          show (2 : Cl F) = 1 + 1 by norm_num, add_mul, one_mul]; abel, hneg2]
    · rw [Equiv.swap_apply_of_ne_of_ne hka hkb, show transGen F a b * e F k * transGen F a b = -(2 * e F k) by
        have hcomm : e F k * transGen F a b = -(transGen F a b * e F k) := by
          unfold transGen; rw [mul_sub, sub_mul, e_anticomm hka, e_anticomm hkb]; abel
        rw [mul_assoc, hcomm, mul_neg, ← mul_assoc, transGen_sq hab], hneg2]
private theorem transGen_conj_e_two (F : Type*) [Field F] [CharZero F] {a b : Fin 28} (hab : a ≠ b) (j : Fin 28) :
    transGen F a b * e F j * star (transGen F a b) = (2 : F) • e F (Equiv.swap a b j) := by
  simpa [smul_smul] using congrArg (fun z => (2 : F) • z) (transGen_conj_e (F := F) hab j)
private theorem permB_apply (k : Fin 28) :
    permB k = Equiv.swap 0 1 (Equiv.swap 4 14 (Equiv.swap 5 15
      (Equiv.swap 16 17 (Equiv.swap 24 25 (Equiv.swap 26 27 k))))) := by
  simp [permB, permBSwaps, Equiv.Perm.mul_apply]
noncomputable def liftB (F : Type*) [Field F] : Cl F :=
  (8 : F)⁻¹ • (transGen F 0 1 * transGen F 4 14 * transGen F 5 15 *
    transGen F 16 17 * transGen F 24 25 * transGen F 26 27)
theorem liftB_mem_spinGroup (F : Type*) [Field F] [CharZero F] : liftB F ∈ SG F := by
  have hp : ∀ a b c d : Fin 28, a ≠ b → c ≠ d →
      (2 : F)⁻¹ • (transGen F a b * transGen F c d) ∈ SG F := fun a b c d hab hcd => by
    rw [transGen_eq_ι, transGen_eq_ι]
    exact pair_mem_spinGroup _ _ (Q28_single_sub_single hab) (Q28_single_sub_single hcd) (by norm_num)
  rw [show liftB F = ((2 : F)⁻¹ • (transGen F 0 1 * transGen F 4 14)) *
      ((2 : F)⁻¹ • (transGen F 5 15 * transGen F 16 17)) *
      ((2 : F)⁻¹ • (transGen F 24 25 * transGen F 26 27)) by
    simp only [liftB, smul_mul_smul_comm, mul_assoc]; congr 1; norm_num]
  exact mul_mem (mul_mem (hp 0 1 4 14 (by decide) (by decide))
    (hp 5 15 16 17 (by decide) (by decide))) (hp 24 25 26 27 (by decide) (by decide))
theorem liftB_conj_e (F : Type*) [Field F] [CharZero F] (k : Fin 28) :
    liftB F * e F k * star (liftB F) = e F (permB k) := by
  rw [show star (liftB F) = (8 : F)⁻¹ • (star (transGen F 26 27) * star (transGen F 24 25) *
      star (transGen F 16 17) * star (transGen F 5 15) * star (transGen F 4 14) * star (transGen F 0 1)) by
    simp [liftB, mul_assoc], liftB, permB_apply]
  calc _ = ((8 : F)⁻¹ * (8 : F)⁻¹) • (transGen F 0 1 * (transGen F 4 14 * (transGen F 5 15 *
          (transGen F 16 17 * (transGen F 24 25 * (transGen F 26 27 * e F k *
            star (transGen F 26 27)) * star (transGen F 24 25)) * star (transGen F 16 17)) *
          star (transGen F 5 15)) * star (transGen F 4 14)) * star (transGen F 0 1)) := by
        simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    _ = ((8 : F)⁻¹ * (8 : F)⁻¹) • ((2 : F) • ((2 : F) • ((2 : F) • ((2 : F) • ((2 : F) •
          ((2 : F) • e F (Equiv.swap 0 1 (Equiv.swap 4 14 (Equiv.swap 5 15
            (Equiv.swap 16 17 (Equiv.swap 24 25 (Equiv.swap 26 27 k)))))))))))) := by
        rw [transGen_conj_e_two F (by decide)]; simp only [mul_smul_comm, smul_mul_assoc]
        rw [transGen_conj_e_two F (by decide)]; simp only [mul_smul_comm, smul_mul_assoc]
        rw [transGen_conj_e_two F (by decide)]; simp only [mul_smul_comm, smul_mul_assoc]
        rw [transGen_conj_e_two F (by decide)]; simp only [mul_smul_comm, smul_mul_assoc]
        rw [transGen_conj_e_two F (by decide)]; simp only [mul_smul_comm, smul_mul_assoc]
        rw [transGen_conj_e_two F (by decide)]
    _ = _ := by simp only [smul_smul]; norm_num
theorem liftB_sq (F : Type*) [Field F] [CharZero F] : liftB F * liftB F = -1 := by
  let pairs : List (Fin 28 × Fin 28) := [(0, 1), (4, 14), (5, 15), (16, 17), (24, 25), (26, 27)]
  let ls : List (Cl F) := pairs.map fun p => transGen F p.1 p.2
  have h := anticomm_list_prod_sq (2 : Cl F)
    (fun x => by rw [show (2 : Cl F) = algebraMap F _ 2 by rw [map_ofNat]]; exact Algebra.commutes 2 x)
    (l := ls) (fun _ hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      simp only [pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
      exact transGen_sq (by rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
    (List.pairwise_map.mpr (List.Pairwise.imp (fun h => transGen_anticomm h.1 h.2.1 h.2.2.1 h.2.2.2)
      (by decide : pairs.Pairwise fun p q => p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)))
  rw [show liftB F = (8 : F)⁻¹ • ls.prod by simp [liftB, ls, pairs, mul_assoc],
    smul_mul_smul_comm, h, show ls.length = 6 from rfl, show 6 * (6 - 1) / 2 = 15 from rfl,
    show (-1 : Cl F) ^ 15 = -1 from (by decide : Odd 15).neg_one_pow,
    show (2 : Cl F) ^ 6 = algebraMap F _ (2 ^ 6) by rw [map_pow, map_ofNat],
    neg_one_mul, ← map_neg, Algebra.smul_def, ← map_mul]; norm_num
theorem lift_hom {G S : Type*} [Group G] [Group S] (act : G → S →* S)
    (comp : ∀ g h z, act (g * h) z = act g (act h z)) (Z : S) (d : G →* S)
    (fixed_d : ∀ g h, act g (d h) = d h)
    (fixed : ∀ g h, act g (Z * d h * (act h Z)⁻¹) = Z * d h * (act h Z)⁻¹) (g h : G) :
    Z * d (g * h) * (act (g * h) Z)⁻¹ = Z * d g * (act g Z)⁻¹ * (Z * d h * (act h Z)⁻¹) := by
  rw [← fixed g h, map_mul d, map_mul (act g), map_mul (act g), map_inv, fixed_d, comp]; group
theorem no_section {G S : Type*} [Group G] [Group S] (p : S →* G) (x : G) (hx : x * x = 1)
    (bad : ∀ y, p y = x → y * y ≠ 1) : ¬ ∃ s : G →* S, p.comp s = MonoidHom.id G := by
  rintro ⟨s, hs⟩; exact bad (s x) (DFunLike.congr_fun hs x) (by rw [← map_mul, hx, map_one])
theorem surjective_lift {A C B : Type} [Group A] [Group C] [Group B] (π : C →* B) (ρ : A →* C)
    (hcard : Nat.card π.ker = 2) (hnonsplit : ¬ ∃ s : B →* C, π.comp s = MonoidHom.id B)
    (hproj : Function.Surjective (π.comp ρ)) : Function.Surjective ρ := by
  let p : ρ.range →* B := π.comp ρ.range.subtype
  have hp : Function.Surjective p := fun b => let ⟨a, ha⟩ := hproj b; ⟨ρ.rangeRestrict a, ha⟩
  have hker : p.ker ≠ ⊥ := fun h => hnonsplit (let e := MulEquiv.ofBijective p ⟨p.ker_eq_bot_iff.mp h, hp⟩
    ⟨ρ.range.subtype.comp e.symm.toMonoidHom, by ext b; exact e.apply_symm_apply b⟩)
  obtain ⟨x, hx, hx1⟩ : ∃ x ∈ p.ker, x ≠ 1 := by
    by_contra! hn; exact hker (bot_unique fun x hx => mem_bot.mpr (hn x hx))
  obtain ⟨_, _, huniq⟩ := (Nat.card_eq_two_iff' (1 : π.ker)).mp hcard
  have hall : π.ker ≤ ρ.range := fun y hy => by
    by_cases hy1 : (⟨y, hy⟩ : π.ker) = 1
    · rw [show y = 1 from congrArg Subtype.val hy1]; exact ρ.range.one_mem
    · have hx1' : (⟨x.1, hx⟩ : π.ker) ≠ 1 := fun h => hx1 (Subtype.ext (congrArg (fun z : π.ker => z.1) h))
      have he : y = x.1 := congrArg Subtype.val ((huniq ⟨y, hy⟩ hy1).trans (huniq ⟨x.1, hx⟩ hx1').symm)
      rw [he]; exact x.2
  intro c; obtain ⟨a, ha⟩ := hproj (π c)
  have hm : (ρ a)⁻¹ * c ∈ π.ker := by
    change π ((ρ a)⁻¹ * c) = 1; rw [map_mul, map_inv, show π (ρ a) = π c from ha, inv_mul_cancel]
  have hmem := ρ.range.mul_mem ⟨a, rfl⟩ (hall hm)
  exact MonoidHom.mem_range.mp (by simpa using hmem)

/-! ### Part 3: Exterior representation, Clifford basis, and `ker(spinToMat) = {±1}` -/
private theorem sd_of_mem {a : Fin 28} {S : Finset (Fin 28)} (ha : a ∈ S) :
    symmDiff ({a} : Finset (Fin 28)) S = S.erase a := by
  ext x; simp only [mem_symmDiff, mem_singleton, mem_erase]
  exact ⟨fun h => h.elim (fun ⟨he, hm⟩ => absurd (he ▸ ha) hm) (fun ⟨h1, h2⟩ => ⟨h2, h1⟩),
    fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩⟩
private theorem sd_of_notMem {a : Fin 28} {S : Finset (Fin 28)} (ha : a ∉ S) :
    symmDiff ({a} : Finset (Fin 28)) S = insert a S := by
  ext x; simp only [mem_symmDiff, mem_singleton, mem_insert]
  exact ⟨fun h => h.elim (fun ⟨he, _⟩ => Or.inl he) (fun ⟨h1, _⟩ => Or.inr h1),
    fun h => h.elim (fun he => Or.inl ⟨he, he ▸ ha⟩) (fun h1 => Or.inr ⟨h1, fun he => ha (he ▸ h1)⟩)⟩
private def signLt (F : Type*) [Field F] (k : Fin 28) (S : Finset (Fin 28)) : F :=
  (-1 : F) ^ (S.filter (· < k)).card
private def repGen (F : Type*) [Field F] (k : Fin 28) : Module.End F (Finset (Fin 28) → F) where
  toFun f S := signLt F k S * f (symmDiff {k} S)
  map_add' _ _ := funext fun _ => by simp [mul_add]
  map_smul' _ _ := funext fun _ => by simp [mul_left_comm]
private theorem signLt_symmDiff_eq {F : Type*} [Field F] {a b : Fin 28} (h : b ≤ a) (S : Finset (Fin 28)) :
    signLt F b (symmDiff {a} S) = signLt F b S := by
  have hf : (symmDiff ({a} : Finset (Fin 28)) S).filter (· < b) = S.filter (· < b) := by
    ext x; simp only [mem_filter, mem_symmDiff, mem_singleton]
    exact ⟨fun ⟨hx, hlt⟩ => ⟨hx.elim (fun ⟨he, _⟩ => absurd (lt_of_lt_of_le hlt h) (he ▸ lt_irrefl _)) And.left, hlt⟩,
      fun ⟨hx, hlt⟩ => ⟨Or.inr ⟨hx, ne_of_lt (lt_of_lt_of_le hlt h)⟩, hlt⟩⟩
  simp [signLt, hf]
private theorem signLt_symmDiff_lt {F : Type*} [Field F] {a b : Fin 28} (hab : a < b) (S : Finset (Fin 28)) :
    signLt F b (symmDiff {a} S) = -(signLt F b S) := by
  let T := S.filter (· < b)
  have hf : (symmDiff ({a} : Finset (Fin 28)) S).filter (· < b) = symmDiff {a} T := by
    ext x; simp only [T, mem_filter, mem_symmDiff, mem_singleton]
    exact ⟨fun ⟨h, hxb⟩ => h.elim (fun ⟨he, ha⟩ => Or.inl ⟨he, fun h' => ha h'.1⟩) (fun ⟨hx, hxa⟩ => Or.inr ⟨⟨hx, hxb⟩, hxa⟩),
      fun h => h.elim (fun ⟨he, ha⟩ => ⟨Or.inl ⟨he, fun h' => ha ⟨h', he ▸ hab⟩⟩, he ▸ hab⟩) (fun ⟨⟨hx, hxb⟩, hxa⟩ => ⟨Or.inr ⟨hx, hxa⟩, hxb⟩)⟩
  unfold signLt; rw [hf]; change (-1 : F) ^ (symmDiff ({a} : Finset (Fin 28)) T).card = -((-1 : F) ^ T.card)
  by_cases ha : a ∈ T
  · rw [sd_of_mem ha, card_erase_of_mem ha]
    have := card_pos.mpr ⟨a, ha⟩; conv_rhs => rw [show T.card = (T.card - 1) + 1 by omega, pow_succ]; simp
  · rw [sd_of_notMem ha, card_insert_of_notMem ha, pow_succ]; simp
private theorem repGen_mul_self (F : Type*) [Field F] (k : Fin 28) : repGen F k * repGen F k = 1 :=
  LinearMap.ext fun f => funext fun S => by
    change signLt F k S * (signLt F k (symmDiff {k} S) * f (symmDiff {k} (symmDiff {k} S))) = f S
    rw [signLt_symmDiff_eq le_rfl, symmDiff_symmDiff_cancel_left]
    simp only [signLt, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
private theorem repGen_anticomm {F : Type*} [Field F] {a b : Fin 28} (hab : a ≠ b) :
    repGen F a * repGen F b + repGen F b * repGen F a = 0 := by
  have hlt : ∀ x y : Fin 28, x < y → repGen F x * repGen F y + repGen F y * repGen F x = 0 :=
    fun x y hxy => LinearMap.ext fun f => funext fun S => by
      change signLt F x S * (signLt F y (symmDiff {x} S) * f (symmDiff {y} (symmDiff {x} S))) +
        signLt F y S * (signLt F x (symmDiff {y} S) * f (symmDiff {x} (symmDiff {y} S))) = 0
      rw [signLt_symmDiff_lt hxy, signLt_symmDiff_eq (le_of_lt hxy),
        show symmDiff ({y} : Finset (Fin 28)) (symmDiff {x} S) = symmDiff {x} (symmDiff {y} S) by
          ext z; simp only [mem_symmDiff, mem_singleton]; tauto]; ring
  rcases lt_or_gt_of_ne hab with h | h
  · exact hlt a b h
  · rw [add_comm]; exact hlt b a h
private noncomputable def repMap (F : Type*) [Field F] : Vec28 F →ₗ[F] Module.End F (Finset (Fin 28) → F) where
  toFun v := ∑ k : Fin 28, v k • repGen F k
  map_add' _ _ := by simp [add_smul, sum_add_distrib]
  map_smul' _ _ := by simp [smul_sum, smul_smul]
private noncomputable def rep (F : Type*) [Field F] [CharZero F] :
    Cl F →ₐ[F] Module.End F (Finset (Fin 28) → F) :=
  lift (Q28 F) ⟨repMap F, fun v => by
    have h2 : (2 : F) • (repMap F v * repMap F v) = (2 : F) • algebraMap F _ (Q28 F v) := by
      have hexp : repMap F v * repMap F v =
          ∑ a : Fin 28, ∑ b : Fin 28, (v a * v b) • (repGen F a * repGen F b) := by
        simp only [repMap, LinearMap.coe_mk, AddHom.coe_mk, sum_mul, mul_sum, smul_mul_smul_comm]
        exact sum_comm
      have hswap : repMap F v * repMap F v =
          ∑ a : Fin 28, ∑ b : Fin 28, (v a * v b) • (repGen F b * repGen F a) := by
        rw [hexp]; conv_lhs => rw [sum_comm]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [mul_comm (v b) (v a)]
      rw [two_smul]
      conv_lhs => arg 1; rw [hexp]
      conv_lhs => arg 2; rw [hswap]
      rw [← sum_add_distrib]
      have hinner : ∀ a : Fin 28,
          (∑ b : Fin 28, (v a * v b) • (repGen F a * repGen F b)) +
          (∑ b : Fin 28, (v a * v b) • (repGen F b * repGen F a)) =
          (2 : F) • ((v a * v a) • (1 : Module.End F (Finset (Fin 28) → F))) := fun a => by
        rw [← sum_add_distrib, sum_eq_single a
          (fun _ _ hba => by rw [← smul_add, repGen_anticomm hba.symm, smul_zero]) (by simp),
          ← smul_add, repGen_mul_self, two_smul, smul_add]
      simp_rw [hinner, ← smul_sum]; congr 1
      rw [Q28_apply, Algebra.algebraMap_eq_smul_one, sum_smul]
    simpa [smul_smul, (by norm_num : (2 : F) ≠ 0)] using congrArg (fun x => (2 : F)⁻¹ • x) h2⟩
private theorem rep_e (F : Type*) [Field F] [CharZero F] (k : Fin 28) : rep F (e F k) = repGen F k := by
  unfold rep e; rw [lift_ι_apply]
  change ∑ j : Fin 28, (Pi.single k (1 : F) : Vec28 F) j • repGen F j = repGen F k
  rw [sum_eq_single k (fun _ _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp
theorem ι_injective (F : Type*) [Field F] [CharZero F] : Function.Injective (ι (Q28 F)) := by
  rw [injective_iff_map_eq_zero]; intro v hv; ext k
  have h := congrArg (fun x => (rep F x) (Pi.single ∅ 1) {k}) hv
  rw [ι_eq_sum_e, map_sum] at h
  simp only [map_smul, rep_e, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply, Pi.zero_apply] at h
  rw [sum_eq_single k (fun j _ hj => by
    have hne : symmDiff ({j} : Finset (Fin 28)) {k} ≠ ∅ :=
      fun he => hj (singleton_injective (symmDiff_eq_bot.mp he))
    change v j * (signLt F j {k} * (Pi.single (∅ : Finset (Fin 28)) (1 : F) : Finset (Fin 28) → F)
      (symmDiff {j} {k})) = 0
    rw [Pi.single_eq_of_ne hne, mul_zero, mul_zero])
    (by simp)] at h
  change v k * (signLt F k {k} * (Pi.single (∅ : Finset (Fin 28)) (1 : F) : Finset (Fin 28) → F)
    (symmDiff {k} {k})) = 0 at h
  simpa [signLt, filter_singleton, symmDiff_self] using h
theorem algebraMap_cliff_injective (F : Type*) [Field F] [CharZero F] :
    Function.Injective (algebraMap F (Cl F)) := fun _ _ hab => by
  simpa [AlgHom.commutes, Algebra.algebraMap_eq_smul_one] using
    congrArg (fun x => (rep F x) (Pi.single ∅ 1) ∅) hab
private noncomputable def eMon (F : Type*) [Field F] (S : Finset (Fin 28)) : Cl F :=
  ((S.sort (· ≤ ·)).map (e F)).prod
private theorem eMon_empty (F : Type*) [Field F] : eMon F ∅ = 1 := by simp [eMon]
private theorem pairwise_lt_sort (S : Finset (Fin 28)) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have haux : ∀ (l : List (Fin 28)), l.Pairwise (· ≤ ·) → l.Nodup → l.Pairwise (· < ·) := fun l hle hnd => by
    induction l with
    | nil => exact List.Pairwise.nil
    | cons a as ih =>
      rw [List.pairwise_cons] at hle ⊢; rw [List.nodup_cons] at hnd
      exact ⟨fun x hx => lt_of_le_of_ne (hle.1 x hx) (fun he => hnd.1 (he ▸ hx)), ih hle.2 hnd.2⟩
  exact haux _ (S.pairwise_sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
private theorem rep_list_prod (F : Type*) [Field F] [CharZero F] :
    ∀ (l : List (Fin 28)), l.Nodup → ∃ s : F, (s = 1 ∨ s = -1) ∧
      ∀ T : Finset (Fin 28), (rep F ((l.map (e F)).prod)) (Pi.single ∅ 1) T = if T = l.toFinset then s else 0
  | [], _ => ⟨1, Or.inl rfl, fun T => by simp [Pi.single_apply]; congr⟩
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    obtain ⟨s, hs, ih⟩ := rep_list_prod F as hnd.2
    have hcoeff := neg_one_pow_eq_or F ((insert a as.toFinset).filter (· < a)).card
    refine ⟨signLt F a (insert a as.toFinset) * s,
      by rcases hcoeff with h1 | h1 <;> rcases hs with h2 | h2 <;> simp [signLt, h1, h2], fun T => ?_⟩
    simp only [List.map_cons, List.prod_cons, map_mul, rep_e, List.toFinset_cons]
    change signLt F a T * (rep F ((as.map (e F)).prod)) (Pi.single ∅ 1) (symmDiff {a} T) = _
    rw [ih]
    have hiff : symmDiff ({a} : Finset (Fin 28)) T = as.toFinset ↔ T = insert a as.toFinset :=
      ⟨fun h => by
        have := congrArg (symmDiff ({a} : Finset (Fin 28))) h
        rw [symmDiff_symmDiff_cancel_left] at this
        rwa [sd_of_notMem (by simpa using hnd.1)] at this,
       fun h => by rw [h, sd_of_mem (Finset.mem_insert_self _ _), erase_insert (by simpa using hnd.1)]⟩
    by_cases hT : T = insert a as.toFinset
    · rw [if_pos (hiff.mpr hT), if_pos hT, hT]
    · rw [if_neg (fun h => hT (hiff.mp h)), if_neg hT, mul_zero]
private theorem eMon_linear_indep {F : Type*} [Field F] [CharZero F]
    (s : Finset (Finset (Fin 28))) (c : Finset (Fin 28) → F)
    (hsum : ∑ S ∈ s, c S • eMon F S = 0) : ∀ T ∈ s, c T = 0 := fun T hT => by
  have h := congrArg (fun x => (rep F x) (Pi.single ∅ 1) T) hsum
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply, Pi.zero_apply] at h
  have hterm : ∀ S : Finset (Fin 28), ∃ t : F, (t = 1 ∨ t = -1) ∧
      (rep F (eMon F S)) (Pi.single ∅ 1) T = if T = S then t else 0 := fun S => by
    obtain ⟨t, ht, hval⟩ := rep_list_prod F (S.sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))
    have htf : (S.sort (· ≤ ·)).toFinset = S := by ext x; exact List.mem_toFinset.trans (S.mem_sort (· ≤ ·))
    exact ⟨t, ht, by change (rep F (((S.sort (· ≤ ·)).map (e F)).prod)) _ T = _; rw [hval T, htf]⟩
  rw [sum_eq_single T (fun S _ hST => by obtain ⟨_, _, hv⟩ := hterm S; rw [hv, if_neg (Ne.symm hST), mul_zero])
    (fun habs => absurd hT habs)] at h
  obtain ⟨t, ht, hval⟩ := hterm T; rw [hval, if_pos rfl] at h
  exact (mul_eq_zero.mp h).resolve_right (by rcases ht with rfl | rfl <;> norm_num)
private theorem e_mul_sorted_prod {F : Type*} [Field F] (k : Fin 28) :
    ∀ (l : List (Fin 28)), l.Pairwise (· < ·) →
      ∃ s : F, (s = 1 ∨ s = -1) ∧ e F k * (l.map (e F)).prod = s • eMon F (symmDiff {k} l.toFinset)
  | [], _ => ⟨1, Or.inl rfl, by
    rw [one_smul, List.toFinset_nil, show symmDiff ({k} : Finset (Fin 28)) ∅ = {k} by simp,
      eMon, sort_singleton]; simp⟩
  | a :: as, hp => by
    rw [List.pairwise_cons] at hp
    have heq_sort : ∀ (m : List (Fin 28)), m.Pairwise (· < ·) → m.toFinset.sort (· ≤ ·) = m :=
      fun m hm => List.Perm.eq_of_pairwise' (m.toFinset.pairwise_sort (· ≤ ·)) (hm.imp le_of_lt)
        ((List.perm_ext_iff_of_nodup (m.toFinset.sort_nodup (· ≤ ·)) (hm.imp ne_of_lt)).mpr
          fun x => (m.toFinset.mem_sort (· ≤ ·)).trans List.mem_toFinset)
    rcases lt_trichotomy k a with hka | rfl | hak
    · have hpw : (k :: a :: as).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨fun x hx => (List.mem_cons.mp hx).elim (· ▸ hka) (lt_trans hka ∘ hp.1 x),
          List.pairwise_cons.mpr hp⟩
      have hkn : k ∉ (a :: as).toFinset := fun h =>
        (List.mem_cons.mp (List.mem_toFinset.mp h)).elim (fun he => lt_irrefl _ (he ▸ hka))
          (fun h' => lt_irrefl _ (lt_trans hka (hp.1 k h')))
      exact ⟨1, Or.inl rfl, by rw [one_smul, sd_of_notMem hkn, show insert k (a :: as).toFinset = (k :: a :: as).toFinset by simp,
        eMon, heq_sort _ hpw]; simp⟩
    · have hkn : k ∉ as := fun h => lt_irrefl k (hp.1 k h)
      exact ⟨1, Or.inl rfl, by
        rw [one_smul, sd_of_mem (by simp : k ∈ (k :: as).toFinset), List.toFinset_cons,
          erase_insert (by simpa using hkn), eMon, heq_sort _ hp.2]; simp [← mul_assoc, e_mul_self]⟩
    · obtain ⟨s, hs, ih⟩ := e_mul_sorted_prod (F := F) k as hp.2
      let S' := symmDiff ({k} : Finset (Fin 28)) as.toFinset
      have hpw' : (a :: S'.sort (· ≤ ·)).Pairwise (· < ·) :=
        List.pairwise_cons.mpr ⟨fun x hx => by
          have hx' := (S'.mem_sort (· ≤ ·)).mp hx
          simp only [S', mem_symmDiff, mem_singleton, List.mem_toFinset] at hx'
          exact hx'.elim (fun h => h.1 ▸ hak) (fun h => hp.1 x h.1), pairwise_lt_sort S'⟩
      have hsd : symmDiff ({k} : Finset (Fin 28)) (a :: as).toFinset = (a :: S'.sort (· ≤ ·)).toFinset := by
        ext x; simp only [S', mem_symmDiff, mem_singleton, List.toFinset_cons,
          mem_insert, List.mem_toFinset, Finset.mem_sort]
        constructor
        · rintro (⟨rfl, h1⟩ | ⟨rfl | hx, h2⟩)
          · exact Or.inr (Or.inl ⟨rfl, fun h => h1 (Or.inr h)⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hx, h2⟩)
        · rintro (rfl | ⟨rfl, h1⟩ | ⟨hx, h2⟩)
          · exact Or.inr ⟨Or.inl rfl, ne_of_lt hak⟩
          · exact Or.inl ⟨rfl, fun h => h.elim (fun he => lt_irrefl _ (he ▸ hak)) h1⟩
          · exact Or.inr ⟨Or.inr hx, h2⟩
      refine ⟨-s, by rcases hs with rfl | rfl <;> simp, ?_⟩
      rw [hsd, eMon, heq_sort _ hpw']
      calc e F k * (e F a * (as.map (e F)).prod)
          = -(e F a * (e F k * (as.map (e F)).prod)) := by rw [← mul_assoc, e_anticomm (ne_of_gt hak), neg_mul, mul_assoc]
        _ = (-s) • (((a :: S'.sort (· ≤ ·)).map (e F)).prod) := by
            rw [ih, mul_smul_comm, ← neg_smul]; change (-s) • (e F a * ((S'.sort (· ≤ ·)).map (e F)).prod) = _; simp
private theorem card_symmDiff_singleton_flip (a : Fin 28) (S : Finset (Fin 28)) :
    (Even (symmDiff ({a} : Finset (Fin 28)) S).card ↔ Odd S.card) ∧
    (Odd (symmDiff ({a} : Finset (Fin 28)) S).card ↔ Even S.card) := by
  by_cases ha : a ∈ S
  · have := card_pos.mpr ⟨a, ha⟩; rw [sd_of_mem ha, card_erase_of_mem ha]
    exact ⟨⟨fun ⟨m, hm⟩ => ⟨m, by omega⟩, fun ⟨m, hm⟩ => ⟨m, by omega⟩⟩,
      ⟨fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩⟩⟩
  · rw [sd_of_notMem ha, card_insert_of_notMem ha]
    exact ⟨⟨fun ⟨m, hm⟩ => ⟨m - 1, by omega⟩, fun ⟨m, hm⟩ => ⟨m + 1, by omega⟩⟩,
      ⟨fun ⟨m, hm⟩ => ⟨m, by omega⟩, fun ⟨m, hm⟩ => ⟨m, by omega⟩⟩⟩
private theorem even_mem_span_eMon {F : Type*} [Field F] {x : Cl F}
    (hx : x ∈ even (Q28 F)) :
    ∃ c : Finset (Fin 28) → F, (∀ S, ¬ Even S.card → c S = 0) ∧ x = ∑ S : Finset (Fin 28), c S • eMon F S := by
  let P := Submodule.span F {y : Cl F | ∃ S : Finset (Fin 28), Even S.card ∧ y = eMon F S}
  have e_mul_eMon : ∀ (k : Fin 28) (S : Finset (Fin 28)), ∃ s : F, e F k * eMon F S = s • eMon F (symmDiff {k} S) :=
    fun k S => by
      obtain ⟨s, _, h⟩ := e_mul_sorted_prod (F := F) k (S.sort (· ≤ ·)) (pairwise_lt_sort S)
      have htf : (S.sort (· ≤ ·)).toFinset = S := by ext t; exact List.mem_toFinset.trans (S.mem_sort (· ≤ ·))
      exact ⟨s, by rwa [htf] at h⟩
  have hmem : x ∈ P := by
    change x ∈ evenOdd (Q28 F) 0 at hx
    induction x, hx using even_induction with
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact P.smul_mem r (Submodule.subset_span ⟨∅, by simp, (eMon_empty F).symm⟩)
    | add _ _ _ _ iha ihb => exact P.add_mem iha ihb
    | ι_mul_ι_mul v₁ v₂ y _ ihy =>
      have hpair : ∀ (a b : Fin 28) (z : Cl F), z ∈ P → e F a * (e F b * z) ∈ P :=
        fun a b z hz => Submodule.span_induction
          (fun _ ⟨S, hev, hS⟩ => by
            subst hS; obtain ⟨_, hb⟩ := e_mul_eMon b S; obtain ⟨_, ha⟩ := e_mul_eMon a (symmDiff {b} S)
            rw [hb, mul_smul_comm, ha, smul_smul]
            exact P.smul_mem _ (Submodule.subset_span ⟨_,
              (card_symmDiff_singleton_flip a _).1.mpr ((card_symmDiff_singleton_flip b S).2.mpr hev), rfl⟩))
          (by simp) (fun _ _ _ _ ihu ihv => by simp [mul_add, P.add_mem ihu ihv])
          (fun r _ _ ihu => by simp [P.smul_mem r ihu]) hz
      rw [ι_eq_sum_e v₁, ι_eq_sum_e v₂, sum_mul, sum_mul]
      refine P.sum_mem fun a _ => by
        rw [mul_sum, sum_mul]
        exact P.sum_mem fun b _ => by rw [smul_mul_smul_comm, smul_mul_assoc, mul_assoc]; exact P.smul_mem _ (hpair a b y ihy)
  refine Submodule.span_induction ?_ ⟨0, fun _ _ => rfl, by simp⟩
    (fun _ _ _ _ ⟨cu, hcu, hu⟩ ⟨cv, hcv, hv⟩ =>
      ⟨cu + cv, fun S hS => by simp [hcu S hS, hcv S hS], by rw [hu, hv]; simp [add_smul, sum_add_distrib]⟩)
    (fun r _ _ ⟨cu, hcu, hu⟩ => ⟨r • cu, fun S hS => by simp [hcu S hS], by rw [hu]; simp [smul_sum, smul_smul]⟩) hmem
  rintro _ ⟨S₀, hS₀, rfl⟩
  exact ⟨fun S => if S = S₀ then 1 else 0, fun S hS => if_neg fun (he : S = S₀) => hS (he ▸ hS₀), by
    rw [sum_eq_single S₀ (fun _ _ hne => by simp [hne]) (fun habs => absurd (mem_univ S₀) habs)]; simp⟩
private theorem e_conj_eMon_even {F : Type*} [Field F] (k : Fin 28) (S : Finset (Fin 28)) (hS : Even S.card) :
    e F k * eMon F S * e F k = if k ∈ S then -(eMon F S) else eMon F S := by
  let js := S.sort (· ≤ ·); have hlen := S.length_sort (· ≤ ·); have hmem : k ∈ js ↔ k ∈ S := S.mem_sort (· ≤ ·)
  change e F k * (js.map (e F)).prod * e F k = _
  rw [mul_assoc, e_prod_comm_nodup (F := F) k js (S.sort_nodup (· ≤ ·))]
  by_cases hk : k ∈ S
  · have hkj := hmem.mpr hk; simp only [hk, hkj, ↓reduceIte]
    have := List.length_pos_of_mem hkj
    have hodd : Odd (js.length - 1) := by rw [hlen] at *; obtain ⟨m, hm⟩ := hS; exact ⟨m - 1, by omega⟩
    rw [hodd.neg_one_pow, neg_one_mul, mul_neg, ← mul_assoc, e_mul_self, one_mul]; rfl
  · simp only [hk, show k ∉ js from fun h => hk (hmem.mp h), ↓reduceIte]
    rw [(show Even js.length by rwa [hlen]).neg_one_pow, one_mul, ← mul_assoc, e_mul_self, one_mul]; rfl
theorem spin_ker_eq_pm_one {F : Type*} [Field F] [CharZero F] (z : SG F)
    (hfix : ∀ k : Fin 28, z.1 * e F k * star z.1 = e F k) : z.1 = 1 ∨ z.1 = -1 := by
  obtain ⟨c, hceven, hz⟩ := even_mem_span_eMon z.2.2
  have hcomm : ∀ k : Fin 28, e F k * z.1 * e F k = z.1 := fun k => by
    have h1 := congrArg (fun x => x * z.1) (hfix k)
    rw [mul_assoc, spinGroup.coe_star_mul_self z, mul_one] at h1
    rw [← h1, mul_assoc, e_mul_self, mul_one]
  have hc0 : ∀ S : Finset (Fin 28), S ≠ ∅ → c S = 0 := fun S hS => by
    by_cases hev : Even S.card
    · obtain ⟨k, hk⟩ := nonempty_iff_ne_empty.mpr hS
      have hdiff : ∑ T : Finset (Fin 28), ((if k ∈ T then -c T else c T) - c T) • eMon F T = 0 := by
        have hLHS : e F k * z.1 * e F k = ∑ T : Finset (Fin 28), (if k ∈ T then -c T else c T) • eMon F T := by
          rw [hz, mul_sum, sum_mul]; refine sum_congr rfl fun T _ => ?_
          by_cases hTe : Even T.card
          · rw [mul_smul_comm, smul_mul_assoc, e_conj_eMon_even k T hTe]; by_cases hkT : k ∈ T <;> simp [hkT]
          · simp [hceven T hTe]
        have h0 : e F k * z.1 * e F k - z.1 = 0 := sub_eq_zero.mpr (hcomm k)
        rw [hLHS, hz, ← sum_sub_distrib] at h0; simpa [sub_smul] using h0
      have h := eMon_linear_indep univ _ hdiff S (mem_univ S); simp only [hk, ↓reduceIte] at h
      exact (mul_eq_zero.mp (by linear_combination -h : (2 : F) * c S = 0)).resolve_left (by norm_num)
    · exact hceven S hev
  have hz_eq : z.1 = algebraMap F _ (c ∅) := by
    rw [hz, sum_eq_single ∅ (fun S _ hS => by simp [hc0 S hS]) (fun h => absurd (mem_univ ∅) h),
      eMon_empty, Algebra.algebraMap_eq_smul_one]
  have hsq : c ∅ * c ∅ = 1 := algebraMap_cliff_injective F (by
    have hmul : z.1 * star z.1 = 1 := spinGroup.coe_mul_star_self z
    rw [hz_eq, show star (algebraMap F (Cl F) (c ∅)) = algebraMap F _ (c ∅) by
      simp [star_def, AlgHom.commutes, reverse.commutes], ← map_mul] at hmul
    simpa [map_one] using hmul)
  rcases mul_self_eq_one_iff.mp hsq with h1 | h1
  · left; rw [hz_eq, h1, map_one]
  · right; rw [hz_eq, h1, map_neg, map_one]

/-! ### Part 4: `spinToMat`, permutation matrices, and base change -/
private theorem spin_conj_mem_range {F : Type*} [Field F] [CharZero F]
    (z : SG F) (j : Fin 28) : z.1 * e F j * star z.1 ∈ LinearMap.range (ι (Q28 F)) := by
  have h := spinGroup.conjAct_smul_ι_mem_range_ι (x := spinGroup.toUnits z) z.2 (Pi.single j 1)
  rwa [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at h
noncomputable def spinToMat (F : Type*) [Field F] [CharZero F]
    (z : SG F) : Mat28 F :=
  fun i j => Classical.choose (spin_conj_mem_range z j) i
theorem spinToMat_conj_e (F : Type*) [Field F] [CharZero F] (z : SG F) (j : Fin 28) :
    z.1 * e F j * star z.1 = ∑ i : Fin 28, spinToMat F z i j • e F i := by
  rw [← Classical.choose_spec (spin_conj_mem_range z j), ι_eq_sum_e]; rfl
theorem spinToMat_eq_of_conj_e {F : Type*} [Field F] [CharZero F] (z : SG F)
    (A : Mat28 F) (h : ∀ j, z.1 * e F j * star z.1 = ∑ i, A i j • e F i) :
    spinToMat F z = A := Matrix.ext fun i j => by
  have hv : ι (Q28 F) (Classical.choose (spin_conj_mem_range z j)) = ι (Q28 F) (fun k => A k j) := by
    rw [Classical.choose_spec (spin_conj_mem_range z j), h j, ι_eq_sum_e]
  exact congrFun (ι_injective F hv) i
theorem spinToMat_one (F : Type*) [Field F] [CharZero F] : spinToMat F 1 = 1 :=
  spinToMat_eq_of_conj_e 1 1 fun _ => by simp [Matrix.one_apply]
theorem spinToMat_mul (F : Type*) [Field F] [CharZero F] (z₁ z₂ : SG F) :
    spinToMat F (z₁ * z₂) = spinToMat F z₁ * spinToMat F z₂ :=
  spinToMat_eq_of_conj_e (z₁ * z₂) _ fun j => by
    calc (z₁ * z₂).1 * e F j * star (z₁ * z₂).1
        = z₁.1 * (z₂.1 * e F j * star z₂.1) * star z₁.1 := by simp [star_mul, mul_assoc]
      _ = ∑ k : Fin 28, spinToMat F z₂ k j • (z₁.1 * e F k * star z₁.1) := by
          rw [spinToMat_conj_e F z₂ j]; simp [mul_sum, sum_mul]
      _ = ∑ i : Fin 28, (spinToMat F z₁ * spinToMat F z₂) i j • e F i := by
          simp_rw [spinToMat_conj_e F z₁, smul_sum]; rw [sum_comm]
          exact sum_congr rfl fun _ _ => by simp [Matrix.mul_apply, sum_smul, smul_smul, mul_comm]
theorem spinToMat_eq_one_iff {F : Type*} [Field F] [CharZero F] (z : SG F) :
    spinToMat F z = 1 ↔ z.1 = 1 ∨ z.1 = -1 :=
  ⟨fun h => spin_ker_eq_pm_one z fun k => by rw [spinToMat_conj_e F z k, h]; simp [Matrix.one_apply],
   fun h => spinToMat_eq_of_conj_e z 1 fun _ => by rcases h with h | h <;> simp [h, Matrix.one_apply]⟩
def permMat (F : Type*) [Field F] (g : Equiv.Perm (Fin 28)) : Mat28 F :=
  fun i j => if i = g j then 1 else 0
theorem permMat_one (F : Type*) [Field F] : permMat F 1 = 1 :=
  Matrix.ext fun i j => by by_cases h : i = j <;> simp [permMat, Matrix.one_apply, h]
theorem permMat_mul (F : Type*) [Field F] (g h : Equiv.Perm (Fin 28)) :
    permMat F (g * h) = permMat F g * permMat F h := Matrix.ext fun i j => by
  simp only [permMat, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [sum_eq_single (h j) (fun _ _ hk => by simp [hk]) (by simp)]
  by_cases hi : i = g (h j) <;> simp [hi]
theorem permMat_inv (F : Type*) [Field F] (g : Equiv.Perm (Fin 28)) :
    permMat F g⁻¹ = (permMat F g)ᵀ := Matrix.ext fun i j => by
  simp only [permMat, Matrix.transpose_apply]
  by_cases h : i = g⁻¹ j
  · rw [if_pos h, if_pos (by rw [h]; exact (g.apply_symm_apply j).symm)]
  · rw [if_neg h, if_neg fun hj => h (by rw [hj]; exact (g.symm_apply_apply i).symm)]
theorem permMat_injective (F : Type*) [Field F] : Function.Injective (permMat F) := fun g h heq => by
  ext j; have := congrArg (fun M : Mat28 F => M (g j) j) heq
  simp only [permMat, ↓reduceIte] at this
  by_contra hne; rw [if_neg fun h' => hne (congrArg Fin.val h')] at this; exact one_ne_zero this
theorem permMat_sum_e (F : Type*) [Field F] (g : Equiv.Perm (Fin 28)) (j : Fin 28) :
    ∑ i : Fin 28, permMat F g i j • e F i = e F (g j) := by
  rw [sum_eq_single (g j) (fun _ _ hi => by simp [permMat, hi]) (by simp)]; simp [permMat]
theorem permMat_map {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) (g : Equiv.Perm (Fin 28)) :
    (permMat F₁ g).map φ = permMat F₂ g :=
  Matrix.ext fun i j => by by_cases h : i = g j <;> simp [permMat, h]
noncomputable def cliffMap {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) :
    Cl F₁ →+* Cl F₂ :=
  letI : Algebra F₁ (Cl F₂) := Algebra.compHom (Cl F₂) φ
  let f : Vec28 F₁ →ₗ[F₁] Cl F₂ :=
    { toFun := fun v => ι (Q28 F₂) (fun k => φ (v k))
      map_add' := fun _ _ => by rw [← map_add]; congr 1; ext _; exact map_add φ _ _
      map_smul' := fun c v => by
        change ι (Q28 F₂) (fun k => φ (c * v k)) = algebraMap F₂ _ (φ c) * ι (Q28 F₂) (fun k => φ (v k))
        rw [← Algebra.smul_def, ← map_smul]; congr 1; ext _; exact map_mul φ c _ }
  (lift (Q28 F₁) (A := Cl F₂) ⟨f, fun v => by
    change ι (Q28 F₂) (fun k => φ (v k)) * ι (Q28 F₂) (fun k => φ (v k)) = _
    rw [ι_sq_scalar]; change algebraMap F₂ _ (Q28 F₂ (fun k => φ (v k))) = algebraMap F₂ _ (φ (Q28 F₁ v))
    congr 1; simp [Q28_apply, map_sum, map_mul]⟩).toRingHom
theorem cliffMap_algebraMap {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) (c : F₁) :
    cliffMap φ (algebraMap F₁ _ c) = algebraMap F₂ _ (φ c) := by
  let _ : Algebra F₁ (Cl F₂) := Algebra.compHom (Cl F₂) φ
  exact AlgHom.commutes (lift (Q28 F₁) _) c
theorem cliffMap_ι {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) (v : Vec28 F₁) :
    cliffMap φ (ι (Q28 F₁) v) = ι (Q28 F₂) (fun k => φ (v k)) := by
  let _ : Algebra F₁ (Cl F₂) := Algebra.compHom (Cl F₂) φ
  exact lift_ι_apply _ _ v
theorem cliffMap_e {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) (k : Fin 28) :
    cliffMap φ (e F₁ k) = e F₂ k := by
  unfold e; rw [cliffMap_ι]; congr 1; ext j; by_cases h : j = k <;> simp [h]
theorem cliffMap_smul {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    (c : F₁) (x : Cl F₁) : cliffMap φ (c • x) = φ c • cliffMap φ x := by
  rw [Algebra.smul_def, map_mul, cliffMap_algebraMap, ← Algebra.smul_def]
theorem cliffMap_id {F : Type*} [Field F] (x : Cl F) :
    cliffMap (RingHom.id F) x = x := by
  induction x using induction with
  | algebraMap _ => rw [cliffMap_algebraMap]; rfl
  | ι _ => rw [cliffMap_ι]; rfl
  | mul _ _ ha hb => rw [map_mul, ha, hb]
  | add _ _ ha hb => rw [map_add, ha, hb]
theorem cliffMap_comp {F₁ F₂ F₃ : Type*} [Field F₁] [Field F₂] [Field F₃]
    (ψ : F₂ →+* F₃) (φ : F₁ →+* F₂) (x : Cl F₁) :
    cliffMap (ψ.comp φ) x = cliffMap ψ (cliffMap φ x) := by
  induction x using induction with
  | algebraMap _ => simp [cliffMap_algebraMap]
  | ι _ => simp [cliffMap_ι]
  | mul _ _ ha hb => simp [map_mul, ha, hb]
  | add _ _ ha hb => simp [map_add, ha, hb]
theorem cliffMap_star {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    (x : Cl F₁) : cliffMap φ (star x) = star (cliffMap φ x) := by
  induction x using induction with
  | algebraMap _ => simp [star_def, AlgHom.commutes, reverse.commutes, cliffMap_algebraMap]
  | ι _ => simp [star_def, involute_ι, reverse_ι, cliffMap_ι]
  | mul _ _ ha hb => rw [star_mul, map_mul, map_mul, star_mul, ha, hb]
  | add _ _ ha hb => rw [star_add, map_add, map_add, star_add, ha, hb]
theorem cliffMap_mem_spinGroup {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂)
    {x : Cl F₁} (hx : x ∈ SG F₁) :
    cliffMap φ x ∈ SG F₂ := by
  refine ⟨⟨?_, by rw [← cliffMap_star, ← map_mul, hx.1.2.1, map_one],
      by rw [← cliffMap_star, ← map_mul, hx.1.2.2, map_one]⟩, ?_⟩
  · obtain ⟨u, huL, rfl⟩ := hx.1.1; refine ⟨Units.map (cliffMap φ).toMonoidHom u, ?_, rfl⟩
    change u ∈ lipschitzGroup (Q28 F₁) at huL
    have hmap : ∀ w ∈ lipschitzGroup (Q28 F₁),
        Units.map (cliffMap φ).toMonoidHom w ∈ lipschitzGroup (Q28 F₂) := fun w hw => by
      induction hw using closure_induction with
      | mem t ht =>
        obtain ⟨v, hv⟩ := ht
        exact subset_closure ⟨fun k => φ (v k),
          (cliffMap_ι φ v).symm.trans (congrArg (cliffMap φ) hv)⟩
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ iha ihb => rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
      | inv _ _ iha => rw [map_inv]; exact Subgroup.inv_mem _ iha
    exact hmap u huL
  · have hmem : x ∈ evenOdd (Q28 F₁) 0 := hx.2; clear hx
    change cliffMap φ x ∈ evenOdd (Q28 F₂) 0
    induction x, hmem using even_induction with
    | algebraMap _ =>
      rw [cliffMap_algebraMap, Algebra.algebraMap_eq_smul_one]
      exact (evenOdd (Q28 F₂) 0).smul_mem _ (SetLike.one_mem_graded _)
    | add _ _ _ _ iha ihb => rw [map_add]; exact (evenOdd (Q28 F₂) 0).add_mem iha ihb
    | ι_mul_ι_mul _ _ _ _ ihy =>
      rw [map_mul, map_mul, cliffMap_ι, cliffMap_ι]
      simpa [add_zero] using SetLike.mul_mem_graded (ι_mul_ι_mem_evenOdd_zero (Q28 F₂) _ _) ihy
noncomputable def spinMap {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) :
    SG F₁ →* SG F₂ where
  toFun z := ⟨cliffMap φ z.1, cliffMap_mem_spinGroup φ z.2⟩
  map_one' := Subtype.ext (map_one (cliffMap φ))
  map_mul' a b := Subtype.ext (map_mul (cliffMap φ) a.1 b.1)
theorem spinMap_id {F : Type*} [Field F] (z : SG F) : spinMap (RingHom.id F) z = z :=
  Subtype.ext (cliffMap_id z.1)
theorem spinMap_comp {F₁ F₂ F₃ : Type*} [Field F₁] [Field F₂] [Field F₃]
    (ψ : F₂ →+* F₃) (φ : F₁ →+* F₂) (z : SG F₁) :
    spinMap (ψ.comp φ) z = spinMap ψ (spinMap φ z) := Subtype.ext (cliffMap_comp ψ φ z.1)
theorem spinMap_injective {F₁ F₂ : Type*} [Field F₁] [Field F₂] [CharZero F₁] [CharZero F₂]
    (φ : F₁ →+* F₂) : Function.Injective (spinMap φ) := fun a b hab => by
  have heq : cliffMap φ (a.1 - b.1) = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hab
  obtain ⟨c, _, hc⟩ := even_mem_span_eMon ((even (Q28 F₁)).sub_mem a.2.2 b.2.2)
  have heMon : ∀ S : Finset (Fin 28), cliffMap φ (eMon F₁ S) = eMon F₂ S := fun S => by
    unfold eMon; rw [map_list_prod]; congr 1; simp [List.map_map, Function.comp_def, cliffMap_e]
  rw [hc, map_sum] at heq
  have hc0 : ∀ S, c S = 0 := fun S => φ.injective (by
    rw [map_zero]; exact eMon_linear_indep univ _ (by simpa [cliffMap_smul, heMon] using heq) S (mem_univ S))
  exact Subtype.ext (sub_eq_zero.mp (by rw [hc]; simp [hc0]))
theorem spinToMat_spinMap {F₁ F₂ : Type*} [Field F₁] [Field F₂] [CharZero F₁] [CharZero F₂]
    (φ : F₁ →+* F₂) (z : SG F₁) :
    spinToMat F₂ (spinMap φ z) = (spinToMat F₁ z).map φ :=
  spinToMat_eq_of_conj_e (spinMap φ z) _ fun j => by
    simpa [spinMap, map_mul, cliffMap_star, cliffMap_e, map_sum, cliffMap_smul] using
      congrArg (cliffMap φ) (spinToMat_conj_e F₁ z j)

/-! ### Part 5: Lifting even swap products to `SG ℚ` -/
private theorem liftEvenSwaps :
    ∀ (l : List (Fin 28 × Fin 28)), Even l.length → (∀ p ∈ l, p.1 ≠ p.2) →
      ∃ z : SG ℚ, spinToMat ℚ z = permMat ℚ ((l.map fun p => Equiv.swap p.1 p.2).prod)
  | [], _, _ => ⟨1, by simp [spinToMat_one, permMat_one]⟩
  | [_], hlen, _ => by obtain ⟨_, hm⟩ := hlen; simp at hm; omega
  | p :: q :: rest, hlen, hne => by
    obtain ⟨zr, hzr⟩ := liftEvenSwaps rest
      (by obtain ⟨m, hm⟩ := hlen; simp only [List.length_cons] at hm; exact ⟨m - 1, by omega⟩)
      (fun r hr => hne r (by simp [hr]))
    have hp := hne p (by simp); have hq := hne q (by simp)
    let zpq : SG ℚ := ⟨(2 : ℚ)⁻¹ • (transGen ℚ p.1 p.2 * transGen ℚ q.1 q.2), by
      rw [transGen_eq_ι, transGen_eq_ι]
      exact pair_mem_spinGroup _ _ (Q28_single_sub_single hp) (Q28_single_sub_single hq) (by norm_num)⟩
    have hzpq : spinToMat ℚ zpq = permMat ℚ (Equiv.swap p.1 p.2 * Equiv.swap q.1 q.2) :=
      spinToMat_eq_of_conj_e zpq _ fun k => by
        rw [permMat_sum_e]
        change (2 : ℚ)⁻¹ • (transGen ℚ p.1 p.2 * transGen ℚ q.1 q.2) * e ℚ k *
          star ((2 : ℚ)⁻¹ • (transGen ℚ p.1 p.2 * transGen ℚ q.1 q.2)) = _
        rw [CliffordAlgebra.star_smul, star_mul]
        calc _ = ((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) • (transGen ℚ p.1 p.2 *
                (transGen ℚ q.1 q.2 * e ℚ k * star (transGen ℚ q.1 q.2)) *
                star (transGen ℚ p.1 p.2)) := by simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
          _ = ((2 : ℚ)⁻¹ * (2 : ℚ)⁻¹) • ((2 : ℚ) • ((2 : ℚ) • e ℚ (Equiv.swap p.1 p.2 (Equiv.swap q.1 q.2 k)))) := by
              rw [transGen_conj_e_two ℚ hq k]; simp only [mul_smul_comm, smul_mul_assoc]
              rw [transGen_conj_e_two ℚ hp]
          _ = _ := by simp only [smul_smul]; norm_num
    exact ⟨zpq * zr, by rw [spinToMat_mul, hzpq, hzr, ← permMat_mul]; simp [List.map_cons, List.prod_cons, mul_assoc]⟩

/-! ### Part 6: Reflections and Cartan–Dieudonné -/
noncomputable def reflMat {F : Type*} [Field F] (u : Vec28 F) : Mat28 F :=
  1 - (2 : F) • Matrix.vecMulVec u u
theorem reflMat_mulVec {F : Type*} [Field F] (u v : Vec28 F) :
    (reflMat u).mulVec v = v - (2 * dotProduct u v) • u := funext fun i => by
  simp only [reflMat, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, Pi.sub_apply, Pi.smul_apply, sub_mul, sum_sub_distrib]
  rw [sum_eq_single i (fun _ _ hk => by simp [hk.symm]) (by simp)]
  simp only [↓reduceIte, one_mul, mul_sum, sum_mul]
  congr 1; exact sum_congr rfl fun _ _ => by ring
theorem reflMat_transpose {F : Type*} [Field F] (u : Vec28 F) : (reflMat u)ᵀ = reflMat u :=
  Matrix.ext fun i j => by
    simp only [reflMat, Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm (a := j), mul_comm (u j)]
theorem reflMat_mul_self {F : Type*} [Field F] {u : Vec28 F} (hu : Q28 F u = 1) : reflMat u * reflMat u = 1 := by
  have hdot : ∑ k : Fin 28, u k * u k = 1 := by rwa [← Q28_apply]
  have hVV : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := Matrix.ext fun i j => by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
    calc ∑ k : Fin 28, (u i * u k) * (u k * u j) = u i * (∑ k : Fin 28, u k * u k) * u j := by
          rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ => by ring
      _ = u i * u j := by rw [hdot, mul_one]
  unfold reflMat
  calc _ = 1 - (2 : F) • Matrix.vecMulVec u u - (2 : F) • Matrix.vecMulVec u u +
        (2 * 2 : F) • (Matrix.vecMulVec u u * Matrix.vecMulVec u u) := by
        rw [sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_smul]
        simp only [Matrix.one_mul, Matrix.mul_one]; abel
    _ = 1 := by rw [hVV]; ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
theorem reflMat_orth {F : Type*} [Field F] {u : Vec28 F} (hu : Q28 F u = 1) : (reflMat u)ᵀ * reflMat u = 1 := by
  rw [reflMat_transpose, reflMat_mul_self hu]
theorem reflMat_det {F : Type*} [Field F] {u : Vec28 F} (hu : Q28 F u = 1) : (reflMat u).det = -1 := by
  have hdot : ∑ k : Fin 28, u k * u k = 1 := by rwa [← Q28_apply]
  let A : Matrix (Fin 28) (Fin 1) F := fun i _ => -(2 : F) * u i
  let B : Matrix (Fin 1) (Fin 28) F := fun _ j => u j
  have heq : reflMat u = 1 + A * B := Matrix.ext fun i j => by
    have hab : (A * B) i j = -(2 : F) * u i * u j := by change ∑ _ : Fin 1, (-(2 : F) * u i) * u j = _; simp
    simp only [reflMat, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, hab]; ring
  rw [heq, Matrix.det_one_add_mul_comm A B, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, A, B]
  calc 1 + ∑ k : Fin 28, u k * (-(2 : F) * u k) = 1 - 2 * ∑ k : Fin 28, u k * u k := by
        rw [mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
        congr 1; exact sum_congr rfl fun _ _ => by ring
    _ = -1 := by rw [hdot]; norm_num
theorem reflMat_map {F₁ F₂ : Type*} [Field F₁] [Field F₂] (φ : F₁ →+* F₂) (u : Vec28 F₁) :
    (reflMat u).map φ = reflMat (fun k => φ (u k)) := Matrix.ext fun i j => by
  by_cases h : i = j <;> simp [reflMat, Matrix.vecMulVec_apply, h, map_sub, map_mul, map_ofNat]
private theorem cliff_refl_conj {F : Type*} [Field F] [CharZero F] {u : Vec28 F} (hu : Q28 F u = 1) (w : Vec28 F) :
    ι (Q28 F) u * ι (Q28 F) w * star (ι (Q28 F) u) = ι (Q28 F) ((reflMat u).mulVec w) := by
  have hanti : ι (Q28 F) u * ι (Q28 F) w + ι (Q28 F) w * ι (Q28 F) u = algebraMap F _ (2 * dotProduct u w) := by
    have hsum : Q28 F (u + w) = Q28 F u + Q28 F w + 2 * dotProduct u w := by
      simp only [Q28_apply, Pi.add_apply, dotProduct, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    have h1 := ι_sq_scalar (Q28 F) (u + w)
    rw [map_add, add_mul, mul_add, mul_add, ι_sq_scalar, ι_sq_scalar, hsum, map_add, map_add] at h1
    apply add_right_cancel (b := algebraMap F _ (Q28 F u) + algebraMap F _ (Q28 F w))
    calc _ = algebraMap F _ (Q28 F u) + ι (Q28 F) u * ι (Q28 F) w + (ι (Q28 F) w * ι (Q28 F) u + algebraMap F _ (Q28 F w)) := by abel
      _ = _ := by rw [h1]; abel
  rw [show star (ι (Q28 F) u) = -ι (Q28 F) u by simp [star_def, involute_ι, reverse_ι],
    mul_neg, reflMat_mulVec, map_sub, map_smul, eq_sub_of_add_eq hanti, sub_mul, mul_assoc,
    show ι (Q28 F) u * ι (Q28 F) u = 1 by rw [ι_sq_scalar, hu, map_one], mul_one, ← Algebra.smul_def, neg_sub]
private theorem liftReflEven {F : Type*} [Field F] [CharZero F] :
    ∀ (vs : List (Vec28 F)), Even vs.length → (∀ u ∈ vs, Q28 F u = 1) →
      ∃ Z : SG F, spinToMat F Z = (vs.map reflMat).prod
  | [], _, _ => ⟨1, by simp [spinToMat_one]⟩
  | [_], hlen, _ => by obtain ⟨_, hm⟩ := hlen; simp at hm; omega
  | u :: v :: rest, hlen, hu => by
    obtain ⟨Zr, hZr⟩ := liftReflEven rest
      (by obtain ⟨m, hm⟩ := hlen; simp only [List.length_cons] at hm; exact ⟨m - 1, by omega⟩)
      (fun w hw => hu w (by simp [hw]))
    have hQu := hu u (by simp); have hQv := hu v (by simp)
    let Zuv : SG F := ⟨ι (Q28 F) u * ι (Q28 F) v, by simpa using pair_mem_spinGroup u v hQu hQv one_ne_zero⟩
    have hZuv : spinToMat F Zuv = reflMat u * reflMat v := spinToMat_eq_of_conj_e Zuv _ fun j => by
      have h1 : Zuv.1 * e F j * star Zuv.1 =
          ι (Q28 F) u * (ι (Q28 F) v * ι (Q28 F) (Pi.single j 1) * star (ι (Q28 F) v)) * star (ι (Q28 F) u) := by
        simp [Zuv, e, star_mul, mul_assoc]
      rw [h1, cliff_refl_conj hQv, cliff_refl_conj hQu, Matrix.mulVec_mulVec, ι_eq_sum_e]
      exact sum_congr rfl fun _ _ => by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    exact ⟨Zuv * Zr, by rw [spinToMat_mul, hZuv, hZr]; simp [List.map_cons, List.prod_cons, mul_assoc]⟩
private theorem orth_dotProduct {F : Type*} [Field F] {A : Mat28 F}
    (hA : Aᵀ * A = 1) (x y : Vec28 F) : dotProduct (A.mulVec x) (A.mulVec y) = dotProduct x y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hA, Matrix.vecMul_one]
private theorem refl_mul_orth {F : Type*} [Field F] {u : Vec28 F} {A : Mat28 F}
    (hu : Q28 F u = 1) (hA : Aᵀ * A = 1) : (reflMat u * A)ᵀ * (reflMat u * A) = 1 := by
  simp only [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (reflMat u)ᵀ, reflMat_orth hu, Matrix.one_mul, hA]
private theorem cartan_dieudonne_aux {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] :
    ∀ (m k : ℕ), k + m = 28 → ∀ (A : Mat28 Ω), Aᵀ * A = 1 →
      (∀ j : Fin 28, j.val < k → A.mulVec (Pi.single j 1) = Pi.single j 1) →
      ∃ us : List (Vec28 Ω), (∀ u ∈ us, Q28 Ω u = 1) ∧ (us.map reflMat).prod * A = 1
  | 0, k, hmk, A, _, hfix => ⟨[], by simp, by
      rw [show A = 1 from Matrix.ext fun i j => by
        simpa [Matrix.mulVec, dotProduct, Matrix.one_apply, Pi.single_apply] using congrFun (hfix j (by omega)) i]; simp⟩
  | m + 1, k, hmk, A, hA, hfix => by
    let idx : Fin 28 := ⟨k, by omega⟩; let ei : Vec28 Ω := Pi.single idx 1; let w : Vec28 Ω := A.mulVec ei
    have hw_dot : dotProduct w w = 1 := by rw [orth_dotProduct hA]; simp [ei, dotProduct, Pi.single_apply]
    have hei_dot : dotProduct ei ei = 1 := by simp [ei, dotProduct, Pi.single_apply]
    have hwei : dotProduct w ei = w idx := by simp [ei, dotProduct, Pi.single_apply]
    have hw_zero : ∀ j : Fin 28, j.val < k → w j = 0 := fun j hj => by
      have h1 := orth_dotProduct hA (Pi.single j 1) ei; rw [hfix j hj] at h1
      simpa [w, ei, dotProduct, Pi.single_apply,
        (show idx ≠ j from fun h => by have := congrArg Fin.val h; simp [idx] at this; omega)] using h1
    have hQsub : Q28 Ω (w - ei) = 2 * (1 - w idx) := by
      rw [Q28_apply]
      have h : ∑ j : Fin 28, (w j - ei j) * (w j - ei j) = dotProduct w w + dotProduct ei ei - 2 * dotProduct w ei := by
        simp only [dotProduct, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      change ∑ j : Fin 28, (w j - ei j) * (w j - ei j) = _; rw [h, hw_dot, hei_dot, hwei]; ring
    have hdot_fix : ∀ (u : Vec28 Ω) (j : Fin 28), dotProduct u (Pi.single j 1) = 0 →
        (reflMat u).mulVec (Pi.single j 1) = Pi.single j 1 := fun u j h => by rw [reflMat_mulVec, h]; simp
    have hidx_eq : ∀ j : Fin 28, j.val < k + 1 → ¬ j.val < k → j = idx :=
      fun _ hj hjk => Fin.ext (by simp [idx]; omega)
    have hne_idx : ∀ j : Fin 28, j.val < k → j ≠ idx :=
      fun _ hjk h => by have := congrArg Fin.val h; simp [idx] at this; omega
    by_cases hc : Q28 Ω (w - ei) = 0
    · have hw_idx : w idx = 1 := by
        rw [hQsub] at hc; exact (sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by norm_num))).symm
      have hQadd : Q28 Ω (w + ei) = 4 := by
        rw [Q28_apply]
        have h : ∑ j : Fin 28, (w j + ei j) * (w j + ei j) = dotProduct w w + dotProduct ei ei + 2 * dotProduct w ei := by
          simp only [dotProduct, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun _ _ => by ring
        change ∑ j : Fin 28, (w j + ei j) * (w j + ei j) = _; rw [h, hw_dot, hei_dot, hwei, hw_idx]; norm_num
      let u₁ : Vec28 Ω := (2 : Ω)⁻¹ • (w + ei); let u₂ : Vec28 Ω := ei
      have hu1 : Q28 Ω u₁ = 1 := by rw [QuadraticMap.map_smul, hQadd]; norm_num
      have hu2 : Q28 Ω u₂ = 1 := Q28_single idx
      let A' := reflMat u₂ * reflMat u₁ * A
      obtain ⟨us, hus, hprod⟩ := cartan_dieudonne_aux m (k + 1) (by omega) A'
        (by show (reflMat u₂ * reflMat u₁ * A)ᵀ * (reflMat u₂ * reflMat u₁ * A) = 1
            rw [Matrix.mul_assoc]; exact refl_mul_orth hu2 (refl_mul_orth hu1 hA)) fun j hj => by
          simp only [A', ← Matrix.mulVec_mulVec]
          by_cases hjk : j.val < k
          · rw [hfix j hjk, hdot_fix u₁ j (by simp [u₁, ei, dotProduct, Pi.single_apply, hw_zero j hjk, hne_idx j hjk]),
              hdot_fix u₂ j (by simp [u₂, ei, dotProduct, Pi.single_apply, hne_idx j hjk])]
          · rw [hidx_eq j hj hjk]
            change (reflMat u₂).mulVec ((reflMat u₁).mulVec w) = ei
            rw [reflMat_mulVec u₁ w, show 2 * dotProduct u₁ w = 2 by
                rw [show u₁ = (2 : Ω)⁻¹ • (w + ei) from rfl, smul_dotProduct, add_dotProduct,
                  hw_dot, dotProduct_comm ei w, hwei, hw_idx]; norm_num,
              show w - (2 : Ω) • u₁ = -ei from funext fun _ => by simp [u₁],
              reflMat_mulVec, show dotProduct u₂ (-ei) = -1 by simp [u₂, ei, dotProduct, Pi.single_apply]]
            ext _; simp [u₂, ei]; ring
      exact ⟨us ++ [u₂, u₁], fun u hu => by
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with h | rfl | rfl <;> [exact hus u h; exact hu2; exact hu1],
        by simpa [A', List.map_append, List.prod_append, Matrix.mul_assoc] using hprod⟩
    · obtain ⟨r, hr⟩ := IsAlgClosed.exists_eq_mul_self (Q28 Ω (w - ei))
      have hrne : r ≠ 0 := fun h => hc (by rw [hr, h, mul_zero])
      let u : Vec28 Ω := r⁻¹ • (w - ei)
      have hu : Q28 Ω u = 1 := by rw [QuadraticMap.map_smul, hr, smul_eq_mul]; field_simp
      let A' := reflMat u * A
      obtain ⟨us, hus, hprod⟩ := cartan_dieudonne_aux m (k + 1) (by omega) A' (refl_mul_orth hu hA) fun j hj => by
        simp only [A', ← Matrix.mulVec_mulVec]
        by_cases hjk : j.val < k
        · rw [hfix j hjk, hdot_fix u j (by simp [u, ei, dotProduct, Pi.single_apply, hw_zero j hjk, hne_idx j hjk])]
        · rw [hidx_eq j hj hjk]; change (reflMat u).mulVec w = ei
          rw [reflMat_mulVec, show 2 * dotProduct u w = r by
            have hdw : 2 * dotProduct (w - ei) w = Q28 Ω (w - ei) := by
              rw [hQsub, sub_dotProduct, hw_dot, dotProduct_comm ei w, hwei]
            calc 2 * dotProduct u w = r⁻¹ * (2 * dotProduct (w - ei) w) := by
                  rw [show u = r⁻¹ • (w - ei) from rfl, smul_dotProduct]; ring
              _ = r⁻¹ * (r * r) := by rw [hdw, hr]
              _ = r := by field_simp]; simp [u, smul_smul, hrne]
      exact ⟨us ++ [u], fun v hv => by
          simp only [List.mem_append, List.mem_singleton] at hv; exact hv.elim (hus v) (· ▸ hu),
        by simpa [A', List.map_append, List.prod_append, Matrix.mul_assoc] using hprod⟩
private theorem cartan_dieudonne_so28 {Ω : Type*} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (P : Mat28 Ω) (hP : Pᵀ * P = 1) (hdet : P.det = 1) :
    ∃ vs : List (Vec28 Ω), Even vs.length ∧ (∀ u ∈ vs, Q28 Ω u = 1) ∧ (vs.map reflMat).prod = P := by
  obtain ⟨us, hus, hprod⟩ := cartan_dieudonne_aux 28 0 (by decide) P hP (fun _ hj => by omega)
  let vs := us.reverse
  have hvs_Q : ∀ u ∈ vs, Q28 Ω u = 1 := fun u hu => hus u (List.mem_reverse.mp hu)
  have hinv : ∀ (l : List (Vec28 Ω)), (∀ u ∈ l, Q28 Ω u = 1) →
      (l.reverse.map reflMat).prod * (l.map reflMat).prod = 1 := fun l hl => by
    induction l with
    | nil => simp
    | cons u _ ih =>
      simp only [List.reverse_cons, List.map_append, List.prod_append, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (reflMat u), reflMat_mul_self (hl u (by simp)), Matrix.one_mul,
        ih fun v hv => hl v (by simp [hv])]
  have hvs_eq : (vs.map reflMat).prod = P := by
    have h1 := congrArg (fun M => (vs.map reflMat).prod * M) hprod
    rw [Matrix.mul_one, ← Matrix.mul_assoc, hinv us hus, Matrix.one_mul] at h1; exact h1.symm
  have hdet_list : ∀ (l : List (Vec28 Ω)), (∀ u ∈ l, Q28 Ω u = 1) →
      ((l.map reflMat).prod).det = (-1 : Ω) ^ l.length := fun l hl => by
    induction l with
    | nil => simp
    | cons u _ ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.det_mul, List.length_cons, pow_succ']
      rw [reflMat_det (hl u (by simp)), ih fun v hv => hl v (by simp [hv])]
  exact ⟨vs, by
    by_contra hodd
    have hpow : (-1 : Ω) ^ vs.length = 1 := by rw [← hdet_list vs hvs_Q, hvs_eq, hdet]
    rw [(Nat.not_even_iff_odd.mp hodd).neg_one_pow] at hpow
    have h2 : (2 : Ω) = 0 := by linear_combination -hpow
    norm_num at h2, hvs_Q, hvs_eq⟩

/-! ### Part 7: Assembly of `prove_main` via finite Galois descent -/
private theorem trace_orth_type0.{u₁, u₂} (m3 : Mod3Out.{u₁, u₂})
    {F : Type} [Field F] [Algebra ℚ F] (α : Fin 28 → F) (hinj : Function.Injective α)
    (heval : ∀ k, aeval (α k) polyF2 = 0) (i j : Fin 28) :
    (∑ k : Fin 28,
      (aeval (α k) (m3.basisPoly i) / aeval (α k) (polyD ℚ)) *
      (aeval (α k) (m3.basisPoly j) / aeval (α k) (polyD ℚ))) =
    if i = j then (diagJ i : F) else 0 := by
  let eU : ULift.{u₂} F ≃ₐ[ℚ] F := { ULift.ringEquiv with commutes' := fun _ => rfl }
  have hval : ∀ (x : F) (p : ℚ[X]), eU.toAlgHom (aeval (ULift.up x) p) = aeval x p :=
    fun x p => (aeval_algHom_apply eU.toAlgHom (ULift.up x) p).symm
  have h' := congrArg eU.toAlgHom (m3.trace_orthogonality (F := ULift.{u₂} F) (fun k => ULift.up (α k))
    (fun _ _ hab => hinj (congrArg ULift.down hab))
    (fun k => eU.injective (((hval (α k) polyF2).trans (heval k)).trans (map_zero eU.toAlgHom).symm)) i j)
  simp only [map_sum, map_mul, map_div₀] at h'; simp_rw [hval] at h'
  rw [show eU.toAlgHom (if i = j then (diagJ i : ULift.{u₂} F) else 0) = if i = j then (diagJ i : F) else 0 by
    by_cases hij : i = j <;> simp [hij]] at h'; exact h'
private theorem hw_rat_step {E : Type} [Field E] [CharZero E] [Algebra ℚ E]
    (Mhat : Subgroup (SG ℚ)) (negOneM : Mhat) (hneg1 : negOneM.1.1 = -1)
    (y : Mhat) (w : SG E) (hmat : spinToMat E (spinMap (algebraMap ℚ E) y.1) = spinToMat E w) :
    ∃ z : Mhat, spinMap (algebraMap ℚ E) z.1 = w := by
  rcases (spinToMat_eq_one_iff ((spinMap (algebraMap ℚ E) y.1)⁻¹ * w)).mp
    (by rw [spinToMat_mul, ← hmat, ← spinToMat_mul, inv_mul_cancel, spinToMat_one]) with h1 | h1
  · exact ⟨y, eq_of_inv_mul_eq_one (Subtype.ext h1)⟩
  · refine ⟨negOneM * y, Subtype.ext ?_⟩
    rw [show (negOneM * y).1 = negOneM.1 * y.1 from rfl, map_mul]
    have hneg : (spinMap (algebraMap ℚ E) negOneM.1).1 = -1 := by
      change cliffMap (algebraMap ℚ E) negOneM.1.1 = -1; rw [hneg1, map_neg, map_one]
    have hc : (spinMap (algebraMap ℚ E) y.1).1 * ((spinMap (algebraMap ℚ E) y.1)⁻¹ * w).1 = w.1 :=
      congrArg Subtype.val (mul_inv_cancel_left (spinMap (algebraMap ℚ E) y.1) w)
    change (spinMap (algebraMap ℚ E) negOneM.1).1 * (spinMap (algebraMap ℚ E) y.1).1 = w.1
    rw [hneg, ← hc, h1]; simp
private theorem build_E_data (m1 : Mod1Out) (m2 : Mod2Out) (m3 : Mod3Out) :
    ∃ (E : Type) (fieldE : Field E) (algE : Algebra ℚ E),
      letI := fieldE; letI := algE
      letI : CharZero E := charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ E))
      FiniteDimensional ℚ E ∧ IsGalois ℚ E ∧
      ∃ (αE : Fin 28 → E) (iE : E) (flipQ : Mat28 ℚ)
        (Z : SG E) (resM : (E ≃ₐ[ℚ] E) →* M),
        iE * iE = -1 ∧ (∀ i j, i ≠ j → flipQ i j = 0) ∧ Function.Surjective resM ∧
        (∀ σ k, σ (αE k) = αE ((resM σ).1 k)) ∧
        spinToMat E Z =
          Matrix.of (fun k j => aeval (αE k) (m3.basisPoly j) / aeval (αE k) (polyD ℚ)) *
          (Matrix.diagonal fun j : Fin 28 => if j.val < 16 then (1 : E) else iE) *
          flipQ.map (algebraMap ℚ E) := by
  have _ : IsSplittingField ℚ polyF2.SplittingField polyF2 := IsSplittingField.splittingField polyF2
  have _ : IsGalois ℚ polyF2.SplittingField := IsGalois.of_separable_splitting_field (p := polyF2) m3.polyF2_separable
  let K : Type := polyF2.SplittingField
  obtain ⟨αK, galEquivM, hαK_inj, hαK_eval, hαK_surj, hgal_αK⟩ := build_galEquivM m1 m2 m3
  let Ω : Type := AlgebraicClosure ℚ; let embKΩ : K →ₐ[ℚ] Ω := IsAlgClosed.lift; let αΩ : Fin 28 → Ω := embKΩ ∘ αK
  have hαΩ_eval : ∀ k, aeval (αΩ k) polyF2 = 0 := fun k => by
    change aeval (embKΩ (αK k)) polyF2 = 0
    rw [aeval_algHom_apply embKΩ (αK k) polyF2, hαK_eval k, map_zero]
  obtain ⟨iΩ, hiΩ⟩ := IsAlgClosed.exists_eq_mul_self (-1 : Ω); have hiΩ_sq : iΩ * iΩ = -1 := hiΩ.symm
  let M0Ω : Mat28 Ω :=
    fun k j => aeval (αΩ k) (m3.basisPoly j) / aeval (αΩ k) (polyD ℚ)
  let DiΩ : Mat28 Ω := Matrix.diagonal fun j => if j.val < 16 then (1 : Ω) else iΩ
  let P0Ω : Mat28 Ω := M0Ω * DiΩ
  have hM0Ω_orth : M0Ωᵀ * M0Ω = Matrix.diagonal fun j => (diagJ j : Ω) := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Matrix.diagonal_apply]; exact trace_orth_type0 m3 αΩ (embKΩ.injective.comp hαK_inj) hαΩ_eval i j
  have hP0Ω_orth : P0Ωᵀ * P0Ω = 1 := by
    simp only [P0Ω, Matrix.transpose_mul, DiΩ, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc M0Ωᵀ, hM0Ω_orth, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; by_cases hlt : i.val < 16
        · simp [diagJ, hlt]
        · simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, if_neg hlt, diagJ, Rat.cast_neg, Rat.cast_one]
          calc iΩ * ((-1 : Ω) * iΩ) = -(iΩ * iΩ) := by ring
            _ = 1 := by rw [hiΩ_sq]; ring
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hP0Ω_det_sq : P0Ω.det * P0Ω.det = 1 := by
    have := congrArg Matrix.det hP0Ω_orth; rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  let flipQ : Mat28 ℚ := Matrix.diagonal fun j => if j = 0 ∧ P0Ω.det = -1 then (-1 : ℚ) else 1
  let flipΩ : Mat28 Ω := flipQ.map (algebraMap ℚ Ω)
  have hflipΩ : flipΩ = Matrix.diagonal fun j => if j = 0 ∧ P0Ω.det = -1 then (-1 : Ω) else 1 :=
    Matrix.ext fun i j => by
      by_cases h : i = j
      · subst h; by_cases hc : i = 0 ∧ P0Ω.det = -1 <;> simp [flipΩ, flipQ, hc]
      · simp [flipΩ, flipQ, h]
  let PΩ : Mat28 Ω := P0Ω * flipΩ
  have hPΩ_orth : PΩᵀ * PΩ = 1 := by
    simp only [PΩ, Matrix.transpose_mul, hflipΩ, Matrix.diagonal_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc P0Ωᵀ, hP0Ω_orth, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
    exact Matrix.ext fun i j => by
      by_cases hij : i = j
      · subst hij; by_cases hc : i = 0 ∧ P0Ω.det = -1 <;> simp [hc]; norm_num
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  have hPΩ_det : PΩ.det = 1 := by
    rw [show PΩ = P0Ω * flipΩ from rfl, Matrix.det_mul, hflipΩ, Matrix.det_diagonal]
    rcases mul_self_eq_one_iff.mp hP0Ω_det_sq with h1 | h1
    · rw [h1, one_mul]; exact prod_eq_one fun _ _ => by simp [show (1 : Ω) ≠ -1 by norm_num]
    · rw [h1, prod_eq_single 0 (fun _ _ hb => by simp [hb]) (by simp)]; simp; norm_num
  obtain ⟨vs, hvs_even, hvs_Q, hvs_prod⟩ := cartan_dieudonne_so28 PΩ hPΩ_orth hPΩ_det
  let S₀ : Finset Ω := univ.image αΩ ∪ {iΩ} ∪ vs.toFinset.biUnion fun u => univ.image u
  let E₀ : IntermediateField ℚ Ω := adjoin ℚ (S₀ : Set Ω)
  have : Algebra.IsAlgebraic ℚ Ω := AlgebraicClosure.isAlgebraic ℚ
  have : FiniteDimensional ℚ E₀ := finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  have : Normal ℚ Ω := { toIsAlgebraic := inferInstance, splits' := fun _ => IsAlgClosed.splits _ }
  have : Nonempty (↥E₀ →ₐ[ℚ] Ω) := ⟨E₀.val⟩
  let E : IntermediateField ℚ Ω := normalClosure ℚ E₀ Ω
  have : FiniteDimensional ℚ E := inferInstance
  have : Normal ℚ E := (isNormalClosure_normalClosure ℚ E₀ Ω).normal
  have : IsGalois ℚ E := ⟨⟩
  have hS₀ : ∀ x ∈ S₀, x ∈ E := fun _ hx => le_normalClosure E₀ (subset_adjoin ℚ _ hx)
  let αE : Fin 28 → E := fun k => ⟨αΩ k, hS₀ _ (mem_union_left _ (mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ k))))⟩
  let iE : E := ⟨iΩ, hS₀ _ (mem_union_left _ (mem_union_right _ (Finset.mem_singleton_self _)))⟩
  have hvs_mem : ∀ u ∈ vs, ∀ k : Fin 28, u k ∈ E := fun u hu k => hS₀ _ (mem_union_right _
    (mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_image_of_mem _ (mem_univ k)⟩))
  let vsE : List (Vec28 E) := vs.attach.map fun ⟨u, hu⟩ => fun k => ⟨u k, hvs_mem u hu k⟩
  let M0E : Mat28 E := Matrix.of fun k j => aeval (αE k) (m3.basisPoly j) / aeval (αE k) (polyD ℚ)
  let DiE : Mat28 E := Matrix.diagonal fun j => if j.val < 16 then (1 : E) else iE
  have hPE_map : (M0E * DiE * flipQ.map (algebraMap ℚ E)).map E.val.toRingHom = PΩ := by
    have ha : ∀ k (p : ℚ[X]), E.val (aeval (αE k) p) = aeval (αΩ k) p :=
      fun k p => (aeval_algHom_apply E.val (αE k) p).symm
    have hM0 : M0E.map E.val.toRingHom = M0Ω := Matrix.ext fun k j => by
      change E.val (aeval (αE k) (m3.basisPoly j) / aeval (αE k) (polyD ℚ)) = _
      rw [map_div₀, ha, ha]
    have hDi : DiE.map E.val.toRingHom = DiΩ := Matrix.ext fun i j => by
      by_cases h : i = j
      · subst h; by_cases hlt : i.val < 16 <;> simp [DiE, DiΩ, hlt, iE]
      · simp [DiE, DiΩ, h]
    have hfl : (flipQ.map (algebraMap ℚ E)).map E.val.toRingHom = flipΩ :=
      Matrix.ext fun i j => by simp only [flipΩ, Matrix.map_apply]; exact E.val.commutes (flipQ i j)
    simp only [PΩ, P0Ω, Matrix.map_mul, hM0, hDi, hfl]
  have hvsE_prod : (vsE.map reflMat).prod = M0E * DiE * flipQ.map (algebraMap ℚ E) := by
    have hlist : ∀ (l : List {u // u ∈ vs}),
        ((l.map fun x => reflMat (fun k => (⟨x.1 k, hvs_mem x.1 x.2 k⟩ : E))).prod).map E.val.toRingHom =
        ((l.map Subtype.val).map reflMat).prod := fun l => by
      induction l with
      | nil => exact Matrix.map_one E.val.toRingHom (map_zero _) (map_one _)
      | cons _ _ ih => rw [List.map_cons, List.prod_cons, Matrix.map_mul, ih, reflMat_map]; rfl
    have hmap : ((vsE.map reflMat).prod).map E.val.toRingHom = (vs.map reflMat).prod := by
      simpa [vsE, List.map_map, Function.comp_def] using hlist vs.attach
    exact Matrix.ext fun i j => E.val.injective
      (congrArg (fun M : Mat28 Ω => M i j) (hmap.trans (hvs_prod.trans hPE_map.symm)))
  obtain ⟨Z, hZ⟩ := liftReflEven vsE (by simpa [vsE] using hvs_even) fun u hu => by
    obtain ⟨⟨w, hw⟩, _, rfl⟩ := List.mem_map.mp hu; exact Subtype.ext (by simpa [Q28_apply] using hvs_Q w hw)
  rw [hvsE_prod] at hZ
  have hemb_mem : ∀ x : K, embKΩ x ∈ E := fun x => by
    have hle : ∀ y ∈ Algebra.adjoin ℚ (polyF2.rootSet K : Set K), embKΩ y ∈ E := fun y hy =>
      Algebra.adjoin_induction
        (fun r hr => by obtain ⟨k, rfl⟩ := hαK_surj r (mem_rootSet.mp hr).2; exact (αE k).2)
        (fun q => by rw [embKΩ.commutes]; exact E.algebraMap_mem q)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact E.add_mem ha hb)
        (fun _ _ _ _ ha hb => by rw [map_mul]; exact E.mul_mem ha hb) hy
    have htopK : Algebra.adjoin ℚ (polyF2.rootSet polyF2.SplittingField) = ⊤ :=
      SplittingField.adjoin_rootSet polyF2
    exact hle x (by change x ∈ Algebra.adjoin ℚ (polyF2.rootSet polyF2.SplittingField); rw [htopK]; trivial)
  let embKE : K →ₐ[ℚ] E := embKΩ.codRestrict E.toSubalgebra hemb_mem
  let : Algebra K E := embKE.toRingHom.toAlgebra
  have : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun q => (embKE.commutes q).symm
  let res : (E ≃ₐ[ℚ] E) →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance,
    αE, iE, flipQ, Z, galEquivM.toMonoidHom.comp res, Subtype.ext hiΩ_sq,
    fun _ _ hij => Matrix.diagonal_apply_ne _ hij,
    galEquivM.surjective.comp (AlgEquiv.restrictNormalHom_surjective E),
    fun σ k => by
      have halg : ∀ j, algebraMap K E (αK j) = αE j := fun _ => Subtype.ext rfl
      rw [← halg k, ← halg _, show ((galEquivM.toMonoidHom.comp res) σ).1 k = (galEquivM (res σ)).1 k from rfl,
        ← hgal_αK (res σ) k]
      exact (σ.restrictNormal_commutes K (αK k)).symm, hZ⟩
private theorem prove_main_impl (m1 : Mod1Out) (m2 : Mod2Out) (m3 : Mod3Out) : MainGoal := by
  obtain ⟨E, fieldE, algE, hfinE, hgalE, αE, iE, flipQ, Z, resM,
    hiE_sq, hflipQ_diag, hresM_surj, hres_α, hZ⟩ := build_E_data m1 m2 m3
  let := fieldE; let := algE
  let : CharZero E := charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℚ E))
  have _ : FiniteDimensional ℚ E := hfinE; have _ : IsGalois ℚ E := hgalE
  let M0E : Mat28 E := Matrix.of fun k j => aeval (αE k) (m3.basisPoly j) / aeval (αE k) (polyD ℚ)
  let DiE : Mat28 E := Matrix.diagonal fun j => if j.val < 16 then (1 : E) else iE
  let PE : Mat28 E := M0E * DiE * flipQ.map (algebraMap ℚ E)
  obtain ⟨lA, hlA_even, hlA_ne, hlA_prod⟩ := m1.permA_even_swaps
  obtain ⟨liftA, hliftA⟩ := liftEvenSwaps lA hlA_even hlA_ne; rw [hlA_prod] at hliftA
  let liftB' : SG ℚ := ⟨liftB ℚ, liftB_mem_spinGroup ℚ⟩
  have hliftB' : spinToMat ℚ liftB' = permMat ℚ permB :=
    spinToMat_eq_of_conj_e liftB' _ fun k => by rw [permMat_sum_e]; exact liftB_conj_e ℚ k
  let negOne : SG ℚ := liftB' * liftB'
  have hnegOne_val : negOne.1 = -1 := liftB_sq ℚ
  let Mhat : Subgroup (SG ℚ) := Subgroup.closure ({liftA, liftB'} : Set (SG ℚ))
  have hliftA_mem : liftA ∈ Mhat := subset_closure (by simp)
  have hliftB_mem : liftB' ∈ Mhat := subset_closure (by simp)
  let negOneM : Mhat := ⟨negOne, Mhat.mul_mem hliftB_mem hliftB_mem⟩
  have hMhat_proj : ∀ z ∈ Mhat, ∃ g : M, spinToMat ℚ z = permMat ℚ g.1 := fun z hz => by
    induction hz using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> [exact ⟨⟨permA, permA_mem_M⟩, hliftA⟩; exact ⟨⟨permB, permB_mem_M⟩, hliftB'⟩]
    | one => exact ⟨1, by simp [spinToMat_one, permMat_one]⟩
    | mul _ _ _ _ ihx ihy => obtain ⟨gx, hgx⟩ := ihx; obtain ⟨gy, hgy⟩ := ihy; exact ⟨gx * gy, by rw [spinToMat_mul, hgx, hgy, ← permMat_mul]; rfl⟩
    | inv x _ ihx =>
      obtain ⟨gx, hgx⟩ := ihx
      have hm : spinToMat ℚ x⁻¹ * permMat ℚ gx.1 = 1 := by rw [← hgx, ← spinToMat_mul, inv_mul_cancel, spinToMat_one]
      have hm2 : permMat ℚ gx.1 * permMat ℚ (gx⁻¹).1 = 1 := by rw [← permMat_mul]; change permMat ℚ (gx.1 * gx.1⁻¹) = 1; simp [permMat_one]
      exact ⟨gx⁻¹, by rw [← Matrix.mul_one (spinToMat ℚ x⁻¹), ← hm2, ← Matrix.mul_assoc, hm, Matrix.one_mul]⟩
  let πMFun : Mhat → M := fun z => Classical.choose (hMhat_proj z.1 z.2)
  have hπM_spec : ∀ z : Mhat, spinToMat ℚ z.1 = permMat ℚ (πMFun z).1 := fun z => Classical.choose_spec (hMhat_proj z.1 z.2)
  let πM : Mhat →* M :=
    { toFun := πMFun
      map_one' := Subtype.ext (permMat_injective ℚ (by rw [← hπM_spec 1]; simp [spinToMat_one, permMat_one]))
      map_mul' := fun x y => Subtype.ext (permMat_injective ℚ (by
        rw [← hπM_spec (x * y)]; change spinToMat ℚ (x.1 * y.1) = permMat ℚ ((πMFun x).1 * (πMFun y).1)
        rw [permMat_mul, ← hπM_spec x, ← hπM_spec y]; exact spinToMat_mul ℚ x.1 y.1)) }
  have hπM_surj : Function.Surjective πM := fun g => by
    have hsub : ∀ p ∈ M, ∃ z : Mhat, (πM z).1 = p := fun p hp => by
      induction hp using closure_induction with
      | mem x hx =>
        rcases hx with rfl | rfl
        · exact ⟨⟨liftA, hliftA_mem⟩, permMat_injective ℚ (by change permMat ℚ (πMFun _).1 = _; rw [← hπM_spec, hliftA])⟩
        · exact ⟨⟨liftB', hliftB_mem⟩, permMat_injective ℚ (by change permMat ℚ (πMFun _).1 = _; rw [← hπM_spec, hliftB'])⟩
      | one => exact ⟨1, by simp [map_one]⟩
      | mul _ _ _ _ ihx ihy => obtain ⟨zx, hzx⟩ := ihx; obtain ⟨zy, hzy⟩ := ihy; exact ⟨zx * zy, by simp [map_mul, hzx, hzy]⟩
      | inv _ _ ihx => obtain ⟨zx, hzx⟩ := ihx; exact ⟨zx⁻¹, by simp [map_inv, hzx]⟩
    obtain ⟨z, hz⟩ := hsub g.1 g.2; exact ⟨z, Subtype.ext hz⟩
  have hnegOne_ne : (-1 : Cl ℚ) ≠ 1 := fun hv => by
    have h2 : (2 : ℚ) = 0 := algebraMap_cliff_injective ℚ (by
      rw [map_ofNat, map_zero]
      simpa [show (1 : Cl ℚ) + 1 = 2 by norm_num] using
        (congrArg (fun x : Cl ℚ => x + 1) hv).symm)
    norm_num at h2
  have hker_cases : ∀ z : Mhat, z ∈ πM.ker → z = 1 ∨ z = negOneM := fun z hz =>
    ((spinToMat_eq_one_iff z.1).mp (by
      rw [hπM_spec z, show (πMFun z).1 = 1 from congrArg Subtype.val hz, permMat_one])).imp
      (fun h => Subtype.ext (Subtype.ext h)) (fun h => Subtype.ext (Subtype.ext (by simpa [negOneM, hnegOne_val] using h)))
  have hnegOne_ker : negOneM ∈ πM.ker := Subtype.ext (permMat_injective ℚ (by
    change permMat ℚ (πMFun negOneM).1 = permMat ℚ 1
    rw [← hπM_spec negOneM, (spinToMat_eq_one_iff negOne).mpr (Or.inr hnegOne_val), permMat_one]))
  let π₀ : Mhat →* OMA.S_mo_275684.Sp6F2 := m1.equivSp6F2.toMonoidHom.comp πM
  have hπ₀_ker : π₀.ker = πM.ker := by ext z; simp [π₀, MonoidHom.mem_ker]
  have hker_card : Nat.card π₀.ker = 2 := by
    rw [hπ₀_ker, Nat.card_eq_two_iff' (1 : πM.ker)]
    exact ⟨⟨negOneM, hnegOne_ker⟩,
      fun h => hnegOne_ne (by simpa [negOneM, hnegOne_val] using congrArg (fun z : πM.ker => z.1.1.1) h),
      fun y hy => (hker_cases y.1 y.2).elim (fun h1 => absurd (Subtype.ext h1) hy) (fun h1 => Subtype.ext h1)⟩
  have hker_center : π₀.ker ≤ Subgroup.center Mhat := fun z hz => by
    rw [hπ₀_ker] at hz; rw [mem_center_iff]; intro x
    rcases hker_cases z hz with rfl | rfl <;> [simp; exact Subtype.ext (Subtype.ext (by simp [negOneM, hnegOne_val]))]
  have hnonsplit : ¬ ∃ s : OMA.S_mo_275684.Sp6F2 →* Mhat, π₀.comp s = MonoidHom.id OMA.S_mo_275684.Sp6F2 :=
    no_section π₀ (m1.equivSp6F2 ⟨permB, permB_mem_M⟩)
      (by rw [← map_mul, show (⟨permB, permB_mem_M⟩ : M) * ⟨permB, permB_mem_M⟩ = 1 from Subtype.ext (by decide : permB * permB = 1), map_one])
      fun y hy hsq => by
        have hdiff : spinToMat ℚ (y.1 * liftB'⁻¹) = 1 := by
          rw [spinToMat_mul, hπM_spec y, show (πMFun y).1 = permB from congrArg Subtype.val (m1.equivSp6F2.injective hy),
            ← hliftB', ← spinToMat_mul, mul_inv_cancel, spinToMat_one]
        have hsq_val : y.1.1 * y.1.1 = -1 := by
          rcases (spinToMat_eq_one_iff (y.1 * liftB'⁻¹)).mp hdiff with h1 | h1
          · simp [eq_of_mul_inv_eq_one (Subtype.ext h1), liftB', liftB_sq]
          · have hyB : y.1.1 = -liftB ℚ := by
              have := congrArg (· * liftB'.1) h1
              rw [show (y.1 * liftB'⁻¹).1 * liftB'.1 = y.1.1 by change ((y.1 * liftB'⁻¹) * liftB').1 = y.1.1; simp] at this
              simpa [liftB'] using this
            simp [hyB, liftB_sq]
        exact hnegOne_ne (hsq_val.symm.trans (congrArg (fun z : Mhat => z.1.1) hsq))
  let signTwistQ : SG ℚ := ⟨signTwist ℚ, signTwist_mem_spinGroup ℚ⟩
  have hsignTwistQ_mat : spinToMat ℚ signTwistQ = Matrix.diagonal fun j => (diagJ j : ℚ) :=
    spinToMat_eq_of_conj_e signTwistQ _ fun k => by
      rw [signTwist_conj_e, sum_eq_single k (fun _ _ hi => by simp [hi]) (by simp)]
      by_cases hlt : k.val < 16 <;> simp [diagJ, hlt]
  have hσ_i : ∀ σ : E ≃ₐ[ℚ] E, σ iE = iE ∨ σ iE = -iE := fun σ =>
    sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using (by rw [← map_mul, hiE_sq, map_neg, map_one] : σ iE * σ iE = iE * iE))
  have hiE_ne_neg : iE ≠ -iE := fun h => by
    have hi0 : iE = 0 := (mul_eq_zero.mp (by linear_combination h : (2 : E) * iE = 0)).resolve_left (by norm_num)
    rw [hi0, mul_zero] at hiE_sq; norm_num at hiE_sq
  let d : (E ≃ₐ[ℚ] E) →* SG ℚ :=
    { toFun := fun σ => if σ iE = iE then 1 else signTwistQ
      map_one' := by simp
      map_mul' := fun σ τ => by
        rw [AlgEquiv.mul_apply]
        by_cases hσ : σ iE = iE <;> by_cases hτ : τ iE = iE
        · simp [hσ, hτ]
        · rw [if_pos hσ, if_neg hτ, one_mul]; exact if_neg (by rw [(hσ_i τ).resolve_left hτ, map_neg, hσ]; exact hiE_ne_neg.symm)
        · rw [if_neg hσ, if_pos hτ, mul_one]; exact if_neg (by rw [hτ, (hσ_i σ).resolve_left hσ]; exact hiE_ne_neg.symm)
        · have hsq : signTwistQ * signTwistQ = 1 := Subtype.ext (signTwist_sq ℚ)
          simp [hσ, hτ, (by rw [(hσ_i τ).resolve_left hτ, map_neg, (hσ_i σ).resolve_left hσ, neg_neg] : σ (τ iE) = iE), hsq] }
  let act : (E ≃ₐ[ℚ] E) → SG E →* SG E := fun σ => spinMap σ.toRingHom
  have hact_rat : ∀ (σ : E ≃ₐ[ℚ] E) (q : SG ℚ),
      act σ (spinMap (algebraMap ℚ E) q) = spinMap (algebraMap ℚ E) q := fun σ _ => by
    rw [← spinMap_comp, show σ.toRingHom.comp (algebraMap ℚ E) = algebraMap ℚ E from RingHom.ext σ.commutes]
  let dE : (E ≃ₐ[ℚ] E) →* SG E := (spinMap (algebraMap ℚ E)).comp d
  let w : (E ≃ₐ[ℚ] E) → SG E := fun σ => Z * dE σ * (act σ Z)⁻¹
  have hw_mat : ∀ σ : E ≃ₐ[ℚ] E, spinToMat E (w σ) = permMat E (resM σ).1 := fun σ => by
    let τ : Equiv.Perm (Fin 28) := (resM σ).1
    have hM0_σ : M0E.map σ.toRingHom = permMat E τ⁻¹ * M0E := Matrix.ext fun k j => by
      have ha : ∀ p : ℚ[X], σ (aeval (αE k) p) = aeval (αE (τ k)) p :=
        fun p => by rw [← hres_α σ k]; exact (aeval_algHom_apply σ (αE k) p).symm
      rw [show (M0E.map σ.toRingHom) k j = M0E (τ k) j by
        change σ (aeval (αE k) (m3.basisPoly j) / aeval (αE k) (polyD ℚ)) = _
        rw [map_div₀, ha, ha]; rfl, permMat_inv]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, permMat]
      rw [sum_eq_single (τ k) (fun _ _ hl => by simp [hl]) (by simp)]; simp
    have hDi_σ : DiE.map σ.toRingHom = DiE * spinToMat E (dE σ) := by
      change DiE.map σ.toRingHom = DiE * spinToMat E (spinMap (algebraMap ℚ E) (d σ)); rw [spinToMat_spinMap]
      by_cases hσ : σ iE = iE
      · rw [show d σ = 1 from if_pos hσ, spinToMat_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
        exact Matrix.ext fun i j => by by_cases hij : i = j <;> [subst hij; simp [DiE, hij]]; by_cases hlt : i.val < 16 <;> simp [DiE, hlt, hσ]
      · rw [show d σ = signTwistQ from if_neg hσ, hsignTwistQ_mat]
        exact Matrix.ext fun i j => by
          rw [Matrix.map_apply, Matrix.mul_apply, sum_eq_single i (fun _ _ hk => by simp [DiE, Matrix.diagonal_apply_ne _ hk.symm]) (by simp)]
          by_cases hij : i = j <;> [subst hij; simp [DiE, Matrix.diagonal_apply_ne _ hij]]
          by_cases hlt : i.val < 16 <;> simp [DiE, diagJ, hlt, (hσ_i σ).resolve_left hσ]
    have hflip_comm : flipQ.map (algebraMap ℚ E) * spinToMat E (dE σ) = spinToMat E (dE σ) * flipQ.map (algebraMap ℚ E) := by
      change flipQ.map (algebraMap ℚ E) * spinToMat E (spinMap (algebraMap ℚ E) (d σ)) =
        spinToMat E (spinMap (algebraMap ℚ E) (d σ)) * flipQ.map (algebraMap ℚ E)
      rw [spinToMat_spinMap]; by_cases hσ : σ iE = iE
      · simp [d, hσ, spinToMat_one]
      · simp only [d, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hσ, hsignTwistQ_mat]
        exact Matrix.ext fun i j => by
          simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.diagonal_apply]
          rw [sum_eq_single i (fun _ _ hk => by simp [hflipQ_diag i _ hk.symm]) (by simp),
            sum_eq_single i (fun _ _ hk => by simp [hk.symm]) (by simp)]
          by_cases hij : i = j <;> [subst hij; simp [hij, hflipQ_diag i j hij]]; simp; ring
    have hact_Z : spinToMat E (act σ Z) = permMat E τ⁻¹ * (PE * spinToMat E (dE σ)) := by
      rw [spinToMat_spinMap, hZ]
      calc (M0E * DiE * flipQ.map (algebraMap ℚ E)).map σ.toRingHom
          = M0E.map σ.toRingHom * DiE.map σ.toRingHom * (flipQ.map (algebraMap ℚ E)).map σ.toRingHom := by rw [Matrix.map_mul, Matrix.map_mul]
        _ = (permMat E τ⁻¹ * M0E) * (DiE * spinToMat E (dE σ)) * flipQ.map (algebraMap ℚ E) := by
            rw [hM0_σ, hDi_σ, show (flipQ.map (algebraMap ℚ E)).map σ.toRingHom = flipQ.map (algebraMap ℚ E) from Matrix.ext fun _ _ => by simp]
        _ = permMat E τ⁻¹ * (M0E * DiE * (spinToMat E (dE σ) * flipQ.map (algebraMap ℚ E))) := by simp only [Matrix.mul_assoc]
        _ = permMat E τ⁻¹ * (PE * spinToMat E (dE σ)) := by rw [← hflip_comm]; simp only [PE, Matrix.mul_assoc]
    have hinv_mat : spinToMat E (act σ Z) * spinToMat E (act σ Z)⁻¹ = 1 := by rw [← spinToMat_mul, mul_inv_cancel, spinToMat_one]
    have hprod_eq : spinToMat E (w σ) * spinToMat E (act σ Z) = permMat E τ * spinToMat E (act σ Z) := by
      calc _ = spinToMat E (w σ * act σ Z) := (spinToMat_mul E _ _).symm
        _ = spinToMat E (Z * dE σ) := by congr 1; simp [w]
        _ = PE * spinToMat E (dE σ) := by rw [spinToMat_mul, hZ]
        _ = (permMat E τ * permMat E τ⁻¹) * (PE * spinToMat E (dE σ)) := by rw [← permMat_mul, mul_inv_cancel, permMat_one, Matrix.one_mul]
        _ = permMat E τ * spinToMat E (act σ Z) := by rw [hact_Z, Matrix.mul_assoc]
    rw [← Matrix.mul_one (spinToMat E (w σ)), ← hinv_mat, ← Matrix.mul_assoc, hprod_eq, Matrix.mul_assoc, hinv_mat, Matrix.mul_one]
  have hw_rat : ∀ σ : E ≃ₐ[ℚ] E, ∃ y : Mhat, spinMap (algebraMap ℚ E) y.1 = w σ := fun σ => by
    obtain ⟨y, hy⟩ := hπM_surj (resM σ)
    exact hw_rat_step Mhat negOneM hnegOne_val y (w σ) (by
      rw [spinToMat_spinMap, hπM_spec y, show (πMFun y).1 = (resM σ).1 from congrArg Subtype.val hy, permMat_map, hw_mat σ])
  let ρhatFun : (E ≃ₐ[ℚ] E) → Mhat := fun σ => Classical.choose (hw_rat σ)
  have hρhat_spec : ∀ σ, spinMap (algebraMap ℚ E) (ρhatFun σ).1 = w σ := fun σ => Classical.choose_spec (hw_rat σ)
  let ρhat : (E ≃ₐ[ℚ] E) →* Mhat :=
    { toFun := ρhatFun
      map_one' := Subtype.ext (spinMap_injective (algebraMap ℚ E) (by
        rw [hρhat_spec 1]; change w 1 = spinMap (algebraMap ℚ E) 1; rw [map_one]
        change Z * (spinMap (algebraMap ℚ E) (d 1)) * (spinMap (RingHom.id E) Z)⁻¹ = 1
        rw [map_one, map_one, mul_one, spinMap_id, mul_inv_cancel]))
      map_mul' := fun σ τ => Subtype.ext (spinMap_injective (algebraMap ℚ E) (by
        rw [hρhat_spec (σ * τ), show (ρhatFun σ * ρhatFun τ : Mhat).1 = (ρhatFun σ).1 * (ρhatFun τ).1 from rfl,
          map_mul, hρhat_spec σ, hρhat_spec τ]
        exact lift_hom act (fun a b z => spinMap_comp a.toRingHom b.toRingHom z) Z dE
          (fun γ δ => hact_rat γ (d δ)) (fun γ δ => by change act γ (w δ) = w δ; rw [← hρhat_spec δ, hact_rat]) σ τ)) }
  have hρhat_surj : Function.Surjective ρhat := surjective_lift π₀ ρhat hker_card hnonsplit (by
    rw [show π₀.comp ρhat = m1.equivSp6F2.toMonoidHom.comp resM from MonoidHom.ext fun σ => by
      change m1.equivSp6F2 (πM (ρhat σ)) = m1.equivSp6F2 (resM σ)
      congr 1; apply Subtype.ext; apply permMat_injective E
      rw [← permMat_map (algebraMap ℚ E) (πM (ρhat σ)).1,
        ← show spinToMat ℚ (ρhat σ).1 = permMat ℚ (πM (ρhat σ)).1 from hπM_spec (ρhat σ),
        ← spinToMat_spinMap, show spinMap (algebraMap ℚ E) (ρhat σ).1 = w σ from hρhat_spec σ, hw_mat σ]]
    exact m1.equivSp6F2.surjective.comp hresM_surj)
  let N := ρhat.ker
  let eGal := (IsGalois.normalAutEquivQuotient N).symm.trans (QuotientGroup.quotientKerEquivOfSurjective ρhat hρhat_surj)
  let π := π₀.comp eGal.toMonoidHom
  refine ⟨↥(fixedField N), inferInstance, (fixedField N).algebra',
    FiniteDimensional.left ℚ (fixedField N) E, inferInstance, π,
    (m1.equivSp6F2.surjective.comp hπM_surj).comp eGal.surjective, ?_, ?_, ?_⟩
  · have he : π.ker ≃ π₀.ker :=
      { toFun := fun z => ⟨eGal z.1, z.2⟩
        invFun := fun z => ⟨eGal.symm z.1, by change π₀ (eGal (eGal.symm z.1)) = 1; rw [eGal.apply_symm_apply]; exact z.2⟩
        left_inv := fun z => Subtype.ext (eGal.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (eGal.apply_symm_apply z.1) }
    rw [Nat.card_congr he, hker_card]
  · intro z hz; rw [mem_center_iff]; intro x; apply eGal.injective
    rw [map_mul, map_mul]; exact mem_center_iff.mp (hker_center hz) (eGal x)
  · rintro ⟨s, hs⟩; exact hnonsplit ⟨eGal.toMonoidHom.comp s, hs⟩

end Mo275684.Mod4

namespace Mo275684

/-- Assemble the complete `mo-275684` proof from the outputs of Modules 1, 2, and 3. -/
theorem prove_main (m1 : Mod1Out) (m2 : Mod2Out) (m3 : Mod3Out) : MainGoal :=
  Mod4.prove_main_impl m1 m2 m3

end Mo275684

theorem OMA.solution : type_of% @OMA.S_mo_275684.main :=
  Mo275684.prove_main.{0, 0} Mo275684.mod1Out Mo275684.mod2Out Mo275684.mod3Out.{0, 0}
