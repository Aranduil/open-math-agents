import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1
import Mathlib
-- Source: proofs/Erdos128.erdos_128.R2.H3.R5.H2.R1.H3.R1.H4.R2.H1.R1.H3.R1.H1.lean (https://github.com/lefttosolve2/open-math-agents/pull/414141)
-- Credit: @damred, Ivan Reznikov (hexagon:2612.03191v1, §4–5), @planet-poler-egion #402645
/-!
# Rooted maximal pentagon automorphism on the exact 16-site Clebsch host
Complete actual weighted theorem, derived by exact finite generator geometry
and Reznikov's local pentagon selection argument (hexagon:2612.03191v1,
§4–5). No floating-point proof or unmatched host. Credit Ivan Reznikov,
@planet-poler-egion #402645, and @damred spectral host reduction.
No claim of mathematical priority, full Clebsch, or unrestricted #128.
-/

namespace H14Moment
abbrev Wt (n:ℕ):=Fin n→ℝ
abbrev Mat (n:ℕ):=Fin n→ Fin n→ℤ
end H14Moment
namespace ClebschMatchingGeometry29
open H14Moment
abbrev Site:=Fin 16
abbrev Coord:=Fin 5
def G:Mat 16:=fun i j=> if ((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val then 1 else 0
end ClebschMatchingGeometry29
namespace ClebschPentagonGeometry29
open ClebschMatchingGeometry29
def c (i:Coord):Site:=(#[3,6,12,8,1]:Array Site)[i.val]?.getD 0
def a (i:Coord):Site:=(#[7,15,14,13,11]:Array Site)[i.val]?.getD 0
end ClebschPentagonGeometry29
namespace ClebschNearUniform29
open ClebschMatchingGeometry29
def shift (s j:Site):Site:=⟨(s.val ^^^ j.val)%16,Nat.mod_lt _ (by decide)⟩
theorem invol:∀s j,shift s (shift s j)=j:=by decide +kernel
theorem graphShift:∀s j k,G (shift s j) (shift s k)=G j k:=by decide +kernel
def perm (s:Site):Equiv.Perm Site:=⟨shift s,shift s,invol s,invol s⟩
end ClebschNearUniform29

/- Module RootedNormalization -/
section
/- Transitive rooted pentagon normalization on the actual Clebsch graph.
The 5 generators are the five four-bit masks of weight 3 or 4.
Four independent consecutive steps determine the automorphism. -/
namespace ClebschPentagonNormalize29
open Finset H14Moment ClebschMatchingGeometry29 ClebschPentagonGeometry29 ClebschNearUniform29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def gen (i:Coord):Site:=(#[15,13,7,14,11]:Array Site)[i.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def coeff (j:Site):Nat:=(#[10,3,9,0,4,13,7,14,15,6,12,5,1,8,2,11]:Array Nat)[j.val]?.getD 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def term (j:Site)(k:Fin 4)(d:Coord):Site:=if (coeff j).testBit k.val then gen d else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def lin (d0 d1 d2 d3:Coord)(j:Site):Site:=shift (shift (term j 0 d0) (term j 1 d1)) (shift (term j 2 d2) (term j 3 d3))
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def iso (s:Site)(d0 d1 d2 d3:Coord)(j:Site):Site:=shift s (lin d0 d1 d2 d3 j)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shiftZero:∀s:Site,shift s 0=s:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shiftComm:∀s t:Site,shift s t=shift t s:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shiftAssoc:∀s t q:Site,shift (shift s t) q=shift s (shift t q):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shiftSelf:∀s:Site,shift s s=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem shiftCancel:∀s t:Site,shift (shift s t) s=t:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem generator:∀s t:Site,G s t=1→∃ k:Coord,shift s t=gen k:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem word:∀d0 d1 d2 d3 d4:Coord,
 shift (shift (shift (shift (gen d0) (gen d1)) (gen d2)) (gen d3)) (gen d4)=0→
 [d0,d1,d2,d3].Nodup:=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem linearGraph:∀d0 d1 d2 d3:Coord,[d0,d1,d2,d3].Nodup→∀i j:Site,
 G (lin d0 d1 d2 d3 i) (lin d0 d1 d2 d3 j)=G i j:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem linearInj:∀d0 d1 d2 d3:Coord,[d0,d1,d2,d3].Nodup→∀i j:Site,
 lin d0 d1 d2 d3 i=lin d0 d1 d2 d3 j→ i=j:=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem linC0:∀d0 d1 d2 d3:Coord,lin d0 d1 d2 d3 (c 0)=0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem linC2:∀d0 d1 d2 d3:Coord,lin d0 d1 d2 d3 (c 2)=gen d0:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem linC4:∀d0 d1 d2 d3:Coord,lin d0 d1 d2 d3 (c 4)=shift (gen d0) (gen d1):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem linC1:∀d0 d1 d2 d3:Coord,lin d0 d1 d2 d3 (c 1)=shift (shift (gen d0) (gen d1)) (gen d2):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem linC3:∀d0 d1 d2 d3:Coord,lin d0 d1 d2 d3 (c 3)=shift (shift (shift (gen d0) (gen d1)) (gen d2)) (gen d3):=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def Cycle (f:Coord→ Site):Prop:=Function.Injective f ∧ ∀i j:Coord,G (f i) (f j)=if i+2=j∨j+2=i then 1 else 0
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
instance (f:Coord→ Site):Decidable (Cycle f):=by unfold Cycle Function.Injective;infer_instance
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem cCycle:Cycle c:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def substitute (k i:Coord):Site:=if i=k then a k else c i
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem swapCycle:∀k:Coord,Cycle (substitute k):=by decide +kernel

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem graphCycle (f:Coord→ Site)(h:Cycle f)(i:Coord):G (f i) (f (i+2))=1:=by rw[h.2];simp
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem step (s t:Site)(h:shift s t=gen d):t=shift s (gen d):=by rw[←h,invol]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootedIso (f:Coord→ Site)(cy:Cycle f):∃p:Equiv.Perm Site,(∀i j,G (p i) (p j)=G i j)∧∀i,p (c i)=f i:=by
 obtain ⟨d0,h0⟩:=generator (f 0) (f 2) (graphCycle f cy 0)
 obtain ⟨d1,h1⟩:=generator (f 2) (f 4) (graphCycle f cy 2)
 obtain ⟨d2,h2⟩:=generator (f 4) (f 1) (graphCycle f cy 4)
 obtain ⟨d3,h3⟩:=generator (f 1) (f 3) (graphCycle f cy 1)
 obtain ⟨d4,h4⟩:=generator (f 3) (f 0) (graphCycle f cy 3)
 have eq2:f 2=shift (f 0) (gen d0):=step _ _ h0
 have eq4:f 4=shift (f 2) (gen d1):=step _ _ h1
 have eq1:f 1=shift (f 4) (gen d2):=step _ _ h2
 have eq3:f 3=shift (f 1) (gen d3):=step _ _ h3
 have eq0:f 0=shift (f 3) (gen d4):=step _ _ h4
 rw[eq3,eq1,eq4,eq2]at eq0
 simp only[shiftAssoc]at eq0
 have eq:=congrArg (shift (f 0)) eq0
 rw[shiftSelf,invol]at eq
 have nd:=word d0 d1 d2 d3 d4 (by simpa only[shiftAssoc]using eq.symm)
 let p:=iso (f 0) d0 d1 d2 d3
 have pinj:Function.Injective p:=by
  intro i j h
  have e:=congrArg (shift (f 0)) h
  change shift (f 0) (shift (f 0) (lin d0 d1 d2 d3 i))=shift (f 0) (shift (f 0) (lin d0 d1 d2 d3 j)) at e
  simp only[invol]at e;exact linearInj _ _ _ _ nd _ _ e
 let P:Equiv.Perm Site:=Equiv.ofBijective p ⟨pinj,Finite.injective_iff_surjective.mp pinj⟩
 refine ⟨P,?_,?_⟩
 · intro i j;change G (p i) (p j)=G i j;unfold p iso;rw[graphShift,linearGraph _ _ _ _ nd]
 · intro i;change p (c i)=f i;unfold p iso
   fin_cases i
   · change shift (f 0) (lin d0 d1 d2 d3 (c 0))=f 0;rw[linC0,shiftZero]
   · change shift (f 0) (lin d0 d1 d2 d3 (c 1))=f 1;rw[linC1,eq1,eq4,eq2];simp only[shiftAssoc]
   · change shift (f 0) (lin d0 d1 d2 d3 (c 2))=f 2;rw[linC2,eq2]
   · change shift (f 0) (lin d0 d1 d2 d3 (c 3))=f 3;rw[linC3,eq3,eq1,eq4,eq2];simp only[shiftAssoc]
   · change shift (f 0) (lin d0 d1 d2 d3 (c 4))=f 4;rw[linC4,eq4,eq2];simp only[shiftAssoc]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem reverseGraph:∀i j:Coord, (i+2=j∨j+2=i)↔((0-i)+2=0-j∨(0-j)+2=0-i):=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem reverseInvol:∀i:Coord,0-(0-i)=i:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def reverseP:Equiv.Perm Coord:=⟨fun i=>0-i,fun i=>0-i,reverseInvol,reverseInvol⟩
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem reverseCycle (f:Coord→ Site)(cy:Cycle f):Cycle (fun i=> f (0-i)):=by
 refine ⟨fun i j h=> reverseP.injective (cy.1 h),?_⟩
 intro i j;rw[cy.2];simp only[←reverseGraph]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem rootedMax (w:Wt 16):∃f:Coord→ Site,Cycle f∧
 (∀j,w j≤ w (f 0))∧w (f 4)≤ w (f 1)∧
 (∀g:Coord→ Site,Cycle g→ g 0=f 0→(∑i,w (g i))≤∑i,w (f i)):=by
 classical
 obtain ⟨v,_,vm⟩:=Finset.exists_max_image (univ:Finset Site) w univ_nonempty
 let F:Finset (Coord→ Site):=univ.filter (fun f=> Cycle f∧f 0=v)
 let e:Coord→ Site:=fun i=> shift (shift v (c 0)) (c i)
 have en: e∈F:=by
  simp only[F,mem_filter,mem_univ,true_and]
  refine ⟨⟨fun i j h=> cCycle.1 ((perm (shift v (c 0))).injective h),?_⟩,?_⟩
  · intro i j;unfold e;rw[graphShift];exact cCycle.2 i j
  · unfold e;rw[shiftComm v (c 0)];exact shiftCancel (c 0) v
 obtain ⟨f,hf,fm⟩:=Finset.exists_max_image F (fun f=>∑i,w (f i)) ⟨e,en⟩
 have fcy:(Cycle f∧f 0=v):=(mem_filter.mp hf).2
 have froot:∀j,w j≤ w (f 0):=fun j=> by rw[fcy.2];exact vm j (mem_univ j)
 have fmax:∀g:Coord→ Site,Cycle g→ g 0=f 0→(∑i,w (g i))≤∑i,w (f i):=by
  intro g gc gr;apply fm;exact mem_filter.mpr ⟨mem_univ _,gc,gr.trans fcy.2⟩
 by_cases ord:w (f 4)≤ w (f 1)
 · exact ⟨f,fcy.1,froot,ord,fmax⟩
 · let g:Coord→ Site:=fun i=> f (0-i)
   have g0:g 0=f 0:=rfl
   have sm:(∑i,w (g i))=∑i,w (f i):=Equiv.sum_comp reverseP (fun i=> w (f i))
   refine ⟨g,reverseCycle f fcy.1,fun j=> by rw[g0];exact froot j,?_,?_⟩
   · change w (f 1)≤ w (f 4);exact le_of_not_ge ord
   · intro k kc kr;rw[sm];exact fmax k kc (kr.trans g0)

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem canonical (w:Wt 16):∃P:Equiv.Perm Site,(∀i j,G (P i) (P j)=G i j)∧
 (∀j,w (P j)≤ w (P (c 0)))∧w (P (c 4))≤ w (P (c 1))∧
 (∀i,w (P (a i))≤ w (P (c i)))∧
 (∀f:Coord→ Site,Cycle f→ f 0=c 0→(∑i,w (P (f i)))≤∑i,w (P (c i))):=by
 obtain ⟨f,fc,froot,ord,fmax⟩:=rootedMax w
 obtain ⟨P,gp,hP⟩:=rootedIso f fc
 have mx:∀k:Coord→ Site,Cycle k→ k 0=c 0→(∑i,w (P (k i)))≤∑i,w (P (c i)):=by
  intro k kc kr
  have cy:Cycle (fun i=> P (k i)):=⟨fun i j h=> kc.1 (P.injective h),fun i j=>(gp _ _).trans (kc.2 i j)⟩
  have z:=fmax (fun i=> P (k i)) cy (by rw[kr,hP])
  simpa only[hP]using z
 refine ⟨P,gp,fun j=> by rw[hP];exact froot _,by simpa only[hP]using ord,?_,mx⟩
 intro i;by_cases h:i=0
 · subst i;rw[hP];exact froot _
 · have z:=mx (substitute i) (swapCycle i) (by simp[substitute,Ne.symm h])
   unfold substitute at z
   simp only[apply_ite]at z
   have zz:(∑j:Coord,(if j=i then w (P (a i)) else w (P (c j))))=w (P (a i))+∑j∈(univ:Finset Coord).erase i,w (P (c j)):=by
    rw[←Finset.add_sum_erase (univ:Finset Coord) (fun j=> if j=i then w (P (a i)) else w (P (c j))) (mem_univ i)]
    congr 1
    · exact if_pos rfl
    · apply sum_congr rfl;intro j hj;rw[if_neg (mem_erase.mp hj).1]
   rw[zz,←Finset.add_sum_erase (univ:Finset Coord) (fun j=> w (P (c j))) (mem_univ i)]at z
   linarith
end ClebschPentagonNormalize29
end

/- Module ActualNormalization -/
section
namespace ClebschPentagonNormalizeActual29
open Finset H14Moment ClebschMatchingGeometry29 ClebschPentagonGeometry29 ClebschPentagonNormalize29

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
def mask (i j:Site):Bool:=((#[59520,54336,45600,28944,36360,19716,11010,5889,33000,16596,8370,4209,2190,1101,555,279]:Array ℕ)[i.val]?.getD 0).testBit j.val

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem maskG (i j:Site):mask i j=true↔G i j=1:=by unfold mask G;split <;> simp_all
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem g01:∀i j:Site,G i j=0∨G i j=1:=by decide +kernel
set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem actualCycle (f:Coord→ Site)(hinj:Function.Injective f)
 (hadj:∀i j,mask (f i) (f j)=true↔i+2=j∨j+2=i):Cycle f:=by
 refine ⟨hinj,?_⟩
 intro i j
 by_cases e:i+2=j∨j+2=i
 · rw[if_pos e];exact (maskG _ _).mp ((hadj i j).mpr e)
 · rw[if_neg e]
   rcases g01 (f i) (f j) with z|o
   · exact z
   · exact False.elim (e ((hadj _ _).mp ((maskG _ _).mpr o)))

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 100000 in
theorem normalizeActual (w:Wt 16):∃P:Equiv.Perm Site,
 (∀i j,mask (P i) (P j)=true↔mask i j=true)∧
 (∀j,w (P j)≤ w (P (c 0)))∧w (P (c 4))≤ w (P (c 1))∧
 (∀i,w (P (a i))≤ w (P (c i)))∧
 (∀f:Coord→ Site,Function.Injective f→(∀i j,mask (f i) (f j)=true↔i+2=j∨j+2=i)→ f 0=c 0→
    (∑i,w (P (f i)))≤∑i,w (P (c i))):=by
 obtain ⟨P,gp,mx,ord,dom,root⟩:=canonical w
 refine ⟨P,?_,mx,ord,dom,fun f fi fa fr=> root f (actualCycle f fi fa) fr⟩
 intro i j;rw[maskG,maskG,gp]

end ClebschPentagonNormalizeActual29
end

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1.H1 :=by
 intro w;exact ClebschPentagonNormalizeActual29.normalizeActual w
