import FormalConjectures.ErdosProblems.«128»
import Mathlib
/-
# Triangle-free templates of vertex cover at most six

Every such template, with arbitrary order and outside vertices, has a
homomorphism into one of six explicit reference hosts: C5, Wagner,
Andrasfai A4, Clebsch, three-pair cube, or H9. This also covers arbitrary
blow-ups, empty/unequal fibres and missing edges. The proof does not assume
bounded vertex cover of the original unweighted graph, which would be a
much weaker condition. All 38 possible six-site cores are enumerated by
extending an independent-neighbourhood bit mask and checking an actual
vertex permutation at each step. The outside neighbourhood is independent
and every independent mask receives a checked target neighbour. No graph
atlas or external numerical solver is trusted by Lean. The core labelling
is allowed to have unused slots; the graph theorem applies without a bound
on the number of outside vertices. The residual root excludes all graphs
mapping to a triangle-free support of cover size at most six. The other
three hypotheses are the indicated reference-host sparse-half theorems.

Credits: earlier reference-host theorems of Bedenknecht–Mota–Reiher–Schacht
(Andrasfai), Ivan Reznikov (Clebsch), Javier Nunez Gallego-Albertos / merged
@gaogentleman-beep and @Brian-Otten paired-shore result; @damred for prior
H9 atlas. Independent exact small-cover classification. No unrestricted
proof or first-prize-solution claim.
-/
namespace OMA.R_Erdos128_erdos_128_R25
/- Exact finite extension induction for triangle-free cores; every row is
an actual equivalence, not a heuristic graph identification. -/
namespace CoverCensus31
private abbrev Adj (n:ℕ):=Fin n→ Fin n→ Bool
private def Good {n:ℕ} (g:Adj n):Prop:=
 (∀i,g i i=false)∧(∀i j,g i j=g j i)∧(∀i j k,g i j=true→ g i k=true→ g j k=false)
private def Indep {n:ℕ}(g:Adj n)(b:Fin n→ Bool):Prop:=∀i j,b i=true→ b j=true→ g i j=false
private instance {n:ℕ}(g:Adj n)(b:Fin n→ Bool):Decidable (Indep g b):=by unfold Indep;infer_instance
private def extend {n:ℕ}(g:Adj n)(b:Fin n→ Bool):Adj (n+1):=
 Fin.lastCases (Fin.lastCases false b) (fun i=> Fin.lastCases (b i) (g i))
private def mask {n:ℕ}(m:Fin (2^n)):Fin n→ Bool:=fun i=> m.val.testBit i.val
private def CompleteMasks (n:ℕ):Prop:=∀b:Fin n→ Bool,∃m:Fin (2^n),∀i,mask m i=b i
private instance (n:ℕ):Decidable (CompleteMasks n):=by unfold CompleteMasks;infer_instance

private def Classifies {n r:ℕ}(cat:Fin r→ Adj n):Prop:=∀g:Adj n,Good g→∃ k:Fin r,∃e:Fin n≃Fin n,∀i j,g i j=cat k (e i) (e j)
private def Fits {n:ℕ}(g h:Adj n)(p:Fin n→ Fin n):Prop:= Function.Bijective p∧∀i j,g i j=h (p i) (p j)
private instance {n:ℕ}(g h:Adj n)(p:Fin n→ Fin n):Decidable (Fits g h p):=by unfold Fits Function.Bijective Function.Injective Function.Surjective;infer_instance

private def bump {n:ℕ}(e:Fin n≃Fin n):Fin (n+1)≃Fin (n+1):=
 finSumFinEquiv.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin 1))).trans finSumFinEquiv)
@[simp] lemma bump_cast {n:ℕ}(e:Fin n≃Fin n)(i:Fin n):bump e i.castSucc=(e i).castSucc:=by
 change finSumFinEquiv ((Equiv.sumCongr e (Equiv.refl (Fin 1))) (finSumFinEquiv.symm i.castSucc)) = _
 rw[finSumFinEquiv_symm_apply_castSucc]
 rfl
@[simp] lemma bump_last {n:ℕ}(e:Fin n≃Fin n):bump e (Fin.last n)=Fin.last n:=by
 change bump e (Fin.natAdd n (0:Fin 1))=Fin.natAdd n (0:Fin 1)
 simp[bump]

theorem advance {n r s:ℕ}(C:Fin r→ Adj n)(D:Fin s→ Adj (n+1))
 (hc:Classifies C)(hm:CompleteMasks n)
 (pick:Fin r→ Fin (2^n)→ Fin s)(perm:Fin r→ Fin (2^n)→ Fin (n+1)→ Fin (n+1))
 (ht:∀k m,Indep (C k) (mask m)→ Fits (extend (C k) (mask m)) (D (pick k m)) (perm k m)):
 Classifies D:=by
 intro g hg
 let c:Adj n:=fun i j=> g i.castSucc j.castSucc
 have cg:Good c:=⟨fun i=> hg.1 _,fun i j=> hg.2.1 _ _,fun i j k=> hg.2.2 _ _ _⟩
 obtain ⟨k,e,he⟩:=hc c cg
 let b:Fin n→ Bool:=fun i=> g (e.symm i).castSucc (Fin.last n)
 have bi:Indep (C k) b:=by
  intro i j hi hj
  have l:=he (e.symm i) (e.symm j)
  simp only [Equiv.apply_symm_apply] at l
  rw[←l]
  exact hg.2.2 (Fin.last n) (e.symm i).castSucc (e.symm j).castSucc ((hg.2.1 _ _).trans hi) ((hg.2.1 _ _).trans hj)
 obtain ⟨m,me⟩:=hm b
 have meq:mask m=b:=funext me
 obtain ⟨pbij,pmap⟩:=ht k m (meq.symm ▸ bi)
 let p:=Equiv.ofBijective (perm k m) pbij
 refine ⟨pick k m,(bump e).trans p,?_⟩
 intro i j
 have hx:g i j=extend (C k) (mask m) (bump e i) (bump e j):=by
  rw[meq]
  refine Fin.lastCases ?_ (fun u=>?_) i
  · refine Fin.lastCases ?_ (fun v=>?_) j
    · simpa[extend] using hg.1 (Fin.last n)
    · simp [extend,b,hg.2.1 (Fin.last n) v.castSucc]
  · refine Fin.lastCases ?_ (fun v=>?_) j
    · simp [extend,b]
    · simpa[extend,c] using he u v
 rw[hx,pmap]
 rfl

private def rows {n:ℕ}(a:Array (Array ℕ)):ℕ→ Adj n:=fun k i j=>(a[k]!.getD i.val 0).testBit j.val

private def chooseIdx {r m s:ℕ}(tab:Array (Array ℕ))(k:Fin r)(b:Fin m):Fin (s+1):=
 ⟨tab[k.val*m+b.val]!.getD 0 0 % (s+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
private def choosePerm {r m n:ℕ}(tab:Array (Array ℕ))(k:Fin r)(b:Fin m)(i:Fin (n+1)):Fin (n+1):=
 ⟨tab[k.val*m+b.val]!.getD (i.val+1) 0 % (n+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
end CoverCensus31

/- Arbitrary-sized finite Boolean mask encoding, without a search axiom. -/
namespace CoverCensus31

theorem masksAll (n:ℕ):CompleteMasks n:=by
 induction n with
 | zero=>
  intro b;exact ⟨0,fun i=> Fin.elim0 i⟩
 | succ n ih=>
  intro b
  obtain ⟨m,hm⟩:=ih (fun i=> b i.succ)
  let c:ℕ:=if b 0 then 1 else 0
  have cl:c<2:=by unfold c;split_ifs <;> omega
  have mlt:=m.isLt
  have bl:2*m.val+c<2^(n+1):=by rw[Nat.pow_succ];omega
  refine ⟨⟨2*m.val+c,bl⟩,?_⟩
  intro i
  refine Fin.cases ?_ (fun j=>?_) i
  · change (2*m.val+c).testBit 0=b 0
    rw[Nat.testBit_zero]
    unfold c;cases b 0 <;> simp
  · change (2*m.val+c).testBit (j.val+1)=b j.succ
    rw[Nat.testBit_succ,show (2*m.val+c)/2=m.val by omega]
    exact hm j
end CoverCensus31

/- Unique empty core for the explicit extension induction. -/
namespace CoverCensus31
private def cat0 : Fin 1→ Adj 0:=fun _ i=> Fin.elim0 i
theorem class0:Classifies cat0:=by
 intro g hg;exact ⟨0,Equiv.refl _,fun i=> Fin.elim0 i⟩
end CoverCensus31

/- Explicit exact triangle-free graph extension catalogue at order 1. -/
namespace CoverCensus31
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private def cat1 : Fin 1→ Adj 1:=fun i=> rows #[#[0]] i.val
private def table1 : Array (Array ℕ):=#[#[0,0]]
private def pick1 (i:Fin 1)(b:Fin (2^0)):Fin 1:=chooseIdx table1 i b
private def perm1 (i:Fin 1)(b:Fin (2^0))(v:Fin 1):Fin 1:=choosePerm table1 i b v
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem masks0:CompleteMasks 0:=by decide
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem check1:∀ i b,Indep (cat0 i) (mask b)→ Fits (extend (cat0 i) (mask b)) (cat1 (pick1 i b)) (perm1 i b):=by
 intro i
 fin_cases i; decide
theorem class1:Classifies cat1:=advance cat0 cat1 class0 masks0 pick1 perm1 check1
end CoverCensus31

/- Explicit exact triangle-free graph extension catalogue at order 2. -/
namespace CoverCensus31
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private def cat2 : Fin 2→ Adj 2:=fun i=> rows #[#[0,0],#[2,1]] i.val
private def table2 : Array (Array ℕ):=#[#[0,0,1],#[1,0,1]]
private def pick2 (i:Fin 1)(b:Fin (2^1)):Fin 2:=chooseIdx table2 i b
private def perm2 (i:Fin 1)(b:Fin (2^1))(v:Fin 2):Fin 2:=choosePerm table2 i b v
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem masks1:CompleteMasks 1:=by decide
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem check2:∀ i b,Indep (cat1 i) (mask b)→ Fits (extend (cat1 i) (mask b)) (cat2 (pick2 i b)) (perm2 i b):=by
 intro i
 fin_cases i; decide
theorem class2:Classifies cat2:=advance cat1 cat2 class1 masks1 pick2 perm2 check2
end CoverCensus31

/- Explicit exact triangle-free graph extension catalogue at order 3. -/
namespace CoverCensus31
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private def cat3 : Fin 3→ Adj 3:=fun i=> rows #[#[0,0,0],#[4,0,1],#[4,4,3]] i.val
private def table3 : Array (Array ℕ):=#[#[0,0,1,2],#[1,0,1,2],#[1,1,0,2],#[2,0,1,2],#[1,0,2,1],#[2,2,0,1],#[2,0,2,1],#[0,0,1,2]]
private def pick3 (i:Fin 2)(b:Fin (2^2)):Fin 3:=chooseIdx table3 i b
private def perm3 (i:Fin 2)(b:Fin (2^2))(v:Fin 3):Fin 3:=choosePerm table3 i b v
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem masks2:CompleteMasks 2:=by decide
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem check3:∀ i b,Indep (cat2 i) (mask b)→ Fits (extend (cat2 i) (mask b)) (cat3 (pick3 i b)) (perm3 i b):=by
 intro i
 fin_cases i <;> decide
theorem class3:Classifies cat3:=advance cat2 cat3 class2 masks2 pick3 perm3 check3
end CoverCensus31

/- Explicit exact triangle-free graph extension catalogue at order 4. -/
namespace CoverCensus31
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private def cat4 : Fin 7→ Adj 4:=fun i=> rows #[#[0,0,0,0],#[8,0,0,1],#[8,8,0,3],#[8,8,8,7],#[4,8,1,2],#[12,8,1,3],#[12,12,3,3]] i.val
private def table4 : Array (Array ℕ):=#[#[0,0,1,2,3],#[1,0,1,2,3],#[1,1,0,2,3],#[2,0,1,2,3],#[1,1,2,0,3],#[2,0,2,1,3],#[2,2,0,1,3],#[3,0,1,2,3],#[1,0,1,3,2],#[2,3,2,0,1],#[4,0,1,2,3],#[5,0,1,2,3],#[2,0,2,3,1],#[0,0,1,2,3],#[5,2,1,0,3],#[0,0,1,2,3],#[2,0,1,3,2],#[5,0,1,3,2],#[5,1,0,3,2],#[6,0,1,2,3],#[3,0,1,3,2],#[0,0,1,2,3],#[0,0,1,2,3],#[0,0,1,2,3]]
private def pick4 (i:Fin 3)(b:Fin (2^3)):Fin 7:=chooseIdx table4 i b
private def perm4 (i:Fin 3)(b:Fin (2^3))(v:Fin 4):Fin 4:=choosePerm table4 i b v
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem masks3:CompleteMasks 3:=by decide
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem check4:∀ i b,Indep (cat3 i) (mask b)→ Fits (extend (cat3 i) (mask b)) (cat4 (pick4 i b)) (perm4 i b):=by
 intro i
 fin_cases i <;> decide
theorem class4:Classifies cat4:=advance cat3 cat4 class3 masks3 pick4 perm4 check4
end CoverCensus31

/- Explicit exact triangle-free graph extension catalogue at order 5. -/
namespace CoverCensus31
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private def cat5 : Fin 14→ Adj 5:=fun i=> rows #[#[0,0,0,0,0],#[16,0,0,0,1],#[16,16,0,0,3],#[16,16,16,0,7],#[16,16,16,16,15],#[8,16,0,1,2],#[24,16,0,1,3],#[8,16,16,1,6],#[24,16,16,1,7],#[24,24,0,3,3],#[24,8,16,3,5],#[24,24,16,3,7],#[24,24,24,7,7],#[12,24,17,3,6]] i.val
private def table5 : Array (Array ℕ):=#[#[0,0,1,2,3,4],#[1,0,1,2,3,4],#[1,1,0,2,3,4],#[2,0,1,2,3,4],#[1,1,2,0,3,4],#[2,0,2,1,3,4],#[2,2,0,1,3,4],#[3,0,1,2,3,4],#[1,1,2,3,0,4],#[2,0,2,3,1,4],#[2,2,0,3,1,4],#[3,0,1,3,2,4],#[2,2,3,0,1,4],#[3,0,3,1,2,4],#[3,3,0,1,2,4],#[4,0,1,2,3,4],#[1,0,1,2,4,3],#[2,4,2,3,0,1],#[5,0,1,2,3,4],#[6,0,1,2,3,4],#[5,0,2,1,3,4],#[6,0,2,1,3,4],#[7,0,1,2,3,4],#[8,0,1,2,3,4],#[2,0,2,3,4,1],#[0,0,1,2,3,4],#[6,3,1,2,0,4],#[0,0,1,2,3,4],#[6,3,2,1,0,4],#[0,0,1,2,3,4],#[8,3,1,2,0,4],#[0,0,1,2,3,4],#[2,0,1,2,4,3],#[6,0,1,2,4,3],#[6,1,0,2,4,3],#[9,0,1,2,3,4],#[7,1,2,0,4,3],#[10,0,1,2,3,4],#[10,1,0,2,3,4],#[11,0,1,2,3,4],#[3,0,1,3,4,2],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[8,1,2,3,4,0],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[3,0,1,2,4,3],#[8,0,1,2,4,3],#[8,1,0,2,4,3],#[11,0,1,2,4,3],#[8,1,2,0,4,3],#[11,0,2,1,4,3],#[11,2,0,1,4,3],#[12,0,1,2,3,4],#[4,0,1,2,4,3],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[5,0,1,3,4,2],#[7,4,0,1,3,2],#[7,0,4,3,1,2],#[10,3,4,1,2,0],#[7,1,0,4,3,2],#[0,0,1,2,3,4],#[10,2,3,4,1,0],#[0,0,1,2,3,4],#[7,0,1,3,4,2],#[10,3,2,1,4,0],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[10,1,2,3,4,0],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[6,0,1,3,4,2],#[8,4,3,1,0,2],#[10,3,4,1,0,2],#[11,4,3,2,0,1],#[10,0,2,3,4,1],#[0,0,1,2,3,4],#[13,0,1,2,3,4],#[0,0,1,2,3,4],#[8,0,1,3,4,2],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[11,0,2,3,4,1],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[9,0,1,3,4,2],#[11,4,3,0,1,2],#[11,3,4,0,1,2],#[12,3,4,0,1,2],#[11,0,1,4,3,2],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[11,0,1,3,4,2],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[12,0,1,3,4,2],#[0,0,1,2,3,4],#[0,0,1,2,3,4],#[0,0,1,2,3,4]]
private def pick5 (i:Fin 7)(b:Fin (2^4)):Fin 14:=chooseIdx table5 i b
private def perm5 (i:Fin 7)(b:Fin (2^4))(v:Fin 5):Fin 5:=choosePerm table5 i b v
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem masks4:CompleteMasks 4:=by decide
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 20000 in
private theorem check5:∀ i b,Indep (cat4 i) (mask b)→ Fits (extend (cat4 i) (mask b)) (cat5 (pick5 i b)) (perm5 i b):=by
 intro i
 fin_cases i <;> decide
theorem class5:Classifies cat5:=advance cat4 cat5 class4 masks4 pick5 perm5 check5
end CoverCensus31

/- Explicit exact triangle-free graph extension catalogue at order 6.
Each fixed-prefix certificate has a separate kernel-checking declaration. -/
namespace CoverCensus31
private def catData6 (k:Fin 38):Array ℕ:=match k.val with
 | 0 => #[0,0,0,0,0,0]
 | 1 => #[32,0,0,0,0,1]
 | 2 => #[32,32,0,0,0,3]
 | 3 => #[32,32,32,0,0,7]
 | 4 => #[32,32,32,32,0,15]
 | 5 => #[32,32,32,32,32,31]
 | 6 => #[16,32,0,0,1,2]
 | 7 => #[48,32,0,0,1,3]
 | 8 => #[16,32,32,0,1,6]
 | 9 => #[48,32,32,0,1,7]
 | 10 => #[16,32,32,32,1,14]
 | 11 => #[48,32,32,32,1,15]
 | 12 => #[48,48,0,0,3,3]
 | 13 => #[48,16,32,0,3,5]
 | 14 => #[48,48,32,0,3,7]
 | 15 => #[16,16,32,32,3,12]
 | 16 => #[48,16,32,32,3,13]
 | 17 => #[48,48,32,32,3,15]
 | 18 => #[16,16,32,32,35,28]
 | 19 => #[48,48,48,0,7,7]
 | 20 => #[48,48,16,32,7,11]
 | 21 => #[48,48,48,32,7,15]
 | 22 => #[48,48,48,48,15,15]
 | 23 => #[8,16,32,1,2,4]
 | 24 => #[40,16,32,1,2,5]
 | 25 => #[40,48,32,1,2,7]
 | 26 => #[24,48,32,1,3,6]
 | 27 => #[56,48,32,1,3,7]
 | 28 => #[24,48,0,33,3,10]
 | 29 => #[24,48,32,33,3,14]
 | 30 => #[8,48,48,1,6,6]
 | 31 => #[40,48,48,1,6,7]
 | 32 => #[56,48,48,1,7,7]
 | 33 => #[24,48,48,33,7,14]
 | 34 => #[24,40,48,3,5,6]
 | 35 => #[56,40,48,3,5,7]
 | 36 => #[56,56,48,3,7,7]
 | _ => #[56,56,56,7,7,7]
private def cat6 : Fin 38→ Adj 6:=fun i u v=>(catData6 i).getD u.val 0 |>.testBit v.val
private def table6 (k:Fin 14):Array (Array ℕ):=match k.val with
 | 0 => #[#[0,0,1,2,3,4,5],#[1,0,1,2,3,4,5],#[1,1,0,2,3,4,5],#[2,0,1,2,3,4,5],#[1,1,2,0,3,4,5],#[2,0,2,1,3,4,5],#[2,2,0,1,3,4,5],#[3,0,1,2,3,4,5],#[1,1,2,3,0,4,5],#[2,0,2,3,1,4,5],#[2,2,0,3,1,4,5],#[3,0,1,3,2,4,5],#[2,2,3,0,1,4,5],#[3,0,3,1,2,4,5],#[3,3,0,1,2,4,5],#[4,0,1,2,3,4,5],#[1,1,2,3,4,0,5],#[2,0,2,3,4,1,5],#[2,2,0,3,4,1,5],#[3,0,1,3,4,2,5],#[2,2,3,0,4,1,5],#[3,0,3,1,4,2,5],#[3,3,0,1,4,2,5],#[4,0,1,2,4,3,5],#[2,2,3,4,0,1,5],#[3,0,3,4,1,2,5],#[3,3,0,4,1,2,5],#[4,0,1,4,2,3,5],#[3,3,4,0,1,2,5],#[4,0,4,1,2,3,5],#[4,4,0,1,2,3,5],#[5,0,1,2,3,4,5]]
 | 1 => #[#[1,0,1,2,3,5,4],#[2,5,2,3,4,0,1],#[6,0,1,2,3,4,5],#[7,0,1,2,3,4,5],#[6,0,2,1,3,4,5],#[7,0,2,1,3,4,5],#[8,0,1,2,3,4,5],#[9,0,1,2,3,4,5],#[6,0,2,3,1,4,5],#[7,0,2,3,1,4,5],#[8,0,1,3,2,4,5],#[9,0,1,3,2,4,5],#[8,0,3,1,2,4,5],#[9,0,3,1,2,4,5],#[10,0,1,2,3,4,5],#[11,0,1,2,3,4,5],#[2,0,2,3,4,5,1],#[0,0,1,2,3,4,5],#[7,4,1,2,3,0,5],#[0,0,1,2,3,4,5],#[7,4,2,1,3,0,5],#[0,0,1,2,3,4,5],#[9,4,1,2,3,0,5],#[0,0,1,2,3,4,5],#[7,4,2,3,1,0,5],#[0,0,1,2,3,4,5],#[9,4,1,3,2,0,5],#[0,0,1,2,3,4,5],#[9,4,3,1,2,0,5],#[0,0,1,2,3,4,5],#[11,4,1,2,3,0,5],#[0,0,1,2,3,4,5]]
 | 2 => #[#[2,0,1,2,3,5,4],#[7,0,1,2,3,5,4],#[7,1,0,2,3,5,4],#[12,0,1,2,3,4,5],#[8,1,2,0,3,5,4],#[13,0,1,2,3,4,5],#[13,1,0,2,3,4,5],#[14,0,1,2,3,4,5],#[8,1,2,3,0,5,4],#[13,0,1,3,2,4,5],#[13,1,0,3,2,4,5],#[14,0,1,3,2,4,5],#[15,0,1,2,3,4,5],#[16,0,1,2,3,4,5],#[16,1,0,2,3,4,5],#[17,0,1,2,3,4,5],#[3,0,1,3,4,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[9,1,2,4,3,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[9,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[18,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 3 => #[#[3,0,1,2,3,5,4],#[9,0,1,2,3,5,4],#[9,1,0,2,3,5,4],#[14,0,1,2,3,5,4],#[9,1,2,0,3,5,4],#[14,0,2,1,3,5,4],#[14,2,0,1,3,5,4],#[19,0,1,2,3,4,5],#[10,1,2,3,0,5,4],#[16,0,2,3,1,5,4],#[16,2,0,3,1,5,4],#[20,0,1,2,3,4,5],#[16,2,3,0,1,5,4],#[20,0,2,1,3,4,5],#[20,2,0,1,3,4,5],#[21,0,1,2,3,4,5],#[4,0,1,2,4,5,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[11,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 4 => #[#[4,0,1,2,3,5,4],#[11,0,1,2,3,5,4],#[11,1,0,2,3,5,4],#[17,0,1,2,3,5,4],#[11,1,2,0,3,5,4],#[17,0,2,1,3,5,4],#[17,2,0,1,3,5,4],#[21,0,1,2,3,5,4],#[11,1,2,3,0,5,4],#[17,0,2,3,1,5,4],#[17,2,0,3,1,5,4],#[21,0,1,3,2,5,4],#[17,2,3,0,1,5,4],#[21,0,3,1,2,5,4],#[21,3,0,1,2,5,4],#[22,0,1,2,3,4,5],#[5,0,1,2,3,5,4],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 5 => #[#[6,0,1,2,4,5,3],#[8,5,0,3,1,4,2],#[8,0,5,3,4,1,2],#[13,4,5,3,1,2,0],#[23,0,1,2,3,4,5],#[24,0,1,2,3,4,5],#[24,1,0,2,4,3,5],#[25,0,1,2,3,4,5],#[8,1,0,3,5,4,2],#[0,0,1,2,3,4,5],#[13,2,4,3,5,1,0],#[0,0,1,2,3,4,5],#[24,3,1,2,0,4,5],#[0,0,1,2,3,4,5],#[25,4,0,2,1,3,5],#[0,0,1,2,3,4,5],#[8,0,1,3,4,5,2],#[13,4,2,3,1,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[24,1,3,2,4,0,5],#[25,0,4,2,3,1,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[13,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[25,3,4,2,0,1,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 6 => #[#[7,0,1,2,4,5,3],#[9,5,4,3,1,0,2],#[13,4,5,3,1,0,2],#[14,5,4,3,2,0,1],#[24,0,2,1,3,5,4],#[25,5,3,4,2,0,1],#[26,0,1,2,3,4,5],#[27,0,1,2,3,4,5],#[13,0,2,3,4,5,1],#[0,0,1,2,3,4,5],#[28,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[26,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[29,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[9,0,1,3,4,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[25,0,2,4,3,5,1],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[14,0,2,3,4,5,1],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[27,4,3,2,1,0,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 7 => #[#[8,0,1,2,4,5,3],#[15,4,2,3,0,5,1],#[24,1,0,2,4,5,3],#[26,0,1,2,3,5,4],#[24,1,2,0,4,5,3],#[26,0,2,1,3,5,4],#[30,0,1,2,3,4,5],#[31,0,1,2,3,4,5],#[15,0,2,3,4,5,1],#[0,0,1,2,3,4,5],#[26,3,1,2,0,5,4],#[0,0,1,2,3,4,5],#[26,3,2,1,0,5,4],#[0,0,1,2,3,4,5],#[31,3,1,2,0,4,5],#[0,0,1,2,3,4,5],#[10,0,1,2,4,5,3],#[16,4,2,3,1,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[16,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 8 => #[#[9,0,1,2,4,5,3],#[18,4,2,3,0,5,1],#[25,0,1,2,3,5,4],#[27,0,1,2,3,5,4],#[25,0,2,1,3,5,4],#[27,0,2,1,3,5,4],#[31,0,1,2,3,5,4],#[32,0,1,2,3,4,5],#[16,0,2,3,4,5,1],#[0,0,1,2,3,4,5],#[29,1,3,2,4,5,0],#[0,0,1,2,3,4,5],#[29,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[33,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[11,0,1,2,4,5,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[17,0,2,3,4,5,1],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 9 => #[#[12,0,1,2,4,5,3],#[14,5,4,3,0,1,2],#[14,4,5,3,0,1,2],#[19,4,5,3,0,1,2],#[30,1,2,0,4,5,3],#[31,5,4,3,1,2,0],#[31,4,5,3,1,2,0],#[32,4,5,3,1,2,0],#[14,0,1,3,5,4,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[31,1,2,3,5,4,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[14,0,1,3,4,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[31,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[19,0,1,3,4,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[32,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 10 => #[#[13,0,1,2,4,5,3],#[25,5,3,4,0,1,2],#[26,1,0,2,4,5,3],#[31,5,4,3,1,0,2],#[26,1,2,0,5,4,3],#[31,5,3,4,0,1,2],#[34,0,1,2,3,4,5],#[35,0,1,2,3,4,5],#[16,0,2,1,5,4,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[29,1,2,0,5,4,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[16,0,1,2,4,5,3],#[0,0,1,2,3,4,5],#[29,1,0,2,4,5,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[20,0,2,3,4,5,1],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 11 => #[#[14,0,1,2,4,5,3],#[27,0,1,2,4,5,3],#[27,1,0,2,4,5,3],#[32,4,5,3,1,0,2],#[31,1,2,0,4,5,3],#[35,0,1,2,3,5,4],#[35,1,0,2,3,5,4],#[36,0,1,2,3,4,5],#[20,0,1,3,4,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[33,1,2,3,4,5,0],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[17,0,1,2,4,5,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[21,0,1,3,4,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | 12 => #[#[19,0,1,2,4,5,3],#[32,0,1,2,4,5,3],#[32,1,0,2,4,5,3],#[36,0,1,2,4,5,3],#[32,1,2,0,4,5,3],#[36,0,2,1,4,5,3],#[36,2,0,1,4,5,3],#[37,0,1,2,3,4,5],#[21,0,1,2,5,4,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[21,0,1,2,4,5,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[22,0,1,2,4,5,3],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
 | _ => #[#[28,0,1,3,4,5,2],#[29,5,0,1,3,4,2],#[29,0,5,4,3,1,2],#[33,4,5,0,1,3,2],#[29,1,0,5,4,3,2],#[0,0,1,2,3,4,5],#[33,3,4,5,0,1,2],#[0,0,1,2,3,4,5],#[29,1,3,4,5,0,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[33,1,3,4,5,0,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[29,0,1,3,4,5,2],#[33,4,3,1,0,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[33,0,1,3,4,5,2],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5],#[0,0,1,2,3,4,5]]
private def pick6 (i:Fin 14)(b:Fin (2^5)):Fin 38:=⟨(table6 i)[b.val]!.getD 0 0 % 38,by omega⟩
private def perm6 (i:Fin 14)(b:Fin (2^5))(v:Fin 6):Fin 6:=⟨(table6 i)[b.val]!.getD (v.val+1) 0 % 6,by omega⟩
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_0:∀ b,Indep (cat5 0) (mask b)→ Fits (extend (cat5 0) (mask b)) (cat6 (pick6 0 b)) (perm6 0 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_1:∀ b,Indep (cat5 1) (mask b)→ Fits (extend (cat5 1) (mask b)) (cat6 (pick6 1 b)) (perm6 1 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_2:∀ b,Indep (cat5 2) (mask b)→ Fits (extend (cat5 2) (mask b)) (cat6 (pick6 2 b)) (perm6 2 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_3:∀ b,Indep (cat5 3) (mask b)→ Fits (extend (cat5 3) (mask b)) (cat6 (pick6 3 b)) (perm6 3 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_4:∀ b,Indep (cat5 4) (mask b)→ Fits (extend (cat5 4) (mask b)) (cat6 (pick6 4 b)) (perm6 4 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_5:∀ b,Indep (cat5 5) (mask b)→ Fits (extend (cat5 5) (mask b)) (cat6 (pick6 5 b)) (perm6 5 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_6:∀ b,Indep (cat5 6) (mask b)→ Fits (extend (cat5 6) (mask b)) (cat6 (pick6 6 b)) (perm6 6 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_7:∀ b,Indep (cat5 7) (mask b)→ Fits (extend (cat5 7) (mask b)) (cat6 (pick6 7 b)) (perm6 7 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_8:∀ b,Indep (cat5 8) (mask b)→ Fits (extend (cat5 8) (mask b)) (cat6 (pick6 8 b)) (perm6 8 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_9:∀ b,Indep (cat5 9) (mask b)→ Fits (extend (cat5 9) (mask b)) (cat6 (pick6 9 b)) (perm6 9 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_10:∀ b,Indep (cat5 10) (mask b)→ Fits (extend (cat5 10) (mask b)) (cat6 (pick6 10 b)) (perm6 10 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_11:∀ b,Indep (cat5 11) (mask b)→ Fits (extend (cat5 11) (mask b)) (cat6 (pick6 11 b)) (perm6 11 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_12:∀ b,Indep (cat5 12) (mask b)→ Fits (extend (cat5 12) (mask b)) (cat6 (pick6 12 b)) (perm6 12 b):=by decide
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
private theorem check6_13:∀ b,Indep (cat5 13) (mask b)→ Fits (extend (cat5 13) (mask b)) (cat6 (pick6 13 b)) (perm6 13 b):=by decide
private theorem check6:∀ i b,Indep (cat5 i) (mask b)→ Fits (extend (cat5 i) (mask b)) (cat6 (pick6 i b)) (perm6 i b):=by
 intro i;fin_cases i
 · exact check6_0
 · exact check6_1
 · exact check6_2
 · exact check6_3
 · exact check6_4
 · exact check6_5
 · exact check6_6
 · exact check6_7
 · exact check6_8
 · exact check6_9
 · exact check6_10
 · exact check6_11
 · exact check6_12
 · exact check6_13
theorem class6:Classifies cat6:=advance cat5 cat6 class5 (masksAll 5) pick6 perm6 check6
end CoverCensus31

/- Exact six-cover map table, dispatched by fixed core type. -/
namespace CoverCensus31
private def refData(k:Fin 9):Array ℕ:=match k.val with
 | 0 => #[18,5,10,20,9]
 | 1 => #[146,37,74,148,41,82,164,73]
 | 2 => #[240,480,960,1920,1793,1539,1031,15,30,60,120]
 | 3 => #[33046,16937,9289,6278,6241,9362,17044,33128,5761,10562,18724,34328,24856,37412,37954,26753]
 | 4 => #[5442,10881,3272,13060,992,15376,16405,16406,16409,16410,16421,16422,16425,16426,16320]
 | 5 => #[7680,7424,6784,5696,6528,5440,2216,1108,562,269,171,87,63]
 | 6 => #[3840,3712,3392,3264,2848,1232,556,298,149,83,47,31]
 | 7 => #[3584,3392,2720,2496,2464,1108,554,1052,538,325,163,31]
 | _ => #[300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
private def ref(k:Fin 9):Adj 16:=fun i j=>(refData k).getD i.val 0 |>.testBit j.val
private def mapTab6(k:Fin 38):Array ℕ:=match k.val with
 | 0 => #[0,0,0,0,0,0,0]
 | 1 => #[0,0,2,2,2,2,4]
 | 2 => #[0,0,0,2,2,2,4]
 | 3 => #[0,0,0,0,2,2,4]
 | 4 => #[0,0,0,0,0,2,4]
 | 5 => #[0,1,1,1,1,1,0]
 | 6 => #[4,0,2,14,14,1,3]
 | 7 => #[1,0,3,6,6,1,4]
 | 8 => #[4,0,2,2,14,1,3]
 | 9 => #[1,0,3,3,6,1,4]
 | 10 => #[1,0,2,2,2,4,6]
 | 11 => #[0,3,0,0,0,2,4]
 | 12 => #[0,0,0,2,2,4,4]
 | 13 => #[3,3,5,9,0,7,11]
 | 14 => #[1,0,0,3,6,1,4]
 | 15 => #[1,0,0,2,2,4,6]
 | 16 => #[1,0,5,3,3,1,7]
 | 17 => #[0,3,3,0,0,2,4]
 | 18 => #[0,0,0,2,2,4,3]
 | 19 => #[0,0,0,0,2,4,4]
 | 20 => #[1,0,0,5,3,1,7]
 | 21 => #[0,3,3,3,0,2,4]
 | 22 => #[0,1,1,1,1,0,0]
 | 23 => #[4,0,2,4,1,3,5]
 | 24 => #[5,6,8,10,11,9,7]
 | 25 => #[3,3,14,0,7,10,1]
 | 26 => #[2,0,2,3,5,6,8]
 | 27 => #[1,5,0,3,6,1,4]
 | 28 => #[3,3,5,0,11,7,10]
 | 29 => #[1,0,3,6,1,4,2]
 | 30 => #[1,0,2,2,4,6,6]
 | 31 => #[1,0,2,2,4,6,1]
 | 32 => #[0,3,0,0,2,4,4]
 | 33 => #[0,0,2,2,4,1,3]
 | 34 => #[4,0,2,5,6,12,11]
 | 35 => #[1,5,0,2,4,6,1]
 | 36 => #[0,3,3,0,2,4,4]
 | _ => #[0,1,1,1,0,0,0]
private def outTab6(k:Fin 38):Array ℕ:=match k.val with
 | 0 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
 | 1 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0]
 | 2 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0]
 | 3 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
 | 4 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 5 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 6 => #[0,1,3,6,6,6,6,6,6,6,6,6,6,6,6,6,0,0,7,0,7,0,7,0,7,0,7,0,7,0,7,0,2,8,0,0,8,8,0,0,8,8,0,0,8,8,0,0,9,0,0,0,9,0,0,0,9,0,0,0,9,0,0,0]
 | 7 => #[0,1,2,4,2,7,2,7,2,7,2,7,2,7,2,7,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,0,0,0,0,5,0,0,0,5,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,5,0,0,0,5,0,0,0]
 | 8 => #[0,1,3,6,3,6,3,6,6,6,6,6,6,6,6,6,0,0,7,0,7,0,7,0,7,0,7,0,7,0,7,0,2,8,0,0,0,0,0,0,8,8,0,0,0,0,0,0,9,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0]
 | 9 => #[0,1,2,4,2,4,2,4,2,7,2,7,2,7,2,7,0,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
 | 10 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,3,0,3,0,3,0,3,0,3,0,3,0,3,0,2,7,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 11 => #[0,2,1,4,1,4,1,4,1,4,1,4,1,4,1,4,1,0,1,0,1,0,1,0,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 12 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0]
 | 13 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,3,0,0,0,6,0,0,0,8,0,0,0,8,0,0,0,3,0,4,0,0,0,0,0,4,0,4,0,0,0,0,0,3,0,0,0,0,0,0,0,15,0,0,0,0,0,0,0]
 | 14 => #[0,1,1,1,2,4,4,4,2,7,7,7,2,7,7,7,0,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
 | 15 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,2,7,7,7,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 16 => #[0,1,1,1,2,4,4,4,2,4,4,4,2,4,4,4,0,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 17 => #[0,2,2,2,1,4,4,4,1,4,4,4,1,4,4,4,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 18 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,3,0,0,0,3,0,0,0,3,0,0,0,2,4,4,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 19 => #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
 | 20 => #[0,1,1,1,1,1,1,1,2,4,4,4,4,4,4,4,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,6,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 21 => #[0,2,2,2,2,2,2,2,1,4,4,4,4,4,4,4,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 22 => #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 23 => #[0,1,3,6,5,6,6,6,0,0,7,0,7,0,7,0,2,8,0,0,8,8,0,0,9,0,0,0,9,0,0,0,4,10,10,10,0,0,0,0,11,0,11,0,0,0,0,0,12,12,0,0,0,0,0,0,13,0,0,0,0,0,0,0]
 | 24 => #[0,3,1,5,0,3,1,5,0,0,1,0,0,0,1,0,0,3,0,0,0,3,0,0,0,0,0,0,0,0,0,0,2,0,4,0,0,0,0,0,2,0,4,0,0,0,0,0,2,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0]
 | 25 => #[0,1,1,1,1,1,1,1,3,0,6,0,8,0,15,0,2,2,0,0,2,2,0,0,5,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
 | 26 => #[0,4,6,6,7,7,7,7,0,0,9,0,9,0,9,0,0,0,0,0,10,0,0,0,0,0,0,0,10,0,0,0,1,4,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
 | 27 => #[0,1,1,1,2,4,4,4,2,0,7,0,2,0,7,0,0,0,0,0,2,0,0,0,2,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
 | 28 => #[0,1,1,1,1,1,1,1,3,0,4,0,4,0,4,0,3,0,0,0,8,0,0,0,3,0,0,0,15,0,0,0,2,2,0,0,2,2,0,0,0,0,0,0,0,0,0,0,5,0,0,0,8,0,0,0,0,0,0,0,0,0,0,0]
 | 29 => #[0,1,2,4,2,7,2,7,0,0,2,0,2,0,2,0,0,0,0,0,5,0,0,0,0,0,0,0,5,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 30 => #[0,1,1,1,1,1,1,1,0,0,3,0,3,0,3,0,2,7,0,0,0,0,0,0,5,0,0,0,0,0,0,0,2,7,0,0,0,0,0,0,5,0,0,0,0,0,0,0,2,7,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
 | 31 => #[0,1,1,1,1,1,1,1,0,0,3,0,3,0,3,0,2,7,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
 | 32 => #[0,2,1,4,1,4,1,4,1,0,1,0,1,0,1,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
 | 33 => #[0,1,1,1,1,1,1,1,0,0,3,0,3,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,4,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
 | 34 => #[0,1,3,6,4,10,10,10,0,0,0,0,4,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,2,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0]
 | 35 => #[0,1,1,1,1,1,1,1,0,0,0,0,3,0,0,0,2,0,7,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0]
 | 36 => #[0,2,2,2,1,4,4,4,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3,0,0,0,0,0,0,0]
 | _ => #[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]
private def kind6(k:Fin 38):Fin 9:=⟨(mapTab6 k).getD 0 0 % 9,by omega⟩
private def inside6(k:Fin 38)(i:Fin 6):Fin 16:=⟨(mapTab6 k).getD (i.val+1) 0 % 16,by omega⟩
private def outside6(k:Fin 38)(b:Fin 64):Fin 16:=⟨(outTab6 k).getD b.val 0 % 16,by omega⟩
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_0:∀ i j,cat6 0 i j=true→ ref (kind6 0) (inside6 0 i) (inside6 0 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_0:∀ b:Fin 64,Indep (cat6 0) (mask b)→ ∀i,mask b i=true→ ref (kind6 0) (outside6 0 b) (inside6 0 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_1:∀ i j,cat6 1 i j=true→ ref (kind6 1) (inside6 1 i) (inside6 1 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_1:∀ b:Fin 64,Indep (cat6 1) (mask b)→ ∀i,mask b i=true→ ref (kind6 1) (outside6 1 b) (inside6 1 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_2:∀ i j,cat6 2 i j=true→ ref (kind6 2) (inside6 2 i) (inside6 2 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_2:∀ b:Fin 64,Indep (cat6 2) (mask b)→ ∀i,mask b i=true→ ref (kind6 2) (outside6 2 b) (inside6 2 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_3:∀ i j,cat6 3 i j=true→ ref (kind6 3) (inside6 3 i) (inside6 3 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_3:∀ b:Fin 64,Indep (cat6 3) (mask b)→ ∀i,mask b i=true→ ref (kind6 3) (outside6 3 b) (inside6 3 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_4:∀ i j,cat6 4 i j=true→ ref (kind6 4) (inside6 4 i) (inside6 4 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_4:∀ b:Fin 64,Indep (cat6 4) (mask b)→ ∀i,mask b i=true→ ref (kind6 4) (outside6 4 b) (inside6 4 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_5:∀ i j,cat6 5 i j=true→ ref (kind6 5) (inside6 5 i) (inside6 5 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_5:∀ b:Fin 64,Indep (cat6 5) (mask b)→ ∀i,mask b i=true→ ref (kind6 5) (outside6 5 b) (inside6 5 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_6:∀ i j,cat6 6 i j=true→ ref (kind6 6) (inside6 6 i) (inside6 6 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_6:∀ b:Fin 64,Indep (cat6 6) (mask b)→ ∀i,mask b i=true→ ref (kind6 6) (outside6 6 b) (inside6 6 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_7:∀ i j,cat6 7 i j=true→ ref (kind6 7) (inside6 7 i) (inside6 7 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_7:∀ b:Fin 64,Indep (cat6 7) (mask b)→ ∀i,mask b i=true→ ref (kind6 7) (outside6 7 b) (inside6 7 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_8:∀ i j,cat6 8 i j=true→ ref (kind6 8) (inside6 8 i) (inside6 8 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_8:∀ b:Fin 64,Indep (cat6 8) (mask b)→ ∀i,mask b i=true→ ref (kind6 8) (outside6 8 b) (inside6 8 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_9:∀ i j,cat6 9 i j=true→ ref (kind6 9) (inside6 9 i) (inside6 9 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_9:∀ b:Fin 64,Indep (cat6 9) (mask b)→ ∀i,mask b i=true→ ref (kind6 9) (outside6 9 b) (inside6 9 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_10:∀ i j,cat6 10 i j=true→ ref (kind6 10) (inside6 10 i) (inside6 10 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_10:∀ b:Fin 64,Indep (cat6 10) (mask b)→ ∀i,mask b i=true→ ref (kind6 10) (outside6 10 b) (inside6 10 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_11:∀ i j,cat6 11 i j=true→ ref (kind6 11) (inside6 11 i) (inside6 11 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_11:∀ b:Fin 64,Indep (cat6 11) (mask b)→ ∀i,mask b i=true→ ref (kind6 11) (outside6 11 b) (inside6 11 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_12:∀ i j,cat6 12 i j=true→ ref (kind6 12) (inside6 12 i) (inside6 12 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_12:∀ b:Fin 64,Indep (cat6 12) (mask b)→ ∀i,mask b i=true→ ref (kind6 12) (outside6 12 b) (inside6 12 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_13:∀ i j,cat6 13 i j=true→ ref (kind6 13) (inside6 13 i) (inside6 13 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_13:∀ b:Fin 64,Indep (cat6 13) (mask b)→ ∀i,mask b i=true→ ref (kind6 13) (outside6 13 b) (inside6 13 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_14:∀ i j,cat6 14 i j=true→ ref (kind6 14) (inside6 14 i) (inside6 14 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_14:∀ b:Fin 64,Indep (cat6 14) (mask b)→ ∀i,mask b i=true→ ref (kind6 14) (outside6 14 b) (inside6 14 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_15:∀ i j,cat6 15 i j=true→ ref (kind6 15) (inside6 15 i) (inside6 15 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_15:∀ b:Fin 64,Indep (cat6 15) (mask b)→ ∀i,mask b i=true→ ref (kind6 15) (outside6 15 b) (inside6 15 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_16:∀ i j,cat6 16 i j=true→ ref (kind6 16) (inside6 16 i) (inside6 16 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_16:∀ b:Fin 64,Indep (cat6 16) (mask b)→ ∀i,mask b i=true→ ref (kind6 16) (outside6 16 b) (inside6 16 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_17:∀ i j,cat6 17 i j=true→ ref (kind6 17) (inside6 17 i) (inside6 17 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_17:∀ b:Fin 64,Indep (cat6 17) (mask b)→ ∀i,mask b i=true→ ref (kind6 17) (outside6 17 b) (inside6 17 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_18:∀ i j,cat6 18 i j=true→ ref (kind6 18) (inside6 18 i) (inside6 18 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_18:∀ b:Fin 64,Indep (cat6 18) (mask b)→ ∀i,mask b i=true→ ref (kind6 18) (outside6 18 b) (inside6 18 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_19:∀ i j,cat6 19 i j=true→ ref (kind6 19) (inside6 19 i) (inside6 19 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_19:∀ b:Fin 64,Indep (cat6 19) (mask b)→ ∀i,mask b i=true→ ref (kind6 19) (outside6 19 b) (inside6 19 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_20:∀ i j,cat6 20 i j=true→ ref (kind6 20) (inside6 20 i) (inside6 20 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_20:∀ b:Fin 64,Indep (cat6 20) (mask b)→ ∀i,mask b i=true→ ref (kind6 20) (outside6 20 b) (inside6 20 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_21:∀ i j,cat6 21 i j=true→ ref (kind6 21) (inside6 21 i) (inside6 21 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_21:∀ b:Fin 64,Indep (cat6 21) (mask b)→ ∀i,mask b i=true→ ref (kind6 21) (outside6 21 b) (inside6 21 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_22:∀ i j,cat6 22 i j=true→ ref (kind6 22) (inside6 22 i) (inside6 22 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_22:∀ b:Fin 64,Indep (cat6 22) (mask b)→ ∀i,mask b i=true→ ref (kind6 22) (outside6 22 b) (inside6 22 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_23:∀ i j,cat6 23 i j=true→ ref (kind6 23) (inside6 23 i) (inside6 23 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_23:∀ b:Fin 64,Indep (cat6 23) (mask b)→ ∀i,mask b i=true→ ref (kind6 23) (outside6 23 b) (inside6 23 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_24:∀ i j,cat6 24 i j=true→ ref (kind6 24) (inside6 24 i) (inside6 24 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_24:∀ b:Fin 64,Indep (cat6 24) (mask b)→ ∀i,mask b i=true→ ref (kind6 24) (outside6 24 b) (inside6 24 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_25:∀ i j,cat6 25 i j=true→ ref (kind6 25) (inside6 25 i) (inside6 25 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_25:∀ b:Fin 64,Indep (cat6 25) (mask b)→ ∀i,mask b i=true→ ref (kind6 25) (outside6 25 b) (inside6 25 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_26:∀ i j,cat6 26 i j=true→ ref (kind6 26) (inside6 26 i) (inside6 26 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_26:∀ b:Fin 64,Indep (cat6 26) (mask b)→ ∀i,mask b i=true→ ref (kind6 26) (outside6 26 b) (inside6 26 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_27:∀ i j,cat6 27 i j=true→ ref (kind6 27) (inside6 27 i) (inside6 27 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_27:∀ b:Fin 64,Indep (cat6 27) (mask b)→ ∀i,mask b i=true→ ref (kind6 27) (outside6 27 b) (inside6 27 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_28:∀ i j,cat6 28 i j=true→ ref (kind6 28) (inside6 28 i) (inside6 28 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_28:∀ b:Fin 64,Indep (cat6 28) (mask b)→ ∀i,mask b i=true→ ref (kind6 28) (outside6 28 b) (inside6 28 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_29:∀ i j,cat6 29 i j=true→ ref (kind6 29) (inside6 29 i) (inside6 29 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_29:∀ b:Fin 64,Indep (cat6 29) (mask b)→ ∀i,mask b i=true→ ref (kind6 29) (outside6 29 b) (inside6 29 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_30:∀ i j,cat6 30 i j=true→ ref (kind6 30) (inside6 30 i) (inside6 30 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_30:∀ b:Fin 64,Indep (cat6 30) (mask b)→ ∀i,mask b i=true→ ref (kind6 30) (outside6 30 b) (inside6 30 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_31:∀ i j,cat6 31 i j=true→ ref (kind6 31) (inside6 31 i) (inside6 31 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_31:∀ b:Fin 64,Indep (cat6 31) (mask b)→ ∀i,mask b i=true→ ref (kind6 31) (outside6 31 b) (inside6 31 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_32:∀ i j,cat6 32 i j=true→ ref (kind6 32) (inside6 32 i) (inside6 32 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_32:∀ b:Fin 64,Indep (cat6 32) (mask b)→ ∀i,mask b i=true→ ref (kind6 32) (outside6 32 b) (inside6 32 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_33:∀ i j,cat6 33 i j=true→ ref (kind6 33) (inside6 33 i) (inside6 33 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_33:∀ b:Fin 64,Indep (cat6 33) (mask b)→ ∀i,mask b i=true→ ref (kind6 33) (outside6 33 b) (inside6 33 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_34:∀ i j,cat6 34 i j=true→ ref (kind6 34) (inside6 34 i) (inside6 34 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_34:∀ b:Fin 64,Indep (cat6 34) (mask b)→ ∀i,mask b i=true→ ref (kind6 34) (outside6 34 b) (inside6 34 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_35:∀ i j,cat6 35 i j=true→ ref (kind6 35) (inside6 35 i) (inside6 35 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_35:∀ b:Fin 64,Indep (cat6 35) (mask b)→ ∀i,mask b i=true→ ref (kind6 35) (outside6 35 b) (inside6 35 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_36:∀ i j,cat6 36 i j=true→ ref (kind6 36) (inside6 36 i) (inside6 36 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_36:∀ b:Fin 64,Indep (cat6 36) (mask b)→ ∀i,mask b i=true→ ref (kind6 36) (outside6 36 b) (inside6 36 i)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem in6_37:∀ i j,cat6 37 i j=true→ ref (kind6 37) (inside6 37 i) (inside6 37 j)=true:=by decide
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
private theorem out6_37:∀ b:Fin 64,Indep (cat6 37) (mask b)→ ∀i,mask b i=true→ ref (kind6 37) (outside6 37 b) (inside6 37 i)=true:=by decide
theorem edgeInside6:∀ k i j,cat6 k i j=true→ ref (kind6 k) (inside6 k i) (inside6 k j)=true:=by
 intro k;fin_cases k
 · exact in6_0
 · exact in6_1
 · exact in6_2
 · exact in6_3
 · exact in6_4
 · exact in6_5
 · exact in6_6
 · exact in6_7
 · exact in6_8
 · exact in6_9
 · exact in6_10
 · exact in6_11
 · exact in6_12
 · exact in6_13
 · exact in6_14
 · exact in6_15
 · exact in6_16
 · exact in6_17
 · exact in6_18
 · exact in6_19
 · exact in6_20
 · exact in6_21
 · exact in6_22
 · exact in6_23
 · exact in6_24
 · exact in6_25
 · exact in6_26
 · exact in6_27
 · exact in6_28
 · exact in6_29
 · exact in6_30
 · exact in6_31
 · exact in6_32
 · exact in6_33
 · exact in6_34
 · exact in6_35
 · exact in6_36
 · exact in6_37
theorem edgeOutside6:∀ (k:Fin 38)(b:Fin 64),Indep (cat6 k) (mask b)→∀ i,mask b i=true→ ref (kind6 k) (outside6 k b) (inside6 k i)=true:=by
 intro k;fin_cases k
 · exact out6_0
 · exact out6_1
 · exact out6_2
 · exact out6_3
 · exact out6_4
 · exact out6_5
 · exact out6_6
 · exact out6_7
 · exact out6_8
 · exact out6_9
 · exact out6_10
 · exact out6_11
 · exact out6_12
 · exact out6_13
 · exact out6_14
 · exact out6_15
 · exact out6_16
 · exact out6_17
 · exact out6_18
 · exact out6_19
 · exact out6_20
 · exact out6_21
 · exact out6_22
 · exact out6_23
 · exact out6_24
 · exact out6_25
 · exact out6_26
 · exact out6_27
 · exact out6_28
 · exact out6_29
 · exact out6_30
 · exact out6_31
 · exact out6_32
 · exact out6_33
 · exact out6_34
 · exact out6_35
 · exact out6_36
 · exact out6_37
theorem maskComplete6:CompleteMasks 6:=masksAll 6
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
theorem refSym:∀k i j,ref k i j=ref k j i:=by
 intro k;fin_cases k <;> decide
end CoverCensus31

namespace CoverCensus31
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem kind6_small : ∀ k, (kind6 k).val < 6 := by
 intro k;fin_cases k <;> decide
end CoverCensus31

/- Lift the checked small-core maps to an arbitrary triangle-free graph
with a six-vertex cover. The number of independent outside vertices is unbounded. -/
namespace CoverCensus31
open Finset SimpleGraph
variable {V:Type} [DecidableEq V]

private def IsCover (G:SimpleGraph V)(C:Finset V):Prop:=∀u v,G.Adj u v→ u∈C∨v∈C

theorem cover6 (G:SimpleGraph V)(tri:G.CliqueFree 3)(C:Finset V)(small:C.card≤6)(hc:IsCover G C):
 ∃ k:Fin 9,k.val<6 ∧ ∃ f:V→ Fin 16,∀u v,G.Adj u v→ ref k (f u) (f v)=true:=by
 classical
 let e:C≃Fin C.card := (Fintype.equivFin C).trans (finCongr (by simp))
 let label:C→ Fin 6:=fun v=>⟨(e v).val,(e v).isLt.trans_le small⟩
 let site:Fin 6→ Option V:=fun i=> if h:i.val< C.card then some (e.symm ⟨i.val,h⟩).val else none
 have labelSite(v:C):site (label v)=some v.val:=by
  unfold site label
  simp[(e v).isLt]
 let a:Adj 6:=fun i j=> match site i,site j with
  |some u,some v=> decide (G.Adj u v)
  |_,_=> false
 have symA(i j:Fin 6):a i j=a j i:=by
  unfold a;cases site i <;> cases site j <;> simp[G.adj_comm]
 have adm:Good a:=by
  refine ⟨?_,symA,?_⟩
  · intro i;unfold a;cases site i <;> simp
  · intro i j k ij ik
    unfold a at ij ik ⊢
    cases hi:site i <;> cases hj:site j <;> cases hk:site k <;> simp_all
    rename_i u v w
    by_contra! h
    exact tri {u,v,w} (is3Clique_triple_iff.mpr ⟨ij,ik,h⟩)
 obtain ⟨k,p,hp⟩:=class6 a adm
 let nb:V→ Fin 6→ Bool:=fun v i=> match site (p.symm i) with
  |some u=> decide (G.Adj v u)
  |none=> false
 have independent(v:V):Indep (cat6 k) (nb v):=by
  intro i j hi hj
  have eq:=hp (p.symm i) (p.symm j)
  simp only [Equiv.apply_symm_apply] at eq
  rw[←eq]
  cases si:site (p.symm i) with
  | none=> simp[a,si]
  | some x=>
    cases sj:site (p.symm j) with
    | none=> simp[a,si,sj]
    | some y=>
      have vx:G.Adj v x:=by simpa[nb,si] using hi
      have vy:G.Adj v y:=by simpa[nb,sj] using hj
      have no:¬G.Adj x y:=fun h=> tri {v,x,y} (is3Clique_triple_iff.mpr ⟨vx,vy,h⟩)
      simp[a,si,sj,no]
 let b:V→ Fin 64:=fun v=> Classical.choose (maskComplete6 (nb v))
 have hb(v:V):mask (b v)=nb v:=funext (Classical.choose_spec (maskComplete6 (nb v)))
 let f:V→ Fin 16:=fun v=> if h:v∈C then inside6 k (p (label ⟨v,h⟩)) else outside6 k (b v)
 refine ⟨kind6 k,kind6_small k,f,?_⟩
 have cross(u v:V)(hu:u∉C)(hv:v∈C)(ed:G.Adj u v):ref (kind6 k) (f u) (f v)=true:=by
  unfold f;rw[dif_neg hu,dif_pos hv]
  have bi:Indep (cat6 k) (mask (b u)):=by rw[hb];exact independent u
  apply edgeOutside6 k (b u) bi
  rw[hb];unfold nb;rw[Equiv.symm_apply_apply,labelSite];simp[ed]
 intro u v ed
 rcases hc u v ed with hu|hv
 · by_cases hv:v∈C
   · unfold f;rw[dif_pos hu,dif_pos hv]
     apply edgeInside6
     rw[←hp];unfold a;rw[labelSite,labelSite];simp[ed]
   · rw[refSym];exact cross v u hv hu ed.symm
 · by_cases hu:u∈C
   · unfold f;rw[dif_pos hu,dif_pos hv]
     apply edgeInside6
     rw[←hp];unfold a;rw[labelSite,labelSite];simp[ed]
   · exact cross u v hu hv ed
end CoverCensus31

open Finset SimpleGraph CoverCensus31
private def SmallTemplate {V:Type}(G:SimpleGraph V):Prop:=
 ∃ (n:ℕ)(H:SimpleGraph (Fin n))(C:Finset (Fin n)),H.CliqueFree 3∧IsCover H C∧C.card≤6∧∃ f:V→ Fin n,∀u v,G.Adj u v→ H.Adj (f u) (f v)
private def Bad {V:Type}[Fintype V](G:SimpleGraph V):Prop:=
 ∀ S:Set V,2*S.ncard+1≥ Fintype.card V→50*(G.induce S).edgeSet.ncard> Fintype.card V^2
private def RefHom {V:Type}(G:SimpleGraph V)(k:Fin 9):Prop:=∃f:V→ Fin 16,∀u v,G.Adj u v→ ref k (f u) (f v)=true
private theorem liftSmall {V:Type}(G:SimpleGraph V)(small:SmallTemplate G):∃k:Fin 9,k.val<6∧RefHom G k:=by
 obtain ⟨n,H,C,tri,hc,sz,f,hf⟩:=small
 obtain ⟨k,ks,g,hg⟩:=cover6 H tri C sz hc
 exact ⟨k,ks,g∘f,fun u v huv=> hg (f u) (f v) (hf u v huv)⟩

def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Bad G → G.CliqueFree 3 → ¬ SmallTemplate G → False
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Bad G → G.CliqueFree 3 → ∀ k : Fin 9, (k.val≤2∨k.val=4) → RefHom G k → False
def H3 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Bad G → G.CliqueFree 3 → RefHom G 3 → False
def H4 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V), Bad G → G.CliqueFree 3 → RefHom G 5 → False

theorem main : H1 → H2 → H3 → H4 → type_of% @Erdos128.erdos_128 := by
 classical
 intro a b c d V _ G bad tri
 by_cases small:SmallTemplate G
 · obtain ⟨k,ks,hk⟩:=liftSmall G small
   by_cases easy:k.val≤2∨k.val=4
   · exact b V G bad tri k easy hk
   · have h:k.val=3∨k.val=5:=by omega
     rcases h with z|z
     · have eq:k=3:=Fin.ext z;rw[eq]at hk;exact c V G bad tri hk
     · have eq:k=5:=Fin.ext z;rw[eq]at hk;exact d V G bad tri hk
 · exact a V G bad tri small
end OMA.R_Erdos128_erdos_128_R25
