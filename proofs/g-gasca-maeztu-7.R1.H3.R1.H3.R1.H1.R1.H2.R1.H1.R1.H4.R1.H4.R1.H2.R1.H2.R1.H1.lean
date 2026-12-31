import OMAReductions.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
-- Credit: @PythonProgrammer77
-- Unconditional exclusion of #402644 H2 Case A (packed exact Z-Farkas certificates).
namespace GM7A
open Finset Function
open List (all_eq_true any_eq_true mem_finRange mem_iff_getElem getElem_mem of_mem_zip nodup_finRange not_mem_nil)
open Bool (and_eq_true or_eq_true)
open Or (inl inr)
open scoped Classical
abbrev F4:=Fin 4
abbrev F:=Fin 24
abbrev S3:=Equiv.Perm (Fin 3)
abbrev S4:=Equiv.Perm F4
abbrev P4:=F4→F4
abbrev P2:=F×F
abbrev V4:=F4→ℚ
abbrev fr:=List.finRange
def p4T:Nat:=0x1b4b278763931e4e36c672d22d8d39c9b1e16c9c78d8b4e4
def p4IT:Nat:=0x410fe38b7aec6388e0e23c678c98
def niT:Nat:=0x2d321de3a9bd8b83eb32d2382a3fe3aa1bef85347f4285c63afbce8fd792791c5ec0ea2e75da3126b08e998f25471277c8ef0702b44019896cdf5229185eb48cc
def k2T:Nat:=0x57115675fea111e7f8fdb27396299e56f4d1640f9bd06f99ca3a85d6bfc46c679ed16c38922f4df82c68b001b87f03569cac9036b92cc392cb7f20545e3c0196b8d7eaf0f01f9e2dce01ce66ed2e86650b9f0a2cdbfe0b0b9b7996b8de179c24189fc4cfbf1b5e1cc25775c302fd3d0f20974dc541c3162ac907c2bf0092f23088e6a4b84939f9e2932e36c19027a98bc6d47e29300b8837cf8d5803eb7beb1d64caaee56f8eb32b89bbe0470162c0c5178faad74040a2dd68ba737fd73a960cca29d9b0bc514a8e06b6ca5dc2bf130c7a7703e908b1923b3bb4817076e93bb8a4b26a8735bd933e798
def tT:Nat:=0x13d369d13c4d3d607813fba9f451177ace105448a2c86651a402ef88890f90c3746869e6f59920a0c2a87d68f1532bebb31a4b065f642d67684cce79b6a0558113054f1092fc6fe06c9d27cf1064b129
def c2T:List Nat:=[0x34a36c5e9ffc8b90801e03c6c32fc868b75fa5fc1889c133826f201d394528863d12b4ca327f4d765d2452d9ec10835a2c8111c710538a7a095c90ab12a774b0ecd927adabec22e1a41502495c45cd53c95b12,0x9b3c36a45ac85e0b0710d8c689948c306e93460f6d0128d9249cded6d6ae237d54cf7a164b92ddc7d5d3a3b1be195353c833e7432f7e0688ba0fce98eac32305e3f2f7a9a70d311e4717377bb32c9cb47f2bad5,0xb9b7834c4246e8f2789d85e23b498713db430cc393d9443ab1df5c4073dbfd8cebe35b009ebed291938ff0893b1231f8260a3d9dd19dea61fb1505e0a69ea7bcb501a637961889393399678e27547b59f1bf251,0xb89f94a97c66385835f3a1fdee300c46ed5ecfdc946ec44020825e87f2354fa4d48a66cbc8182bf0aaf958d5e04cd92241e0d94ca7a0b41983d44eb398ee24365c29ca7338ff8a360b362465bfe1096db551598,0x9f1ca7ca260d12d87f87af7bd649e1b37eb92e2e2241e658e44e592b06478a1ec9bfdd4bbb19352dcd8250ca237d0735e3787d46e04b308cf3c16a9c1df0d5fe1fce540e22bc0c319b08824f0fd340153d02343,0xa1e20a9c3e2c1dc8a2e6b80fa21fa31f96a119c0935e1fdc9051e9a5361e90ba08a9883177d6ce338f44cf08b515f7093a97cb1b016c8df567f6b263319d66e5d4a175747d1e1c52a8f23baa9f41c4cdd0d2ad6]
def c3T:Nat:=0x2fc538907181c8450955525489842a714f18261fe454636cb6795b341b31fec06389955cc1b68ded2704f7e4d8e62b2b10deae5b98c313a7a1679fa372aac8d6ef01e
def u (b:Nat):Nat→Nat→List Nat|0,_=>[]|k+1,n=>n%b::u b k (n/b)
def uz (b:Nat) (o:ℤ):Nat→Nat→List ℤ|0,_=>[]|k+1,n=>(Int.ofNat (n%b)-o)::uz b o k (n/b)
def z24 (n:Nat):F:=⟨n%24,Nat.mod_lt _ (Nat.succ_pos 23)⟩
lemma mf {n} (x:Fin n):x∈fr n:=by simp [mem_finRange]
lemma al {α} {l:List α} {p} (h:l.all p=true) {x} (hx:x∈l):p x=true:=all_eq_true.mp h x hx
lemma ay {α} {l:List α} {p} (h:l.any p=true):∃ a∈l,p a=true:=any_eq_true.mp h
def p4 (g:F) (i:F4):F4:=⟨p4T/4^(4*g.val+i.val)%4,Nat.mod_lt _ (Nat.succ_pos 3)⟩
def pI (g:F):F:=⟨p4IT/24^g.val%24,Nat.mod_lt _ (Nat.succ_pos 23)⟩
abbrev Ad (X Y:V4) (p:P2):Prop:=∀ i,X i+Y (p4 p.1 i)=X (p4 p.2 i)+Y (p4 p.2 i)
lemma pIOk:(fr 24).all (fun g=>(fr 4).all fun x=>p4 (pI g) (p4 g x)==x&&p4 g (p4 (pI g) x)==x)=true:=by decide
lemma pIL (g:F) (x:F4):p4 (pI g) (p4 g x)=x:=beq_iff_eq.mp ((and_eq_true _ _).mp (al (al pIOk (mf g)) (mf x))).1
lemma pIR (g:F) (x:F4):p4 g (p4 (pI g) x)=x:=beq_iff_eq.mp ((and_eq_true _ _).mp (al (al pIOk (mf g)) (mf x))).2
lemma p4Inj (g:F):Injective (p4 g):=fun _ _ h=>by have:=congrArg (p4 (pI g)) h;simpa [pIL] using this
lemma p4All:(fr 4).all (fun a=>(fr 4).all fun b=>(fr 4).all fun c=>(fr 4).all fun d=>a==b||a==c||a==d||b==c||b==d||c==d||(fr 24).any fun k=>p4 k 0==a&&p4 k 1==b&&p4 k 2==c&&p4 k 3==d)=true:=by decide
def pf (p:P4):List F→F|[]=>0|k::ks=>if (fr 4).all (fun i=>p4 k i==p i) then k else pf p ks
def pIdx (p:P4):F:=pf p (fr 24)
lemma p4OfIdx (p:S4):p4 (pIdx p)=p:=by
 have hf:∀ ks,(∃ k∈ks,∀ i,p4 k i=p i)→p4 (pf p ks)=p:=fun ks=>by
  induction ks with
  |nil=>simp
  |cons k ks ih=>
   intro h;unfold pf;split_ifs with he
   · funext i;exact beq_iff_eq.mp (al he (mf i))
   · obtain ⟨j,hm,hj⟩:=h;rcases List.mem_cons.mp hm with rfl|hm'
     · exact absurd (all_eq_true.mpr fun i _=>beq_iff_eq.mpr (hj i)) he
     · exact ih ⟨j,hm',hj⟩
 apply hf;have h:=p4All;simp only [all_eq_true,or_eq_true,beq_iff_eq,any_eq_true,and_eq_true] at h
 have d:∀ {i j:F4},i≠j→p i≠p j:=fun h=>p.injective.ne h
 rcases h (p 0) (mf _) (p 1) (mf _) (p 2) (mf _) (p 3) (mf _) with (((((e|e)|e)|e)|e)|e)|⟨k,hk,⟨⟨⟨e0,e1⟩,e2⟩,e3⟩⟩
 iterate 6 (exact (d (by decide) e).elim)
 exact ⟨k,hk,fun i=>by fin_cases i<;>assumption⟩
lemma p4Inj24:Injective p4:=fun a b h=>by
 have hd:(fr 24).all (fun x=>(fr 24).all fun y=>x==y||(fr 4).any fun i=>p4 x i != p4 y i)=true:=by decide
 have hy:=al (al hd (mf a)) (mf b);simp only [or_eq_true,beq_iff_eq,any_eq_true,bne_iff_ne] at hy
 exact hy.elim id fun ⟨i,_,hi⟩=>(hi (congrFun h i)).elim
def pm (g:F):S4:=⟨p4 g,p4 (pI g),pIL g,pIR g⟩
def cp (g p:F):F:=pIdx ((pm g).trans ((pm p).trans (pm (pI g))))
def cP2 (g:F) (p:P2):P2:=(cp g p.1,cp g p.2)
lemma p4cp (g p:F) (i:F4):p4 (cp g p) i=p4 (pI g) (p4 p (p4 g i)):=by simpa [cp,pm,Equiv.trans_apply] using congrFun (p4OfIdx ((pm g).trans ((pm p).trans (pm (pI g))))) i
lemma p3cls (X Y:Fin 3→ℚ) (p s:S3) (hX:Injective X) (hY:Injective Y) (add:∀ i,X i+Y (p i)=X (s i)+Y (s i)):
 (p 0=0∧p 1=1∧p 2=2)∨(p 0=1∧p 1=2∧p 2=0∧s 0=2∧s 1=0)∨(p 0=2∧p 1=0∧p 2=1∧s 0=1∧s 1=2):=by
 have q (i:Fin 3) (h:(p i).val≠i.val):(s i).val≠i.val∧(s i).val≠(p i).val:=⟨fun e=>h (congrArg Fin.val (hY (add_left_cancel (by have:=add i;rwa [Fin.ext e] at this)))),fun e=>h (congrArg Fin.val (hX (add_right_cancel (by have:=add i;rwa [Fin.ext e] at this)))).symm⟩
 have:=or_iff_not_imp_left.mpr (q 0);have:=or_iff_not_imp_left.mpr (q 1);have:=or_iff_not_imp_left.mpr (q 2)
 have di (f:S3) {i j:Fin 3} (h:i≠j):(f i).val≠(f j).val:=fun e=>f.injective.ne h (Fin.ext e)
 have:=di p (by decide:(0:Fin 3)≠1);have:=di p (by decide:(0:Fin 3)≠2);have:=di p (by decide:(1:Fin 3)≠2)
 have:=di s (by decide:(0:Fin 3)≠1);have:=di s (by decide:(0:Fin 3)≠2);have:=di s (by decide:(1:Fin 3)≠2)
 have:=(p 0).isLt;have:=(p 1).isLt;have:=(p 2).isLt;have:=(s 0).isLt;have:=(s 1).isLt;have:=(s 2).isLt
 simp only [Fin.ext_iff]
 change (p 0).val=0∧(p 1).val=1∧(p 2).val=2∨(p 0).val=1∧(p 1).val=2∧(p 2).val=0∧(s 0).val=2∧(s 1).val=0∨(p 0).val=2∧(p 1).val=0∧(p 2).val=1∧(s 0).val=1∧(s 1).val=2;omega
def rv (p s:F) (i:Fin 3) (j:Fin 8):ℤ:=(if j.val=i.val then 1 else 0)+(if j.val=4+(p4 p ⟨i.val,by omega⟩).val then 1 else 0)-(if j.val=(p4 s ⟨i.val,by omega⟩).val then 1 else 0)-(if j.val=4+(p4 s ⟨i.val,by omega⟩).val then 1 else 0)
def ro (ps:List P2):List (F×F×Fin 3):=ps.flatMap fun x=>(fr 3).map fun i=>(x.1,x.2,i)
def fv (ps:List P2) (cs:List ℤ) (j:Fin 8):ℤ:=((cs.zip (ro ps)).map fun (c,p,s,i)=>c*rv p s i j).sum
def cf (ps:List P2) (cs:List ℤ):Bool:=match (fr 8).filter fun j=>fv ps cs j != 0 with|[a,b]=>decide (a.val<4)==decide (b.val<4)&&fv ps cs a+fv ps cs b==0|_=>false
def vp (p s:F):Bool:=(fr 4).all fun i=>if p4 p i==i then true else p4 s i != i && p4 s i != p4 p i
section
variable {X Y:V4} (hX:Injective X) (hY:Injective Y)
include hX hY
lemma fSnd (ps:List P2) (ha:∀ x∈ps,Ad X Y x) (cs:List ℤ) (hc:cf ps cs=true):False:=by
 let v:Fin 8→ℚ:=fun j=>if h:j.val<4 then X ⟨j.val,h⟩ else Y ⟨j.val-4,by omega⟩
 have hq (j:Fin 8):(fv ps cs j:ℚ)=((cs.zip (ro ps)).map fun (c,p,s,i)=>(c:ℚ)*(rv p s i j:ℚ)).sum:=by unfold fv;simp only [Int.cast_list_sum,List.map_map,Function.comp_def,Int.cast_mul]
 let sm (o:ℕ) (k:F4):=∑ j:Fin 8,(if j.val=o+k.val then (1:ℚ) else 0)*v j
 have ht (k:F4) (o:ℕ) (ho:o=0∨o=4):sm o k=if o=0 then X k else Y k:=by
  dsimp only [sm];rw [sum_eq_single ⟨o+k.val,by rcases ho with rfl|rfl<;>omega⟩]
  · rcases ho with rfl|rfl<;>simp [v,show ¬(4+k.val<4) by omega]
  · intro j _ hj;simp [show j.val≠o+k.val from fun e=>hj (Fin.ext e)]
  · intro hm;exact (hm (mem_univ _)).elim
 have hr0 (x:P2) (hx:x∈ps) (i:Fin 3):(∑ j:Fin 8,(rv x.1 x.2 i j:ℚ)*v j)=0:=by
  have h1:=ha x hx ⟨i.val,by omega⟩
  have he:(∑ j:Fin 8,(rv x.1 x.2 i j:ℚ)*v j)=sm 0 ⟨i.val,by omega⟩+sm 4 (p4 x.1 ⟨i.val,by omega⟩)-sm 0 (p4 x.2 ⟨i.val,by omega⟩)-sm 4 (p4 x.2 ⟨i.val,by omega⟩):=by
   simp only [sm,rv,zero_add,Int.cast_sub,Int.cast_add,apply_ite (Int.cast:ℤ→ℚ),Int.cast_one,Int.cast_zero,sub_mul,add_mul,sum_sub_distrib,sum_add_distrib]
  rw [he,ht _ 0 (inl rfl),ht _ 4 (inr rfl),ht _ 0 (inl rfl),ht _ 4 (inr rfl)];simp only [if_true,show ¬((4:ℕ)=0) by decide,if_false];linarith
 have hs0:(∑ j:Fin 8,(fv ps cs j:ℚ)*v j)=0:=by
  simp_rw [hq]
  have hsw:(∑ j:Fin 8,((cs.zip (ro ps)).map fun (c,p,s,i)=>(c:ℚ)*(rv p s i j:ℚ)).sum*v j)=((cs.zip (ro ps)).map fun (c,p,s,i)=>(c:ℚ)*∑ j:Fin 8,(rv p s i j:ℚ)*v j).sum:=by
   induction cs.zip (ro ps) with
   |nil=>simp
   |cons _ _ ih=>simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib,ih,mul_sum];congr 1;exact sum_congr rfl fun _ _=>by ring
  rw [hsw];apply List.sum_eq_zero;intro z hz;obtain ⟨⟨c,p,s,i⟩,hm,rfl⟩:=List.mem_map.mp hz
  obtain ⟨x,hx,hxm⟩:=List.mem_flatMap.mp (of_mem_zip hm).2;obtain ⟨_,_,hi'⟩:=List.mem_map.mp hxm
  dsimp only;rw [hr0 (p,s) ((by cases hi';rfl:(p,s)=x)▸hx) i,mul_zero]
 unfold cf at hc;generalize heq:(fr 8).filter (fun j=>fv ps cs j != 0)=l at hc
 rcases l with _|⟨a,_|⟨b,_|⟨_,_⟩⟩⟩
 · cases hc
 · cases hc
 · have hmem (j:Fin 8):j∈[a,b]↔fv ps cs j≠0:=by have:=congrArg (j∈·) heq;simpa [List.mem_filter,mem_finRange] using this.symm
   have hab:a≠b:=by simpa using (heq▸(nodup_finRange 8).filter _:([a,b]:List (Fin 8)).Nodup)
   have hane:fv ps cs a≠0:=(hmem a).mp (by simp);simp only [and_eq_true,beq_iff_eq] at hc
   have hrest:∑ j∈(univ.erase a).erase b,(fv ps cs j:ℚ)*v j=0:=sum_eq_zero fun j hj=>by simp [show fv ps cs j=0 from by_contra fun h=>by have:=(hmem j).mpr h;simp [(mem_erase.mp (mem_erase.mp hj).2).1,(mem_erase.mp hj).1] at this]
   have hba:(fv ps cs b:ℚ)=-(fv ps cs a:ℚ):=by have:=congrArg (Int.cast:ℤ→ℚ) hc.2;push_cast at this;linarith
   have hab0:(fv ps cs a:ℚ)*(v a-v b)=0:=by have h2:=hs0;rw [←add_sum_erase _ _ (mem_univ a),←add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),hrest,add_zero,hba] at h2;linarith
   have hv:v a=v b:=sub_eq_zero.mp ((mul_eq_zero.mp hab0).resolve_left (by exact_mod_cast hane))
   by_cases hlt:a.val<4
   · have hb4:b.val<4:=by have:=hc.1;simp [hlt] at this;exact this
     simp only [v,hlt,hb4,dite_true] at hv;exact hab (Fin.ext (congrArg (fun x:F4=>x.val) (hX hv)))
   · have hb4:¬b.val<4:=by have:=hc.1;simp [hlt] at this;omega
     simp only [v,hlt,hb4,dite_false] at hv;exact hab (Fin.ext (by have:=congrArg (fun x:F4=>x.val) (hY hv);dsimp only at this;omega))
 · cases hc
lemma vpAdd (p:P2) (h:Ad X Y p):vp p.1 p.2=true:=by
 simp only [vp,all_eq_true];intro i _;by_cases hp:p4 p.1 i=i
 · simp [hp]
 · simp only [beq_iff_eq,hp,if_false,and_eq_true,bne_iff_ne]
   exact ⟨fun hs=>hp (hY (add_left_cancel (by have e:=h i;rwa [hs] at e))),fun hs=>Ne.symm hp (hX (add_right_cancel (by have e:=h i;rwa [hs] at e)))⟩
end
lemma ac2 {X Y:V4} (g:F) (p:P2) (h:Ad X Y p):Ad (X∘p4 g) (Y∘p4 g) (cP2 g p):=fun i=>by dsimp [cP2,Function.comp];rw [p4cp,p4cp,pIR,pIR];exact h (p4 g i)
def ni:List P2:=(u 576 56 niT).map fun v=>(z24 (v/24),z24 v)
def ok1:List P2:=[(3,4),(3,10),(7,16),(7,17),(9,16),(9,18)]
def ok2:List (P2×P2):=[((3,4),(7,22)),((3,4),(7,23)),((3,4),(11,19)),((3,4),(11,22)),((3,10),(7,22)),((3,10),(7,23)),((3,10),(20,13))]
def k1:List (P2×List ℤ):=[((1,16),[-1,0,-1]),((1,17),[0,1,1])]
def k2:List (P2×P2×List ℤ):=(u 39529984 74 k2T).map fun v=>(ok1.getD (v%6) (0,0),ni.getD (v/6%56) (0,0),uz 7 3 6 (v/336))
def tc:List (Fin 7×P2×List ℤ):=(u 3950456832 20 tT).map fun v=>(⟨v%7,Nat.mod_lt _ (Nat.succ_pos 6)⟩,ni.getD (v/7%56) (0,0),uz 6 2 9 (v/392))
def c3O:List Nat:=u 1392384 26 c3T
lemma k1Ok:k1.all (fun x=>cf [x.1] x.2)=true:=by decide
lemma k2Ok:k2.all (fun x=>cf [x.1,x.2.1] x.2.2)=true:=by decide
lemma tcOk:tc.all (fun x=>let (a,b):=ok2.get ⟨x.1.val,by simp [ok2]⟩;cf [a,b,x.2.1] x.2.2)=true:=by decide
def ec (g a b:F):Bool:=(fr 4).all fun i=>p4 a (p4 g i)==p4 g (p4 b i)
def e2 (g:F) (a b:P2):Bool:=ec g a.1 b.1&&ec g a.2 b.2
lemma e2i (g:F) (a b:P2):e2 g a b=true↔cP2 g a=b:=by
 have ei (x y:F):ec g x y=true↔cp g x=y:=by simp only [ec,all_eq_true,beq_iff_eq];exact ⟨fun h=>p4Inj24 (funext fun i=>by rw [p4cp,h i (mf i),pIL]),fun h i _=>by rw [←h,p4cp,pIR]⟩
 simp only [e2,and_eq_true,ei,cP2,Prod.ext_iff]
def c1 (a b:P2):Bool:=(fr 24).any fun g=>e2 g a b
def ca (a1 a2 b1 b2:P2) (g:F) (sw:Nat):Bool:=if sw==0 then e2 g a1 b1&&e2 g a2 b2 else e2 g a1 b2&&e2 g a2 b1
def c2 (a1 a2 b1 b2:P2):Bool:=(fr 24).any fun g=>ca a1 a2 b1 b2 g 0||ca a1 a2 b1 b2 g 1
lemma caIff (a1 a2 b1 b2:P2) (g:F):(ca a1 a2 b1 b2 g 0||ca a1 a2 b1 b2 g 1)=true↔(cP2 g a1=b1∧cP2 g a2=b2)∨(cP2 g a1=b2∧cP2 g a2=b1):=by
 simp [ca,or_eq_true,and_eq_true,e2i]
lemma c2Of (a1 a2 b1 b2:P2) (g:F) (sw:Nat) (h:ca a1 a2 b1 b2 g sw=true):c2 a1 a2 b1 b2=true:=
 any_eq_true.mpr ⟨g,mf g,(or_eq_true _ _).mpr (by unfold ca at h;split at h<;>first|exact inl h|exact inr h)⟩
def ck (r p:P2) (e:Nat):Bool:=if hk:e/48<k2.length then ca r p k2[e/48].1 k2[e/48].2.1 (z24 (e/2)) (e%2) else false
lemma cks (r p:P2) (e:Nat) (h:ck r p e=true):k2.any (fun x=>c2 r p x.1 x.2.1)=true:=by
 unfold ck at h;split at h
 · rename_i hk;exact any_eq_true.mpr ⟨k2[e/48],getElem_mem hk,c2Of _ _ _ _ _ _ h⟩
 · cases h
def cc (r p:P2) (w:Nat):Bool:=if w==0 then r.1==p.1 else if w<337 then if hi:(w-1)/48<ok2.length then ca r p ok2[(w-1)/48].1 ok2[(w-1)/48].2 (z24 ((w-1)/2)) ((w-1)%2) else false else ck r p (w-337)
def r2 (r:P2):List P2→Nat→Bool|[],_=>true|p::ps,n=>cc r p (n%3889)&&r2 r ps (n/3889)
def c2P (r p:P2):Bool:=r.1==p.1||ok2.any (fun q=>c2 r p q.1 q.2)||k2.any (fun x=>c2 r p x.1 x.2.1)
def c3P (ti:Fin 7) (a b p:P2):Bool:=p.1==a.1||p.1==b.1||tc.any (fun x=>x.1==ti&&x.2.1==p)||k2.any (fun x=>c2 a p x.1 x.2.1)||k2.any (fun x=>c2 b p x.1 x.2.1)
lemma cov1:(fr 24).all (fun p=>p==0||(fr 24).all fun s=>!vp p s||ni.contains (p,s)||k1.any (fun x=>c1 (p,s) x.1))=true:=by decide
lemma cov1Ok:ni.all (fun ps=>ok1.any fun r=>c1 ps r)=true:=by decide
set_option maxRecDepth 4096 in
lemma cov2 (r:P2) (hr:r∈ok1) (p:P2) (hp:p∈ni):c2P r p=true:=by
 have hc (x:P2) (w:Nat) (h:cc r x w=true):c2P r x=true:=by
  unfold cc at h;unfold c2P;simp only [or_eq_true];split at h
  · exact inl (inl h)
  · split at h
    · split at h
      · rename_i hi;exact inl (inr (any_eq_true.mpr ⟨ok2[(w-1)/48],getElem_mem hi,c2Of _ _ _ _ _ _ h⟩))
      · cases h
    · exact inr (cks r x _ h)
 have hsp (ls:List P2) (n:Nat) (h:r2 r ls n=true) (hp:p∈ls):c2P r p=true:=by
  induction ls generalizing n with
  |nil=>simp at hp
  |cons a ls ih=>simp only [r2,and_eq_true] at h;exact (List.mem_cons.mp hp).elim (fun e=>e▸hc a (n%3889) h.1) (ih (n/3889) h.2)
 have hs (i:Fin 6):r2 (ok1.get ⟨i.val,by simp [ok1]⟩) ni (c2T.get ⟨i.val,by simp [c2T]⟩)=true:=by fin_cases i<;>decide
 obtain ⟨ri,hri,hreq⟩:=mem_iff_getElem.mp hr;have hrow:=hs ⟨ri,by simpa [ok1] using hri⟩
 rw [show ok1.get ⟨ri,hri⟩=r from hreq] at hrow;exact hsp ni _ hrow hp
def r3 (ti:Fin 7) (a b:P2) (j:Nat):List P2→Nat→Bool|[],_=>true|p::ps,n=>(p.1==a.1||p.1==b.1||tc.any (fun x=>x.1==ti&&x.2.1==p)||(decide (337≤n%3889)&&ck a p (n%3889-337))||c3O.any (fun o=>o%392==ti.val*56+j&&ck b p (o/392)))&&r3 ti a b (j+1) ps (n/3889)
set_option maxRecDepth 4096 in
lemma cov3 (ti:Fin 7) (p:P2) (hp:p∈ni):let (a,b):=ok2.get ⟨ti.val,by simp [ok2]⟩;c3P ti a b p=true:=by
 have hsp (a b:P2) (j:Nat) (ls:List P2) (n:Nat) (h:r3 ti a b j ls n=true) (hp:p∈ls):c3P ti a b p=true:=by
  induction ls generalizing j n with
  |nil=>simp at hp
  |cons z ls ih=>
   simp only [r3,and_eq_true] at h;rcases List.mem_cons.mp hp with rfl|hp'
   · have h1:=h.1;unfold c3P;simp only [or_eq_true,and_eq_true] at h1 ⊢
     rcases h1 with (((h0|h0)|h3)|hk1)|hk2
     · exact inl (inl (inl (inl h0)))
     · exact inl (inl (inl (inr h0)))
     · exact inl (inl (inr h3))
     · exact inl (inr (cks a p _ hk1.2))
     · obtain ⟨o,_,ho⟩:=ay hk2;exact inr (cks b p _ ((and_eq_true _ _).mp ho).2)
   · exact ih (j+1) (n/3889) h.2 hp'
 have hs (i:Fin 7):let (a,b):=ok2.get ⟨i.val,by simp [ok2]⟩;r3 i a b 0 ni (c2T.get ⟨if i.val<4 then 0 else 1,by split<;>simp [c2T]⟩)=true:=by fin_cases i<;>decide
 exact hsp _ _ 0 ni _ (hs ti) hp
section
variable {X Y:V4} (hX:Injective X) (hY:Injective Y)
include hX hY
lemma nk1 (a:P2) (ha:Ad X Y a) (h:k1.any (fun x=>c1 a x.1)=true):False:=by
 obtain ⟨⟨kc,cs⟩,hm,hc⟩:=ay h;obtain ⟨g,_,hg⟩:=ay hc;rw [e2i] at hg;dsimp only at hg
 exact fSnd (hX.comp (p4Inj g)) (hY.comp (p4Inj g)) [kc] (fun _ hp=>by rw [List.mem_singleton.mp hp];exact hg▸ac2 g a ha) cs (al k1Ok hm)
lemma nk2 (a1 a2:P2) (ha1:Ad X Y a1) (ha2:Ad X Y a2) (h:k2.any (fun x=>c2 a1 a2 x.1 x.2.1)=true):False:=by
 obtain ⟨⟨x1,x2,cs⟩,hm,hc⟩:=ay h;obtain ⟨g,_,hg⟩:=ay hc;rw [caIff] at hg;dsimp only at hg
 refine fSnd (hX.comp (p4Inj g)) (hY.comp (p4Inj g)) [x1,x2] ?_ cs (al k2Ok hm)
 intro pr hp;simp only [List.mem_cons,not_mem_nil,or_false] at hp
 rcases hg with ⟨e1,e2⟩|⟨e1,e2⟩<;>rcases hp with rfl|rfl
 · exact e1▸ac2 g a1 ha1
 · exact e2▸ac2 g a2 ha2
 · exact e2▸ac2 g a2 ha2
 · exact e1▸ac2 g a1 ha1
lemma mni (p:P2) (hp0:p.1≠0) (ha:Ad X Y p):p∈ni:=by
 have hc:=al cov1 (mf p.1);simp only [or_eq_true,beq_iff_eq,hp0,false_or] at hc
 have hs:=al hc (mf p.2);simp only [or_eq_true,vpAdd hX hY p ha,Bool.not_true,Bool.false_eq_true,false_or,List.contains_eq_mem,decide_eq_true_eq] at hs
 exact hs.elim id fun hk=>(nk1 hX hY p ha hk).elim
lemma no3 (p1 s1 p2 s2 p3 s3:S4) (hn1:p1≠1) (hn2:p2≠1) (hn3:p3≠1) (hd12:p1≠p2) (hd13:p1≠p3) (hd23:p2≠p3)
 (ha1:∀ i,X i+Y (p1 i)=X (s1 i)+Y (s1 i)) (ha2:∀ i,X i+Y (p2 i)=X (s2 i)+Y (s2 i)) (ha3:∀ i,X i+Y (p3 i)=X (s3 i)+Y (s3 i)):False:=by
 have tne (p q:S4) (h:p≠q):pIdx p≠pIdx q:=fun e=>h (Equiv.ext fun i=>by have:=congrFun (congrArg p4 e) i;rwa [p4OfIdx,p4OfIdx] at this)
 have tn0 (p:S4) (h:p≠1):pIdx p≠0:=(show pIdx (1:S4)=0 by decide)▸tne p 1 h
 have cne (g p q:F) (h:p≠q):cp g p≠cp g q:=fun e=>h (p4Inj24 (funext fun j=>by have h1:=congrFun (congrArg p4 e) (p4 (pI g) j);rw [p4cp,p4cp,pIR] at h1;exact p4Inj (pI g) h1))
 have cn0 (g p:F) (h:p≠0):cp g p≠0:=(p4Inj24 (funext fun j=>by simp only [p4cp,show ∀ x,p4 0 x=x from fun x=>by fin_cases x<;>decide,pIL]):cp g 0=0)▸cne g p 0 h
 let a1:P2:=(pIdx p1,pIdx s1);let a2:P2:=(pIdx p2,pIdx s2);let a3:P2:=(pIdx p3,pIdx s3)
 have h1:Ad X Y a1:=fun i=>by simpa [a1,p4OfIdx] using ha1 i
 have h2:Ad X Y a2:=fun i=>by simpa [a2,p4OfIdx] using ha2 i
 have h3:Ad X Y a3:=fun i=>by simpa [a3,p4OfIdx] using ha3 i
 obtain ⟨r1,hr1,hcr1⟩:=ay (al cov1Ok (mni hX hY a1 (tn0 p1 hn1) h1))
 obtain ⟨g1,_,hg1⟩:=ay hcr1;rw [e2i] at hg1
 have hX1:=hX.comp (p4Inj g1);have hY1:=hY.comp (p4Inj g1)
 let b2:=cP2 g1 a2;let b3:=cP2 g1 a3;have hb1:Ad (X∘p4 g1) (Y∘p4 g1) r1:=hg1▸ac2 g1 a1 h1;have hb2:=ac2 g1 a2 h2;have hb3:=ac2 g1 a3 h3
 have hr1b2:r1.1≠b2.1:=congrArg Prod.fst hg1▸cne g1 a1.1 a2.1 (tne p1 p2 hd12)
 have hr1b3:r1.1≠b3.1:=congrArg Prod.fst hg1▸cne g1 a1.1 a3.1 (tne p1 p3 hd13)
 have hb2b3:b2.1≠b3.1:=cne g1 a2.1 a3.1 (tne p2 p3 hd23)
 have hc2:=cov2 r1 hr1 b2 (mni hX1 hY1 b2 (cn0 g1 a2.1 (tn0 p2 hn2)) hb2)
 unfold c2P at hc2;simp only [or_eq_true,beq_iff_eq,hr1b2,false_or] at hc2
 rcases hc2 with hok|hk2
 · obtain ⟨⟨q1,q2⟩,hqm,hcq⟩:=ay hok;obtain ⟨k,hk,hgk⟩:=mem_iff_getElem.mp hqm
   let ti:Fin 7:=⟨k,by simpa [ok2] using hk⟩;have hti:ok2.get ⟨ti.val,by simp [ok2]⟩=(q1,q2):=hgk
   obtain ⟨g2,_,hg2⟩:=ay hcq;rw [caIff] at hg2
   have hX2:=hX1.comp (p4Inj g2);have hY2:=hY1.comp (p4Inj g2)
   let c3:=cP2 g2 b3;have hc3:=ac2 g2 b3 hb3
   have hst (u1 u2:P2) (hU:cP2 g2 r1=u1∧cP2 g2 b2=u2):Ad ((X∘p4 g1)∘p4 g2) ((Y∘p4 g1)∘p4 g2) u1∧Ad ((X∘p4 g1)∘p4 g2) ((Y∘p4 g1)∘p4 g2) u2∧c3.1≠u1.1∧c3.1≠u2.1:=
    ⟨hU.1▸ac2 g2 r1 hb1,hU.2▸ac2 g2 b2 hb2,congrArg Prod.fst hU.1▸cne g2 b3.1 r1.1 hr1b3.symm,congrArg Prod.fst hU.2▸cne g2 b3.1 b2.1 hb2b3.symm⟩
   have ⟨hq1,hq2,nq1,nq2⟩:=hg2.elim (hst q1 q2) fun h=>let ⟨a,b,c,d⟩:=hst q2 q1 h;⟨b,a,d,c⟩
   have hit:=cov3 ti c3 (mni hX2 hY2 c3 (cn0 g2 b3.1 (cn0 g1 a3.1 (tn0 p3 hn3))) hc3);rw [hti] at hit
   unfold c3P at hit;simp only [or_eq_true,beq_iff_eq,nq1,nq2,false_or] at hit
   rcases hit with (ht3|hk13)|hk23
   · obtain ⟨⟨ti',t3,cs⟩,htm,htb⟩:=ay ht3;simp only [and_eq_true,beq_iff_eq] at htb
     have hchk:=al tcOk htm;dsimp only at hchk;rw [htb.1,hti,htb.2] at hchk
     refine fSnd hX2 hY2 [q1,q2,c3] ?_ cs hchk
     intro pr hp;simp only [List.mem_cons,not_mem_nil,or_false] at hp;rcases hp with rfl|rfl|rfl<;>assumption
   · exact nk2 hX2 hY2 q1 c3 hq1 hc3 hk13
   · exact nk2 hX2 hY2 q2 c3 hq2 hc3 hk23
 · exact nk2 hX1 hY1 r1 b2 hb1 hb2 hk2
end
lemma caseA (X Y:Fin 7→ℚ) (P S:Fin 6→Equiv.Perm (Fin 7)) (T:Finset (Fin 7)) (hT:T.card=3)
 (hX:Injective X) (hY:Injective Y) (add:∀ h i,X i+Y (P h i)=X (S h i)+Y (S h i))
 (hST:∀ h i,S h i∈T↔i∈T) (hPT:∀ h i,P h i∈T↔i∈T)
 (hnt:∀ F G:Finset (Fin 6),F.card=G.card→(∀ i j,(F.filter fun h=>P h i=j).card=(G.filter fun h=>P h i=j).card)→F=G):False:=by
 let eT:Fin 3≃↥T:=(Fintype.equivFinOfCardEq (by simp [hT])).symm
 let eU:F4≃↥Tᶜ:=(Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,card_compl,Fintype.card_fin,hT])).symm
 let fT i:=(eT i).val;let fU i:=(eU i).val;let XT:=X∘fT;let YT:=Y∘fT
 have hfT:Injective fT:=fun _ _ h=>eT.injective (Subtype.ext h);have hfU:Injective fU:=fun _ _ h=>eU.injective (Subtype.ext h)
 have hXT:=hX.comp hfT;have hYT:=hY.comp hfT
 let rP {k} (R:Finset (Fin 7)) (e:Fin k≃↥R) (Q:Equiv.Perm (Fin 7)) (hQ:∀ i,Q i∈R↔i∈R):Equiv.Perm (Fin k):=⟨fun i=>e.symm ⟨Q (e i).val,(hQ _).mpr (e i).property⟩,fun i=>e.symm ⟨Q.symm (e i).val,(hQ _).mp (by simp [(e i).property])⟩,fun _=>by simp,fun _=>by simp⟩
 let PT h:=rP T eT (P h) (hPT h);let ST h:=rP T eT (S h) (hST h)
 let PU h:=rP Tᶜ eU (P h) (fun i=>by simp [hPT h i]);let SU h:=rP Tᶜ eU (S h) (fun i=>by simp [hST h i])
 let A:=univ.image PT;let B:=univ.image PU
 have haT h i:XT i+YT (PT h i)=XT (ST h i)+YT (ST h i):=by simpa [XT,YT,fT,PT,ST,rP] using add h (eT i).val
 have haU h i:(X∘fU) i+(Y∘fU) (PU h i)=(X∘fU) (SU h i)+(Y∘fU) (SU h i):=by simpa [fU,PU,SU,rP] using add h (eU i).val
 have hPinj:Injective P:=fun h1 h2 e=>singleton_injective<|hnt {h1} {h2} (by simp) fun i j=>by simp only [filter_singleton,e];by_cases hp:P h2 i=j<;>simp [hp]
 have eqR {k} {R:Finset (Fin 7)} {e:Fin k≃↥R} {Q1 Q2:Equiv.Perm (Fin 7)} {h1 h2} (h:rP R e Q1 h1=rP R e Q2 h2) {i} (hi:i∈R):Q1 i=Q2 i:=by simpa [rP] using congrArg (fun q:Equiv.Perm (Fin k)=>(e (q (e.symm ⟨i,hi⟩))).val) h
 have hPT2:A.card≤2:=by
  have ep (q1 q2:S3) (h0:q1 0=q2 0) (h1:q1 1=q2 1) (h2:q1 2=q2 2):q1=q2:=Equiv.ext fun i=>by fin_cases i<;>assumption
  have nb h1 h2 (a:PT h1 0=1∧PT h1 1=2∧PT h1 2=0∧ST h1 0=2∧ST h1 1=0) (b:PT h2 0=2∧PT h2 1=0∧PT h2 2=1∧ST h2 0=1∧ST h2 1=2):False:=by
   have e0:=haT h1 0;have e1:=haT h1 1;have f0:=haT h2 0;have f1:=haT h2 1
   rw [a.1,a.2.2.2.1] at e0;rw [a.2.1,a.2.2.2.2] at e1;rw [b.1,b.2.2.2.1] at f0;rw [b.2.1,b.2.2.2.2] at f1
   exact (by decide:(0:Fin 3)≠2) (hYT (by linarith))
  by_cases hex:∃ h,PT h≠1
  · obtain ⟨h0,hh0⟩:=hex;refine (card_le_card (t:={1,PT h0}) fun q hq=>?_).trans card_le_two
    obtain ⟨h,_,rfl⟩:=mem_image.mp hq;simp only [mem_insert,mem_singleton]
    rcases p3cls XT YT (PT h0) (ST h0) hXT hYT (haT h0) with ⟨a,b,c⟩|hA|hB
    · exact (hh0 (ep _ _ a b c)).elim
    · rcases p3cls XT YT (PT h) (ST h) hXT hYT (haT h) with ⟨d,e,f⟩|hC|hD
      · exact inl (ep _ _ d e f)
      · exact inr (ep _ _ (hC.1.trans hA.1.symm) (hC.2.1.trans hA.2.1.symm) (hC.2.2.1.trans hA.2.2.1.symm))
      · exact (nb h0 h hA hD).elim
    · rcases p3cls XT YT (PT h) (ST h) hXT hYT (haT h) with ⟨d,e,f⟩|hC|hD
      · exact inl (ep _ _ d e f)
      · exact (nb h h0 hC hB).elim
      · exact inr (ep _ _ (hD.1.trans hB.1.symm) (hD.2.1.trans hB.2.1.symm) (hD.2.2.1.trans hB.2.2.1.symm))
  · exact (card_le_card (t:={1}) fun q hq=>by obtain ⟨h,_,rfl⟩:=mem_image.mp hq;simp [not_not.mp (not_exists.mp hex h)]).trans (by simp)
 have hPU3:B.card≤3:=by
  let nu:=B.erase 1
  have hnu:nu.card≤2:=by
   by_contra hgt;obtain ⟨p1,hp1⟩:=card_pos.mp (show 0<nu.card by omega)
   obtain ⟨p2,hp2,p3,hp3,h23⟩:=one_lt_card.mp (show 1<(nu.erase p1).card by rw [card_erase_of_mem hp1];omega)
   rcases mem_erase.mp hp1 with ⟨n1,m1⟩;rcases mem_erase.mp hp2 with ⟨n21,hp2'⟩;rcases mem_erase.mp hp2' with ⟨n2,m2⟩
   rcases mem_erase.mp hp3 with ⟨n31,hp3'⟩;rcases mem_erase.mp hp3' with ⟨n3,m3⟩
   obtain ⟨h1,_,rfl⟩:=mem_image.mp m1;obtain ⟨h2,_,rfl⟩:=mem_image.mp m2;obtain ⟨h3,_,rfl⟩:=mem_image.mp m3
   exact no3 (hX.comp hfU) (hY.comp hfU) (PU h1) (SU h1) (PU h2) (SU h2) (PU h3) (SU h3) n1 n2 n3 n21.symm n31.symm h23 (haU h1) (haU h2) (haU h3)
  by_cases h1:(1:S4)∈B
  · have:=card_erase_of_mem h1;change nu.card=_ at this;omega
  · have:=erase_eq_of_notMem h1;change nu=_ at this;rw [this] at hnu;omega
 let g h:=(PT h,PU h)
 have hpi:Injective g:=fun h1 h2 e=>hPinj (Equiv.ext fun i=>if hi:i∈T then @eqR 3 T eT (P h1) (P h2) (hPT h1) (hPT h2) (congrArg Prod.fst e) i hi else @eqR 4 Tᶜ eU (P h1) (P h2) (fun j=>by simp [hPT h1 j]) (fun j=>by simp [hPT h2 j]) (congrArg Prod.snd e) i (mem_compl.mpr hi))
 have hsub:univ.image g⊆A×ˢB:=by intro ⟨a,b⟩ hab;obtain ⟨h,_,he⟩:=mem_image.mp hab;cases he;exact mem_product.mpr ⟨mem_image_of_mem PT (mem_univ h),mem_image_of_mem PU (mem_univ h)⟩
 have hcp:(A×ˢB).card=6:=by
  have hge:6≤(A×ˢB).card:=(by rw [card_image_of_injective _ hpi];simp : 6=(univ.image g).card).symm▸card_le_card hsub
  rw [card_product] at hge ⊢;nlinarith
 have heqI:univ.image g=A×ˢB:=eq_of_subset_of_card_le hsub (by rw [card_image_of_injective _ hpi,hcp];simp)
 obtain ⟨t1,ht1,t2,ht2,htne⟩:=one_lt_card.mp (show 1<A.card by rw [card_product] at hcp;nlinarith)
 obtain ⟨u1,hu1,u2,hu2,hune⟩:=one_lt_card.mp (show 1<B.card by rw [card_product] at hcp;nlinarith)
 have hit t (ht:t∈A) u (hu:u∈B):∃ h:Fin 6,PT h=t∧PU h=u:=by have hm:(t,u)∈univ.image g:=heqI▸mem_product.mpr ⟨ht,hu⟩;obtain ⟨h,_,he⟩:=mem_image.mp hm;exact ⟨h,congrArg Prod.fst he,congrArg Prod.snd he⟩
 obtain ⟨h11,ht11,hu11⟩:=hit t1 ht1 u1 hu1;obtain ⟨h22,ht22,hu22⟩:=hit t2 ht2 u2 hu2
 obtain ⟨h12,ht12,hu12⟩:=hit t1 ht1 u2 hu2;obtain ⟨h21,ht21,hu21⟩:=hit t2 ht2 u1 hu1
 have h11_22:h11≠h22:=fun e=>htne (ht11.symm.trans ((congrArg PT e).trans ht22))
 have h12_21:h12≠h21:=fun e=>htne (ht12.symm.trans ((congrArg PT e).trans ht21))
 have hc2 {a b:Fin 6} (hne:a≠b) (p:Fin 6→Prop) [DecidablePred p]:(({a,b}:Finset (Fin 6)).filter p).card=(if p a then 1 else 0)+(if p b then 1 else 0):=by
  rw [filter_insert,filter_singleton];by_cases ha:p a<;>by_cases hb:p b<;>simp [ha,hb,hne]
 have hFG:({h11,h22}:Finset (Fin 6))={h12,h21}:=hnt _ _ (by rw [card_pair h11_22,card_pair h12_21]) fun i j=>by
  rw [hc2 h11_22,hc2 h12_21];by_cases hi:i∈T
  · rw [@eqR 3 T eT (P h11) (P h12) (hPT h11) (hPT h12) (ht11.trans ht12.symm) i hi,@eqR 3 T eT (P h22) (P h21) (hPT h22) (hPT h21) (ht22.trans ht21.symm) i hi]
  · rw [@eqR 4 Tᶜ eU (P h11) (P h21) (fun x=>by simp [hPT h11 x]) (fun x=>by simp [hPT h21 x]) (hu11.trans hu21.symm) i (mem_compl.mpr hi),@eqR 4 Tᶜ eU (P h22) (P h12) (fun x=>by simp [hPT h22 x]) (fun x=>by simp [hPT h12 x]) (hu22.trans hu12.symm) i (mem_compl.mpr hi),add_comm]
 exact ((by simpa using (hFG▸mem_insert_self h11 {h22}:h11∈({h12,h21}:Finset (Fin 6))):h11=h12∨h11=h21)).elim (fun e=>hune (hu11.symm.trans ((congrArg PU e).trans hu12))) (fun e=>htne (ht11.symm.trans ((congrArg PT e).trans ht21)))
end GM7A
theorem OMA.solution : OMA.R_g_gasca_maeztu_7_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1.H1 := by
 rintro ⟨X,Y,P,S,T,hT,_,_,_,hX,hY,hadd,hST,hPT,hnt⟩;exact GM7A.caseA X Y P S T hT hX hY hadd hST hPT hnt
