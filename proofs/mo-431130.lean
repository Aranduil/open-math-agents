import OMAStatements.S_mo_431130
section
open Finset
open Function Set
namespace Erdos1124
section AddGroup
variable {X:Type*} [AddGroup X]
noncomputable def fk(B:Set X)(D:Finset X)(a:X):Finset B:=by
 classical
 exact(D.image fun d=>d+a).subtype (·∈B)
noncomputable def eW(A:Set X)(D:Finset X)(b:X):Finset A:=by
 classical
 exact(D.image fun d=>-d+b).subtype (·∈A)
@[simp] lemma gh{B:Set X}{D:Finset X}{a:X}(b:B):b∈fk B D a↔(b:X)-a∈D:=by
 classical
 simp[fk,sub_eq_add_neg]
@[simp] lemma g0{A:Set X}{D:Finset X}{b:X}(a:A):a∈eW A D b↔b-(a:X)∈D:=by
 classical
 simp only[eW,mem_subtype,Finset.mem_image];constructor
 ·rintro⟨d,hd,v5⟩;have v7:b-(a:X)=d:=by
   rw[←v5];simp
  rwa[v7]
 ·intro h;exact⟨b-(a:X),h,by simp⟩
def cI(A B:Set X)(D:Finset X):Prop:=by
 classical
 exact(∀ s:Finset A,s.card≤(s.biUnion fun a=>fk B D (a:X)).card)∧∀ t:Finset B,t.card≤(t.biUnion fun b=>eW A D (b:X)).card
lemma gB{A B:Set X}{D:Finset X}(o2:cI A B D):∃ f:A→B,Bijective f∧∀ a:A,((f a:B):X)-(a:X)∈D:=by
 classical
 obtain⟨f,s6,s7⟩:=(all_card_le_biUnion_card_iff_exists_injective (fun a:A=>fk B D (a:X))).mp o2.1
 obtain⟨g,s8,s9⟩:=(all_card_le_biUnion_card_iff_exists_injective (fun b:B=>eW A D (b:X))).mp o2.2
 exact Embedding.schroeder_bernstein_of_rel s6 s8
  (fun a b=>((b:B):X)-(a:X)∈D)
  (fun a=>gh (f a) |>.mp (s7 a))
  (fun b=>g0 (g b) |>.mp (s9 b))
lemma iC{A B:Set X}{D:Finset X}(o2:cI A B D):∃ e:A ≃ B,∀ a:A,((e a:B):X)-(a:X)∈D:=by
 obtain⟨f,hf,hD⟩:=gB o2;exact⟨Equiv.ofBijective f hf,hD⟩
noncomputable def fO{A B:Set X}(e:A ≃ B)(x:X):X:=by
 classical
 exact if hx:x∈A then (e ⟨x,hx⟩:B) else x
omit [AddGroup X] in
@[simp] lemma eQ{A B:Set X}(e:A ≃ B){x:X}(hx:x∈A):fO e x=e ⟨x,hx⟩:=by simp[fO,hx]
lemma iD{A B:Set X}{D:Finset X}(o2:cI A B D):∃ f:X→X,BijOn f A B∧∀ x∈A,f x-x∈D:=by
 classical
 obtain⟨e,he⟩:=iC o2;refine⟨fO e,?_,?_⟩
 ·refine⟨?_,?_,?_⟩
  ·intro x hx;simp[fO,hx]
  ·intro x hx y hy qj;have hv:((e ⟨x,hx⟩:B):X)=((e ⟨y,hy⟩:B):X):=by simpa only[eQ e hx,eQ e hy]using qj
   exact congrArg Subtype.val (e.injective (Subtype.ext hv))
  ·intro y hy;let x:A:=e.symm ⟨y,hy⟩
   refine⟨(x:X),x.property,?_⟩;rw[eQ e x.property];exact congrArg Subtype.val (e.apply_symm_apply ⟨y,hy⟩)
 ·intro x hx;simpa[fO,hx]using he ⟨x,hx⟩
def b4(D:Finset X):Finset (Multiplicative X):=D.map Multiplicative.ofAdd.toEmbedding
omit [AddGroup X] in
@[simp] lemma ja{D:Finset X}{d:X}:Multiplicative.ofAdd d∈b4 D↔d∈D:=by simp[b4]
lemma l4{A B:Set X}{D:Finset X}(o2:cI A B D):∃ e:Equidecomp X (Multiplicative X),e.source=A∧e.target=B∧Equidecomp.IsDecompOn e A (b4 D):=by
 classical
 obtain⟨f,hf,hD⟩:=iD o2;let pe:PartialEquiv X X:=hf.toPartialEquiv f A B
 have q5:Equidecomp.IsDecompOn f A (b4 D):=by
  intro x hx;refine⟨Multiplicative.ofAdd (f x-x),?_,?_⟩
  ·exact ja.mpr (hD x hx)
  ·change f x=(f x-x)+x;simp
 let e:Equidecomp X (Multiplicative X):=
  {toPartialEquiv:=pe
   isDecompOn':=⟨b4 D,q5⟩}
 exact⟨e,rfl,rfl,q5⟩
end AddGroup
end Erdos1124
end
section
open AddCircle
noncomputable section
open Function Set
namespace Erdos1124.aA
variable {ι:Type*} [Fintype ι]
abbrev Euclidean(ι:Type*)[Fintype ι]:=EuclideanSpace ℝ ι
abbrev ax(ι:Type*):=UnitAddTorus ι
def quotientMap(x:Euclidean ι):ax ι:=fun i=>(x i:UnitAddCircle)
def bk:Set (Euclidean ι):=
 {x | ∀ i,x i∈Set.Ico (0:ℝ) 1}
def representative(x:ax ι):Euclidean ι:=WithLp.toLp 2 fun i=>((equivIco 1 0) (x i):ℝ)
@[simp] lemma er(x:ax ι):quotientMap (representative x)=x:=by
 ext i;exact coe_equivIco
lemma bj{x:Euclidean ι}(hx:x∈bk):representative (quotientMap x)=x:=by
 ext i;simpa[representative,quotientMap]using (equivIco_coe_of_mem (p:=(1:ℝ)) (a:=0) (by simpa using hx i))
lemma nQ(g:UnitAddCircle){x:ℝ}(hx:x∈Set.Ico (0:ℝ) 1):∃ b:Bool,((equivIco 1 0) (g+(x:UnitAddCircle)):ℝ)=x+((equivIco 1 0) g:ℝ)-if b then 1 else 0:=by
 let r:ℝ:=((equivIco 1 0) g:ℝ)
 have hr:r∈Set.Ico (0:ℝ) 1:=by simpa[r]using (equivIco 1 0 g).property
 have q6:(r:UnitAddCircle)=g:=by exact coe_equivIco
 by_cases h:x+r<1
 ·refine⟨false,?_⟩;have oS:x+r∈Set.Ico (0:ℝ) 1:=⟨by linarith[hx.1,hr.1],h⟩
  have sa:((x+r:ℝ):UnitAddCircle)=g+(x:UnitAddCircle):=by rw[coe_add,q6,add_comm]
  rw[←sa];simp only[Bool.false_eq_true,if_false,sub_zero];change ((equivIco 1 0) ((x+r:ℝ):UnitAddCircle):ℝ)=x+r;have qL:x+r∈Set.Ico (0:ℝ) (0+1):=by simpa only[zero_add]using oS
  exact congrArg Subtype.val (equivIco_coe_eq qL)
 ·refine⟨true,?_⟩;have oS:x+r-1∈Set.Ico (0:ℝ) 1:=by
   constructor
   ·linarith
   ·linarith[hx.2,hr.2]
  have sa:((x+r-1:ℝ):UnitAddCircle)=g+(x:UnitAddCircle):=by
   rw[coe_sub,coe_add,q6];have tY:((1:ℝ):UnitAddCircle)=0:=coe_period (p:=(1:ℝ));rw[tY,sub_zero,add_comm]
  rw[←sa];simp only[if_true];change ((equivIco 1 0) ((x+r-1:ℝ):UnitAddCircle):ℝ)=x+r-1;have qL:x+r-1∈Set.Ico (0:ℝ) (0+1):=by simpa only[zero_add]using oS
  exact congrArg Subtype.val (equivIco_coe_eq qL)
def i2(g:ax ι)(wrap:ι→Bool):Euclidean ι:=WithLp.toLp 2 fun i=>((equivIco 1 0) (g i):ℝ)-if wrap i then 1 else 0
lemma jt(g:ax ι){x:Euclidean ι}(hx:x∈bk):∃ wrap:ι→Bool,representative (g+quotientMap x)=i2 g wrap+x:=by
 classical
 choose wrap qM using fun i=>nQ (g i) (hx i)
 refine⟨wrap,?_⟩;ext i;simpa[representative,quotientMap,i2,add_comm,add_left_comm,add_assoc,sub_eq_add_neg]using qM i
def oe{A B:Set (Euclidean ι)}(hA:A⊆bk)(hB:B⊆bk)(e:Equidecomp (ax ι) (Multiplicative (ax ι)))(ln:e.source=quotientMap '' A)(i3:e.target=quotientMap '' B):Equidecomp (Euclidean ι) (Multiplicative (Euclidean ι)) where
 toPartialEquiv:=
  {toFun:=fun x=>representative (e (quotientMap x))
   invFun:=fun y=>representative (e.symm (quotientMap y))
   source:=A
   target:=B
   map_source':=by
    intro x hx;have sY:quotientMap x∈e.source:=ln.symm ▸ ⟨x,hx,rfl⟩;have tZ:e (quotientMap x)∈quotientMap '' B:=by
     rw[←i3];exact e.apply_mem_target sY
    obtain⟨y,uE,hy⟩:=tZ;rw[←hy,bj (hB uE)];exact uE
   map_target':=by
    intro y hy;have u0:quotientMap y∈e.target:=i3.symm ▸ ⟨y,hy,rfl⟩;have u1:e.symm (quotientMap y)∈quotientMap '' A:=by
     rw[←ln];exact e.map_target u0
    obtain⟨x,uF,hx⟩:=u1;rw[←hx,bj (hA uF)];exact uF
   left_inv':=by
    intro x hx;have sY:quotientMap x∈e.source:=ln.symm ▸ ⟨x,hx,rfl⟩;rw[er];change representative (e.toPartialEquiv.symm (e (quotientMap x)))=x;rw[e.left_inv sY,bj (hA hx)]
   right_inv':=by
    intro y hy;have u0:quotientMap y∈e.target:=i3.symm ▸ ⟨y,hy,rfl⟩;rw[er];change representative (e (e.toPartialEquiv.symm (quotientMap y)))=y;rw[e.right_inv u0,bj (hB hy)]}
 isDecompOn':=by
  classical
  let lifts:Finset (Multiplicative (Euclidean ι)):=(e.witness ×ˢ (Finset.univ:Finset (ι→Bool))).image fun p=>Multiplicative.ofAdd (i2 p.1.toAdd p.2)
  refine⟨lifts,?_⟩;intro x hx;have sY:quotientMap x∈e.source:=ln.symm ▸ ⟨x,hx,rfl⟩;obtain⟨g,hg,sb⟩:=e.isDecompOn (quotientMap x) sY;obtain⟨wrap,qM⟩:=jt g.toAdd (hA hx);refine⟨Multiplicative.ofAdd (i2 g.toAdd wrap),?_,?_⟩
  ·exact Finset.mem_image.2 ⟨(g,wrap),Finset.mem_product.2 ⟨hg,Finset.mem_univ _⟩,rfl⟩
  ·change representative (e (quotientMap x))=_;rw[sb];change representative (g.toAdd+quotientMap x)=_;simpa only[ofAdd_smul,vadd_eq_add]using qM
end Erdos1124.aA
end
end
section
open Real
open Finset
namespace Erdos1124.a1
noncomputable section
def aT{n:ℕ}(x:Fin n→ℝ)(a b:ℝ):ℕ:=(univ.filter fun i=>x i∈Set.Ico a b).card
def bb{n:ℕ}(x:Fin n→ℝ)(Δ:ℝ):Prop:=∀ ⦃a b:ℝ⦄,0≤a→a ≤ b → b≤1→|(aT x a b:ℝ)/n-(b-a)|≤Δ
lemma gV{n:ℕ}{x:Fin n→ℝ}(hx:StrictMono x)(oH:∀ i,x i∈Set.Ico (0:ℝ) 1)(j:Fin n):aT x 0 (x j)=j.val:=by
 unfold aT;rw[show (univ.filter fun i=>x i∈Set.Ico (0:ℝ) (x j))=Finset.Iio j by
  ext i;simp only[mem_filter,mem_univ,true_and,mem_Iio,Set.mem_Ico];exact and_iff_right (oH i).1 |>.trans hx.lt_iff_lt]
 simp
lemma fy{n:ℕ}(_m:0 < n)
  {x:Fin n→ℝ} (hx:StrictMono x)
  (oH:∀ i,x i∈Set.Ico (0:ℝ) 1) {Δ:ℝ}
  (hΔ:bb x Δ) (j:Fin n) : |x j-(j.val:ℝ)/n|≤Δ:=by
 have h:=hΔ (a:=0) (b:=x j) le_rfl (oH j).1 (oH j).2.le;rw[gV hx oH j]at h;simpa[abs_sub_comm]using h
abbrev bO(k m:ℕ):=Fin k→Fin m
abbrev b8(k m q:ℕ):=Fin k→Fin m × Fin q
abbrev Point(k:ℕ):=Fin k→ℝ
def bu{k m q:ℕ}(x:Fin k→Fin (m*q)→ℝ)(p:b8 k m q):Point k:=fun i=>x i (finProdFinEquiv (p i))
def bS{k m q:ℕ}(p:b8 k m q):Point k:=fun i=>((finProdFinEquiv (p i):Fin (m*q)).val:ℝ)/(m*q)
lemma eh{k m q:ℕ}(hm:0 < m)(hq:0 < q)(x:Fin k→Fin (m*q)→ℝ)(Δ:ℝ)(hx:∀ i,StrictMono (x i))(oH:∀ i j,x i j∈Set.Ico (0:ℝ) 1)(hΔ:∀ i,bb (x i) Δ)(p:b8 k m q)(i:Fin k) : |bu x p i-bS p i|≤Δ:=by simpa[bu,bS]using fy (Nat.mul_pos hm hq) (hx i) (oH i) (hΔ i) (finProdFinEquiv (p i))
def bz{k m q:ℕ}(p:b8 k m q):bO k m:=fun i=>(p i).1
def dF{k m q:ℕ}(cells:Finset (bO k m)):Finset (b8 k m q):=univ.filter fun p=>bz p∈cells
def kH(k m q:ℕ):b8 k m q ≃ bO k m × (Fin k→Fin q):=Equiv.arrowProdEquivProdArrow (Fin k) (fun _=>Fin m) (fun _=>Fin q)
@[simp] lemma kI{k m q:ℕ}(p:b8 k m q):(kH k m q p).1=bz p:=rfl
lemma nc{k m q:ℕ}(cells:Finset (bO k m)):(dF (q:=q) cells).card=cells.card*q^k:=by
 classical
 let e:=kH k m q
 have se:(dF (q:=q) cells).map e.toEmbedding=cells ×ˢ (univ:Finset (Fin k→Fin q)):=by
  ext z;rcases z with ⟨c,r⟩
  simp only[mem_map,dF,mem_filter,mem_univ,true_and,mem_product];constructor
  ·rintro⟨p,hp,v8⟩;have sZ:bz p=c:=by
    have he:=congrArg Prod.fst v8;change (kH k m q p).1=c at he;exact(kI p).symm ▸ he
   exact⟨by simpa only[←sZ]using hp,trivial⟩
  ·intro hc;rcases hc with ⟨hc,-⟩
   refine⟨e.symm (c,r),?_,e.apply_symm_apply (c,r)⟩;have sZ:bz (e.symm (c,r))=c:=by
    have he:=congrArg Prod.fst (e.apply_symm_apply (c,r));simpa only[e,kI]using he
   simpa only[sZ]using hc
 calc
  (dF (q:=q) cells).card=((dF (q:=q) cells).map e.toEmbedding).card:=(card_map e.toEmbedding).symm
  _=(cells ×ˢ (univ:Finset (Fin k→Fin q))).card:=congrArg card se
  _=cells.card*q^k:=by simp
noncomputable def aL{k m q:ℕ}(P:b8 k m q→Prop):ℝ:=by
 classical
 exact((univ.filter P).card:ℝ)/((m:ℝ)^k*(q:ℝ)^k)
lemma kn{k m q:ℕ}(hm:0 < m)(hq:0 < q)(lower upper:Finset (bO k m))(P:b8 k m q→Prop)(ju:∀ p,bz p∈lower→P p)(kJ:∀ p,P p → bz p∈upper):aL P∈Set.Icc ((lower.card:ℝ)/(m:ℝ)^k) ((upper.card:ℝ)/(m:ℝ)^k):=by
 classical
 have kK:0<(m:ℝ):=by exact_mod_cast hm
 have t3:0<(q:ℝ):=by exact_mod_cast hq
 have pd:0<(m:ℝ)^k*(q:ℝ)^k:=mul_pos (pow_pos kK _) (pow_pos t3 _);have pg:(dF (q:=q) lower).card≤(univ.filter P).card:=by
  apply card_le_card;intro p hp;simp only[dF,mem_filter,mem_univ,true_and]at hp ⊢;exact ju p hp
 have ph:(univ.filter P).card≤(dF (q:=q) upper).card:=by
  apply card_le_card;intro p hp;simp only[dF,mem_filter,mem_univ,true_and]at hp ⊢;exact kJ p hp
 rw[nc]at pg ph;have sR:(lower.card:ℝ)*(q:ℝ)^k≤((univ.filter P).card:ℝ):=by exact_mod_cast pg
 have sS:((univ.filter P).card:ℝ)≤(upper.card:ℝ)*(q:ℝ)^k:=by exact_mod_cast ph
 constructor
 ·rw[aL];apply (div_le_div_iff₀ (pow_pos kK k) pd).2;nlinarith[pow_pos kK k,pow_pos t3 k]
 ·rw[aL];apply (div_le_div_iff₀ pd (pow_pos kK k)).2;nlinarith[pow_pos kK k,pow_pos t3 k]
structure cx (k m:ℕ) where
 lower:Finset (bO k m)
 upper:Finset (bO k m)
 boundary:Finset (bO k m)
 near:bO k m→Finset (bO k m)
 nd:lower⊆upper
 ho:upper \ lower⊆boundary.biUnion near
 nB:∀ c∈boundary,(near c).card≤3^k
lemma cx.k1{k m:ℕ}(C:cx k m):C.upper.card ≤ C.lower.card+3^k*C.boundary.card:=by
 classical
 have kJ:C.upper⊆C.lower∪C.boundary.biUnion C.near:=by
  intro c hc;by_cases uG:c∈C.lower
  ·exact mem_union_left _ uG
  ·exact mem_union_right _ (C.ho (by simp[hc,uG]))
 calc
  C.upper.card≤(C.lower∪C.boundary.biUnion C.near).card:=card_le_card kJ
  _ ≤ C.lower.card+(C.boundary.biUnion C.near).card:=card_union_le _ _
  _ ≤ C.lower.card+C.boundary.card*(3^k):=by
   gcongr;exact card_biUnion_le_card_mul C.boundary C.near (3^k) C.nB
  _=C.lower.card+3^k*C.boundary.card:=by simp only[Nat.mul_comm]
def cC{k m:ℕ}(C:cx k m)(ε:ℝ):Prop:=(C.boundary.card:ℝ)≤(m:ℝ)^((k:ℝ)-ε)
lemma jb{k m q:ℕ}(hm:0 < m)(hq:0 < q)(C:cx k m)(ε μ:ℝ)(P:b8 k m q→Prop)(ju:∀ p,bz p∈C.lower→P p)(kJ:∀ p,P p → bz p∈C.upper)(nC:(C.lower.card:ℝ)/(m:ℝ)^k≤μ)(nD:μ≤(C.upper.card:ℝ)/(m:ℝ)^k)(lL:cC C ε) : |aL P-μ|≤(3:ℝ)^k*(m:ℝ)^((k:ℝ)-ε)/(m:ℝ)^k:=by
 have kK:0<(m:ℝ):=by exact_mod_cast hm
 have v9:0<(m:ℝ)^k:=pow_pos kK k;obtain⟨rP,rQ⟩:=kn hm hq C.lower C.upper P ju kJ;have qN:=C.k1;have n9:(C.upper.card:ℝ)≤(C.lower.card:ℝ)+(3:ℝ)^k*(C.boundary.card:ℝ):=by exact_mod_cast qN
 have qO:(C.upper.card:ℝ)/(m:ℝ)^k-(C.lower.card:ℝ)/(m:ℝ)^k≤(3:ℝ)^k*(m:ℝ)^((k:ℝ)-ε)/(m:ℝ)^k:=by
  have sg:0≤(3:ℝ)^k:=pow_nonneg (by norm_num) _
  have hb:=mul_le_mul_of_nonneg_left lL sg;apply (sub_le_iff_le_add).2;rw[←add_div];apply div_le_div_of_nonneg_right _ v9.le;nlinarith
 rw[abs_le];constructor<;>nlinarith
lemma m4(Δ ε error pj:ℝ)(k m:ℕ)(mB:0 < Δ)(hε:0 < ε)(hm:0 < m)(lv:1/(2*(m:ℝ))≤Δ)(u2:pj≤(3:ℝ)^k*(m:ℝ)^((k:ℝ)-ε))(oT:error≤pj/(m:ℝ)^k):error≤(2:ℝ)^ε*(3:ℝ)^k*Δ^ε:=by
 have kK:0<(m:ℝ):=by exact_mod_cast hm
 have rR:(m:ℝ) ≠ 0:=ne_of_gt kK;have qP:0<(m:ℝ)^k:=pow_pos kK k;have pM:error≤((3:ℝ)^k*(m:ℝ)^((k:ℝ)-ε))/(m:ℝ)^k:=oT.trans (div_le_div_of_nonneg_right u2 qP.le);have pN:((3:ℝ)^k*(m:ℝ)^((k:ℝ)-ε))/(m:ℝ)^k=(3:ℝ)^k*(m:ℝ)^(-ε):=by
  rw[rpow_sub kK,rpow_natCast];rw[rpow_neg kK.le];field_simp[rR,(rpow_pos_of_pos kK ε).ne']
 have rm:(m:ℝ)⁻¹≤2*Δ:=by
  have h:=mul_le_mul_of_nonneg_left lv (show (0:ℝ)≤2 by norm_num)
  field_simp[rR]at h ⊢;nlinarith
 have qk:(m:ℝ)^(-ε)=((m:ℝ)⁻¹)^ε:=by rw[rpow_neg kK.le,inv_rpow kK.le]
 have dd:(m:ℝ)^(-ε)≤(2*Δ)^ε:=by
  rw[qk];exact rpow_le_rpow (inv_nonneg.mpr kK.le) rm hε.le
 calc
  error≤(3:ℝ)^k*(m:ℝ)^(-ε):=by simpa[pN]using pM
  _≤(3:ℝ)^k*(2*Δ)^ε:=mul_le_mul_of_nonneg_left dd (pow_nonneg (by norm_num) k)
  _=(2:ℝ)^ε*(3:ℝ)^k*Δ^ε:=by
   rw[mul_rpow (by norm_num:(0:ℝ)≤2) mB.le]
   ring
lemma l5{k m q:ℕ}(hm:0 < m)(hq:0 < q)(C:cx k m)(Δ ε μ:ℝ)(mB:0 < Δ)(hε:0 < ε)(lv:1/(2*(m:ℝ))≤Δ)(P:b8 k m q→Prop)(ju:∀ p,bz p∈C.lower→P p)(kJ:∀ p,P p → bz p∈C.upper)(nC:(C.lower.card:ℝ)/(m:ℝ)^k≤μ)(nD:μ≤(C.upper.card:ℝ)/(m:ℝ)^k)(lL:cC C ε) : |aL P-μ|≤(2:ℝ)^ε*(3:ℝ)^k*Δ^ε:=by
 apply m4 Δ ε |aL P-μ|
  ((3:ℝ)^k*(m:ℝ)^((k:ℝ)-ε)) k m mB hε hm lv le_rfl
 simpa using jb hm hq C ε μ P ju kJ
  nC nD lL
lemma cV{k m q:ℕ}(hm:0 < m)(hq:0 < q)(C:cx k m)(x:Fin k→Fin (m*q)→ℝ)(A:Set (Point k))(Δ ε μ:ℝ)(mB:0 < Δ)(hε:0 < ε)(lv:1/(2*(m:ℝ))≤Δ)(hx:∀ i,StrictMono (x i))(oH:∀ i j,x i j∈Set.Ico (0:ℝ) 1)(hΔ:∀ i,bb (x i) Δ)(ju:∀ p:b8 k m q,bz p∈C.lower→∀ y,(∀ i,|y i-bS p i|≤Δ)→y∈A)(kJ:∀ (p:b8 k m q) y,y∈A→(∀ i,|y i-bS p i|≤Δ) → bz p∈C.upper)(nC:(C.lower.card:ℝ)/(m:ℝ)^k≤μ)(nD:μ≤(C.upper.card:ℝ)/(m:ℝ)^k)(lL:cC C ε) : |aL (fun p=>bu x p∈A)-μ|≤(2:ℝ)^ε*(3:ℝ)^k*Δ^ε:=by
 classical
 apply l5 hm hq C Δ ε μ mB hε lv
 ·intro p hp;exact ju p hp (bu x p)
   (eh hm hq x Δ hx oH hΔ p)
 ·intro p hp;exact kJ p (bu x p) hp
   (eh hm hq x Δ hx oH hΔ p)
 ·exact nC
 ·exact nD
 ·exact lL
end
end Erdos1124.a1
end
section
open Real
open Set Metric MeasureTheory Bornology
open scoped Pointwise
namespace Erdos1124.aj
noncomputable section
abbrev b1:=EuclideanSpace ℝ (Fin 2)
abbrev bX:=ℤ × ℤ
def f4(z:bX):Fin 2→ℤ:=![z.1,z.2]
@[simp] lemma qH(z:bX):f4 z 0=z.1:=rfl
@[simp] lemma qQ(z:bX):f4 z 1=z.2:=rfl
def cD(m:ℕ)(z:bX):Set b1:=
 {x | ∀ i,((f4 z i:ℤ):ℝ)/(m:ℝ)≤x i∧x i<(((f4 z i:ℤ):ℝ)+1)/(m:ℝ)}
lemma og{m:ℕ}{z:bX}{x:b1}:x∈cD m z↔∀ i,((f4 z i:ℤ):ℝ)/(m:ℝ)≤x i∧x i<(((f4 z i:ℤ):ℝ)+1)/(m:ℝ):=Iff.rfl
lemma lx(m:ℕ)(z:bX):MeasurableSet (cD m z):=by
 unfold cD
 measurability
def gC(m:ℕ)(x:b1):bX:=(⌊(m:ℝ)*x 0⌋,⌊(m:ℝ)*x 1⌋)
lemma aZ{m:ℕ}(hm:0 < m)
  {z:bX} {x:b1}:x∈cD m z↔gC m x=z:=by
 have kK:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 constructor
 ·intro hx;apply Prod.ext
  ·apply (Int.floor_eq_iff).2;constructor
   ·simpa[mul_comm]using (div_le_iff₀ kK).1 (hx 0).1
   ·simpa[mul_comm]using (lt_div_iff₀ kK).1 (hx 0).2
  ·apply (Int.floor_eq_iff).2;constructor
   ·simpa[mul_comm]using (div_le_iff₀ kK).1 (hx 1).1
   ·simpa[mul_comm]using (lt_div_iff₀ kK).1 (hx 1).2
 ·rintro rfl;intro i;fin_cases i
  ·change ((⌊(m:ℝ)*x 0⌋ : ℤ):ℝ)/(m:ℝ)≤x 0∧x 0<(((⌊(m:ℝ)*x 0⌋ : ℤ):ℝ)+1)/(m:ℝ);exact⟨(div_le_iff₀ kK).2 (by simpa[mul_comm]using (Int.floor_le ((m:ℝ)*x 0))),(lt_div_iff₀ kK).2 (by simp[mul_comm])⟩
  ·change ((⌊(m:ℝ)*x 1⌋ : ℤ):ℝ)/(m:ℝ)≤x 1∧x 1<(((⌊(m:ℝ)*x 1⌋ : ℤ):ℝ)+1)/(m:ℝ);exact⟨(div_le_iff₀ kK).2 (by simpa[mul_comm]using (Int.floor_le ((m:ℝ)*x 1))),(lt_div_iff₀ kK).2 (by simp[mul_comm])⟩
lemma ly{m:ℕ}(hm:0 < m)(x:b1):x∈cD m (gC m x):=(aZ hm).2 rfl
lemma mX{m:ℕ}(hm:0 < m){z w:bX}(va:z ≠ w):Disjoint (cD m z) (cD m w):=by
 rw[disjoint_left];intro x vb vd;have hz:=(aZ hm).1 vb;have hw:=(aZ hm).1 vd;exact va (hz.symm.trans hw)
lemma nE{m:ℕ}(hm:0 < m)(z:bX):volume (cD m z)=ENNReal.ofReal (1/(m:ℝ)^2):=by
 let a:Fin 2→ℝ:=fun i↦((f4 z i:ℤ):ℝ)/(m:ℝ)
 let b:Fin 2→ℝ:=fun i↦(((f4 z i:ℤ):ℝ)+1)/(m:ℝ)
 have u3:MeasurableEmbedding (WithLp.toLp 2:(Fin 2→ℝ) → b1):=(PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin 2↦ℝ)).symm.toHomeomorph.measurableEmbedding
 rw[←(PiLp.volume_preserving_toLp (Fin 2)).measure_preimage_emb u3];have rn:(WithLp.toLp 2:(Fin 2→ℝ) → b1) ⁻¹' cD m z=Set.pi univ fun i↦Set.Ico (a i) (b i):=by
  ext x;simp only[Set.mem_preimage,og,mem_pi,mem_univ,forall_const,mem_Ico,a,b]
 rw[rn,volume_pi_Ico,Fin.prod_univ_two];have kK:(m:ℝ) ≠ 0:=by positivity
 simp only[a,b];have q7 (i:Fin 2):(((f4 z i:ℤ):ℝ)+1)/(m:ℝ)-((f4 z i:ℤ):ℝ)/(m:ℝ)=1/(m:ℝ):=by
  field_simp;ring
 rw[q7 0,q7 1,←ENNReal.ofReal_mul (by positivity)]
 congr 1;field_simp
def f5(R m:ℕ):Finset ℤ:=Finset.Icc (-((R*m:ℕ):ℤ)) ((R*m:ℕ):ℤ)
def es(R m:ℕ):Finset bX:=f5 R m ×ˢ f5 R m
def de(R:ℕ)(E:Set b1):Prop:=∀ ⦃x⦄,x∈E→∀ i,|x i|≤(R:ℝ)
noncomputable def bF(R m:ℕ)(E:Set b1):Finset bX:=by
 classical
 exact(es R m).filter fun z↦(cD m z ∩ E).Nonempty
def bl(R m:ℕ)(E:Set b1):ℕ:=(bF R m E).card
@[simp] lemma b0{R m:ℕ}{E:Set b1}{z:bX}:z∈bF R m E↔z∈es R m∧(cD m z ∩ E).Nonempty:=by simp[bF]
lemma k2{R m:ℕ}(hm:0 < m){E:Set b1}(hE:de R E){x:b1}(hx:x∈E):gC m x∈es R m:=by
 rw[es,Finset.mem_product];constructor<;>rw[f5,Finset.mem_Icc]
 ·constructor
  ·change -((R*m:ℕ):ℤ)≤⌊(m:ℝ)*x 0⌋;rw[Int.le_floor];have qI:=(abs_le.mp (hE hx 0)).1;push_cast;nlinarith
  ·change ⌊(m:ℝ)*x 0⌋≤((R*m:ℕ):ℤ);have qI:=(abs_le.mp (hE hx 0)).2;rw[Int.floor_le_iff];push_cast;have pk:(m:ℝ)*x 0≤(m:ℝ)*(R:ℝ):=mul_le_mul_of_nonneg_left qI (by positivity)
   nlinarith
 ·constructor
  ·change -((R*m:ℕ):ℤ)≤⌊(m:ℝ)*x 1⌋;rw[Int.le_floor];have q8:=(abs_le.mp (hE hx 1)).1;push_cast;nlinarith
  ·change ⌊(m:ℝ)*x 1⌋≤((R*m:ℕ):ℤ);have q8:=(abs_le.mp (hE hx 1)).2;rw[Int.floor_le_iff];push_cast;have pk:(m:ℝ)*x 1≤(m:ℝ)*(R:ℝ):=mul_le_mul_of_nonneg_left q8 (by positivity)
   nlinarith
lemma ko{R m:ℕ}(hm:0 < m){E:Set b1}(hE:de R E){x:b1}(hx:x∈E):gC m x∈bF R m E:=by
 rw[b0];exact⟨k2 hm hE hx,⟨x,ly hm x,hx⟩⟩
def fG:Set b1:={x | x 0^2+x 1^2=1}
def bP:Set b1:=closedBall 0 1
lemma jJ:fG=sphere (0:b1) 1:=by
 ext x;rw[fG,mem_ofPred_eq,mem_sphere,dist_zero_right];constructor
 ·intro h;have w6:‖x‖ ^ 2=1:=by
   rw[EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two];exact h
  nlinarith[norm_nonneg x]
 ·intro h;calc
   x 0^2+x 1^2=‖x‖ ^ 2:=by rw[EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
   _=1:=by rw[h]; norm_num
lemma lq:frontier bP=fG:=by rw[bP,frontier_closedBall (0:b1) one_ne_zero,jJ]
lemma mC:de 1 fG:=by
 intro x hx i;rw[jJ,mem_sphere,dist_zero_right]at hx;simpa using (PiLp.norm_apply_le x i).trans_eq hx
def b5(positive:Bool)(x:ℝ):ℝ:=if positive then x else -x
def aI(positive:Bool)(z:ℤ):ℤ:=if positive then z else -z
lemma dO(positive:Bool):Function.Injective (aI positive):=by
 intro z w h;cases positive
 ·change -z = -w at h;omega
 ·exact h
def qR(q:Bool × Bool):Set b1:=
 {x | 0 ≤ b5 q.1 (x 0)∧0 ≤ b5 q.2 (x 1)}
def iN(q:Bool × Bool):Set b1:=fG ∩ qR q
def dt(m:ℕ)(q:Bool × Bool):Finset bX:=bF 1 m (iN q)
lemma df{m:ℕ}(hm:0 < m)(positive:Bool)
  {z w:ℤ} {x y:ℝ}
  (hz : ⌊(m:ℝ)*x⌋ = z) (hw : ⌊(m:ℝ)*y⌋ = w)
  (qj:b5 positive x ≤ b5 positive y):aI positive z≤aI positive w:=by
 cases positive
 ·change -x≤-y at qj;change -z≤-w;have hmul:(m:ℝ)*y≤(m:ℝ)*x:=mul_le_mul_of_nonneg_left (neg_le_neg_iff.mp qj) (by positivity)
  have hf:=Int.floor_mono hmul;omega
 ·change x≤y at qj;change z≤w;have hmul:(m:ℝ)*x≤(m:ℝ)*y:=mul_le_mul_of_nonneg_left qj (by positivity)
  simpa[hz,hw]using Int.floor_mono hmul
lemma hH{q:Bool × Bool}{x y:b1}(pO:x∈iN q)(rS:y∈iN q)(qj:b5 q.1 (x 0) ≤ b5 q.1 (y 0)):b5 q.2 (y 1) ≤ b5 q.2 (x 1):=by
 have qI:0 ≤ b5 q.1 (x 0):=pO.2.1;have q8:0 ≤ b5 q.2 (x 1):=pO.2.2;have sT:0 ≤ b5 q.1 (y 0):=rS.2.1;have sU:0 ≤ b5 q.2 (y 1):=rS.2.2;have u4:b5 q.1 (x 0)^2 ≤ b5 q.1 (y 0)^2:=(sq_le_sq₀ qI sT).2 qj;have oi:=pO.1;have qS:=rS.1;change x 0^2+x 1^2=1 at oi;change y 0^2+y 1^2=1 at qS;have ql:b5 q.1 (x 0)^2=x 0^2:=by cases q.1<;>simp[b5]
 have qm:b5 q.2 (x 1)^2=x 1^2:=by cases q.2<;>simp[b5]
 have qn:b5 q.1 (y 0)^2=y 0^2:=by cases q.1<;>simp[b5]
 have qo:b5 q.2 (y 1)^2=y 1^2:=by cases q.2<;>simp[b5]
 apply (sq_le_sq₀ sU q8).1;rw[qo,qm];rw[ql,qn]at u4;nlinarith
lemma i6{m:ℕ}(hm:0 < m)(q:Bool × Bool):InjOn (fun z:bX↦aI q.1 z.1-aI q.2 z.2) (dt m q):=by
 intro z hz w hw q7;obtain⟨x,nf,pO⟩:=(b0.mp hz).2;obtain⟨y,oj,rS⟩:=(b0.mp hw).2;have pl:=(aZ hm).1 nf;have pn:=(aZ hm).1 oj;have qI : ⌊(m:ℝ)*x 0⌋ = z.1:=congrArg Prod.fst pl;have q8 : ⌊(m:ℝ)*x 1⌋ = z.2:=congrArg Prod.snd pl;have sT : ⌊(m:ℝ)*y 0⌋ = w.1:=congrArg Prod.fst pn;have sU : ⌊(m:ℝ)*y 1⌋ = w.2:=congrArg Prod.snd pn;change aI q.1 z.1-aI q.2 z.2=aI q.1 w.1-aI q.2 w.2 at q7;rcases le_total (b5 q.1 (x 0)) (b5 q.1 (y 0)) with qj | uH
 ·have h0:=df hm q.1 qI sT qj;have po:=hH pO rS qj;have h1:=df hm q.2 sU q8 po;have sh:aI q.1 z.1=aI q.1 w.1:=by omega
  have si:aI q.2 z.2=aI q.2 w.2:=by omega
  apply Prod.ext
  ·exact dO q.1 sh
  ·exact dO q.2 si
 ·have h0:=df hm q.1 sT qI uH;have po:=hH rS pO uH;have h1:=df hm q.2 q8 sU po;have sh:aI q.1 z.1=aI q.1 w.1:=by omega
  have si:aI q.2 z.2=aI q.2 w.2:=by omega
  apply Prod.ext
  ·exact dO q.1 sh
  ·exact dO q.2 si
lemma k3{m:ℕ}(q:Bool × Bool):MapsTo (fun z:bX↦aI q.1 z.1-aI q.2 z.2) (dt m q) (Finset.Icc (-2*(m:ℤ)) (2*(m:ℤ))):=by
 intro z hz;have ng:=(b0.mp hz).1;rw[es,Finset.mem_product]at ng;have w7:=(Finset.mem_Icc.mp ng.1);have uI:=(Finset.mem_Icc.mp ng.2);apply Finset.mem_Icc.mpr;have w8 : -(m:ℤ)≤aI q.1 z.1∧aI q.1 z.1≤(m:ℤ):=by cases q.1<;>simp[aI]<;>omega
 have w9 : -(m:ℤ)≤aI q.2 z.2∧aI q.2 z.2≤(m:ℤ):=by cases q.2<;>simp[aI]<;>omega
 constructor
 ·change -2*(m:ℤ)≤aI q.1 z.1-aI q.2 z.2;omega
 ·change aI q.1 z.1-aI q.2 z.2≤2*(m:ℤ);omega
lemma kp{m:ℕ}(hm:0 < m)(q:Bool × Bool):(dt m q).card≤4*m+1:=by
 have hle:=Finset.card_le_card_of_injOn
  (fun z:bX↦aI q.1 z.1-aI q.2 z.2)
  (k3 (m:=m) q)
  (i6 hm q)
 rw[Int.card_Icc]at hle;norm_num at hle ⊢;omega
lemma i7:fG⊆⋃ q:Bool × Bool,iN q:=by
 intro x hx;by_cases qI:0≤x 0<;>by_cases q8:0≤x 1
 ·refine mem_iUnion.2 ⟨(true,true),⟨hx,?_⟩⟩;change 0≤x 0∧0≤x 1;exact⟨qI,q8⟩
 ·refine mem_iUnion.2 ⟨(true,false),⟨hx,?_⟩⟩;change 0≤x 0∧0≤-x 1;exact⟨qI,by linarith⟩
 ·refine mem_iUnion.2 ⟨(false,true),⟨hx,?_⟩⟩;change 0≤-x 0∧0≤x 1;exact⟨by linarith,q8⟩
 ·refine mem_iUnion.2 ⟨(false,false),⟨hx,?_⟩⟩;change 0≤-x 0∧0≤-x 1;constructor<;>linarith
lemma iO(m:ℕ):bF 1 m fG⊆(Finset.univ:Finset (Bool × Bool)).biUnion (dt m):=by
 intro z hz;obtain⟨x,nf,oi⟩:=(b0.mp hz).2;obtain⟨q,ve⟩:=mem_iUnion.mp (i7 oi);rw[Finset.mem_biUnion];exact⟨q,Finset.mem_univ q,b0.mpr
  ⟨(b0.mp hz).1,⟨x,nf,ve⟩⟩⟩
lemma hJ{m:ℕ}(hm:0 < m):bl 1 m fG≤20*m:=by
 unfold bl;calc
  (bF 1 m fG).card≤((Finset.univ:Finset (Bool × Bool)).biUnion (dt m)).card:=Finset.card_le_card (iO m)
  _≤∑ q∈(Finset.univ:Finset (Bool × Bool)),(dt m q).card:=Finset.card_biUnion_le
  _≤∑ _q∈(Finset.univ:Finset (Bool × Bool)),(4*m+1):=by exact Finset.sum_le_sum fun q _↦kp hm q
  _=4*(4*m+1):=by norm_num
  _≤20*m:=by omega
lemma fH{m:ℕ}(hm:0 < m):bl 1 m (frontier bP)≤20*m:=by
 rw[lq];exact hJ hm
def al:ℝ:=Real.sqrt Real.pi/2
lemma nh:0 < al:=by
 unfold al;positivity
lemma jm:al<1:=by
 unfold al;have rT:Real.sqrt Real.pi<2:=(sqrt_lt' (by norm_num)).2 (by norm_num[pi_lt_four])
 linarith
lemma jn:0≤al:=nh.le
def ao:Set b1:=
 {x | |x 0|≤al∧|x 1|≤al}
lemma hO:IsClosed ao:=by
 unfold ao;exact(isClosed_le ((PiLp.continuous_apply 2 (fun _:Fin 2↦ℝ) 0).abs) continuous_const).inter
  (isClosed_le ((PiLp.continuous_apply 2 (fun _:Fin 2↦ℝ) 1).abs)
   continuous_const)
lemma gQ:de 1 ao:=by
 intro x hx i;fin_cases i
 ·simpa using hx.1.trans jm.le
 ·simpa using hx.2.trans jm.le
def cX(mm positive:Bool):Set b1:=if mm then
  {x | x 0=(if positive then al else -al)∧|x 1|≤al}
 else
  {x | x 1=(if positive then al else -al)∧|x 0|≤al}
lemma gD:frontier ao⊆⋃ q:Bool × Bool,cX q.1 q.2:=by
 intro x hx;have qr:x∈ao:=hO.frontier_subset hx;have t4:x ∉ interior ao:=hx.2;have u5 : |x 0| = al ∨ |x 1| = al:=by
  by_contra h
  push Not at h
  have qI : |x 0| < al:=lt_of_le_of_ne qr.1 h.1
  have q8 : |x 1| < al:=lt_of_le_of_ne qr.2 h.2
  have hr:0 < min (al - |x 0|) (al - |x 1|):=by simp[sub_pos.mpr qI,sub_pos.mpr q8]
  apply t4;rw[mem_interior_iff_mem_nhds];refine Filter.mem_of_superset (Metric.ball_mem_nhds x hr) ?_;intro y hy;rw[mem_ball]at hy;have k4 (i:Fin 2) : |y i-x i| < min (al - |x 0|) (al - |x 1|):=by
   have mj:=PiLp.norm_apply_le (y-x) i;have o3:‖y-x‖ < min (al - |x 0|) (al - |x 1|):=by simpa[dist_eq_norm]using hy
   exact lt_of_le_of_lt (by simpa using mj) o3
  constructor
  ·have sj:=abs_add_le (y 0-x 0) (x 0);have sT : |y 0|≤|y 0-x 0| + |x 0|:=by simpa only[sub_add_cancel]using sj
   have hsum : |y 0-x 0| + |x 0| < al:=by
    have hc:=k4 0;have u6:=min_le_left (al - |x 0|)
     (al - |x 1|)
    linarith
   exact(sT.trans_lt hsum).le
  ·have sj:=abs_add_le (y 1-x 1) (x 1);have sU : |y 1|≤|y 1-x 1| + |x 1|:=by simpa only[sub_add_cancel]using sj
   have hsum : |y 1-x 1| + |x 1| < al:=by
    have hc:=k4 1;have u6:=min_le_right (al - |x 0|)
     (al - |x 1|)
    linarith
   exact(sU.trans_lt hsum).le
 rcases u5 with h0 | h1
 ·rcases(abs_eq jn).1 h0 with hp | hn
  ·exact mem_iUnion.2 ⟨(true,true),by simp[cX,hp,qr.2]⟩
  ·exact mem_iUnion.2 ⟨(true,false),by simp[cX,hn,qr.2]⟩
 ·rcases(abs_eq jn).1 h1 with hp | hn
  ·exact mem_iUnion.2 ⟨(false,true),by simp[cX,hp,qr.1]⟩
  ·exact mem_iUnion.2 ⟨(false,false),by simp[cX,hn,qr.1]⟩
def eV(m:ℕ)(mm positive:Bool):Finset bX:=bF 1 m (cX mm positive)
def dQ(mm:Bool)(z:bX):ℤ:=if mm then z.2 else z.1
lemma jc{m:ℕ}(hm:0 < m)(mm positive:Bool):InjOn (dQ mm) (eV m mm positive):=by
 intro z hz w hw qT;obtain⟨x,nf,nR⟩:=(b0.mp hz).2;obtain⟨y,oj,oU⟩:=(b0.mp hw).2;have pl:=(aZ hm).1 nf;have pn:=(aZ hm).1 oj;cases mm
 ·have om:z.2=w.2:=by
   have vf : ⌊(m:ℝ)*x 1⌋ = z.2:=congrArg Prod.snd pl;have vg : ⌊(m:ℝ)*y 1⌋ = w.2:=congrArg Prod.snd pn;simp only[cX,Bool.false_eq_true,if_false,mem_ofPred_eq]at nR oU;rw[nR.1]at vf;rw[oU.1]at vg;omega
  apply Prod.ext
  ·simpa[dQ]using qT
  ·exact om
 ·have om:z.1=w.1:=by
   have uI : ⌊(m:ℝ)*x 0⌋ = z.1:=congrArg Prod.fst pl;have vh : ⌊(m:ℝ)*y 0⌋ = w.1:=congrArg Prod.fst pn;simp only[cX,if_true,mem_ofPred_eq]at nR oU;rw[nR.1]at uI;rw[oU.1]at vh;omega
  apply Prod.ext
  ·exact om
  ·simpa[dQ]using qT
lemma l6{m:ℕ}(mm positive:Bool):MapsTo (dQ mm) (eV m mm positive) (Finset.Icc (-(m:ℤ)) (m:ℤ)):=by
 intro z hz;have ng:=(b0.mp hz).1;rw[es,Finset.mem_product]at ng;cases mm
 ·simpa[dQ,f5]using ng.1
 ·simpa[dQ,f5]using ng.2
lemma lM{m:ℕ}(hm:0 < m)(mm positive:Bool):(eV m mm positive).card≤2*m+1:=by
 have hle:=Finset.card_le_card_of_injOn (dQ mm)
  (l6 (m:=m) mm positive)
  (jc hm mm positive)
 rw[Int.card_Icc]at hle;norm_num at hle ⊢;omega
lemma gW(m:ℕ):bF 1 m (frontier ao)⊆(Finset.univ:Finset (Bool × Bool)).biUnion (fun q↦eV m q.1 q.2):=by
 intro z hz;obtain⟨x,nf,pP⟩:=(b0.mp hz).2;obtain⟨q,nR⟩:=mem_iUnion.mp
  (gD pP)
 rw[Finset.mem_biUnion];exact⟨q,Finset.mem_univ q,b0.mpr
  ⟨(b0.mp hz).1,⟨x,nf,nR⟩⟩⟩
lemma eH{m:ℕ}(hm:0 < m):bl 1 m (frontier ao)≤12*m:=by
 unfold bl;calc
  (bF 1 m (frontier ao)).card≤((Finset.univ:Finset (Bool × Bool)).biUnion (fun q↦eV m q.1 q.2)).card:=Finset.card_le_card (gW m)
  _≤∑ q∈(Finset.univ:Finset (Bool × Bool)),(eV m q.1 q.2).card:=Finset.card_biUnion_le
  _≤∑ _q∈(Finset.univ:Finset (Bool × Bool)),(2*m+1):=by exact Finset.sum_le_sum fun q _↦lM hm q.1 q.2
  _=4*(2*m+1):=by norm_num
  _≤12*m:=by omega
def d0:b1:=WithLp.toLp 2 (fun _↦(1/2:ℝ))
def aE(x:b1):b1:=d0+(1/4:ℝ)•x
lemma lN(x:b1)(i:Fin 2):aE x i=1/2+(1/4:ℝ)*x i:=rfl
lemma bQ{E:Set b1}(hE:de 1 E):aE '' E⊆aA.bk:=by
 rintro y ⟨x,hx,rfl⟩ i;have hi:=abs_le.mp (hE hx i);norm_num at hi;constructor
 ·rw[lN];linarith
 ·rw[lN];linarith
lemma c6:aE '' bP⊆aA.bk:=by
 apply bQ;intro x hx i;have mj:‖x‖≤1:=by simpa[bP]using hx
 simpa using (PiLp.norm_apply_le x i).trans mj
lemma bK:aE '' ao⊆aA.bk:=bQ gQ
def gj:b1 ≃ₜ b1:=(Homeomorph.smulOfNeZero (1/4:ℝ) (by norm_num)).trans (Homeomorph.addLeft d0)
lemma o7:volume bP=ENNReal.ofReal Real.pi:=by
 rw[bP,EuclideanSpace.volume_closedBall_fin_two];norm_num
lemma iP:ao=(@WithLp.ofLp 2 (Fin 2→ℝ)) ⁻¹' Icc (fun _↦-al) (fun _↦al):=by
 ext x;simp only[ao,mem_ofPred_eq,mem_preimage,mem_Icc,Pi.le_def];constructor
 ·intro hx;constructor
  ·intro i;fin_cases i
   ·exact(abs_le.mp hx.1).1
   ·exact(abs_le.mp hx.2).1
  ·intro i;fin_cases i
   ·exact(abs_le.mp hx.1).2
   ·exact(abs_le.mp hx.2).2
 ·intro hx;constructor
  ·exact abs_le.2 ⟨hx.1 0,hx.2 0⟩
  ·exact abs_le.2 ⟨hx.1 1,hx.2 1⟩
lemma m5:volume ao=ENNReal.ofReal Real.pi:=by
 rw[iP,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,volume_Icc_pi];simp only[Fin.prod_univ_two];have qO:al - -al=Real.sqrt Real.pi:=by
  rw[al];ring
 rw[qO,←pow_two,←ENNReal.ofReal_pow (sqrt_nonneg _),sq_sqrt pi_nonneg]
lemma i8(E:Set b1):aE '' E=(fun y↦d0+y) '' ((1/4:ℝ)•E):=by
 ext y;constructor
 ·rintro⟨x,hx,rfl⟩;exact⟨(1/4:ℝ)•x,⟨x,hx,rfl⟩,rfl⟩
 ·rintro⟨z,⟨x,hx,rfl⟩,rfl⟩;exact⟨x,hx,rfl⟩
lemma iw(E:Set b1):volume (aE '' E)=ENNReal.ofReal ((1/4:ℝ)^2)*volume E:=by
 rw[i8];have m6 (S:Set b1):volume ((fun y↦d0+y) '' S)=volume S:=by
  rw[show (fun y↦d0+y) '' S=(fun y↦-d0+y) ⁻¹' S by ext y; simp]
  exact measure_preimage_add volume (-d0) S
 rw[m6];simp
lemma gk:volume (aE '' bP)=ENNReal.ofReal ((1/4:ℝ)^2*Real.pi):=by rw[iw,o7,←ENNReal.ofReal_mul (by positivity)]
lemma eJ:volume (aE '' ao)=ENNReal.ofReal ((1/4:ℝ)^2*Real.pi):=by rw[iw,m5,←ENNReal.ofReal_mul (by positivity)]
lemma eR(E:Set b1):frontier (aE '' E)=aE '' frontier E:=by
 change frontier (gj '' E)=gj '' frontier E;exact(gj.image_frontier E).symm
lemma jK(n:ℕ)(x:b1):gC (4*n) (aE x)=(((2*n:ℕ):ℤ)+(gC n x).1,((2*n:ℕ):ℤ)+(gC n x).2):=by
 apply Prod.ext
 ·change ⌊((4*n:ℕ):ℝ)*(1/2+(1/4:ℝ)*x 0)⌋ = ((2*n:ℕ):ℤ) + ⌊(n:ℝ)*x 0⌋;convert Int.floor_natCast_add (2*n) ((n:ℝ)*x 0) using 1
  push_cast;ring_nf
 ·change ⌊((4*n:ℕ):ℝ)*(1/2+(1/4:ℝ)*x 1)⌋ = ((2*n:ℕ):ℤ) + ⌊(n:ℝ)*x 1⌋;convert Int.floor_natCast_add (2*n) ((n:ℝ)*x 1) using 1
  push_cast;ring_nf
def dJ(n:ℕ)(z:bX):bX:=(z.1-((2*n:ℕ):ℤ),z.2-((2*n:ℕ):ℤ))
lemma jv(n:ℕ):Function.Injective (dJ n):=by
 intro z w h;apply Prod.ext
 ·have:=congrArg Prod.fst h;change z.1-((2*n:ℕ):ℤ)=w.1-((2*n:ℕ):ℤ) at this;omega
 ·have:=congrArg Prod.snd h;change z.2-((2*n:ℕ):ℤ)=w.2-((2*n:ℕ):ℤ) at this;omega
lemma k5(n:ℕ)(x:b1):dJ n (gC (4*n) (aE x))=gC n x:=by
 rw[jK];apply Prod.ext<;>simp[dJ]
lemma kq{R n:ℕ}(hn:0 < n){E:Set b1}(kL:de R (frontier E)):MapsTo (dJ n) (bF 1 (4*n) (frontier (aE '' E))) (bF R n (frontier E)):=by
 intro z hz;obtain⟨y,oj,q9⟩:=(b0.mp hz).2;rw[eR]at q9;obtain⟨x,ro,rfl⟩:=q9;have t5:=(aZ (Nat.mul_pos (by norm_num) hn)).1 oj
 have rU:=ko hn kL ro;rw[←k5 n x,t5]at rU;exact rU
lemma dg{R n:ℕ}(hn:0 < n)
  {E:Set b1} (kL:de R (frontier E)):bl 1 (4*n) (frontier (aE '' E)) ≤ bl R n (frontier E):=by
 unfold bl;exact Finset.card_le_card_of_injOn (dJ n)
  (kq hn kL)
  (jv n).injOn
lemma g6:de 1 (frontier bP):=by
 rw[lq];exact mC
lemma et:de 1 (frontier ao):=by
 intro x hx i;exact gQ (hO.frontier_subset hx) i
lemma gE{n:ℕ}(hn:0 < n):bl 1 (4*n) (frontier (aE '' bP))≤20*n:=(dg hn g6).trans (fH hn)
lemma fl{n:ℕ}(hn:0 < n):bl 1 (4*n) (frontier (aE '' ao))≤12*n:=(dg hn et).trans (eH hn)
def cy{m:ℕ}(c:a1.bO 2 m):bX:=(((c 0).val:ℕ),((c 1).val:ℕ))
noncomputable def aP(m:ℕ)(E:Set b1):Finset (a1.bO 2 m):=by
 classical
 exact Finset.univ.filter fun c↦(cD m (cy c) ∩ frontier E).Nonempty
lemma iQ{m:ℕ}:Function.Injective (@cy m):=by
 intro c d h;funext i;fin_cases i
 ·have h0:=congrArg Prod.fst h;change ((c 0).val:ℤ)=((d 0).val:ℤ) at h0;exact Fin.ext (by exact_mod_cast h0)
 ·have h1:=congrArg Prod.snd h;change ((c 1).val:ℤ)=((d 1).val:ℤ) at h1;exact Fin.ext (by exact_mod_cast h1)
lemma fA{m:ℕ}:MapsTo (@cy m) (↑(aP m E):Set (a1.bO 2 m)) (↑(bF 1 m (frontier E)):Set bX):=by
 classical
 intro c hc;change c∈aP m E at hc;rw[aP,Finset.mem_filter]at hc;apply b0.mpr;constructor
 ·rw[es,Finset.mem_product];constructor
  ·rw[f5,Finset.mem_Icc]
   ·constructor
    ·unfold cy;exact(neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
    ·simp[cy]
  ·rw[f5,Finset.mem_Icc];constructor
   ·unfold cy;exact(neg_nonpos.mpr (Int.natCast_nonneg _)).trans (Int.natCast_nonneg _)
   ·simp[cy]
 ·exact hc.2
lemma eX(m:ℕ)(E:Set b1):(aP m E).card ≤ bl 1 m (frontier E):=by
 unfold bl;exact Finset.card_le_card_of_injOn cy
  fA iQ.injOn
lemma e3{n:ℕ}(hn:0 < n):(aP (4*n) (aE '' bP)).card≤20*n:=(eX _ _).trans (gE hn)
lemma dy
  {n:ℕ} (hn:0 < n):(aP (4*n) (aE '' ao)).card≤12*n:=(eX _ _).trans (fl hn)
def bV(m:ℕ)(c:a1.bO 2 m):Set b1:=
 {x | ∀ i,(((c i).val:ℝ)-1)/(m:ℝ)≤x i∧x i<(((c i).val:ℝ)+2)/(m:ℝ)}
lemma kr{m:ℕ}(hm:0 < m)(c:a1.bO 2 m):(bV m c).Nonempty:=by
 let x:b1:=WithLp.toLp 2 fun i↦((c i).val:ℝ)/(m:ℝ)
 refine⟨x,?_⟩;intro i;change (((c i).val:ℝ)-1)/(m:ℝ)≤((c i).val:ℝ)/(m:ℝ)∧((c i).val:ℝ)/(m:ℝ)<(((c i).val:ℝ)+2)/(m:ℝ);have kK:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 constructor
 ·exact(div_le_div_iff_of_pos_right kK).2 (by norm_num)
 ·exact(div_lt_div_iff_of_pos_right kK).2 (by norm_num)
lemma l7(m:ℕ)(c:a1.bO 2 m):Convex ℝ (bV m c):=by
 intro x hx y hy a b ha hb hab i;change ∀ i,(((c i).val:ℝ)-1)/(m:ℝ)≤x i∧x i<(((c i).val:ℝ)+2)/(m:ℝ) at hx;change ∀ i,(((c i).val:ℝ)-1)/(m:ℝ)≤y i∧y i<(((c i).val:ℝ)+2)/(m:ℝ) at hy;change (((c i).val:ℝ)-1)/(m:ℝ)≤(a•x+b•y:b1) i∧(a•x+b•y:b1) i<(((c i).val:ℝ)+2)/(m:ℝ);simp only[PiLp.add_apply,PiLp.smul_apply,smul_eq_mul];constructor
 ·calc
   (((c i).val:ℝ)-1)/(m:ℝ)=a*((((c i).val:ℝ)-1)/(m:ℝ))+b*((((c i).val:ℝ)-1)/(m:ℝ)):=by rw[←add_mul,hab,one_mul]
   _≤a*x i+b*y i:=add_le_add
    (mul_le_mul_of_nonneg_left (hx i).1 ha)
    (mul_le_mul_of_nonneg_left (hy i).1 hb)
 ·by_cases uJ:a=0
  ·have vi:b=1:=by linarith
   simpa[uJ,vi]using (hy i).2
  ·have vj:0 < a:=lt_of_le_of_ne ha (Ne.symm uJ);calc
    a*x i+b*y i < a*((((c i).val:ℝ)+2)/(m:ℝ))+b*((((c i).val:ℝ)+2)/(m:ℝ)):=add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i).2 vj) (mul_le_mul_of_nonneg_left (hy i).2.le hb)
    _=(((c i).val:ℝ)+2)/(m:ℝ):=by rw[←add_mul,hab,one_mul]
noncomputable def ch(m:ℕ)(E:Set b1):Finset (a1.bO 2 m):=by
 classical
 exact Finset.univ.filter fun c↦bV m c⊆E
noncomputable def cj(m:ℕ)(E:Set b1):Finset (a1.bO 2 m):=by
 classical
 exact Finset.univ.filter fun c↦(bV m c ∩ E).Nonempty
def cn{m:ℕ}(e:Fin m):Finset (Fin m):=Finset.univ.filter fun c↦c.val≤e.val+1∧e.val≤c.val+1
def fY{m:ℕ}(e:a1.bO 2 m):Finset (a1.bO 2 m):=Fintype.piFinset fun i↦cn (e i)
@[simp] lemma ix{m:ℕ}{c e:Fin m}:c∈cn e↔c.val≤e.val+1∧e.val≤c.val+1:=by simp[cn]
@[simp] lemma nF{m:ℕ}
  {c e:a1.bO 2 m}:c∈fY e↔∀ i,c i∈cn (e i):=by
 simp[fY]
lemma eK{m:ℕ}(e:Fin m):(cn e).card≤3:=by
 let f:Fin m ↪ ℕ:=⟨Fin.val,Fin.val_injective⟩
 have u7:MapsTo f (↑(cn e):Set (Fin m)) (↑(Finset.Icc (e.val-1) (e.val+1)):Set ℕ):=by
  intro c hc;change c∈cn e at hc;rw[ix]at hc;change f c∈Finset.Icc (e.val-1) (e.val+1);rw[Finset.mem_Icc];dsimp[f];omega
 calc
  (cn e).card≤(Finset.Icc (e.val-1) (e.val+1)).card:=Finset.card_le_card_of_injOn f u7 f.injective.injOn
  _≤3:=by simp; omega
lemma kM{m:ℕ}(e:a1.bO 2 m):(fY e).card≤3^2:=by
 rw[fY,Fintype.card_piFinset,Fin.prod_univ_two];exact Nat.mul_le_mul (eK (e 0))
  (eK (e 1))
lemma IsPreconnected.lO{S E:Set b1}(hS:IsPreconnected S)(sm:(S ∩ E).Nonempty)(pQ:(S ∩ Eᶜ).Nonempty):(S ∩ frontier E).Nonempty:=by
 by_contra kL;have oI:S⊆(frontier E)ᶜ:=by
  intro x hx vk;exact kL ⟨x,hx,vk⟩
 rw[compl_frontier_eq_union_interior]at oI;have pq:Disjoint (interior E) (interior Eᶜ):=by
  apply disjoint_left.2;intro x hx vl;have rl:x∈E:=interior_subset hx;have sn:x∈Eᶜ:=interior_subset vl;exact sn rl
 rcases hS.subset_or_subset isOpen_interior isOpen_interior pq oI with h | h
 ·obtain⟨x,u8,rl⟩:=pQ;have u9:x∈interior E:=h u8;exact rl (interior_subset u9)
 ·obtain⟨x,u8,rl⟩:=sm;have sn:x∈Eᶜ:=interior_subset (h u8);exact sn rl
lemma iR{m:ℕ}(hm:0 < m){x:b1}(hx:x∈aA.bk):∃ c:a1.bO 2 m,x∈cD m (cy c):=by
 have kK:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 have k4 (i:Fin 2):0≤⌊(m:ℝ)*x i⌋∧⌊(m:ℝ)*x i⌋ < (m:ℤ):=by
  constructor
  ·rw[Int.le_floor];simpa using mul_nonneg kK.le (hx i).1
  ·rw[Int.floor_lt];simpa using mul_lt_mul_of_pos_left (hx i).2 kK
 let c:a1.bO 2 m:=fun i↦⟨⌊(m:ℝ)*x i⌋.toNat,by
   have hi:=(k4 i).2;have t6:(0:ℤ)<(m:ℤ):=by exact_mod_cast hm
   have:=(Int.toNat_lt_toNat t6).2 hi;simpa using this⟩
 refine⟨c,?_⟩;rw[aZ hm];apply Prod.ext
 ·change ⌊(m:ℝ)*x 0⌋ = ((c 0).val:ℤ);simp only[c];exact(Int.toNat_of_nonneg (k4 0).1).symm
 ·change ⌊(m:ℝ)*x 1⌋ = ((c 1).val:ℤ);simp only[c];exact(Int.toNat_of_nonneg (k4 1).1).symm
lemma dU{m:ℕ}(hm:0 < m)(c:a1.bO 2 m):cD m (cy c)⊆bV m c:=by
 intro x hx i;have kK:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 have hi:=hx i;fin_cases i
 ·change ((c 0).val:ℝ)/(m:ℝ)≤x 0∧x 0<(((c 0).val:ℝ)+1)/(m:ℝ) at hi;change (((c 0).val:ℝ)-1)/(m:ℝ)≤x 0∧x 0<(((c 0).val:ℝ)+2)/(m:ℝ);constructor
  ·exact((div_le_div_iff_of_pos_right kK).2 (by norm_num)).trans hi.1
  ·exact hi.2.trans ((div_lt_div_iff_of_pos_right kK).2 (by norm_num))
 ·change ((c 1).val:ℝ)/(m:ℝ)≤x 1∧x 1<(((c 1).val:ℝ)+1)/(m:ℝ) at hi;change (((c 1).val:ℝ)-1)/(m:ℝ)≤x 1∧x 1<(((c 1).val:ℝ)+2)/(m:ℝ);constructor
  ·exact((div_le_div_iff_of_pos_right kK).2 (by norm_num)).trans hi.1
  ·exact hi.2.trans ((div_lt_div_iff_of_pos_right kK).2 (by norm_num))
lemma gX{m:ℕ}(hm:0 < m)
  {c e:a1.bO 2 m} {x:b1}
  (pO:x∈bV m c)
  (t7:x∈cD m (cy e)):c∈fY e:=by
 rw[nF];intro i;rw[ix];have kK:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 have hc:=pO i;have he:=t7 i;fin_cases i
 ·change (((c 0).val:ℝ)-1)/(m:ℝ)≤x 0∧x 0<(((c 0).val:ℝ)+2)/(m:ℝ) at hc;change ((e 0).val:ℝ)/(m:ℝ)≤x 0∧x 0<(((e 0).val:ℝ)+1)/(m:ℝ) at he;change (c 0).val≤(e 0).val+1∧(e 0).val≤(c 0).val+1;have ua:((c 0).val:ℝ)-1<((e 0).val:ℝ)+1:=(div_lt_div_iff_of_pos_right kK).1 (hc.1.trans_lt he.2);have ss:((e 0).val:ℝ)<((c 0).val:ℝ)+2:=(div_lt_div_iff_of_pos_right kK).1 (he.1.trans_lt hc.2);have vm:(c 0).val<(e 0).val+2:=by exact_mod_cast (by linarith:((c 0).val:ℝ)<((e 0).val:ℝ)+2)
  have sZ:(e 0).val<(c 0).val+2:=by exact_mod_cast ss
  omega
 ·change (((c 1).val:ℝ)-1)/(m:ℝ)≤x 1∧x 1<(((c 1).val:ℝ)+2)/(m:ℝ) at hc;change ((e 1).val:ℝ)/(m:ℝ)≤x 1∧x 1<(((e 1).val:ℝ)+1)/(m:ℝ) at he;change (c 1).val≤(e 1).val+1∧(e 1).val≤(c 1).val+1;have ua:((c 1).val:ℝ)-1<((e 1).val:ℝ)+1:=(div_lt_div_iff_of_pos_right kK).1 (hc.1.trans_lt he.2);have ss:((e 1).val:ℝ)<((c 1).val:ℝ)+2:=(div_lt_div_iff_of_pos_right kK).1 (he.1.trans_lt hc.2);have vm:(c 1).val<(e 1).val+2:=by exact_mod_cast (by linarith:((c 1).val:ℝ)<((e 1).val:ℝ)+2)
  have sZ:(e 1).val<(c 1).val+2:=by exact_mod_cast ss
  omega
noncomputable def dP{m:ℕ}(hm:0 < m)
  {E:Set b1}
  (kL:frontier E⊆aA.bk):a1.cx 2 m where
 lower:=ch m E
 upper:=cj m E
 boundary:=aP m E
 near:=fY
 nd:=by
  classical
  intro c hc;rw[ch,Finset.mem_filter]at hc;rw[cj,Finset.mem_filter];refine⟨Finset.mem_univ c,?_⟩;obtain⟨x,hx⟩:=kr hm c;exact⟨x,hx,hc.2 hx⟩
 ho:=by
  classical
  intro c hc;rw[Finset.mem_sdiff]at hc;rw[cj,Finset.mem_filter]at hc;have qa : ¬ bV m c⊆E:=by
   intro oI;apply hc.2;rw[ch,Finset.mem_filter];exact⟨Finset.mem_univ c,oI⟩
  obtain⟨x,pO,rl⟩:=hc.1.2;have pQ:(bV m c ∩ Eᶜ).Nonempty:=by
   rw[not_subset]at qa;obtain⟨y,rS,su⟩:=qa;exact⟨y,rS,su⟩
  have sm:(bV m c ∩ E).Nonempty:=⟨x,pO,rl⟩;obtain⟨b,vn,qb⟩:=aj.IsPreconnected.lO (l7 m c).isPreconnected sm pQ;obtain⟨e,uK⟩:=iR hm (kL qb);rw[Finset.mem_biUnion];refine⟨e,?_,gX hm vn uK⟩;rw[aP,Finset.mem_filter];exact⟨Finset.mem_univ e,⟨b,uK,qb⟩⟩
 nB:=by
  intro e _;exact kM e
lemma bG:frontier (aE '' bP)⊆aA.bk:=by
 rw[eR];exact bQ g6
lemma bw:frontier (aE '' ao)⊆aA.bk:=by
 rw[eR];exact bQ et
noncomputable def d1(m:ℕ)(hm:0 < m):a1.cx 2 m:=dP hm bG
noncomputable def bY(m:ℕ)(hm:0 < m):a1.cx 2 m:=dP hm bw
@[simp] lemma iS(m:ℕ)(hm:0 < m):(d1 m hm).boundary=aP m (aE '' bP):=rfl
@[simp] lemma gd(m:ℕ)(hm:0 < m):(bY m hm).boundary=aP m (aE '' ao):=rfl
def c7(y:a1.Point 2):b1:=WithLp.toLp 2 y
lemma i9{m q:ℕ}(hm:0 < m)(hq:0 < q)(p:a1.b8 2 m q)(i:Fin 2):((a1.bz p i).val:ℝ)/(m:ℝ)≤a1.bS p i∧a1.bS p i<(((a1.bz p i).val:ℝ)+1)/(m:ℝ):=by
 have kK:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 have t3:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq
 have t8:(0:ℝ)<(m:ℝ)*(q:ℝ):=mul_pos kK t3;simp only[a1.bz,a1.bS,finProdFinEquiv,Equiv.coe_fn_mk];change ((p i).1.val:ℝ)/(m:ℝ)≤(((p i).2.val+q*(p i).1.val:ℕ):ℝ)/((m:ℝ)*(q:ℝ))∧(((p i).2.val+q*(p i).1.val:ℕ):ℝ)/((m:ℝ)*(q:ℝ))<(((p i).1.val:ℝ)+1)/(m:ℝ);have t9:(0:ℝ)≤((p i).2.val:ℝ):=by positivity
 have wa:((p i).2.val:ℝ)<(q:ℝ):=by exact_mod_cast (p i).2.isLt
 constructor
 ·apply (div_le_div_iff₀ kK t8).2;push_cast;nlinarith
 ·apply (div_lt_div_iff₀ t8 kK).2;push_cast;nlinarith
lemma d2{m q:ℕ}(hm:0 < m)(hq:0 < q)(p:a1.b8 2 m q)(y:a1.Point 2)(hy:∀ i,|y i-a1.bS p i|≤1/(m:ℝ)):c7 y∈bV m (a1.bz p):=by
 intro i;change
  (((a1.bz p i).val:ℝ)-1)/(m:ℝ)≤y i∧y i<(((a1.bz p i).val:ℝ)+2)/(m:ℝ)
 have kK:(0:ℝ)<(m:ℝ):=by exact_mod_cast hm
 obtain⟨uL,uM⟩:=i9 hm hq p i;obtain⟨uN,uO⟩:=abs_le.mp (hy i);constructor
 ·have ta:(((a1.bz p i).val:ℝ)-1)/(m:ℝ)=((a1.bz p i).val:ℝ)/(m:ℝ)-1/(m:ℝ):=by ring
  rw[ta];linarith
 ·have ta:(((a1.bz p i).val:ℝ)+2)/(m:ℝ)=((((a1.bz p i).val:ℝ)+1)/(m:ℝ))+1/(m:ℝ):=by ring
  rw[ta];linarith
lemma dV{m q:ℕ}(hm:0 < m)(hq:0 < q){E:Set b1}(kL:frontier E⊆aA.bk)(p:a1.b8 2 m q)(hp:a1.bz p∈(dP hm kL).lower)(y:a1.Point 2)(hy:∀ i,|y i-a1.bS p i|≤1/(m:ℝ)):c7 y∈E:=by
 classical
 change a1.bz p∈ch m E at hp;rw[ch,Finset.mem_filter]at hp;exact hp.2 (d2 hm hq p y hy)
lemma dW{m q:ℕ}(hm:0 < m)(hq:0 < q){E:Set b1}(kL:frontier E⊆aA.bk)(p:a1.b8 2 m q)(y:a1.Point 2)(su:c7 y∈E)(hy:∀ i,|y i-a1.bS p i|≤1/(m:ℝ)):a1.bz p∈(dP hm kL).upper:=by
 classical
 change a1.bz p∈cj m E;rw[cj,Finset.mem_filter];exact⟨Finset.mem_univ _,c7 y,d2 hm hq p y hy,su⟩
def cr{m:ℕ}(cells:Finset (a1.bO 2 m)):Set b1:=⋃ c∈cells,cD m (cy c)
lemma fP{m:ℕ}(hm:0 < m)(cells:Finset (a1.bO 2 m)):volume (cr cells)=(cells.card:ENNReal)*ENNReal.ofReal (1/(m:ℝ)^2):=by
 classical
 have pq:(↑cells:Set (a1.bO 2 m)).PairwiseDisjoint fun c↦cD m (cy c):=by
  intro c hc d hd vo;exact mX hm fun h↦vo (iQ h)
 rw[cr,measure_biUnion_finset pq
  (fun b _↦lx m (cy b))]
 simp only[nE hm];simp
lemma ei{m:ℕ}(hm:0 < m)(cells:Finset (a1.bO 2 m)):(volume (cr cells)).toReal=(cells.card:ℝ)/(m:ℝ)^2:=by
 rw[fP hm,ENNReal.toReal_mul];have rp:(0:ℝ)≤1/(m:ℝ)^2:=by positivity
 rw[ENNReal.toReal_ofReal rp];have n9:((cells.card:ENNReal).toReal)=(cells.card:ℝ):=by norm_num
 rw[n9];ring
lemma fe{m:ℕ}(hm:0 < m)(E:Set b1):cr (ch m E)⊆E:=by
 classical
 intro x hx;rw[cr,Set.mem_iUnion]at hx;obtain⟨c,hx⟩:=hx;rw[Set.mem_iUnion]at hx;obtain⟨hc,pO⟩:=hx;rw[ch,Finset.mem_filter]at hc;exact hc.2 (dU hm c pO)
lemma ff{m:ℕ}(hm:0 < m)
  {E:Set b1} (hE:E⊆aA.bk):E⊆cr (cj m E):=by
 classical
 intro x rl;obtain⟨c,pO⟩:=iR hm (hE rl);rw[cr,Set.mem_iUnion];refine⟨c,?_⟩;rw[Set.mem_iUnion];refine⟨?_,pO⟩;rw[cj,Finset.mem_filter];exact⟨Finset.mem_univ c,x,dU hm c pO,rl⟩
lemma dh{m:ℕ}(hm:0 < m)
  {E:Set b1} (tb:volume E ≠ ⊤):((ch m E).card:ℝ)/(m:ℝ)^2≤(volume E).toReal:=by
 rw[←ei hm];exact ENNReal.toReal_mono tb
  (measure_mono (fe hm E))
lemma di{m:ℕ}(hm:0 < m)
  {E:Set b1} (hE:E⊆aA.bk):(volume E).toReal≤((cj m E).card:ℝ)/(m:ℝ)^2:=by
 rw[←ei hm];apply ENNReal.toReal_mono
 ·rw[fP hm];exact ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top
 ·exact measure_mono (ff hm hE)
lemma eL:(volume (aE '' bP)).toReal=Real.pi/16:=by
 rw[gk,ENNReal.toReal_ofReal (by positivity)]
 ring
lemma dz:(volume (aE '' ao)).toReal=Real.pi/16:=by
 rw[eJ,ENNReal.toReal_ofReal (by positivity)]
 ring
lemma gF(m:ℕ)(hm:0 < m):(((d1 m hm).lower.card:ℝ)/(m:ℝ)^2)≤Real.pi/16:=by
 change ((ch m (aE '' bP)).card:ℝ)/(m:ℝ)^2≤Real.pi/16;rw[←eL];apply dh hm;rw[gk];exact ENNReal.ofReal_ne_top
lemma gG(m:ℕ)(hm:0 < m):Real.pi/16≤((d1 m hm).upper.card:ℝ)/(m:ℝ)^2:=by
 change Real.pi/16≤((cj m (aE '' bP)).card:ℝ)/(m:ℝ)^2;rw[←eL];exact di hm
  c6
lemma fm(m:ℕ)(hm:0 < m):(((bY m hm).lower.card:ℝ)/(m:ℝ)^2)≤Real.pi/16:=by
 change ((ch m (aE '' ao)).card:ℝ)/(m:ℝ)^2≤Real.pi/16;rw[←dz];apply dh hm;rw[eJ];exact ENNReal.ofReal_ne_top
lemma fp(m:ℕ)(hm:0 < m):Real.pi/16≤((bY m hm).upper.card:ℝ)/(m:ℝ)^2:=by
 change Real.pi/16≤((cj m (aE '' ao)).card:ℝ)/(m:ℝ)^2;rw[←dz];exact di hm
  bK
lemma fB{m:ℕ}(hm:625 ≤ m):((5*m:ℕ):ℝ)≤(m:ℝ)^((2:ℝ)-3/4):=by
 have rV:(0:ℝ)<(m:ℝ):=by positivity
 have qU:(625:ℝ)≤(m:ℝ):=by exact_mod_cast hm
 have ub:(625:ℝ)^(1/4:ℝ)=5:=by
  convert pow_rpow_inv_natCast (x:=(5:ℝ)) (n:=4)
   (by positivity) (by norm_num) using 1
  norm_num
 have tc:(5:ℝ)≤(m:ℝ)^(1/4:ℝ):=by
  rw[←ub];exact rpow_le_rpow (by norm_num) qU (by norm_num)
 have qV:(m:ℝ)^((2:ℝ)-3/4)=(m:ℝ)*(m:ℝ)^(1/4:ℝ):=by
  calc
   (m:ℝ)^((2:ℝ)-3/4)=(m:ℝ)^((1:ℝ)+1/4):=by norm_num
   _=(m:ℝ)^(1:ℝ)*(m:ℝ)^(1/4:ℝ):=rpow_add rV _ _
   _=(m:ℝ)*(m:ℝ)^(1/4:ℝ):=by rw[rpow_one]
 rw[qV];push_cast;simpa[mul_comm]using mul_le_mul_of_nonneg_left tc rV.le
lemma cM
  {n:ℕ} (hn:0 < n) (na:625≤4*n):((aP (4*n) (aE '' bP)).card:ℝ)≤((4*n:ℕ):ℝ)^((2:ℝ)-3/4):=by
 have n9:=e3 hn;have pR:((aP (4*n) (aE '' bP)).card:ℝ)≤((5*(4*n):ℕ):ℝ):=by exact_mod_cast (n9.trans (by omega:20*n≤5*(4*n)))
 exact pR.trans (fB na)
lemma ct
  {n:ℕ} (hn:0 < n) (na:625≤4*n):((aP (4*n) (aE '' ao)).card:ℝ)≤((4*n:ℕ):ℝ)^((2:ℝ)-3/4):=by
 have n9:=dy hn;have pR:((aP (4*n) (aE '' ao)).card:ℝ)≤((5*(4*n):ℕ):ℝ):=by exact_mod_cast (n9.trans (by omega:12*n≤5*(4*n)))
 exact pR.trans (fB na)
lemma dA
  {n:ℕ} (hn:0 < n) (na:625≤4*n):a1.cC
   (d1 (4*n) (Nat.mul_pos (by norm_num) hn))
   (3/4:ℝ):=by
 unfold a1.cC;rw[iS];exact cM
  hn na
lemma d3
  {n:ℕ} (hn:0 < n) (na:625≤4*n):a1.cC
   (bY (4*n) (Nat.mul_pos (by norm_num) hn))
   (3/4:ℝ):=by
 unfold a1.cC;rw[gd];exact ct
  hn na
end
end Erdos1124.aj
end
section
open Set Function
namespace Erdos1124
noncomputable section
variable {V:Type*} [AddCommGroup V]
def iT(t:V):V ≃ V where
 toFun x:=t+x
 invFun x:=-t+x
 left_inv x:=by simp
 right_inv x:=by simp
@[simp] lemma gR(t x:V):(iT t).symm x = -t+x:=rfl
noncomputable def cN(e:Equidecomp V (Multiplicative V))(t:V):Equidecomp V (Multiplicative V) where
 toPartialEquiv:=((iT t).symm.transPartialEquiv e.toPartialEquiv).transEquiv (iT t)
 isDecompOn':=by
  refine⟨e.witness,?_⟩;intro x hx;have t7:(iT t).symm x∈e.source:=hx;obtain⟨g,hg,sb⟩:=e.isDecompOn _ t7;refine⟨g,hg,?_⟩;have sv:e (-t+x)=g.toAdd+(-t+x):=by
   rw[←ofAdd_toAdd g,ofAdd_smul]at sb;exact sb
  change t+e (-t+x)=g.toAdd+x;rw[sv];abel
@[simp] lemma kN(e:Equidecomp V (Multiplicative V))(t:V):(cN e t).source=(fun x↦t+x) '' e.source:=by
 ext x;simp only[cN,PartialEquiv.transEquiv_source,Equiv.transPartialEquiv_source,gR,mem_preimage,mem_image];constructor
 ·intro hx;exact⟨-t+x,hx,by abel⟩
 ·rintro⟨y,hy,rfl⟩;simpa only[neg_add_cancel_left]using hy
@[simp] lemma kO(e:Equidecomp V (Multiplicative V))(t:V):(cN e t).target=(fun x↦t+x) '' e.target:=by
 ext x;simp only[cN,PartialEquiv.transEquiv_target,Equiv.transPartialEquiv_target,gR,mem_preimage,mem_image];constructor
 ·intro hx;exact⟨-t+x,hx,by abel⟩
 ·rintro⟨y,hy,rfl⟩;simpa only[neg_add_cancel_left]using hy
variable [Module ℝ V]
def kP(c:ℝ)(hc:c ≠ 0):V ≃ V where
 toFun x:=c•x
 invFun x:=c⁻¹•x
 left_inv x:=inv_smul_smul₀ hc x
 right_inv x:=smul_inv_smul₀ hc x
@[simp] lemma jo(c:ℝ)(hc:c ≠ 0)(x:V):(kP c hc).symm x=c⁻¹•x:=rfl
def gS(c:ℝ)(hc:c ≠ 0):Multiplicative V ↪ Multiplicative V where
 toFun g:=Multiplicative.ofAdd (c•g.toAdd)
 inj' g h uP:=by
  change c•g.toAdd=c•h.toAdd at uP;apply (@Multiplicative.toAdd V).injective;exact(smul_right_injective V hc) uP
noncomputable def dR(e:Equidecomp V (Multiplicative V))(c:ℝ)(hc:c ≠ 0):Equidecomp V (Multiplicative V) where
 toPartialEquiv:=((kP c hc).symm.transPartialEquiv e.toPartialEquiv).transEquiv (kP c hc)
 isDecompOn':=by
  refine⟨e.witness.map (gS c hc),?_⟩;intro x hx;have t7:(kP c hc).symm x∈e.source:=hx;obtain⟨g,hg,sb⟩:=e.isDecompOn _ t7;have sv:e (c⁻¹•x)=g.toAdd+c⁻¹•x:=by
   rw[←ofAdd_toAdd g,ofAdd_smul]at sb;simpa[kP]using sb
  refine⟨gS c hc g,Finset.mem_map.mpr ⟨g,hg,rfl⟩,?_⟩;change c•e (c⁻¹•x)=c•g.toAdd+x;rw[sv,smul_add,smul_inv_smul₀ hc]
@[simp] lemma m7(e:Equidecomp V (Multiplicative V))(c:ℝ)(hc:c ≠ 0):(dR e c hc).source=(fun x↦c•x) '' e.source:=by
 ext x;simp only[dR,PartialEquiv.transEquiv_source,Equiv.transPartialEquiv_source,jo,mem_preimage,mem_image];constructor
 ·intro hx;exact⟨c⁻¹•x,hx,smul_inv_smul₀ hc x⟩
 ·rintro⟨y,hy,rfl⟩;simpa only[inv_smul_smul₀ hc]using hy
@[simp] lemma m8(e:Equidecomp V (Multiplicative V))(c:ℝ)(hc:c ≠ 0):(dR e c hc).target=(fun x↦c•x) '' e.target:=by
 ext x;simp only[dR,PartialEquiv.transEquiv_target,Equiv.transPartialEquiv_target,jo,mem_preimage,mem_image];constructor
 ·intro hx;exact⟨c⁻¹•x,hx,smul_inv_smul₀ hc x⟩
 ·rintro⟨y,hy,rfl⟩;simpa only[inv_smul_smul₀ hc]using hy
end
end Erdos1124
end
section
open Set
namespace Erdos1124.ni
noncomputable section
abbrev b1:=aj.b1
abbrev ax:=aA.ax (Fin 2)
def d4:Set b1:=(@WithLp.ofLp 2 (Fin 2→ℝ)) ⁻¹'
  Icc (fun _↦-(Real.sqrt Real.pi)/2) (fun _↦Real.sqrt Real.pi/2)
lemma cz:d4=aj.ao:=by
 ext x;change ((∀ i,-(Real.sqrt Real.pi)/2≤x i)∧∀ i,x i≤Real.sqrt Real.pi/2)↔|x 0|≤aj.al∧|x 1|≤aj.al
 simp only[aj.al,abs_le];rw[show -(Real.sqrt Real.pi/2) = -(Real.sqrt Real.pi)/2 by ring]
 constructor
 ·rintro⟨hl,hu⟩;exact⟨⟨hl 0,hu 0⟩,⟨hl 1,hu 1⟩⟩
 ·rintro⟨⟨vq,vr⟩,⟨vs,vt⟩⟩;constructor<;>intro i<;>fin_cases i
  ·exact vq
  ·exact vs
  ·exact vr
  ·exact vt
lemma gf:((@WithLp.ofLp 2 (Fin 2→ℝ)) ⁻¹' Icc (fun _↦-(Real.sqrt Real.pi*1)/2) (fun _↦Real.sqrt Real.pi*1/2):Set b1)=aj.ao:=by simpa[d4]using cz
lemma nb(E:Set b1):(fun y:b1↦(4:ℝ)•y) '' ((fun y:b1↦-aj.d0+y) '' (aj.aE '' E))=E:=by
 ext x;constructor
 ·rintro⟨y,⟨z,⟨w,hw,rfl⟩,rfl⟩,rfl⟩;simpa[aj.aE,smul_smul]using hw
 ·intro hx;refine⟨(1/4:ℝ)•x,?_,?_⟩
  ·refine⟨aj.aE x,⟨x,hx,rfl⟩,?_⟩;simp[aj.aE]
  ·simp[smul_smul]
lemma lz(e:Equidecomp ax (Multiplicative ax))(ln:e.source=aA.quotientMap '' (aj.aE '' aj.bP))(i3:e.target=aA.quotientMap '' (aj.aE '' aj.ao)):∃ e':Equidecomp b1 (Multiplicative b1),e'.source=aj.bP∧e'.target=d4:=by
 let lifted:Equidecomp b1 (Multiplicative b1):=aA.oe aj.c6 aj.bK e ln i3
 let centered:Equidecomp b1 (Multiplicative b1):=cN lifted (-aj.d0)
 let pT:Equidecomp b1 (Multiplicative b1):=dR centered 4 (by norm_num)
 refine⟨pT,?_,?_⟩
 ·change (dR centered 4 (by norm_num)).source=aj.bP
  rw[m7];change (fun y:b1↦(4:ℝ)•y) ''
   ((cN lifted (-aj.d0)).source)=aj.bP
  rw[kN];change (fun y:b1↦(4:ℝ)•y) ''
   ((fun y:b1↦-aj.d0+y) '' lifted.source)=aj.bP
  rw[show lifted.source=aj.aE '' aj.bP by rfl]
  exact nb aj.bP
 ·change (dR centered 4 (by norm_num)).target=d4
  rw[m8];change (fun y:b1↦(4:ℝ)•y) ''
   ((cN lifted (-aj.d0)).target)=d4
  rw[kO];change (fun y:b1↦(4:ℝ)•y) ''
   ((fun y:b1↦-aj.d0+y) '' lifted.target)=d4
  rw[show lifted.target=aj.aE '' aj.ao by rfl]
  rw[nb aj.ao,cz]
lemma iE(e:Equidecomp ax (Multiplicative ax))(ln:e.source=aA.quotientMap '' (aj.aE '' aj.bP))(i3:e.target=aA.quotientMap '' (aj.aE '' aj.ao)):∃ e':Equidecomp b1 (Multiplicative b1),e'.source=aj.bP∧e'.target=aj.ao:=by
 obtain⟨e',hs,ht⟩:=lz e ln i3;exact⟨e',hs,ht.trans cz⟩
end
end Erdos1124.ni
end
section
open Finset
namespace Erdos1124.c3
noncomputable section
abbrev b6(d:ℕ):=Fin d→ℤ
abbrev aw(d:ℕ):=Fin d→Fin 2
def bc{d:ℕ}(g:aw d):b6 d:=fun i↦((g i:ℕ):ℤ)
def bJ{d n:ℕ}(q:Fin d→Fin n):b6 d:=fun i↦((q i:ℕ):ℤ)
def fQ(d n:ℕ):aw d × (Fin d→Fin n) ≃ (Fin d→Fin (2*n)) where
 toFun p i:=finProdFinEquiv (p.1 i,p.2 i)
 invFun q:=(fun i↦(finProdFinEquiv.symm (q i)).1,fun i↦(finProdFinEquiv.symm (q i)).2)
 left_inv p:=by ext i<;>simp
 right_inv q:=by
  funext i;exact finProdFinEquiv.apply_symm_apply (q i)
@[simp] lemma l8{d n:ℕ}(g:aw d)(q:Fin d→Fin n):bJ (fQ d n (g,q))=n•bc g+bJ q:=by
 ext i;simp[bJ,fQ,bc,nsmul_eq_mul];ring
section pr
variable {d:ℕ} {X dj:Type*}
variable [AddAction (b6 d) X]
variable [Field dj] [CharZero dj]
def ks(f:X → dj)(n:ℕ)(x:X):dj:=∑ q:Fin d→Fin n,f (-bJ q +ᵥ x)
def b3(f:X → dj)(n:ℕ)(x:X):dj:=(((n:dj)^d)⁻¹)*ks (d:=d) f n x
omit [CharZero dj] in
@[simp] lemma rW(f:X → dj)(x:X):ks (d:=d) f 1 x=f x:=by
 have hz:bJ (fun _:Fin d↦(0:Fin 1))=0:=by
  ext i;simp[bJ]
 simp[ks,hz]
omit [CharZero dj] in
@[simp] lemma qJ(f:X → dj)(x:X):b3 (d:=d) f 1 x=f x:=by simp[b3]
omit [CharZero dj] in
lemma o8(f:X → dj)(n:ℕ)(x:X):ks (d:=d) f (2*n) x=∑ g:aw d,ks (d:=d) f n (-(n•bc g) +ᵥ x):=by
 rw[ks];calc
  (∑ q:Fin d→Fin (2*n),f (-bJ q +ᵥ x))=∑ p:aw d × (Fin d→Fin n),f (-bJ (fQ d n p) +ᵥ x):=by
      exact(Equiv.sum_comp (fQ d n)
       (fun q↦f (-bJ q +ᵥ x))).symm
  _=∑ g:aw d,∑ q:Fin d→Fin n,f (-bJ (fQ d n (g,q)) +ᵥ x):=by rw[Fintype.sum_prod_type]
  _=∑ g:aw d,ks f n (-(n•bc g) +ᵥ x):=by
   apply Fintype.sum_congr;intro g;rw[ks];apply Fintype.sum_congr;intro q;rw[l8];simp only[neg_add_rev,←vadd_assoc];congr 1
lemma mY(f:X → dj)(n:ℕ)(x:X):b3 (d:=d) f (2*n) x=(((2:dj)^d)⁻¹)*∑ g:aw d,b3 (d:=d) f n (-(n•bc g) +ᵥ x):=by
 rw[b3,o8 (d:=d)];simp_rw[b3];rw[←mul_sum];push_cast;rw[mul_pow,mul_inv_rev];ring
end pr
section pU
variable {d:ℕ} {X dj:Type*}
variable [AddAction (b6 d) X]
variable [Field dj] [CharZero dj]
def e4:dj:=((2:dj)^d)⁻¹
abbrev dS:=aw d→X → dj
def aR(φ:dS (d:=d) (X:=X) (dj:=dj))(x:X):dj:=∑ g:aw d,(φ g (-bc g +ᵥ x)-φ g x)
def mD(F:X → dj)(n:ℕ):dS (d:=d) (X:=X) (dj:=dj):=fun g x↦e4 (d:=d) (dj:=dj)*∑ m∈Finset.range n,F (-(m•bc g) +ᵥ x)
omit [CharZero dj] in
lemma nj(F:X → dj)(n:ℕ)(g:aw d)(x:X):(∑ m∈Finset.range n,F (-(m•bc g) +ᵥ (-bc g +ᵥ x)))-(∑ m∈Finset.range n,F (-(m•bc g) +ᵥ x))=F (-(n•bc g) +ᵥ x)-F x:=by
 rw[←sum_sub_distrib];convert sum_range_sub
  (fun m↦F (-(m•bc g) +ᵥ x)) n using 1
 ·apply sum_congr rfl;intro m hm;congr 1;simp only[←vadd_assoc];congr 1;rw[add_nsmul]
  abel_nf
  rfl
 ·simp
omit [CharZero dj] in
lemma mZ(F:X → dj)(n:ℕ)(x:X):aR (d:=d) (mD (d:=d) F n) x=e4 (d:=d) (dj:=dj)*∑ g:aw d,(F (-(n•bc g) +ᵥ x)-F x):=by
 rw[aR,mul_sum];apply Fintype.sum_congr;intro g;rw[mD,mD,←mul_sub,nj]
def d5(f:X → dj)(n:ℕ):dS (d:=d) (X:=X) (dj:=dj):=mD (d:=d) (b3 (d:=d) f n) n
lemma gY(f:X → dj)(n:ℕ)(x:X):aR (d:=d) (d5 (d:=d) f n) x+b3 (d:=d) f n x=b3 (d:=d) f (2*n) x:=by
 rw[d5,mZ (d:=d),mY (d:=d)];rw[sum_sub_distrib];simp only[sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul];change e4 (d:=d) (dj:=dj)*((∑ g:aw d,b3 (d:=d) f n (-(n•bc g) +ᵥ x))-(2^d:ℕ)*b3 (d:=d) f n x)+b3 (d:=d) f n x=e4 (d:=d) (dj:=dj)*∑ g:aw d,b3 (d:=d) f n (-(n•bc g) +ᵥ x);have td:(((2:dj)^d)) ≠ 0:=pow_ne_zero _ (by norm_num)
 have oV:e4 (d:=d) (dj:=dj)*(2:dj)^d=1:=by exact inv_mul_cancel₀ td
 push_cast;rw[mul_sub];rw[←mul_assoc,oV,one_mul];abel
def cP(f:X → dj)(m:ℕ):dS (d:=d) (X:=X) (dj:=dj):=fun g x↦∑ q∈Finset.range m,d5 (d:=d) f (2^q) g x
omit [CharZero dj] in
lemma k6(f:X → dj)(m:ℕ)(x:X):aR (d:=d) (cP (d:=d) f m) x=∑ q∈Finset.range m,aR (d:=d) (d5 (d:=d) f (2^q)) x:=by
 simp only[aR,cP];simp_rw[←sum_sub_distrib];rw[sum_comm]
lemma iU(f:X → dj)(m:ℕ)(x:X):aR (d:=d) (cP (d:=d) f m) x+f x=b3 (d:=d) f (2^m) x:=by
 rw[k6 (d:=d)];induction m with
 | zero=>simp
 | succ m ih =>
   rw[sum_range_succ];calc
    (∑ q∈Finset.range m,aR (d:=d) (d5 (d:=d) f (2^q)) x)+aR (d:=d) (d5 (d:=d) f (2^m)) x+f x=aR (d:=d) (d5 (d:=d) f (2^m)) x+((∑ q∈Finset.range m,aR (d:=d) (d5 (d:=d) f (2^q)) x)+f x):=by abel
    _=aR (d:=d) (d5 (d:=d) f (2^m)) x+b3 (d:=d) f (2^m) x:=by rw[ih]
    _=b3 (d:=d) f (2^(m+1)) x:=by simpa[pow_succ,mul_comm]using gY (d:=d) f (2^m) x
end pU
end
end Erdos1124.c3
end
section
open Finset
open Set MeasureTheory
namespace Erdos1124.a6
noncomputable section
abbrev ax(k:ℕ):=UnitAddTorus (Fin k)
abbrev b6(d:ℕ):=c3.b6 d
def bq{d k:ℕ}(u:Fin d→ax k)(n:b6 d):ax k:=∑ i,n i•u i
lemma iV{d k:ℕ}(u:Fin d→ax k):bq u 0=0:=by simp[bq]
lemma jw{d k:ℕ}(u:Fin d→ax k)(m n:b6 d):bq u (m+n)=bq u m+bq u n:=by simp[bq,add_zsmul,sum_add_distrib]
abbrev aB{d k:ℕ}(u:Fin d→ax k):AddAction (b6 d) (ax k) where
 vadd n x:=bq u n+x
 zero_vadd x:=by
  change bq u 0+x=x;simp[iV]
 add_vadd m n x:=by
  change bq u (m+n)+x=bq u m+(bq u n+x);rw[jw];abel
def Free{d k:ℕ}(u:Fin d→ax k):Prop:=Function.Injective (bq u)
def m9{d k n:ℕ}(u:Fin d→ax k)(x:ax k)(q:Fin d→Fin n):ax k:=bq u (-c3.bJ q)+x
def iy{d k:ℕ}(u:Fin d→ax k)(E:Set (ax k))(n:ℕ)(x:ax k):ℕ:=by
 classical
 letI:=aB u;exact ∑ q:Fin d→Fin n,if (-c3.bJ q +ᵥ x)∈E then 1 else 0
def aJ{d k:ℕ}(u:Fin d→ax k)(E:Set (ax k))(n:ℕ)(x:ax k):ℝ:=iy u E n x/(n:ℝ)^d
noncomputable def c9{k:ℕ}(A B:Set (ax k))(x:ax k):ℝ:=by
 classical
 exact(if x∈A then 1 else 0)-if x∈B then 1 else 0
lemma kt{d k:ℕ}(u:Fin d→ax k)(A B:Set (ax k))(n:ℕ)(x:ax k):letI:=aB u
  c3.b3 (d:=d) (c9 A B) n x=aJ u A n x-aJ u B n x:=by
 let:=aB u
 rw[c3.b3,c3.ks];simp only[c9,sum_sub_distrib];unfold aJ iy;push_cast;ring
lemma ia{d k:ℕ}(u:Fin d→ax k)(A B:Set (ax k))(n:ℕ)(x:ax k)(mean error:ℝ)(hA : |aJ u A n x-mean|≤error)(hB : |aJ u B n x-mean|≤error):letI:=aB u
  |c3.b3 (d:=d) (c9 A B) n x|≤2*error:=by
 let:=aB u
 rw[kt];have ta:aJ u A n x-aJ u B n x=(aJ u A n x-mean)-(aJ u B n x-mean):=by ring
 rw[ta];calc
  |aJ u A n x-mean-(aJ u B n x-mean)|≤|aJ u A n x-mean| + |aJ u B n x-mean|:=abs_sub _ _
  _≤error+error:=add_le_add hA hB
  _=2*error:=by ring
end
end Erdos1124.a6
end
section
open Finset
open Set Function MeasureTheory
namespace Erdos1124.b2
noncomputable section
lemma iz(x:UnitAddCircle):volume ({x}:Set UnitAddCircle)=0:=by
 rw[←Metric.closedBall_zero,AddCircle.volume_closedBall];norm_num
abbrev eY(d:ℕ):=Fin d→UnitAddCircle
def aD{d:ℕ}(u:eY d)(n:a6.b6 d):UnitAddCircle:=∑ i,n i•u i
def aW{d:ℕ}(u:eY d):Prop:=Function.Injective (aD u)
def jL{d:ℕ}(n:a6.b6 d):eY d →+ UnitAddCircle where
 toFun u:=aD u n
 map_zero':=by simp[aD]
 map_add' u v:=by simp only[aD,Pi.add_apply,zsmul_add,sum_add_distrib]
lemma ma{d:ℕ}(n:a6.b6 d):Continuous (jL n):=by
 change Continuous fun u:eY d=>∑ i,n i•u i
 fun_prop
lemma mb{d:ℕ}{n:a6.b6 d}(hn:n ≠ 0):Function.Surjective (jL n):=by
 obtain⟨j,hj⟩:∃ j,n j ≠ 0:=by simpa only[ne_eq,funext_iff,Pi.zero_apply,not_forall,not_not]using hn
 intro y;let u:eY d:=Function.update 0 j (DivisibleBy.div y (n j))
 refine⟨u,?_⟩;change aD u n=y;rw[aD];rw[sum_eq_single j]
 ·simpa[u]using DivisibleBy.div_cancel y hj
 ·intro i _ hij;simp[u,hij]
 ·simp
lemma jM{d:ℕ}{n:a6.b6 d}(hn:n ≠ 0):MeasurePreserving (jL n) volume volume:=by
 apply (jL n).measurePreserving (ma n) (mb hn);rw[volume_pi,Measure.pi_univ];simp[AddCircle.measure_univ]
lemma mn{d:ℕ}{n:a6.b6 d}(hn:n ≠ 0):volume {u:eY d | aD u n=0}=0:=by
 change volume ((jL n) ⁻¹' {0})=0;exact(jM hn).measure_preimage
  (nullMeasurableSet_singleton 0) |>.trans (iz 0)
lemma rr(d:ℕ):∀ᵐ u:eY d,aW u:=by
 have qs:∀ n:a6.b6 d,n ≠ 0→∀ᵐ u:eY d,aD u n ≠ 0:=by
  intro n hn;exact compl_mem_ae_iff.mpr (mn hn)
 have sw:∀ᵐ u:eY d,∀ n:a6.b6 d,n ≠ 0→aD u n ≠ 0:=by
  rw[ae_all_iff];intro n;by_cases hn:n=0
  ·simp[hn]
  ·exact Filter.Eventually.mono (qs n hn) fun _ h _=>h
 filter_upwards [sw]with u hu
 intro m n tS;by_contra sx;have oI:m-n ≠ 0:=sub_ne_zero.mpr sx;apply hu (m-n) oI;rw[aD];simp only[Pi.sub_apply,sub_zsmul];rw[sum_add_distrib];rw[sum_neg_distrib];unfold aD at tS;rw[tS,add_neg_cancel]
end
end Erdos1124.b2
end
section
open AddCircle
open Real
open scoped ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set
namespace Erdos1124.a0
noncomputable section
abbrev a3:=UnitAddCircle
abbrev af:Measure a3:=haarAddCircle
lemma mE:af=(volume:Measure a3):=by
 symm;simpa[af]using (volume_eq_smul_haarAddCircle (T:=(1:ℝ)))
def ar(x:a3):ℝ:=‖x‖
lemma e5(x:a3):0≤ar x:=norm_nonneg x
@[simp] lemma kg(x:a3):ar (-x)=ar x:=by simp[ar]
@[simp] lemma n0(x:ℝ):ar (x:a3) = |x-round x|:=by simp[ar,UnitAddCircle.norm_eq]
def character(x:a3):ℂ:=toCircle x
@[simp] lemma oo:character 0=1:=by simp[character]
@[simp] lemma jF(x y:a3):character (x+y)=character x*character y:=by
 unfold character;rw[toCircle_add];rfl
@[simp] lemma o9(n:ℕ)(x:a3):character (n•x)=character x^n:=by
 unfold character;rw[toCircle_nsmul];rfl
@[simp] lemma qK(n:ℤ)(x:a3):character (n•x)=character x^n:=by
 unfold character;rw[toCircle_zsmul];rfl
@[simp] lemma ps{I:Type*}(s:Finset I)(f:I→a3):character (∑ i∈s,f i)=∏ i∈s,character (f i):=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert a s ha ih=>simp[ha,ih,jF]
@[simp] lemma mo{I:Type*}[Fintype I](f:I→a3):character (∑ i,f i)=∏ i,character (f i):=by simp
@[simp] lemma iW(x:a3):‖character x‖=1:=by exact Circle.norm_coe _
def ah(N:ℕ)(x:a3):ℂ:=∑ n∈range N,character (n•x)
lemma l9(N:ℕ)(x:a3):ah N x*(character x-1)=character (N•x)-1:=by
 simp only[ah,o9];exact geom_sum_mul (character x) N
lemma jN(x:a3):‖character x-1‖≤2:=by
 calc
  ‖character x-1‖≤‖character x‖+‖(1:ℂ)‖:=norm_sub_le _ _
  _=2:=by norm_num
lemma eu(x:a3):4*ar x≤‖character x-1‖:=by
 obtain⟨r,rfl⟩:=QuotientAddGroup.mk_surjective x;let y:ℝ:=r-round r
 have uQ : |y|≤1/2:=by simpa[y]using abs_sub_round r
 have qW : |π*y|≤π/2:=by
  rw[abs_mul,abs_of_pos pi_pos];nlinarith[pi_pos]
 have uc:2 * |y|≤|Real.sin (π*y)|:=by
  have h:=mul_abs_le_abs_sin qW;calc
   2 * |y| = (2/π) * |π*y|:=by
    rw[abs_mul,abs_of_pos pi_pos];field_simp[pi_ne_zero]
   _≤|Real.sin (π*y)|:=h
 have vu:(r:a3)=(y:a3):=by simp[y,sub_eq_add_neg]
 have pV:character (y:a3)=Complex.exp (Complex.I*(2*π*y:ℝ)):=by
  unfold character;rw[toCircle,Function.Periodic.lift_coe,Circle.coe_exp];congr 1;push_cast;ring
 rw[n0];change 4 * |y|≤_
 rw[vu,pV,Complex.norm_exp_I_mul_ofReal_sub_one];change 4 * |y|≤|2*Real.sin ((2*π*y)/2)|
 rw[abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
 calc
  4 * |y| = 2*(2 * |y|):=by ring
  _≤2 * |Real.sin (π*y)|:=mul_le_mul_of_nonneg_left uc (by norm_num)
  _=2 * |Real.sin ((2*π*y)/2)|:=by ring_nf
lemma bU(N:ℕ)(x:a3):2*ar x*‖ah N x‖≤1:=by
 have qc:‖ah N x‖*‖character x-1‖≤2:=by
  rw[←norm_mul,l9];exact jN _
 have pd:=eu x;have mj:0≤‖ah N x‖:=norm_nonneg _;nlinarith[mul_le_mul_of_nonneg_left pd mj]
def d6{d:ℕ}(N:ℕ)(u:Fin d→a3)(h:ℤ):ℂ:=∑ n:Fin d→Fin N,character (h•(∑ i,(n i:ℕ)•u i))
lemma eZ(N:ℕ)(x:a3):ah N x=∑ n:Fin N,character ((n:ℕ)•x):=by
 rw[sum_fin_eq_sum_range];rw[ah];apply sum_congr rfl;intro n hn;simp[Finset.mem_range.mp hn]
lemma k7{d:ℕ}(N:ℕ)(u:Fin d→a3)(h:ℤ):d6 N u h=∏ i:Fin d,ah N (h•u i):=by
 rw[d6];simp_rw[eZ];rw[Fintype.prod_sum];apply Fintype.sum_congr;intro n;rw[←mo];congr 1;simp only[smul_sum];apply sum_congr rfl;intro i _
 module
lemma iF{d:ℕ}(N:ℕ)(u:Fin d→a3)(h:ℤ):‖d6 N u h‖=∏ i:Fin d,‖ah N (h•u i)‖:=by
 rw[k7];exact norm_prod _ _
lemma ib{d:ℕ}(N:ℕ)(u:Fin d→a3)(h:ℤ):(∏ i:Fin d,2*ar (h•u i))*‖d6 N u h‖≤1:=by
 rw[iF];rw[←prod_mul_distrib];exact prod_le_one (fun i _↦mul_nonneg (mul_nonneg (by norm_num) (e5 _)) (norm_nonneg (ah N (h•u i))))
  (fun i _↦bU N (h•u i))
def bI(x:a3):ℝ:=ar x^(-(1/2:ℝ))
lemma la(x:a3):0 ≤ bI x:=by exact rpow_nonneg (e5 x) _
lemma jx:IntegrableOn (fun x:ℝ↦|x| ^ (-(1/2:ℝ))) (Ioc (-(1/2:ℝ)) (1/2)):=by
 have hpow : -1 < -(1/2:ℝ):=by norm_num
 have te:IntegrableOn (fun x:ℝ↦x^(-(1/2:ℝ))) (Ioo 0 (1/2)):=(intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num:(0:ℝ)<1/2)).2 hpow
 have hp:IntegrableOn (fun x:ℝ↦|x| ^ (-(1/2:ℝ))) (Ioc 0 (1/2)):=by
  have h:=te.congr_set_ae Ioo_ae_eq_Ioc.symm;apply h.congr_fun
  ·intro x hx;simp only[abs_of_nonneg hx.1.le]
  ·exact measurableSet_Ioc
 have hn:IntegrableOn (fun x:ℝ↦|x| ^ (-(1/2:ℝ))) (Ioc (-(1/2:ℝ)) 0):=by
  rw[←(Measure.measurePreserving_neg (volume:Measure ℝ)).integrableOn_comp_preimage
   (Homeomorph.neg ℝ).measurableEmbedding]
  simp only[Function.comp_def,neg_preimage,neg_Ioc,neg_zero,neg_neg];have vv:IntegrableOn (fun x:ℝ↦|x| ^ (-(1/2:ℝ))) (Ico 0 (1/2)):=hp.congr_set_ae Ico_ae_eq_Ioc
  simpa only[abs_neg]using vv
 rw[←Ioc_union_Ioc_eq_Ioc (by norm_num:(-(1/2:ℝ))≤0)
  (by norm_num:(0:ℝ)≤1/2),integrableOn_union]
 exact⟨hn,hp⟩
lemma gg:AEStronglyMeasurable bI af:=by
 apply Measurable.aestronglyMeasurable;apply measurable_of_measurable_on_compl_singleton (0:a3);have hc:ContinuousOn bI {x:a3 | x ≠ 0}:=by
  unfold bI ar;exact continuous_norm.continuousOn.rpow_const fun x hx↦Or.inl <| norm_ne_zero_iff.mpr <| by simpa only[mem_ofPred_eq]using hx
 exact(continuousOn_iff_continuous_domRestrict.mp hc).measurable
lemma jO:Integrable bI af:=by
 have tf:(volume:Measure a3)=af:=by simpa[af]using (volume_eq_smul_haarAddCircle (T:=(1:ℝ)))
 have hc:IntegrableOn (fun x:ℝ↦bI (x:a3)) (Ioc (-(1/2:ℝ)) (1/2)):=by
  apply jx.congr_fun
  ·intro x hx;change |x| ^ (-(1/2:ℝ))=‖(x:a3)‖ ^ (-(1/2:ℝ))
   have mj:‖(x:a3)‖ = |x|:=(norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 <| by
     rw[abs_le];constructor<;>linarith[hx.1,hx.2]
   rw[mj]
  ·exact measurableSet_Ioc
 have hc':Integrable (bI ∘ ((↑):ℝ→a3)) (volume.restrict (Ioc (-(1/2:ℝ)) (-(1/2:ℝ)+1))):=by
  convert hc using 1
  norm_num[IntegrableOn,Function.comp_def]
 rw[←tf];have hm:AEStronglyMeasurable bI (volume:Measure a3):=by
  rw[tf];exact gg
 apply ((UnitAddCircle.measurePreserving_mk (-(1/2:ℝ))).integrable_comp hm).mp;simpa[show (-(1/2:ℝ))+1=1/2 by norm_num]using hc'
def bd(d:ℕ):Measure (Fin d→a3):=Measure.pi fun _↦af
instance nS(d:ℕ):IsProbabilityMeasure (bd d):=by
 unfold bd af;infer_instance
def bh{d:ℕ}(u:Fin d→a3):ℝ:=∏ i,bI (u i)
lemma ew(d:ℕ):Integrable (bh (d:=d)) (bd d):=by exact Integrable.fintype_prod fun _↦jO
lemma gZ{d:ℕ}(u:Fin d→a3):bh u=(∏ i,ar (u i))^(-(1/2:ℝ)):=by
 change (∏ i,ar (u i)^(-(1/2:ℝ)))=_;exact finsetProd_rpow Finset.univ (fun i↦ar (u i))
  (fun i _↦e5 _) _
lemma eM(h:ℤ)(hh:h ≠ 0):MeasurePreserving (fun x:a3↦h•x) af af:=by exact Measure.measurePreserving_zsmul af hh
lemma dK(d:ℕ)(h:ℤ)(hh:h ≠ 0):MeasurePreserving (fun u:Fin d→a3↦fun i↦h•u i) (bd d) (bd d):=by exact measurePreserving_pi _ _ fun _↦eM h hh
def c5{d:ℕ}(h:ℤ)(u:Fin d→a3):ℝ:=∏ i,bI (h•u i)
lemma h3(d:ℕ){h:ℤ}(hh:h ≠ 0):Integrable (c5 (d:=d) h) (bd d):=by
 have hm:=(dK d h hh).integrable_comp_of_integrable
  (ew d)
 change Integrable
  (fun u:Fin d→a3↦∏ i,bI (h•u i)) (bd d)
 exact hm
lemma ic(d:ℕ){h:ℤ}(hh:h ≠ 0):(∫ u,c5 (d:=d) h u ∂(bd d)) = ∫ u,bh (d:=d) u ∂(bd d):=by
 let f:(Fin d→a3)→(Fin d→a3):=fun u i↦h•u i
 have hp:MeasurePreserving f (bd d) (bd d):=dK d h hh;have tg:AEStronglyMeasurable (bh (d:=d)) ((bd d).map f):=by
  rw[hp.map_eq];exact(ew d).aestronglyMeasurable
 have hi:=integral_map hp.measurable.aemeasurable tg;rw[hp.map_eq]at hi;change (∫ u,bh (f u) ∂(bd d)) = ∫ u,bh (d:=d) u ∂(bd d);exact hi.symm
lemma fI(d:ℕ){h:ℤ}(hh:h ≠ 0)(ε:ℝ):ε*(bd d).real
    {u | ε≤c5 (d:=d) h u}≤∫ u,bh (d:=d) u ∂(bd d):=by
 rw[←ic d hh];exact mul_meas_ge_le_integral_of_nonneg
  (ae_of_all _ fun u↦prod_nonneg fun i _↦la _)
  (h3 d hh) ε
def arc(a:a3)(ℓ:ℝ):Set a3:=
 {x | ((equivIco 1 0) (x-a):ℝ) < ℓ}
def g7(F:Finset a3)(a:a3)(ℓ:ℝ):ℝ:=by
  classical
  exact(F.filter (·∈arc a ℓ)).card/F.card
def au(F:Finset a3):ℝ:=sSup {r:ℝ | ∃ a:a3,∃ ℓ∈Set.Icc (0:ℝ) 1,r = |g7 F a ℓ-ℓ|}
lemma oq(F:Finset a3)(a:a3)(ℓ:ℝ):0 ≤ g7 F a ℓ:=by
 unfold g7;positivity
lemma os{F:Finset a3}(hF:F.Nonempty)(a:a3)(ℓ:ℝ):g7 F a ℓ≤1:=by
 classical
 rw[g7,div_le_one (by exact_mod_cast hF.card_pos)]
 exact_mod_cast card_filter_le _ _
def ck(F:Finset a3)(f:a3→ℝ):ℝ:=(∑ x∈F,f x)/F.card
def cS(S:Finset ℤ)(c:ℤ→ℂ)(x:a3):ℝ:=(∑ h∈S,c h*character (h•x)).re
def bL(F:Finset a3)(c:ℤ→ℂ)(h:ℤ):ℝ:=‖c h‖*‖∑ x∈F,character (h•x)‖/F.card
def av(F:Finset a3)(h:ℤ):ℝ:=‖∑ x∈F,character (h•x)‖/F.card
lemma jP(F:Finset a3)(c:ℤ→ℂ)(h:ℤ):0 ≤ bL F c h:=by
 unfold bL;positivity
lemma fC(F:Finset a3)(h:ℤ):0≤av F h:=by
 unfold av;positivity
def cE{d N:ℕ}(u:Fin d→a3)(x:a3)(n:Fin d→Fin N):a3:=-(∑ i,(n i:ℕ)•u i)+x
def a5{d:ℕ}(u:Fin d→a3)(N:ℕ)(x:a3):Finset a3:=by
 classical
 exact Finset.univ.image (cE (N:=N) u x)
lemma dT{d N:ℕ}{u:Fin d→a3}(hu:b2.aW u)(x:a3):Function.Injective (cE (N:=N) u x):=by
 intro n m vw;have hsum:(∑ i,(n i:ℕ)•u i)=∑ i,(m i:ℕ)•u i:=by
  apply neg_injective;exact add_right_cancel vw
 have th:b2.aD u (fun i↦((n i:ℕ):ℤ))=b2.aD u (fun i↦((m i:ℕ):ℤ)):=by simpa[b2.aD]using hsum
 have sy:=hu th;funext i;apply Fin.ext;exact_mod_cast congrFun sy i
lemma aU{d:ℕ}{u:Fin d→a3}(hu:b2.aW u)(N:ℕ)(x:a3):(a5 u N x).card=N^d:=by
 classical
 rw[a5,Finset.card_image_of_injective _ (dT hu x),card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
lemma k8{d N:ℕ}(u:Fin d→a3)(x:a3)(n:Fin d→Fin N)(h:ℤ):character (h•cE u x n)=star (character (h•(∑ i,(n i:ℕ)•u i)))*character (h•x):=by
 rw[cE,smul_add,smul_neg,jF];congr 1;unfold character;rw[toCircle_neg,_root_.Circle.coe_inv,Complex.inv_def,_root_.Circle.normSq_coe];simp
lemma gl{d:ℕ}{u:Fin d→a3}(hu:b2.aW u)(N:ℕ)(x:a3)(h:ℤ):‖∑ y∈a5 u N x,character (h•y)‖=‖d6 N u h‖:=by
 classical
 rw[a5,sum_image (dT hu x).injOn];simp_rw[k8];rw[←Finset.sum_mul,←star_sum];rw[norm_mul,norm_star,iW,mul_one];rfl
lemma fJ{d:ℕ}{u:Fin d→a3}(hu:b2.aW u)(N:ℕ)(x:a3)(h:ℤ):av (a5 u N x) h=‖d6 N u h‖/(N:ℝ)^d:=by
 rw[av,gl hu,aU hu];norm_cast
def a9{d:ℕ}(u:Fin d→a3)(h:ℤ):ℝ:=∏ i,ar (h•u i)
lemma fa{d:ℕ}(u:Fin d→a3)(h:ℤ):(∏ i:Fin d,2*ar (h•u i))=(2:ℝ)^d*a9 u h:=by
 rw[a9,prod_mul_distrib];simp
lemma fh{d:ℕ}
  {u:Fin d→a3} (hu:b2.aW u) {N:ℕ} (hN:0 < N)
  (x:a3) (h:ℤ) (hz:∀ i:Fin d,h•u i ≠ 0):av (a5 u N x) h≤((2:ℝ)^d*a9 u h)⁻¹/(N:ℝ)^d:=by
 rw[fJ hu];have vx:0<(N:ℝ)^d:=by positivity
 rw[div_le_div_iff_of_pos_right vx];have hD:0<(2:ℝ)^d*a9 u h:=by
  rw[←fa];apply prod_pos;intro i hi;have:0 < ar (h•u i):=by simpa only[ar,norm_pos_iff]using hz i
  positivity
 rw[inv_eq_one_div,le_div_iff₀ hD];rw[←fa];simpa only[mul_comm]using ib N u h
lemma oJ(x:a3):character (-x)=star (character x):=by
 unfold character;rw[toCircle_neg,_root_.Circle.coe_inv,Complex.inv_def,_root_.Circle.normSq_coe];simp
noncomputable def aM(a:a3)(ℓ:ℝ):a3→ℝ:=by
 classical
 exact fun x↦if x∈arc a ℓ then 1 else 0
noncomputable def mF(F:Finset a3)(a:a3)(ℓ:ℝ):Finset a3:=by
 classical
 exact F.filter (·∈arc a ℓ)
lemma nG(F:Finset a3)(a:a3)(ℓ:ℝ):∑ x∈F,aM a ℓ x=(mF F a ℓ).card:=by
 classical
 simp[aM,mF]
lemma jy(F:Finset a3)(a:a3)(ℓ:ℝ):ck F (aM a ℓ)=g7 F a ℓ:=by
 classical
 rw[ck,nG];simp[g7,mF]
lemma gm{F:Finset a3}(hF:F.Nonempty)(b:ℝ)(f:a3→ℝ):ck F (fun x↦b+f x)=b+ck F f:=by
 classical
 simp only[ck,sum_add_distrib,sum_const,nsmul_eq_mul];field_simp[hF.card_ne_zero]
lemma jq(F:Finset a3){f g:a3→ℝ}(vy:∀ x∈F,f x ≤ g x):ck F f≤ck F g:=by
 unfold ck;gcongr with x hx
 exact vy x hx
lemma gH(F:Finset a3)(c:ℤ→ℂ)(h:ℤ) : |∑ x∈F,(c h*character (h•x)).re| ≤ bL F c h*F.card:=by
 classical
 have vz:(∑ x∈F,c h*character (h•x)).re=∑ x∈F,(c h*character (h•x)).re:=by simp
 rw[←vz];calc
  |(∑ x∈F,c h*character (h•x)).re|≤‖∑ x∈F,c h*character (h•x)‖:=Complex.abs_re_le_norm _
  _=‖c h*∑ x∈F,character (h•x)‖:=by
   congr 1;rw[mul_sum]
  _=‖c h‖*‖∑ x∈F,character (h•x)‖:=norm_mul _ _
  _=bL F c h*F.card:=by
   unfold bL;by_cases n9:F.card=0
   ·have hF:F = ∅:=card_eq_zero.mp n9;simp[hF]
   ·field_simp
lemma dX{F:Finset a3}(hF:F.Nonempty)(S:Finset ℤ)(c:ℤ→ℂ) : |ck F (cS S c)|≤∑ h∈S,bL F c h:=by
 classical
 unfold ck;have qX : |(F.card:ℝ)| = F.card:=abs_of_nonneg (Nat.cast_nonneg _)
 rw[abs_div,qX];simp only[cS];change |∑ x∈F,(∑ h∈S,c h*character (h•x)).re| / F.card≤_
 have ti:∑ x∈F,(∑ h∈S,c h*character (h•x)).re=∑ h∈S,∑ x∈F,(c h*character (h•x)).re:=by
  simp_rw[Complex.re_sum];exact sum_comm
 rw[ti];calc
  |∑ h∈S,∑ x∈F,(c h*character (h•x)).re| / F.card≤(∑ h∈S,|∑ x∈F,(c h*character (h•x)).re|)/F.card:=by
   gcongr;exact abs_sum_le_sum_abs _ _
  _≤(∑ h∈S,bL F c h*F.card)/F.card:=by
   gcongr with h hh
   exact gH F c h
  _=∑ h∈S,bL F c h:=by
   rw[←sum_mul];field_simp[hF.card_ne_zero]
lemma gn
  {F:Finset a3} (hF:F.Nonempty) (a:a3) (ℓ δ rX qY:ℝ)
  (qd oW:Finset ℤ) (pu ot:ℤ→ℂ)
  (_c:0≤δ)
  (ud:rX-ℓ≤δ) (tT:ℓ-qY≤δ)
  (kJ:∀ x,aM a ℓ x ≤ rX+cS qd pu x)
  (ju:∀ x,qY+cS oW ot x≤aM a ℓ x) : |g7 F a ℓ-ℓ|≤δ+(∑ h∈qd,bL F pu h)+(∑ h∈oW,bL F ot h):=by
 classical
 have qt:=jq F (fun x _↦kJ x)
 have qu:=jq F (fun x _↦ju x)
 rw[jy,gm hF]at qt qu;have qv:=dX hF qd pu;have pW:=dX hF oW ot;have sV:0≤∑ h∈qd,bL F pu h:=sum_nonneg (fun h _↦jP F pu h)
 have sA:0≤∑ h∈oW,bL F ot h:=sum_nonneg (fun h _↦jP F ot h)
 rw[abs_le]at qv pW;rw[abs_le];constructor<;>linarith
lemma hQ(F:Finset a3)(B:ℝ)(hB:∀ a ℓ,ℓ∈Set.Icc (0:ℝ) 1→|g7 F a ℓ-ℓ|≤B):au F≤B:=by
 apply csSup_le
 ·exact⟨|g7 F 0 0-0|,0,0,by simp,rfl⟩
 ·rintro r ⟨a,ℓ,oa,rfl⟩;exact hB a ℓ oa
end
end Erdos1124.a0
end
section
open AddCircle
open Finset Function Set
namespace Erdos1124.bC
noncomputable section
open a1
abbrev cw:=a0.a3
def cT(F:Finset cw):Finset (Set.Ico (0:ℝ) (0+1)):=F.map (equivIco (1:ℝ) 0).toEmbedding
@[simp] lemma d7(F:Finset cw):(cT F).card=F.card:=by simp[cT]
def a7(F:Finset cw):Fin F.card→ℝ:=fun i↦((cT F).orderIsoOfFin (d7 F) i:Set.Ico (0:ℝ) (0+1))
lemma eN(F:Finset cw):StrictMono (a7 F):=by exact((cT F).orderIsoOfFin (d7 F)).strictMono
lemma cJ(F:Finset cw)(i:Fin F.card):a7 F i∈Set.Ico (0:ℝ) 1:=by simpa[a7]using ((cT F).orderIsoOfFin (d7 F) i).val.property
def dk(F:Finset cw):Fin F.card ≃ F where
 toFun i:=by
  let y:=(cT F).orderIsoOfFin (d7 F) i
  refine⟨(equivIco (1:ℝ) 0).symm y.1,?_⟩;have hy:y.1∈cT F:=y.2;rcases mem_map.mp hy with ⟨z,hz,vA⟩
  have:z=(equivIco (1:ℝ) 0).symm y.1:=by
   rw[←vA];exact((equivIco (1:ℝ) 0).symm_apply_apply z).symm
  simpa[←this]using hz
 invFun z:=((cT F).orderIsoOfFin (d7 F)).symm ⟨equivIco (1:ℝ) 0 z.1,by exact mem_map.mpr ⟨z.1,z.2,rfl⟩⟩
 left_inv i:=by
  apply ((cT F).orderIsoOfFin (d7 F)).injective;apply Subtype.ext;simp
 right_inv z:=by
  apply Subtype.ext;simp
@[simp] lemma g1(F:Finset cw)(i:Fin F.card):((equivIco (1:ℝ) 0) (dk F i):ℝ)=a7 F i:=by simp[dk,a7]
lemma ie(F:Finset cw)(P:ℝ→Prop)[DecidablePred P]:(Finset.univ.filter fun i↦P (a7 F i)).card=(F.filter fun z↦P ((equivIco (1:ℝ) 0 z:Set.Ico (0:ℝ) (0+1)):ℝ)).card:=by
 classical
 apply card_bij (fun i _↦(dk F i:cw))
 ·intro i hi;simp only[mem_filter,Finset.mem_univ,true_and]at hi ⊢;exact⟨(dk F i).property,by simpa only[g1]using hi⟩
 ·intro i₁ uR i₂ uS h;exact(dk F).injective (Subtype.ext h)
 ·intro z hz;simp only[mem_filter]at hz;let i:Fin F.card:=(dk F).symm ⟨z,hz.1⟩
  have uT:dk F i=⟨z,hz.1⟩:=(dk F).apply_symm_apply ⟨z,hz.1⟩;refine⟨i,?_,?_⟩
  ·simp only[mem_filter,Finset.mem_univ,true_and];rw[←g1 F i,uT];exact hz.2
  ·exact congrArg Subtype.val uT
noncomputable def mG(F:Finset cw)(a:cw)(b:ℝ):ℕ:=by
 classical
 exact(F.filter (·∈a0.arc a b)).card
lemma fq(F:Finset cw)(b:ℝ):a1.aT (a7 F) 0 b=mG F 0 b:=by
 classical
 rw[a1.aT];calc
  (Finset.univ.filter fun i↦a7 F i∈Set.Ico 0 b).card=(Finset.univ.filter fun i↦a7 F i < b).card:=by
   congr 1;ext i;simp only[mem_filter,Finset.mem_univ,true_and,Set.mem_Ico];exact and_iff_right (cJ F i).1
  _=(F.filter fun z↦((equivIco (1:ℝ) 0 z:Set.Ico (0:ℝ) (0+1)):ℝ) < b).card:=ie F (fun t↦t < b)
  _=mG F 0 b:=by
   rw[mG];congr 1;ext z;simp[a0.arc]
lemma lr(F:Finset cw)(a:cw)(b:ℝ):(mG F a b:ℝ)/F.card=a0.g7 F a b:=by
 classical
 simp[mG,a0.g7]
lemma dL{F:Finset cw}(hF:F.Nonempty)(a:cw){b:ℝ}(hb:b∈Set.Icc (0:ℝ) 1) : |a0.g7 F a b-b|≤a0.au F:=by
 rw[a0.au];apply le_csSup
 ·refine⟨1,?_⟩;rintro r ⟨c,ℓ,oa,rfl⟩;rw[abs_le];constructor
  ·linarith[a0.oq F c ℓ,oa.2]
  ·linarith[a0.os hF c ℓ,oa.1]
 ·exact⟨a,b,hb,rfl⟩
lemma ku(F:Finset cw)
  {a b:ℝ} (_o:0≤a) (hab:a ≤ b):a1.aT (a7 F) a b=a1.aT (a7 F) 0 b-a1.aT (a7 F) 0 a:=by
 classical
 let Sa:=Finset.univ.filter fun i:Fin F.card↦a7 F i < a
 let Sb:=Finset.univ.filter fun i:Fin F.card↦a7 F i < b
 have tj:Sa⊆Sb:=by
  intro i hi;simp only[Sa,Sb,mem_filter,Finset.mem_univ,true_and]at hi ⊢;exact hi.trans_le hab
 have hint:Finset.univ.filter (fun i:Fin F.card↦a7 F i∈Set.Ico a b)=Sb \ Sa:=by
  ext i;simp only[Sa,Sb,mem_filter,Finset.mem_univ,true_and,Finset.mem_sdiff,Set.mem_Ico];constructor
  ·rintro⟨sW,tk⟩;exact⟨tk,not_lt_of_ge sW⟩
  ·rintro⟨tk,uf⟩;exact⟨le_of_not_gt uf,tk⟩
 rw[a1.aT,hint,card_sdiff_of_subset tj];congr 1
 ·rw[a1.aT];congr 1;ext i;simp only[Sb,mem_filter,Finset.mem_univ,true_and,Set.mem_Ico];exact(and_iff_right (cJ F i).1).symm
 ·rw[a1.aT];congr 1;ext i;simp only[Sa,mem_filter,Finset.mem_univ,true_and,Set.mem_Ico];exact(and_iff_right (cJ F i).1).symm
lemma cW{F:Finset cw}(hF:F.Nonempty):a1.bb (a7 F) (2*a0.au F):=by
 intro a b ha hab hb;have qZ:0 < F.card:=hF.card_pos;have pv:a1.aT (a7 F) 0 a≤a1.aT (a7 F) 0 b:=by
  rw[a1.aT,a1.aT];apply Finset.card_le_card;intro i hi;simp only[mem_filter,Finset.mem_univ,true_and,Set.mem_Ico]at hi ⊢;exact⟨hi.1,hi.2.trans_le hab⟩
 have vB:a≤1:=hab.trans hb;have uU : |(a1.aT (a7 F) 0 a:ℝ)/F.card-a|≤a0.au F:=by
  rw[fq,lr];exact dL hF 0 ⟨ha,vB⟩
 have uV : |(a1.aT (a7 F) 0 b:ℝ)/F.card-b|≤a0.au F:=by
  rw[fq,lr];exact dL hF 0 ⟨ha.trans hab,hb⟩
 rw[ku F ha hab];rw[Nat.cast_sub pv];have qw : |((a1.aT (a7 F) 0 b:ℝ)/F.card-b)-((a1.aT (a7 F) 0 a:ℝ)/F.card-a)|≤|(a1.aT (a7 F) 0 b:ℝ)/F.card-b| + |(a1.aT (a7 F) 0 a:ℝ)/F.card-a|:=by simpa only[sub_eq_add_neg,abs_neg]using abs_add_le ((a1.aT (a7 F) 0 b:ℝ)/F.card-b) (-((a1.aT (a7 F) 0 a:ℝ)/F.card-a))
 have heq:((a1.aT (a7 F) 0 b:ℝ)-a1.aT (a7 F) 0 a)/F.card-(b-a)=((a1.aT (a7 F) 0 b:ℝ)/F.card-b)-((a1.aT (a7 F) 0 a:ℝ)/F.card-a):=by
  field_simp[show (F.card:ℝ) ≠ 0 by exact_mod_cast qZ.ne']
  ring
 rw[heq];exact qw.trans (by linarith)
end
end Erdos1124.bC
end
section
open Set MeasureTheory
namespace Erdos1124.a4
noncomputable section
abbrev b1:=aj.b1
abbrev ax:=aA.ax (Fin 2)
def e6:Set b1:=aj.aE '' aj.bP
def dm:Set b1:=aj.aE '' aj.ao
def d8:Set ax:=aA.quotientMap '' e6
def c4:Set ax:=aA.quotientMap '' dm
def aN:ℝ:=Real.pi/16
lemma lP:0 < aN:=by
 unfold aN;positivity
lemma hR:e6⊆aA.bk:=aj.c6
lemma gI:dm⊆aA.bk:=aj.bK
lemma dv
  {E:Set b1} (hE:E⊆aA.bk) (z:ax):z∈aA.quotientMap '' E↔aA.representative z∈E:=by
 constructor
 ·rintro⟨x,hx,rfl⟩;simpa[aA.bj (hE hx)]using hx
 ·intro hz;refine⟨aA.representative z,hz,?_⟩;exact aA.er z
lemma h4(z:ax):z∈d8↔aA.representative z∈e6:=by
 exact dv
  hR z
lemma gp(z:ax):z∈c4↔aA.representative z∈dm:=by
 exact dv
  gI z
end
end Erdos1124.a4
end
section
open AddCircle
open Real
open scoped ENNReal NNReal Topology
open Finset Function MeasureTheory Set Filter
namespace Erdos1124.g8
noncomputable section
abbrev a3:=a0.a3
abbrev bd(d:ℕ):=a0.bd d
def a9{d:ℕ}(h:ℤ)(u:Fin d→a3):ℝ:=∏ i,a0.ar (h•u i)
@[simp] lemma n1{d:ℕ}(h:ℤ)(u:Fin d→a3):a9 (-h) u=a9 h u:=by simp[a9,neg_smul]
lemma gJ{d:ℕ}(h:ℤ)(u:Fin d→a3):a0.c5 h u=a9 h u^(-(1/2:ℝ)):=by exact a0.gZ (fun i↦h•u i)
def frequency(n:ℕ):ℤ:=(n+1:ℕ)
def ca(n:ℕ):ℝ:=(n+1:ℝ)^(3/2:ℝ)
def iA{d:ℕ}(n:ℕ):Set (Fin d→a3):=
 {u | ca n≤a0.c5 (frequency n) u}
lemma iX(n:ℕ):frequency n ≠ 0:=by
 change ((n+1:ℕ):ℤ) ≠ 0;exact_mod_cast Nat.succ_ne_zero n
lemma fj(n:ℕ):0 < ca n:=by exact rpow_pos_of_pos (by positivity) _
lemma kQ(d n:ℕ):(bd d).real (iA (d:=d) n)≤(∫ u,a0.bh (d:=d) u ∂(bd d))/ca n:=by
 apply (le_div_iff₀ (fj n)).2;simpa[iA,mul_comm]using a0.fI d (iX n) (ca n)
lemma lA(d:ℕ):Summable (fun n:ℕ↦(∫ u,a0.bh (d:=d) u ∂(bd d))/ca n):=by
 have vC:Summable (fun n:ℕ↦(n:ℝ)^(-(3/2:ℝ))):=summable_nat_rpow.mpr (by norm_num)
 have hs:Summable (fun n:ℕ↦(n+1:ℝ)^(-(3/2:ℝ))):=by simpa[Nat.cast_add,Nat.cast_one]using (summable_nat_add_iff 1).2 vC
 have hmul:=hs.mul_left
  (∫ u,a0.bh (d:=d) u ∂(bd d))
 apply hmul.congr;intro n;rw[ca,div_eq_mul_inv,rpow_neg
  (by positivity:0≤(n+1:ℝ))]
 rfl
lemma jd(d:ℕ):∑' n,bd d (iA (d:=d) n) ≠ ∞:=by
 have hs:=lA d;have ug:∑' n:ℕ,ENNReal.ofReal ((∫ u,a0.bh (d:=d) u ∂(bd d))/ca n) ≠ ∞:=hs.tsum_ofReal_ne_top;apply ne_top_of_le_ne_top ug;apply ENNReal.tsum_le_tsum;intro n;rw[←ofReal_measureReal];exact ENNReal.ofReal_le_ofReal (kQ d n)
lemma jQ(d:ℕ):∀ᵐ u ∂(bd d),∀ᶠ n in atTop,u ∉ iA (d:=d) n:=ae_eventually_notMem (jd d)
lemma fK{d:ℕ}(h:ℤ)(hh:h ≠ 0)(i:Fin d):bd d {u | h•u i=0}=0:=by
 have heval:MeasurePreserving (fun u:Fin d→a3↦u i) (bd d) a0.af:=by exact measurePreserving_eval (fun _:Fin d↦a0.af) i
 have hmul:=(a0.eM h hh).comp heval;have rn:=hmul.measure_preimage
  (measurableSet_singleton (0:a3)).nullMeasurableSet
 change bd d {u | h•u i=0}=a0.af ({0}:Set a3) at rn
 have hz:a0.af ({0}:Set a3)=0:=by
   have hv:(volume:Measure a3)=a0.af:=by simpa using (volume_eq_smul_haarAddCircle (T:=(1:ℝ)))
   rw[←hv];exact b2.iz 0
 exact rn.trans hz
lemma iG(d:ℕ):∀ᵐ u ∂(bd d),∀ h:ℤ,h ≠ 0→∀ i,h•u i ≠ 0:=by
 rw[ae_all_iff];intro h;by_cases hh:h=0
 ·subst h;simp
 ·have hi:∀ i:Fin d,∀ᵐ u ∂(bd d),h•u i ≠ 0:=by
   intro i;rw[ae_iff];simpa only[not_ne_iff]using fK h hh i
  filter_upwards [ae_all_iff.mpr hi]with u hu
  exact fun _ i↦hu i
lemma ey{d:ℕ}{h:ℤ}
  {u:Fin d→a3} (hu:∀ i,h•u i ≠ 0):0 < a9 h u:=by
 apply prod_pos;intro i _;simpa[a0.ar,norm_pos_iff]using hu i
lemma jz{d:ℕ}{u:Fin d→a3}(pX:∀ᶠ n in atTop,u ∉ iA (d:=d) n)(tU:∀ h:ℤ,h ≠ 0→∀ i,h•u i ≠ 0):∀ᶠ n:ℕ in atTop,(n+1:ℝ)^(-(3:ℝ))≤a9 (frequency n) u:=by
 filter_upwards [pX]with n hn
 have hp:0 < a9 (frequency n) u:=ey (tU _ (iX n));have hm:a0.c5 (frequency n) u < ca n:=by simpa[iA]using hn
 rw[gJ]at hm;have rT:a9 (frequency n) u^(1/2:ℝ) > (ca n)⁻¹:=by
  rw[rpow_neg hp.le]at hm;have hi:=(inv_lt_inv₀ (fj n)
   (inv_pos.mpr (rpow_pos_of_pos hp _))).2 hm
  simpa using hi
 have nH:=rpow_lt_rpow (inv_nonneg.mpr (fj n).le)
  rT (by norm_num:(0:ℝ)<2)
 rw[←rpow_mul hp.le]at nH;have rt:a9 (frequency n) u^((1/2:ℝ)*2)=a9 (frequency n) u:=by norm_num
 rw[rt]at nH;have vD:((ca n)⁻¹)^((2:ℝ))=(n+1:ℝ)^(-(3:ℝ)):=by
  rw[←rpow_neg_one,←rpow_mul (fj n).le,ca,←rpow_mul (by positivity:0≤(n+1:ℝ))]
  norm_num
 rw[vD]at nH;exact nH.le
lemma jA(f:ℕ→ℝ)(hf:∀ n,0 < f n)(oX:∀ᶠ n in atTop,1≤f n):∃ c:ℝ,0 < c∧∀ n,c≤f n:=by
 rw[eventually_atTop]at oX;obtain⟨N,hN⟩:=oX;have pw:∀ N:ℕ,∃ c:ℝ,0 < c∧∀ n < N,c≤f n:=by
  intro M;induction M with
  | zero=>exact⟨1,zero_lt_one,by simp⟩
  | succ M ih =>
    obtain⟨c,hc,sB⟩:=ih;refine⟨min c (f M),lt_min hc (hf M),?_⟩;intro n hn;rw[Nat.lt_succ_iff]at hn;rcases hn.lt_or_eq with tn | rfl
    ·exact(min_le_left _ _).trans (sB n tn)
    ·exact min_le_right _ _
 obtain⟨c,hc,sB⟩:=pw N;refine⟨min c 1,lt_min hc zero_lt_one,fun n↦?_⟩
 by_cases hn:n < N
 ·exact(min_le_left _ _).trans (sB n hn)
 ·exact(min_le_right _ _).trans (hN n (Nat.le_of_not_gt hn))
lemma hT(d:ℕ):∀ᵐ u ∂(bd d),∃ c:ℝ,0 < c∧∀ n:ℕ,c*(n+1:ℝ)^(-(3:ℝ))≤a9 (frequency n) u:=by
 filter_upwards [jQ d,iG d]with u pX tU
 have oX:=jz pX tU;let f:ℕ→ℝ:=fun n↦a9 (frequency n) u/(n+1:ℝ)^(-(3:ℝ))
 have hf:∀ n,0 < f n:=by
  intro n;exact div_pos (ey (tU _ (iX n)))
   (rpow_pos_of_pos (by positivity) _)
 have ru:∀ᶠ n in atTop,1≤f n:=by
  filter_upwards [oX]with n hn
  exact(le_div_iff₀ (rpow_pos_of_pos (by positivity:0<(n+1:ℝ)) _)).2
   (by simpa[f,mul_comm]using hn)
 obtain⟨c,hc,tp⟩:=jA f hf ru;refine⟨c,hc,fun n↦?_⟩
 exact(le_div_iff₀ (rpow_pos_of_pos (by positivity:0<(n+1:ℝ)) _)).mp
  (tp n)
lemma n2(d:ℕ):bd d=(volume:Measure (Fin d→a3)):=by
 rw[volume_pi];unfold bd a0.bd;congr 1;funext i;symm;simpa using (volume_eq_smul_haarAddCircle (T:=(1:ℝ)))
lemma oK(d:ℕ):∀ᵐ u ∂(bd d),b2.aW u:=by
 rw[n2];exact b2.rr d
lemma dM:∃ (u:Fin 32→a3) (c:ℝ),b2.aW u∧0 < c∧∀ h:ℤ,h ≠ 0→c*(|h| : ℝ)^(-(3:ℝ))≤a9 h u:=by
 have uh:∀ᵐ u ∂(bd 32),b2.aW u∧∃ c:ℝ,0 < c∧∀ n:ℕ,c*(n+1:ℝ)^(-(3:ℝ))≤a9 (frequency n) u:=(oK 32).and (hT 32);obtain⟨u,b7,c,hc,hu⟩:=uh.exists;refine⟨u,c,b7,hc,fun h hh↦?_⟩
 obtain⟨m,rfl | rfl⟩:=Int.eq_nat_or_neg h
 ·have hm:m ≠ 0:=by simpa using hh
  obtain⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm;simpa[frequency,abs_of_nonneg (by positivity:(0:ℝ)≤n+1)]using hu n
 ·have hm:m ≠ 0:=by simpa using hh
  obtain⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hm;rw[n1];convert hu n using 1
  ·rw[Int.cast_neg,Int.cast_natCast,Nat.cast_succ,abs_of_nonpos (by have wb:(0:ℝ)≤n:=Nat.cast_nonneg n; linarith)]
   simp
  ·simp[frequency]
lemma fL:∃ (u v:Fin 32→a3) (cu cv:ℝ),b2.aW u∧b2.aW v∧0 < cu∧0 < cv∧(∀ h:ℤ,h ≠ 0→cu*(|h| : ℝ)^(-(3:ℝ))≤a9 h u)∧(∀ h:ℤ,h ≠ 0→cv*(|h| : ℝ)^(-(3:ℝ))≤a9 h v):=by
 obtain⟨u,cu,sC,tp,hu⟩:=dM;obtain⟨v,cv,sD,ui,hv⟩:=dM;exact⟨u,v,cu,cv,sC,sD,tp,ui,hu,hv⟩
end
end Erdos1124.g8
end
section
open AddCircle
open Real
open scoped ComplexConjugate ENNReal Real
open Finset Function MeasureTheory Set
namespace Erdos1124.a0
noncomputable section
def aF{N:ℕ}(p:Fin N × Fin N):ℤ:=(p.1.val:ℤ)-p.2.val
def ai(N:ℕ):Finset ℤ:=by
 classical
 exact(Finset.univ:Finset (Fin N × Fin N)).image aF
def aK(N:ℕ)(h:ℤ):ℝ:=by
 classical
 exact((Finset.univ.filter fun p:Fin N × Fin N=>aF p=h).card:ℝ)/N
def aO(N:ℕ)(x:a3):ℝ:=(∑ h∈ai N,(aK N h:ℂ)*character (h•x)).re
lemma oL(N:ℕ)(x:a3):∑ h∈ai N,(∑ p∈(Finset.univ.filter fun p:Fin N × Fin N=>aF p=h),character (aF p•x))=∑ p:Fin N × Fin N,character (aF p•x):=by
 classical
 rw[sum_fiberwise_eq_sum_filter];rw[filter_eq_self.2];intro p hp;simp only[ai,Finset.mem_image];exact⟨p,Finset.mem_univ _,rfl⟩
lemma nI(N:ℕ)(x:a3):∑ p:Fin N × Fin N,character (aF p•x)=(∑ j:Fin N,character ((j.val:ℤ)•x))*(∑ k:Fin N,character ((-(k.val:ℤ))•x)):=by
 calc
  _=∑ j:Fin N,∑ k:Fin N,character (aF (j,k)•x):=by
   exact Fintype.sum_prod_type (γ:=ℂ)
    (fun p:Fin N × Fin N=>character (aF p•x))
  _=_:=by
   rw[sum_mul];apply sum_congr rfl;intro j hj;rw[mul_sum];apply sum_congr rfl;intro k hk;rw[←jF];congr 2;simp only[aF,sub_eq_add_neg,add_smul]
lemma mq(N:ℕ)(x:a3):(∑ k:Fin N,character ((-(k.val:ℤ))•x))=star (∑ k:Fin N,character ((k.val:ℤ)•x)):=by
 change (∑ k:Fin N,character ((-(k.val:ℤ))•x))=(starRingEnd ℂ) (∑ k:Fin N,character ((k.val:ℤ)•x));rw[map_sum];apply sum_congr rfl;intro k hk;change toCircle ((-(k.val:ℤ))•x)=(starRingEnd ℂ) (toCircle ((k.val:ℤ)•x));rw[neg_smul,toCircle_neg];exact _root_.Circle.coe_inv_eq_conj _
lemma mH(N:ℕ)(x:a3):(∑ k:Fin N,character ((k.val:ℤ)•x))=ah N x:=by
 rw[eZ];apply sum_congr rfl;intro k hk;rw[natCast_zsmul]
lemma lb(N:ℕ)(x:a3):∑ p:Fin N × Fin N,character (aF p•x)=(‖ah N x‖ ^ 2:ℝ):=by
 rw[nI,mq,mH];change ah N x*(starRingEnd ℂ) (ah N x)=_;rw[Complex.mul_conj];norm_cast;exact Complex.sq_norm _ |>.symm
lemma gq(N:ℕ)(x:a3):∑ h∈ai N,(aK N h:ℂ)*character (h•x)=((‖ah N x‖ ^ 2/N:ℝ):ℂ):=by
 classical
 rw[Complex.ofReal_div];push_cast;have tq:=lb N x;rw[←Complex.ofReal_pow,←tq,←oL N x,sum_div];apply sum_congr rfl;intro h hh;rw[aK,Complex.ofReal_div];push_cast;rw[div_mul_eq_mul_div];congr 1;calc
  (#{p:Fin N × Fin N | aF p=h}:ℂ)*character (h•x)=∑ p with aF p=h,character (h•x):=by rw[Finset.sum_const,nsmul_eq_mul]
  _=∑ p with aF p=h,character (aF p•x):=by
   apply sum_congr rfl;intro p hp;rw[(mem_filter.mp hp).2]
lemma cY(N:ℕ)(x:a3):aO N x=‖ah N x‖ ^ 2/N:=by
 have h:=congrArg Complex.re (gq N x);simpa only[aO,Complex.ofReal_re]using h
lemma e7(N:ℕ)(x:a3):0≤aO N x:=by
 rw[cY];positivity
lemma ft{N:ℕ}(hN:0 < N)
  {η:ℝ} (hη:0 < η) {x:a3} (hx:η≤ar x):aO N x≤1/(4*N*η^2):=by
 rw[cY];have qe:=bU N x;have mj:=norm_nonneg (ah N x);have o3:=e5 x;have hbound:2*η*‖ah N x‖≤1:=by nlinarith
 have nH:4*η^2*‖ah N x‖ ^ 2≤1:=by
  have hs:=mul_self_le_mul_self (mul_nonneg (by positivity) mj) hbound
  nlinarith
 have wc:‖ah N x‖ ^ 2≤1/(4*η^2):=by
  rw[le_div_iff₀ (by positivity:(0:ℝ)<4*η^2)]
  nlinarith
 calc
  ‖ah N x‖ ^ 2/(N:ℝ)≤(1/(4*η^2))/N:=by gcongr
  _=1/(4*N*η^2):=by field_simp
lemma nk(h:ℤ) : ∫ x:a3,character (h•x) ∂af=if h=0 then 1 else 0:=by
 by_cases hh:h=0
 ·subst h;simp
 ·simp only[hh,↓reduceIte];exact integral_eq_zero_of_add_right_eq_neg (μ:=af)
   (fourier_add_half_inv_index hh (by norm_num))
lemma lB{N:ℕ}(hN:0 < N) : ∫ x:a3,aO N x ∂af=1:=by
 simp_rw[aO];have oQ:∀ h∈ai N,Integrable (fun x:a3=>(aK N h:ℂ)*character (h•x)) af:=by
  intro h hh;apply Integrable.const_mul;apply Integrable.of_bound (fourier h).continuous.aestronglyMeasurable 1;exact ae_of_all _ fun x=>(iW (h•x)).le
 have hint:Integrable (fun x:a3=>∑ h∈ai N,(aK N h:ℂ)*character (h•x)) af:=by
  have hi:=integrable_finsetSum' (ai N) oQ;have heq:(∑ h∈ai N,fun x:a3=>(aK N h:ℂ)*character (h•x))=fun x:a3=>∑ h∈ai N,(aK N h:ℂ)*character (h•x):=by
   funext x;exact Finset.sum_apply x (ai N) _
  rw[←heq];exact hi
 calc
  (∫ x:a3,(∑ h∈ai N,(aK N h:ℂ)*character (h•x)).re ∂af)=(∫ x:a3,∑ h∈ai N,(aK N h:ℂ)*character (h•x) ∂af).re:=integral_re hint
  _=1:=by
   rw[integral_finsetSum (ai N) oQ];simp_rw[integral_const_mul,nk];rw[sum_eq_single 0]
   ·rw[if_pos rfl,mul_one];unfold aK aF;have qf:(Finset.univ.filter fun p:Fin N × Fin N=>(p.1.val:ℤ)-p.2.val=0).card=N:=by
     rw[show (Finset.univ.filter fun p:Fin N × Fin N=>(p.1.val:ℤ)-p.2.val=0)=Finset.univ.image (fun j:Fin N=>(j,j)) by
      ext p;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_image];constructor
      ·intro hp;have:p.1=p.2:=by
        apply Fin.ext;omega
       exact⟨p.1,by ext<;>simp[this]⟩
      ·rintro⟨j,-,rfl⟩;simp]
     calc
      (Finset.univ.image (fun j:Fin N=>(j,j))).card=(Finset.univ:Finset (Fin N)).card:=Finset.card_image_of_injective _ fun i j h=>by simpa using congrArg Prod.fst h
      _=N:=by simp
    rw[qf,div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))];norm_num
   ·intro h hh sx;rw[if_neg sx,mul_zero]
   ·intro hz;exfalso;apply hz;unfold ai;apply Finset.mem_image.2;exact⟨(⟨0,hN⟩,⟨0,hN⟩),Finset.mem_univ _,by simp[aF]⟩
def d9(N:ℕ)(f:a3→ℝ)(x:a3):ℝ:=∫ y:a3,f y*aO N (x-y) ∂af
def br(N:ℕ)(f:a3→ℝ)(h:ℤ):ℂ:=(aK N h:ℂ) * ∫ y:a3,(f y:ℂ)*character ((-h)•y) ∂af
lemma kh(h:ℤ)(x y:a3):character (h•(x-y))=character (h•x)*character ((-h)•y):=by rw[smul_sub,sub_eq_add_neg,jF,←neg_smul]
lemma iY{f:a3→ℝ}(hf:Integrable f af)(h:ℤ):Integrable (fun y:a3=>(f y:ℂ)*character (h•y)) af:=by
 apply Integrable.mul_bdd hf.ofReal
 ·exact(fourier h).continuous.aestronglyMeasurable
 ·exact ae_of_all _ fun y=>(iW (h•y)).le
lemma kR(N:ℕ){f:a3→ℝ}(hf:Integrable f af)(x:a3):d9 N f x=cS (ai N) (br N f) x:=by
 unfold d9 cS;let q:ℤ→a3→ℂ:=fun h y=>(f y:ℂ)*((aK N h:ℂ)*character (h•(x-y)))
 have hq:∀ h∈ai N,Integrable (q h) af:=by
  intro h hh;unfold q;have hi:=iY hf (-h);have vE:Integrable (fun y:a3=>((aK N h:ℂ)*character (h•x))*((f y:ℂ)*character ((-h)•y))) af:=hi.const_mul _
  apply vE.congr;filter_upwards []with y
  rw[kh];ring
 have hsum:Integrable (fun y:a3=>∑ h∈ai N,q h y) af:=by
  have hi:=integrable_finsetSum' (ai N) hq;have heq:(∑ h∈ai N,q h)=fun y:a3=>∑ h∈ai N,q h y:=by
   funext y;exact Finset.sum_apply y (ai N) q
  rw[←heq];exact hi
 calc
  (∫ y:a3,f y*aO N (x-y) ∂af) = ∫ y:a3,(∑ h∈ai N,q h y).re ∂af:=by
   apply integral_congr_ae;filter_upwards []with y
   unfold q;rw[←mul_sum];change f y*aO N (x-y)=((f y:ℂ)*(∑ h∈ai N,(aK N h:ℂ)*character (h•(x-y)))).re;rw[gq,cY];simp only[Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  _=(∫ y:a3,∑ h∈ai N,q h y ∂af).re:=integral_re hsum
  _=(∑ h∈ai N,br N f h*character (h•x)).re:=by
   rw[integral_finsetSum (ai N) hq];congr 1;apply sum_congr rfl;intro h hh;unfold q br;rw[show (∫ y:a3,(f y:ℂ)*((aK N h:ℂ)*character (h•(x-y))) ∂af) = ∫ y:a3,((aK N h:ℂ)*character (h•x))*((f y:ℂ)*character ((-h)•y)) ∂af by
    apply integral_congr_ae;filter_upwards []with y
    rw[kh];ring]
   rw[integral_const_mul];ring
lemma iZ(a:a3)(ℓ:ℝ):MeasurableSet (arc a ℓ):=by
 unfold arc;change MeasurableSet ((fun x:a3=>((equivIco 1 0) (x-a):ℝ)) ⁻¹' Iio ℓ)
 exact measurableSet_Iio.preimage <| measurable_subtype_coe.comp <| (measurableEquivIco 1 0).measurable.comp (measurable_id.sub measurable_const)
lemma lQ(a:a3)(ℓ:ℝ):Integrable (aM a ℓ) af:=by
 apply Integrable.of_bound _ 1
 ·exact ae_of_all _ fun x=>by by_cases hx:x∈arc a ℓ<;>simp[aM,hx]
 ·change AEStronglyMeasurable
   ((arc a ℓ).indicator (fun _:a3=>(1:ℝ))) af
  exact(aestronglyMeasurable_indicator_iff (iZ a ℓ)).2
   aestronglyMeasurable_const
lemma kS{ℓ:ℝ}(qg:0≤ℓ)(px:ℓ≤1) : ∫ x:a3,aM 0 ℓ x ∂af=ℓ:=by
 rw[mE,←AddCircle.integral_preimage 1 0];simp only[zero_add];have uh:(fun x:ℝ=>aM 0 ℓ (x:a3)) =ᵐ[(volume:Measure ℝ).restrict (Ioc 0 1)] (Ioo 0 ℓ).indicator (fun _:ℝ=>(1:ℝ)):=by
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_le ((volume:Measure ℝ).ae_ne 1)]with x hx q8
  have uj:x ≠ 1:=by simpa only[Set.mem_ofPred_eq]using q8
  have ts:x∈Ico (0:ℝ) 1:=⟨hx.1.le,lt_of_le_of_ne hx.2 uj⟩;rw[aM];have heq:=equivIco_coe_eq
   (p:=(1:ℝ)) (a:=(0:ℝ)) (x:=x)
   (by simpa only[zero_add]using ts)
  simp only[arc,sub_zero,heq,Set.mem_ofPred_eq,indicator_apply,Set.mem_Ioo];split_ifs<;>simp_all
 rw[integral_congr_ae uh,setIntegral_indicator measurableSet_Ioo];rw[inter_eq_right.2]
 ·simp[qg]
 ·intro x hx;exact⟨hx.1,hx.2.le.trans px⟩
lemma mr(a x:a3)(ℓ:ℝ):aM a ℓ (a+x)=aM 0 ℓ x:=by
 simp only[aM];congr 1;simp[arc]
lemma mv(a:a3){ℓ:ℝ}(qg:0≤ℓ)(px:ℓ≤1) : ∫ x:a3,aM a ℓ x ∂af=ℓ:=by
 have hi:=MeasurePreserving.integral_comp
  (measurePreserving_add_left af a)
  (MeasurableEquiv.addLeft a).measurableEmbedding (aM a ℓ)
 calc
  (∫ x:a3,aM a ℓ x ∂af) = ∫ x:a3,aM 0 ℓ x ∂af:=by
   rw[←hi];apply integral_congr_ae;exact ae_of_all _ fun x=>mr a x ℓ
  _=ℓ:=kS qg px
lemma dN
  {a x y:a3} {ℓ η:ℝ} (_j:0 < η) (mI:ℓ+2*η≤1)
  (hx:x∈arc a ℓ) (qj:ar (x-y) < η):y∈arc (a-(η:a3)) (ℓ+2*η):=by
 let r:ℝ:=((equivIco 1 0) (x-a):ℝ)
 let e:ℝ:=((equivIco 1 (-(1/2:ℝ))) (y-x):ℝ)
 have tu:r∈Ico (0:ℝ) 1:=by simpa[r]using (equivIco 1 0 (x-a)).property
 have rY:e∈Ico (-(1/2:ℝ)) (1/2):=by
  have hp:=(equivIco 1 (-(1/2:ℝ)) (y-x)).property;dsimp[e];constructor
  ·exact hp.1
  ·linarith[hp.2]
 have q6:(r:a3)=x-a:=by simp[r]
 have rZ:(e:a3)=y-x:=by simp[e]
 have tv : |e| = ar (y-x):=by
  symm;rw[ar,←rZ];exact(norm_coe_eq_abs_iff (1:ℝ) one_ne_zero).2 <| by
   rw[abs_le];constructor<;>linarith[rY.1,rY.2]
 have o3:ar (y-x) < η:=by
  calc
   ar (y-x)=ar (-(y-x)):=(kg _).symm
   _=ar (x-y):=by rw[neg_sub]
   _ < η:=qj
 have he : -η < e∧e < η:=by
  rw[←abs_lt,tv];exact o3
 have uk:r < ℓ:=by simpa only[arc,r,mem_ofPred_eq]using hx
 let s:ℝ:=η+r+e
 have tw:0 < s:=by dsimp[s]; linarith[tu.1,he.1]
 have qh:s < ℓ+2*η:=by dsimp[s]; linarith[uk,he.2]
 have tx:s∈Ico (0:ℝ) 1:=⟨tw.le,qh.trans_le mI⟩;have tz:(s:a3)=y-(a-(η:a3)):=by
  dsimp[s];rw[q6,rZ];abel
 change ((equivIco 1 0) (y-(a-(η:a3))):ℝ) < ℓ+2*η;rw[←tz,equivIco_coe_eq (by simpa only[zero_add]using tx)]
 exact qh
lemma n3(N:ℕ)(h:ℤ):(Finset.univ.filter fun p:Fin N × Fin N=>aF p=h).card≤N:=by
 let s:=Finset.univ.filter fun p:Fin N × Fin N=>aF p=h
 calc
  s.card≤(Finset.univ:Finset (Fin N)).card:=by
   apply card_le_card_of_injOn Prod.fst
   ·intro p hp;exact Finset.mem_univ _
   ·intro p hp q hq hpq;apply Prod.ext hpq;apply Fin.ext;have vF:=(mem_filter.mp hp).2;have vG:=(mem_filter.mp hq).2;unfold aF at vF vG;omega
  _=N:=by simp
lemma lR(N:ℕ)(h:ℤ):0≤aK N h:=by
 unfold aK;positivity
lemma lS{N:ℕ}(hN:0 < N)(h:ℤ):aK N h≤1:=by
 unfold aK;rw[div_le_one (Nat.cast_pos.mpr hN)];exact_mod_cast n3 N h
lemma ez{N:ℕ}(hN:0 < N)
  {f:a3→ℝ} (_p:Integrable f af)
  (um:∀ x,|f x|≤1) (h:ℤ):‖br N f h‖≤1:=by
 unfold br;rw[norm_mul];have uW:‖(aK N h:ℂ)‖≤1:=by
  rw[Complex.norm_real,norm_eq_abs,abs_of_nonneg (lR N h)];exact lS hN h
 have hint:‖∫ y:a3,(f y:ℂ)*character ((-h)•y) ∂af‖≤1:=by
  have hi:=norm_integral_le_of_norm_le_const
   (μ:=af) (f:=fun y:a3=>(f y:ℂ)*character ((-h)•y))
   (ae_of_all _ fun y=>by
    rw[norm_mul,iW,mul_one,Complex.norm_real,norm_eq_abs];exact um y)
  simpa using hi
 nlinarith[norm_nonneg ((aK N h:ℂ)),norm_nonneg (∫ y:a3,(f y:ℂ)*character ((-h)•y) ∂af)]
lemma kT(N:ℕ):Continuous (aO N):=by
 rw[show aO N=fun x=>‖ah N x‖ ^ 2/N by
  funext x;exact cY N x]
 apply Continuous.div_const;apply Continuous.pow;apply Continuous.norm;unfold ah;apply continuous_finsetSum;intro n hn;unfold character;exact continuous_subtype_val.comp
  (continuous_toCircle.comp (continuous_nsmul n))
lemma ig(N:ℕ)(x:a3):‖ah N x‖≤N:=by
 unfold ah;calc
  ‖∑ n∈range N,character (n•x)‖≤∑ n∈range N,‖character (n•x)‖:=norm_sum_le _ _
  _=N:=by simp
lemma lT(N:ℕ)(x:a3):aO N x≤N:=by
 rw[cY];by_cases hN:N=0
 ·simp[hN]
 ·rw[div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN))];have h:=ig N x;simpa[pow_two]using mul_self_le_mul_self (norm_nonneg _) h
lemma cR(N:ℕ)(x:a3):Integrable (fun y:a3=>aO N (x-y)) af:=by
 apply Integrable.of_bound
  ((kT N).comp
   (continuous_const.sub continuous_id)).aestronglyMeasurable N
 exact ae_of_all _ fun y=>by
  change |aO N (x-y)|≤(N:ℝ)
  rw[abs_of_nonneg (e7 N _)];exact lT N _
lemma n4(N:ℕ)(x:a3):aO N (-x)=aO N x:=by
 rw[cY,cY];congr 2;unfold ah;calc
  ‖∑ n∈range N,character (n • -x)‖=‖star (∑ n∈range N,character (n•x))‖:=by
   congr 1;change _=(starRingEnd ℂ) _;rw[map_sum];apply sum_congr rfl;intro n hn;rw[smul_neg,oJ];rfl
  _=_:=Complex.norm_conj _
lemma eO{N:ℕ}(hN:0 < N)(x:a3) : ∫ y:a3,aO N (x-y) ∂af=1:=by
 calc
  ∫ y:a3,aO N (x-y) ∂af = ∫ y:a3,aO N (y-x) ∂af:=by
   apply integral_congr_ae;filter_upwards []with y
   rw[show x-y = -(y-x) by abel,n4]
  _ = ∫ y:a3,aO N y ∂af:=by simpa only[sub_eq_add_neg]using integral_add_right_eq_self (aO N) (-x)
  _=1:=lB hN
def aC(E:Set a3)(x:a3):ℝ:=by
 classical
 exact if x∈E then 1 else 0
lemma kv{N:ℕ}(hN:0 < N)
  {η:ℝ} (hη:0 < η) {E:Set a3} (hE:MeasurableSet E)
  {x:a3} (r0:∀ y,y ∉ E→η≤ar (x-y)):1 ≤ d9 N (aC E) x+1/(4*N*η^2):=by
 let K:a3→ℝ:=fun y=>aO N (x-y)
 let f:a3→ℝ:=fun y=>aC E y*K y
 let t:ℝ:=1/(4*N*η^2)
 have hK:Integrable K af:=cR N x;have hf:Integrable f af:=by
  have hi:=hK.indicator hE;apply hi.congr;filter_upwards []with y
  simp[f,K,aC,indicator]
 have ht:Integrable (fun y:a3=>t) af:=integrable_const t
 have pk:K≤fun y=>f y+t:=by
  intro y;have uo:0 ≤ t:=by dsimp[t]; positivity
  by_cases hy:y∈E
  ·dsimp[f];simp only[aC,hy,if_true,one_mul];exact le_add_of_nonneg_right uo
  ·dsimp[f];simp only[aC,hy,if_false,zero_mul,zero_add];exact ft hN hη (r0 y hy)
 have hi:=integral_mono hK (hf.add ht) pk;rw[eO hN x]at hi;change 1≤∫ y:a3,f y+(fun _:a3=>t) y ∂af at hi
 rw[integral_add hf ht,integral_const]at hi;simpa[d9,f,K,t]using hi
lemma kx{N:ℕ}(hN:0 < N)
  {η:ℝ} (hη:0 < η) {E:Set a3} (hE:MeasurableSet E)
  {x:a3} (r0:∀ y,y∈E→η≤ar (x-y)):d9 N (aC E) x≤1/(4*N*η^2):=by
 let K:a3→ℝ:=fun y=>aO N (x-y)
 let f:a3→ℝ:=fun y=>aC E y*K y
 let t:ℝ:=1/(4*N*η^2)
 have hK:Integrable K af:=cR N x;have hf:Integrable f af:=by
  have hi:=hK.indicator hE;apply hi.congr;filter_upwards []with y
  simp[f,K,aC,indicator]
 have ht:Integrable (fun _:a3=>t) af:=integrable_const t
 have pk:f≤fun _=>t:=by
  intro y;have uo:0 ≤ t:=by dsimp[t]; positivity
  by_cases hy:y∈E
  ·dsimp[f];simp only[aC,hy,if_true,one_mul];exact ft hN hη (r0 y hy)
  ·dsimp[f];simp only[aC,hy,if_false,zero_mul];exact uo
 have hi:=integral_mono hf ht pk;rw[integral_const]at hi;simpa[d9,f,K,t]using hi
def ay(N:ℕ):Finset ℤ:=(ai N).erase 0
lemma ld{N:ℕ}(hN:0 < N):0∈ai N:=by
 unfold ai;apply Finset.mem_image.2;exact⟨(⟨0,hN⟩,⟨0,hN⟩),Finset.mem_univ _,by simp[aF]⟩
lemma mw{N:ℕ}(hN:0 < N):aK N 0=1:=by
 unfold aK aF;have qf:(Finset.univ.filter fun p:Fin N × Fin N=>(p.1.val:ℤ)-p.2.val=0).card=N:=by
  rw[show (Finset.univ.filter fun p:Fin N × Fin N=>(p.1.val:ℤ)-p.2.val=0)=Finset.univ.image (fun j:Fin N=>(j,j)) by
   ext p;simp only[mem_filter,Finset.mem_univ,true_and,Finset.mem_image];constructor
   ·intro hp;have heq:p.1=p.2:=by
     apply Fin.ext;omega
    exact⟨p.1,by ext<;>simp[heq]⟩
   ·rintro⟨j,-,rfl⟩;simp]
  calc
   (Finset.univ.image (fun j:Fin N=>(j,j))).card=(Finset.univ:Finset (Fin N)).card:=Finset.card_image_of_injective _ fun i j h=>by simpa using congrArg Prod.fst h
   _=N:=by simp
 rw[qf,div_self (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN))]
lemma ky{N:ℕ}(hN:0 < N)
  {f:a3→ℝ}:br N f 0=((∫ x:a3,f x ∂af:ℝ):ℂ):=by
 unfold br;rw[mw hN];simp only[neg_zero,zero_smul,oo,mul_one];norm_num;exact integral_ofReal
lemma fD{N:ℕ}(hN:0 < N)
  {f:a3→ℝ} (hf:Integrable f af) (x:a3):d9 N f x=(∫ y:a3,f y ∂af)+cS (ay N) (br N f) x:=by
 rw[kR N hf];unfold cS ay;rw[←sum_erase_add (ai N)
  (fun h=>br N f h*character (h•x))
  (ld hN)]
 rw[ky hN];norm_num;ring
lemma hU(N:ℕ)(E:Set a3)(x:a3):0 ≤ d9 N (aC E) x:=by
 unfold d9;apply integral_nonneg;intro y;exact mul_nonneg (by unfold aC; split_ifs<;>positivity)
  (e7 N (x-y))
lemma h5{N:ℕ}(hN:0 < N)
  {η:ℝ} (hη:0 < η) {a:a3} {ℓ:ℝ}
  (mI:ℓ+2*η≤1) (x:a3):aM a ℓ x ≤ d9 N (aC (arc (a-(η:a3)) (ℓ+2*η))) x+1/(4*N*η^2):=by
 by_cases hx:x∈arc a ℓ
 ·have sE:aM a ℓ x=1:=by simp[aM,hx]
  rw[sE];apply kv hN hη
   (iZ (a-(η:a3)) (ℓ+2*η))
  intro y hy;by_contra o3;exact hy (dN hη mI hx
   (lt_of_not_ge o3))
 ·have sE:aM a ℓ x=0:=by simp[aM,hx]
  rw[sE];have hs:=hU N
   (arc (a-(η:a3)) (ℓ+2*η)) x
  positivity
lemma gu{N:ℕ}(hN:0 < N)
  {η:ℝ} (hη:0 < η) {a:a3} {ℓ:ℝ}
  (oa:ℓ≤1) (x:a3):d9 N (aC (arc (a+(η:a3)) (ℓ-2*η))) x-1/(4*N*η^2)≤aM a ℓ x:=by
 by_cases hx:x∈arc a ℓ
 ·have sE:aM a ℓ x=1:=by simp[aM,hx]
  rw[sE];have hs:d9 N (aC (arc (a+(η:a3)) (ℓ-2*η))) x≤1:=by
   unfold d9;calc
    (∫ y:a3,aC (arc (a+(η:a3)) (ℓ-2*η)) y*aO N (x-y) ∂af)≤∫ y:a3,aO N (x-y) ∂af:=by
     apply integral_mono_of_nonneg
     ·exact ae_of_all _ fun y=>mul_nonneg
       (by unfold aC; split_ifs<;>positivity)
       (e7 N (x-y))
     ·exact cR N x
     ·exact ae_of_all _ fun y=>by
       have hK:=e7 N (x-y);by_cases hy:y∈arc (a+(η:a3)) (ℓ-2*η)
       ·simp[aC,hy]
       ·simp[aC,hy,hK]
    _=1:=eO hN x
  have ht:0≤1/(4*(N:ℝ)*η^2):=by positivity
  linarith
 ·have hs:=kx hN hη
   (iZ (a+(η:a3)) (ℓ-2*η)) (x:=x)
  have r0:∀ y,y∈arc (a+(η:a3)) (ℓ-2*η)→η≤ar (x-y):=by
   intro y hy;by_contra o3;apply hx;have sF:ar (y-x) < η:=by
    rw[show y-x = -(x-y) by abel,kg]
    exact lt_of_not_ge o3
   have mI:(ℓ-2*η)+2*η≤1:=by linarith
   have hm:=dN hη (x:=y) (y:=x)
    (a:=a+(η:a3)) (ℓ:=ℓ-2*η) mI hy sF
   simpa only[sub_add_cancel,add_sub_cancel_right]using hm
  have:=hs r0;have sE:aM a ℓ x=0:=by simp[aM,hx]
  rw[sE];linarith
lemma jR(a:a3)(ℓ:ℝ):aC (arc a ℓ)=aM a ℓ:=by
 funext x;simp[aC,aM]
lemma cB(a:a3)(ℓ:ℝ):Integrable (aC (arc a ℓ)) af:=by
 rw[jR];exact lQ a ℓ
lemma fE(a:a3){ℓ:ℝ}(h0:0≤ℓ)(h1:ℓ≤1) : ∫ x:a3,aC (arc a ℓ) x ∂af=ℓ:=by
 rw[jR];exact mv a h0 h1
lemma kz{N:ℕ}(hN:0 < N)
  {η:ℝ} (hη:0 < η) {a:a3} {ℓ:ℝ}
  (qg:0≤ℓ) (_d:ℓ≤1):∃ b S c,b-ℓ≤2*η+1/(4*N*η^2)∧(∀ x,aM a ℓ x ≤ b+cS S c x)∧S⊆ay N∧(∀ h∈S,‖c h‖≤1):=by
 by_cases mI:ℓ+2*η≤1
 ·let f:=aC (arc (a-(η:a3)) (ℓ+2*η))
  let c:=br N f
  refine⟨ℓ+2*η+1/(4*N*η^2),ay N,c,by ring_nf; rfl,?_,Finset.Subset.rfl,?_⟩
  ·intro x;have hp:=h5 hN hη
    (a:=a) (ℓ:=ℓ) mI x
   have hf:Integrable f af:=by
    dsimp[f];exact cB _ _
   rw[fD hN hf]at hp;have hi:(∫ y:a3,f y ∂af)=ℓ+2*η:=by
    dsimp[f];exact fE _ (by linarith) mI
   rw[hi]at hp;dsimp[c];linarith
  ·intro h hh;dsimp[c,f];apply ez hN
    (cB _ _)
   intro x;by_cases hx:x∈arc (a-(η:a3)) (ℓ+2*η)<;>simp[aC,hx]
 ·refine⟨1,∅,fun _=>0,?_,?_,by simp,by simp⟩
  ·have ht:0≤1/(4*(N:ℝ)*η^2):=by positivity
   have hs:1 < ℓ+2*η:=lt_of_not_ge mI;linarith
  ·intro x;simp only[cS,sum_empty,Complex.zero_re,add_zero];unfold aM;split_ifs<;>norm_num
lemma kA{N:ℕ}(hN:0 < N)
  {η:ℝ} (hη:0 < η) {a:a3} {ℓ:ℝ}
  (_e:0≤ℓ) (px:ℓ≤1):∃ b S c,ℓ-b≤2*η+1/(4*N*η^2)∧(∀ x,b+cS S c x≤aM a ℓ x)∧S⊆ay N∧(∀ h∈S,‖c h‖≤1):=by
 by_cases mI:2*η≤ℓ
 ·let f:=aC (arc (a+(η:a3)) (ℓ-2*η))
  let c:=br N f
  refine⟨ℓ-2*η-1/(4*N*η^2),ay N,c,by ring_nf; rfl,?_,Finset.Subset.rfl,?_⟩
  ·intro x;have hp:=gu hN hη
    (a:=a) (ℓ:=ℓ) px x
   have hf:Integrable f af:=by
    dsimp[f];exact cB _ _
   rw[fD hN hf]at hp;have hi:(∫ y:a3,f y ∂af)=ℓ-2*η:=by
    dsimp[f];apply fE
    ·linarith
    ·linarith
   rw[hi]at hp;dsimp[c];linarith
  ·intro h hh;dsimp[c,f];apply ez hN
    (cB _ _)
   intro x;by_cases hx:x∈arc (a+(η:a3)) (ℓ-2*η)<;>simp[aC,hx]
 ·refine⟨0,∅,fun _=>0,?_,?_,by simp,by simp⟩
  ·have ht:0≤1/(4*(N:ℝ)*η^2):=by positivity
   have hs:ℓ<2*η:=lt_of_not_ge mI;linarith
  ·intro x;simp only[cS,sum_empty,Complex.zero_re,add_zero];unfold aM;split_ifs<;>norm_num
lemma dD{F:Finset a3}(hF:F.Nonempty)(c:ℤ→ℂ)(h:ℤ)(hc:‖c h‖≤1):bL F c h≤av F h:=by
 unfold bL av;gcongr;simpa only[one_mul]using mul_le_mul_of_nonneg_right hc (norm_nonneg (∑ x∈F,character (h•x)))
lemma lC{F:Finset a3}(hF:F.Nonempty)
  {N:ℕ} (hN:0 < N) {η:ℝ} (hη:0 < η)
  (a:a3) {ℓ:ℝ} (oa:ℓ∈Icc (0:ℝ) 1) : |g7 F a ℓ-ℓ|≤2*η+1/(4*N*η^2)+2*∑ h∈ay N,av F h:=by
 obtain⟨bp,Sp,cp,vH,vI,vJ,vK⟩:=kz hN hη oa.1 oa.2;obtain⟨bm,Sm,cm,vL,uq,vM,vN⟩:=kA hN hη oa.1 oa.2;have mJ:0≤2*η+1/(4*(N:ℝ)*η^2):=by positivity
 have uX:=gn hF a ℓ
  (2*η+1/(4*N*η^2)) bp bm Sp Sm cp cm
  mJ vH vL vI uq
 have hp:∑ h∈Sp,bL F cp h≤∑ h∈ay N,av F h:=by
  calc
   _≤∑ h∈Sp,av F h:=by
    gcongr with h hh
    exact dD hF cp h (vK h hh)
   _≤_:=sum_le_sum_of_subset_of_nonneg vJ
    (fun h _ _=>fC F h)
 have hm:∑ h∈Sm,bL F cm h≤∑ h∈ay N,av F h:=by
  calc
   _≤∑ h∈Sm,av F h:=by
    gcongr with h hh
    exact dD hF cm h (vN h hh)
   _≤_:=sum_le_sum_of_subset_of_nonneg vM
    (fun h _ _=>fC F h)
 linarith
lemma k9(F:Finset a3)(hF:F.Nonempty)
  {N:ℕ} (hN:0 < N) {η:ℝ} (hη:0 < η):au F≤2*η+1/(4*N*η^2)+2*∑ h∈ay N,av F h:=by
 apply hQ;intro a ℓ oa;exact lC hF hN hη a oa
lemma mc{M:ℕ}{h:ℤ}(hh:h∈ai M) : |(h:ℝ)| < M:=by
 rw[ai,Finset.mem_image]at hh;obtain⟨p,-,rfl⟩:=hh;unfold aF;rw[abs_lt];have uY:(p.1.val:ℤ)<(M:ℤ):=by exact_mod_cast p.1.isLt
 have sG:(p.2.val:ℤ)<(M:ℤ):=by exact_mod_cast p.2.isLt
 constructor
 ·exact_mod_cast (show -(M:ℤ)<(p.1.val:ℤ)-p.2.val by omega)
 ·exact_mod_cast (show (p.1.val:ℤ)-p.2.val<(M:ℤ) by omega)
lemma je(M:ℕ):(ay M).card≤M^2:=by
 calc
  (ay M).card≤(ai M).card:=by exact card_erase_le
  _≤(Finset.univ:Finset (Fin M × Fin M)).card:=by
   unfold ai;exact card_image_le
  _=M^2:=by simp[pow_two]
lemma h6{d:ℕ}{u:Fin d→a3}
  {c:ℝ} (hc:0 < c)
  (hu:∀ h:ℤ,h ≠ 0→c * |(h:ℝ)| ^ (-(3:ℝ))≤a9 u h)
  {h:ℤ} (hh:h ≠ 0):0 < a9 u h:=by
 have r2:0 < |(h:ℝ)|:=abs_pos.mpr (by exact_mod_cast hh)
 exact(mul_pos hc (rpow_pos_of_pos r2 _)).trans_le (hu h hh)
lemma en
  {u:Fin 32→a3} (b7:b2.aW u)
  {c:ℝ} (hc:0 < c)
  (hu:∀ h:ℤ,h ≠ 0→c * |(h:ℝ)| ^ (-(3:ℝ))≤a9 u h)
  {N:ℕ} (hN:0 < N) (x:a3) {h:ℤ} (hh:h ≠ 0):av (a5 u N x) h≤c⁻¹ * |(h:ℝ)| ^ 3/(N:ℝ)^32:=by
 have qc:0 < a9 u h:=h6 hc hu hh;have hz:∀ i:Fin 32,h•u i ≠ 0:=by
  intro i hi;have hzero:a9 u h=0:=by
   unfold a9;apply prod_eq_zero (Finset.mem_univ i);simp[hi,ar]
  linarith
 have qU:=fh b7 hN x h hz;have td:1≤(2:ℝ)^(32:ℕ):=one_le_pow₀ (by norm_num)
 have oV:0<(2:ℝ)^(32:ℕ)*a9 u h:=mul_pos (by positivity) qc
 have tA:((2:ℝ)^(32:ℕ)*a9 u h)⁻¹≤(a9 u h)⁻¹:=by exact(inv_le_inv₀ oV qc).2 (by nlinarith)
 have r2:0 < |(h:ℝ)|:=abs_pos.mpr (by exact_mod_cast hh)
 have ju:=hu h hh;have qV : |(h:ℝ)| ^ (-(3:ℝ))=(|(h:ℝ)| ^ 3)⁻¹:=by
  rw[show (-(3:ℝ)) = -(3:ℕ) by norm_num,rpow_neg_natCast]
  simp
 rw[qV]at ju;have uZ:(a9 u h)⁻¹≤c⁻¹ * |(h:ℝ)| ^ 3:=by
  have tB:0 < |(h:ℝ)| ^ 3:=by positivity
  have sH:0 < c*(|(h:ℝ)| ^ 3)⁻¹:=mul_pos hc (inv_pos.mpr tB)
  have rv:c*(|(h:ℝ)| ^ 3)⁻¹≤a9 u h:=ju
  have hi:=(inv_le_inv₀ qc sH).2 rv;calc
   (a9 u h)⁻¹≤(c*(|(h:ℝ)| ^ 3)⁻¹)⁻¹:=hi
   _=c⁻¹ * |(h:ℝ)| ^ 3:=by field_simp
 calc
  av (a5 u N x) h≤(((2:ℝ)^32*a9 u h)⁻¹/(N:ℝ)^32):=qU
  _≤(a9 u h)⁻¹/(N:ℝ)^32:=by gcongr
  _≤c⁻¹ * |(h:ℝ)| ^ 3/(N:ℝ)^32:=by gcongr
lemma eI
  {u:Fin 32→a3} (b7:b2.aW u)
  {c:ℝ} (hc:0 < c)
  (hu:∀ h:ℤ,h ≠ 0→c * |(h:ℝ)| ^ (-(3:ℝ))≤a9 u h)
  {N:ℕ} (hN:0 < N) (x:a3):(∑ h∈ay (N^6),av (a5 u N x) h)≤c⁻¹/(N:ℝ)^2:=by
 let M:ℕ:=N^6
 have hM:0 < M:=by dsimp[M]; positivity
 have oQ:∀ h∈ay M,av (a5 u N x) h≤c⁻¹*(M:ℝ)^3/(N:ℝ)^32:=by
  intro h hh;have vO:h ≠ 0:=(mem_erase.mp hh).1;have r2:=mc (mem_erase.mp hh).2;have tB : |(h:ℝ)| ^ 3≤(M:ℝ)^3:=by gcongr
  have wd:0≤c⁻¹:=inv_nonneg.mpr hc.le;calc
   av (a5 u N x) h≤c⁻¹ * |(h:ℝ)| ^ 3/(N:ℝ)^32:=en b7 hc hu hN x vO
   _≤c⁻¹*(M:ℝ)^3/(N:ℝ)^32:=by gcongr
 calc
  (∑ h∈ay (N^6),av (a5 u N x) h)=∑ h∈ay M,av (a5 u N x) h:=by rfl
  _≤∑ _h∈ay M,(c⁻¹*(M:ℝ)^3/(N:ℝ)^32):=by
   gcongr with h hh
   exact oQ h hh
  _=(ay M).card*(c⁻¹*(M:ℝ)^3/(N:ℝ)^32):=by simp only[sum_const,nsmul_eq_mul]
  _≤(M:ℝ)^2*(c⁻¹*(M:ℝ)^3/(N:ℝ)^32):=by
   gcongr;exact_mod_cast je M
  _=c⁻¹/(N:ℝ)^2:=by
   dsimp[M];push_cast;field_simp
lemma eS
  {u:Fin 32→a3} (b7:b2.aW u)
  {c:ℝ} (hc:0 < c)
  (hu:∀ h:ℤ,h ≠ 0→c * |(h:ℝ)| ^ (-(3:ℝ))≤a9 u h)
  {N:ℕ} (hN:0 < N) (x:a3):au (a5 u N x)≤((9/4:ℝ)+2*c⁻¹)/(N:ℝ)^2:=by
 have hF:(a5 u N x).Nonempty:=by
  rw[←card_pos,aU b7];positivity
 let η:ℝ:=1/(N:ℝ)^2
 have hη:0 < η:=by dsimp[η]; positivity
 have hM:0 < N^6:=by positivity
 have H:=k9
  (a5 u N x) hF hM hη
 have hsum:=eI
  b7 hc hu hN x
 change au (a5 u N x)≤((9/4:ℝ)+2*c⁻¹)/(N:ℝ)^2;dsimp[η]at H;norm_cast at H;have wg:(0:ℝ) < N:=by positivity
 calc
  au (a5 u N x)≤2*(1/(N:ℝ)^2)+1/(4*(N:ℝ)^6*(1/(N:ℝ)^2)^2)+2*∑ h∈ay (N^6),av (a5 u N x) h:=by simpa using H
  _≤2*(1/(N:ℝ)^2)+1/(4*(N:ℝ)^6*(1/(N:ℝ)^2)^2)+2*(c⁻¹/(N:ℝ)^2):=by gcongr
  _=((9/4:ℝ)+2*c⁻¹)/(N:ℝ)^2:=by
   field_simp;ring
lemma cb
  {u:Fin 32→a3} (b7:b2.aW u)
  {c:ℝ} (hc:0 < c)
  (hu:∀ h:ℤ,h ≠ 0→c * |(h:ℝ)| ^ (-(3:ℝ))≤a9 u h):∃ K:ℝ,0 < K∧∀ N:ℕ,0 < N→∀ x:a3,au (a5 u N x)≤K*(N:ℝ)^(-(2:ℝ)):=by
 refine⟨(9/4:ℝ)+2*c⁻¹,by positivity,fun N hN x=>?_⟩
 have H:=eS b7 hc hu hN x;rw[show (-(2:ℝ)) = -(2:ℕ) by norm_num,rpow_neg_natCast]
 simp only[zpow_neg];simpa[div_eq_mul_inv,mul_assoc]using H
end
end Erdos1124.a0
end
section
open Equiv
open AddCircle
open Finset
namespace Erdos1124.a8
noncomputable section
open a0
abbrev cK:=a0.a3
abbrev a2:ℕ:=32
abbrev b9:ℕ:=a2+a2
def fR(z:cK):a6.ax 2:=![z,0]
def eo(z:cK):a6.ax 2:=![0,z]
@[simp] lemma ou(z:cK):fR z 0=z:=rfl
@[simp] lemma oF(z:cK):fR z 1=0:=rfl
@[simp] lemma oc(z:cK):eo z 0=0:=rfl
@[simp] lemma ov(z:cK):eo z 1=z:=rfl
abbrev cd:Fin a2 ⊕ Fin a2 ≃ Fin b9:=finSumFinEquiv
def aq(u v:Fin a2→cK):Fin b9→a6.ax 2:=fun i=>Sum.elim (fun j=>fR (u j))
  (fun j=>eo (v j)) (cd.symm i)
@[simp] lemma md(u v:Fin a2→cK)(i:Fin a2):aq u v (cd (Sum.inl i))=fR (u i):=by simp[aq]
@[simp] lemma lU(u v:Fin a2→cK)(i:Fin a2):aq u v (cd (Sum.inr i))=eo (v i):=by
 unfold aq;rw[symm_apply_apply];rfl
@[simp] lemma oG(u v:Fin a2→cK)(i:Fin a2):aq u v (Fin.castAdd a2 i)=fR (u i):=by simpa[cd]using md u v i
@[simp] lemma lD(u v:Fin a2→cK)(i:Fin a2):aq u v (Fin.natAdd a2 i)=eo (v i):=by simpa[cd]using lU u v i
@[simp] lemma oM(u v:Fin a2→cK)(i:Fin a2):aq u v (Fin.addNat i a2)=eo (v i):=by
 rw[show Fin.addNat i a2=Fin.natAdd a2 i by
  apply Fin.ext;simp]
 exact lD u v i
def dn:(Fin b9→ℤ) ≃ (Fin a2→ℤ) × (Fin a2→ℤ):=(arrowCongr cd (Equiv.refl ℤ)).symm.trans (sumArrowEquivProdArrow _ _ _)
@[simp] lemma pb(n:Fin b9→ℤ)(i:Fin a2):(dn n).1 i=n (cd (Sum.inl i)):=rfl
@[simp] lemma pc(n:Fin b9→ℤ)(i:Fin a2):(dn n).2 i=n (cd (Sum.inr i)):=rfl
def aD(u:Fin a2→cK)(n:Fin a2→ℤ):cK:=∑ i,n i•u i
lemma dB(u v:Fin a2→cK)(n:Fin b9→ℤ):a6.bq (aq u v) n = ![aD u (dn n).1,aD v (dn n).2]:=by
 funext j;simp only[a6.bq,Finset.sum_apply,Pi.smul_apply];fin_cases j<;>rw[←Equiv.sum_comp cd (fun i=>n i•aq u v i _)]<;>simp[aD]
def aW(u:Fin a2→cK):Prop:=Function.Injective (aD u)
lemma me{u v:Fin a2→cK}(hu:aW u)(hv:aW v):a6.Free (aq u v):=by
 intro a b hab;apply dn.injective;apply Prod.ext
 ·apply hu;have h:=congrFun hab 0;simpa[dB]using h
 ·apply hv;have h:=congrFun hab 1;simpa[dB]using h
def dq(N:ℕ):(Fin b9→Fin N) ≃ (Fin a2→Fin N) × (Fin a2→Fin N):=(arrowCongr cd (Equiv.refl (Fin N))).symm.trans (sumArrowEquivProdArrow _ _ _)
@[simp] lemma pY{N:ℕ}(a:Fin b9→Fin N)(i:Fin a2):(dq N a).1 i=a (cd (Sum.inl i)):=rfl
@[simp] lemma pZ{N:ℕ}(a:Fin b9→Fin N)(i:Fin a2):(dq N a).2 i=a (cd (Sum.inr i)):=rfl
def dC(u:Fin a2→cK)(x:cK)
  {N:ℕ} (a:Fin a2→Fin N):cK:=aD u (-c3.bJ a)+x
lemma ka(u v:Fin a2→cK)(x:a6.ax 2)
  {N:ℕ} (a:Fin b9→Fin N):a6.m9 (aq u v) x a = ![dC u (x 0) (dq N a).1,dC v (x 1) (dq N a).2]:=by
 have ur:(dn (-c3.bJ a)).1 = -c3.bJ (dq N a).1:=by
  funext i;simp[c3.bJ]
 have uu:(dn (-c3.bJ a)).2 = -c3.bJ (dq N a).2:=by
  funext i;simp[c3.bJ]
 rw[a6.m9,dB];rw[ur,uu];funext j;fin_cases j<;>simp[dC]
def cF{m q N:ℕ}(iH j0:Fin (m*q) ≃ (Fin a2→Fin N)):a1.b8 2 m q ≃ (Fin b9→Fin N):=(finTwoArrowEquiv (Fin m × Fin q)).trans ((finProdFinEquiv.prodCongr finProdFinEquiv).trans ((iH.prodCongr j0).trans (dq N).symm))
@[simp] lemma mU{m q N:ℕ}(iH j0:Fin (m*q) ≃ (Fin a2→Fin N))(p:a1.b8 2 m q):(dq N (cF iH j0 p)).1=iH (finProdFinEquiv (p 0)):=by simp[cF]
@[simp] lemma mV{m q N:ℕ}(iH j0:Fin (m*q) ≃ (Fin a2→Fin N))(p:a1.b8 2 m q):(dq N (cF iH j0 p)).2=j0 (finProdFinEquiv (p 1)):=by simp[cF]
def aH{m q N:ℕ}(u v:Fin a2→cK)(x:a6.ax 2)(iH j0:Fin (m*q) ≃ (Fin a2→Fin N)):Fin 2→Fin (m*q)→ℝ
 | 0,j=>((equivIco 1 0) (dC u (x 0) (iH j)):ℝ)
 | 1,j=>((equivIco 1 0) (dC v (x 1) (j0 j)):ℝ)
def bW(y:a1.Point 2):a6.ax 2:=fun i=>(y i:cK)
lemma fi{m q N:ℕ}(u v:Fin a2→cK)(x:a6.ax 2)(iH j0:Fin (m*q) ≃ (Fin a2→Fin N))(p:a1.b8 2 m q):bW (a1.bu (aH u v x iH j0) p)=a6.m9 (aq u v) x (cF iH j0 p):=by
 rw[ka];funext j;fin_cases j<;>simp[bW,a1.bu,aH,coe_equivIco]
lemma mf{m q N:ℕ}(e:Fin (m*q) ≃ (Fin a2→Fin N)):m*q=N^a2:=by simpa using Fintype.card_congr e
lemma lE{m q N:ℕ}(e:Fin (m*q) ≃ (Fin a2→Fin N)):(m:ℝ)^2*(q:ℝ)^2=(N:ℝ)^b9:=by
 have h:(m:ℝ)*q=(N:ℝ)^a2:=by exact_mod_cast mf e
 rw[show (m:ℝ)^2*(q:ℝ)^2=((m:ℝ)*q)^2 by ring,h]
 norm_num[b9,a2,←pow_mul]
noncomputable def gK{m q N:ℕ}(u v:Fin a2→cK)(E:Set (a6.ax 2))(x:a6.ax 2)(iH j0:Fin (m*q) ≃ (Fin a2→Fin N)):ℕ:=by
 classical
 exact(univ.filter fun p:a1.b8 2 m q=>bW (a1.bu (aH u v x iH j0) p)∈E).card
lemma kB{m q N:ℕ}(u v:Fin a2→cK)(E:Set (a6.ax 2))(x:a6.ax 2)(iH j0:Fin (m*q) ≃ (Fin a2→Fin N)):a6.iy (aq u v) E N x=gK u v E x iH j0:=by
 classical
 unfold a6.iy gK;let _:=a6.aB (aq u v)
 rw[←Equiv.sum_comp (cF iH j0)
  (fun a=>if (-c3.bJ a +ᵥ x)∈E then 1 else 0)]
 rw[card_filter];apply sum_congr rfl;intro p hp;have heq:(-c3.bJ (cF iH j0 p) +ᵥ x)=bW (a1.bu (aH u v x iH j0) p):=by
  symm;change bW (a1.bu (aH u v x iH j0) p)=a6.m9 (aq u v) x (cF iH j0 p);exact fi u v x iH j0 p
 rw[heq]
lemma eA{m q N:ℕ}(u v:Fin a2→cK)(E:Set (a6.ax 2))(x:a6.ax 2)(iH j0:Fin (m*q) ≃ (Fin a2→Fin N)):a6.aJ (aq u v) E N x=a1.aL (fun p:a1.b8 2 m q=>bW (a1.bu (aH u v x iH j0) p)∈E):=by
 rw[a6.aJ,a1.aL];rw[kB];change (gK u v E x iH j0:ℝ)/(N:ℝ)^b9=(gK u v E x iH j0:ℝ)/((m:ℝ)^2*(q:ℝ)^2);rw[lE iH]
end
end Erdos1124.a8
end
section
open Equiv
open Real
open scoped ENNReal NNReal Topology
open Finset Function MeasureTheory Set Filter
namespace Erdos1124.ki
noncomputable section
abbrev a3:=a0.a3
def ij{d N:ℕ}{u:Fin d→a3}(hu:b2.aW u)(x:a3):(Fin d→Fin N) ≃ a0.a5 u N x:=ofBijective
  (fun a↦⟨a0.cE u x a,Finset.mem_image.mpr ⟨a,Finset.mem_univ a,rfl⟩⟩)
  ⟨fun a b h↦a0.dT hu x (Subtype.ext_iff.mp h),fun y↦by
    rcases Finset.mem_image.mp y.property with ⟨a,_,ha⟩
    refine⟨a,Subtype.ext ?_⟩;exact ha⟩
def ag{d m q N:ℕ}{u:Fin d→a3}(hu:b2.aW u)(x:a3)(kb:m*q=N^d):Fin (m*q) ≃ (Fin d→Fin N):=(finCongr (kb.trans (a0.aU hu N x).symm)).trans ((bC.dk
   (a0.a5 u N x)).trans (ij hu x).symm)
@[simp] lemma fS{d m q N:ℕ}
  {u:Fin d→a3} (hu:b2.aW u) (x:a3)
  (kb:m*q=N^d) (j:Fin (m*q)):a0.cE u x (ag hu x kb j)=bC.dk (a0.a5 u N x) (finCongr (kb.trans (a0.aU hu N x).symm) j):=by
 change ((ij hu x) ((ij hu x).symm (bC.dk (a0.a5 u N x) (finCongr (kb.trans (a0.aU hu N x).symm) j))):a3)=_;rw[apply_symm_apply]
lemma gv(u:Fin a8.a2→a3)(x:a3)
  {N:ℕ} (a:Fin a8.a2→Fin N):a8.dC u x a=a0.cE u x a:=by
 simp only[a8.dC,a0.cE,a8.aD,c3.bJ,Pi.neg_apply,neg_zsmul];congr 1;rw[←sum_neg_distrib];apply sum_congr rfl;intro i _;simp
lemma bf
  {m q N:ℕ}
  {u v:Fin a8.a2→a3}
  (hu:b2.aW u) (hv:b2.aW v)
  (x:a6.ax 2)
  (kb:m*q=N^a8.a2)
  (i:Fin 2) (j:Fin (m*q)):a8.aH u v x (ag hu (x 0) kb) (ag hv (x 1) kb) i j=match i with
   | 0=>bC.a7 (a0.a5 u N (x 0)) (finCongr (kb.trans (a0.aU hu N (x 0)).symm) j)
   | 1=>bC.a7 (a0.a5 v N (x 1)) (finCongr (kb.trans (a0.aU hv N (x 1)).symm) j):=by
 fin_cases i<;>simp only[a8.aH]<;>rw[gv,fS,bC.g1]
lemma kj{n m:ℕ}(h:n=m):StrictMono (finCongr h):=by
 intro i j hij;exact hij
lemma fb{n m:ℕ}(h:n=m)(y:Fin m→ℝ)(Δ:ℝ)(hy:a1.bb y Δ):a1.bb (fun i↦y (finCongr h i)) Δ:=by
 subst m;simpa using hy
lemma kC{n:ℕ}{y:Fin n→ℝ}
  {Δ Δ':ℝ} (hy:a1.bb y Δ)
  (hΔ:Δ≤Δ'):a1.bb y Δ':=by
 intro a b ha hab hb;exact(hy ha hab hb).trans hΔ
lemma jB{m q N:ℕ}
  {u v:Fin a8.a2→a3}
  (hu:b2.aW u) (hv:b2.aW v)
  (x:a6.ax 2)
  (kb:m*q=N^a8.a2):∀ i,StrictMono (a8.aH u v x
   (ag hu (x 0) kb)
   (ag hv (x 1) kb) i):=by
 intro i;fin_cases i
 ·change StrictMono (a8.aH u v x
   (ag hu (x 0) kb)
   (ag hv (x 1) kb) 0)
  rw[show a8.aH u v x (ag hu (x 0) kb) (ag hv (x 1) kb) 0=fun j↦bC.a7 (a0.a5 u N (x 0)) (finCongr (kb.trans (a0.aU hu N (x 0)).symm) j) by
   funext j;exact bf hu hv x kb 0 j]
  exact(bC.eN _).comp
   (kj _)
 ·change StrictMono (a8.aH u v x
   (ag hu (x 0) kb)
   (ag hv (x 1) kb) 1)
  rw[show a8.aH u v x (ag hu (x 0) kb) (ag hv (x 1) kb) 1=fun j↦bC.a7 (a0.a5 v N (x 1)) (finCongr (kb.trans (a0.aU hv N (x 1)).symm) j) by
   funext j;exact bf hu hv x kb 1 j]
  exact(bC.eN _).comp
   (kj _)
lemma kD{m q N:ℕ}
  {u v:Fin a8.a2→a3}
  (hu:b2.aW u) (hv:b2.aW v)
  (x:a6.ax 2)
  (kb:m*q=N^a8.a2):∀ i j,a8.aH u v x
   (ag hu (x 0) kb)
   (ag hv (x 1) kb) i j∈Set.Ico (0:ℝ) 1:=by
 intro i j;rw[bf hu hv x kb i j];split<;>apply bC.cJ
lemma fM{m q N:ℕ}
  {u v:Fin a8.a2→a3}
  (hu:b2.aW u) (hv:b2.aW v)
  (hN:0 < N) (x:a6.ax 2)
  (kb:m*q=N^a8.a2) (i:Fin 2):a1.bb
   (a8.aH u v x
    (ag hu (x 0) kb)
    (ag hv (x 1) kb) i)
   (match i with
   | 0=>2*a0.au
     (a0.a5 u N (x 0))
   | 1=>2*a0.au
     (a0.a5 v N (x 1))):=by
 have q0:(a0.a5 u N (x 0)).Nonempty:=by
  apply card_pos.mp;rw[a0.aU hu];positivity
 have q1:(a0.a5 v N (x 1)).Nonempty:=by
  apply card_pos.mp;rw[a0.aU hv];positivity
 fin_cases i
 ·change a1.bb
   (a8.aH u v x
    (ag hu (x 0) kb)
    (ag hv (x 1) kb) 0)
   (2*a0.au
    (a0.a5 u N (x 0)))
  rw[show a8.aH u v x (ag hu (x 0) kb) (ag hv (x 1) kb) 0=fun j↦bC.a7 (a0.a5 u N (x 0)) (finCongr (kb.trans (a0.aU hu N (x 0)).symm) j) by
   funext j;exact bf hu hv x kb 0 j]
  exact fb _ _ _
   (bC.cW q0)
 ·change a1.bb
   (a8.aH u v x
    (ag hu (x 0) kb)
    (ag hv (x 1) kb) 1)
   (2*a0.au
    (a0.a5 v N (x 1)))
  rw[show a8.aH u v x (ag hu (x 0) kb) (ag hv (x 1) kb) 1=fun j↦bC.a7 (a0.a5 v N (x 1)) (finCongr (kb.trans (a0.aU hv N (x 1)).symm) j) by
   funext j;exact bf hu hv x kb 1 j]
  exact fb _ _ _
   (bC.cW q1)
lemma dw(y:a1.Point 2):a8.bW y=aA.quotientMap (aj.c7 y):=rfl
lemma jf{y:a1.Point 2}(hy:∀ i,y i∈Set.Ico (0:ℝ) 1):a8.bW y∈a4.d8↔aj.c7 y∈a4.e6:=by
 rw[a4.h4,dw,aA.bj];exact hy
lemma iI{y:a1.Point 2}(hy:∀ i,y i∈Set.Ico (0:ℝ) 1):a8.bW y∈a4.c4↔aj.c7 y∈a4.dm:=by
 rw[a4.gp,dw,aA.bj];exact hy
lemma gL
  {n q N:ℕ} (hn:0 < n) (hq:0 < q)
  (kb:(4*n)*q=N^a8.a2)
  (na:625≤4*n)
  {u v:Fin a8.a2→a3}
  (hu:b2.aW u) (hv:b2.aW v)
  (Δ:ℝ) (mB:0 < Δ)
  (lv:1/(2*((4*n:ℕ):ℝ))≤Δ)
  (r3:Δ≤1/((4*n:ℕ):ℝ))
  (nm:∀ z:a3,a0.au (a0.a5 u N z)≤Δ/2)
  (nn:∀ z:a3,a0.au (a0.a5 v N z)≤Δ/2):∀ x:a6.ax 2,|a6.aJ (a8.aq u v) a4.d8 N x-a4.aN|≤(2:ℝ)^(3/4:ℝ)*(3:ℝ)^(2:ℕ)*Δ^(3/4:ℝ)∧|a6.aJ (a8.aq u v) a4.c4 N x-a4.aN|≤(2:ℝ)^(3/4:ℝ)*(3:ℝ)^(2:ℕ)*Δ^(3/4:ℝ):=by
 classical
 intro x;let iH:Fin ((4*n)*q) ≃ (Fin a8.a2→Fin N):=ag hu (x 0) kb
 let j0:Fin ((4*n)*q) ≃ (Fin a8.a2→Fin N):=ag hv (x 1) kb
 let eF:Fin 2→Fin ((4*n)*q)→ℝ:=a8.aH u v x iH j0
 have nJ:∀ i,StrictMono (eF i):=by exact jB hu hv x kb
 have mK:∀ i j,eF i j∈Set.Ico (0:ℝ) 1:=by exact kD hu hv x kb
 have hN:0 < N:=by
  by_contra h;have hzero:N=0:=Nat.eq_zero_of_not_pos h;subst N;norm_num[a8.a2]at kb;omega
 have nK:∀ i,a1.bb (eF i) Δ:=by
  intro i;apply kC
   (fM hu hv
    hN x kb i)
  fin_cases i
  ·have h:=nm (x 0);norm_num;linarith
  ·have h:=nn (x 1);norm_num;linarith
 have oY (p:a1.b8 2 (4*n) q) (y:a1.Point 2) (hy:∀ i,|y i-a1.bS p i|≤Δ):∀ i,|y i-a1.bS p i|≤1/(((4*n:ℕ):ℝ)):=by
  intro i;exact(hy i).trans r3
 have ml (p:a1.b8 2 (4*n) q):∀ i,a1.bu eF p i∈Set.Ico (0:ℝ) 1:=by
  intro i;exact mK i _
 have qx : |a1.aL (fun p:a1.b8 2 (4*n) q↦aj.c7 (a1.bu eF p)∈a4.e6)-a4.aN|≤(2:ℝ)^(3/4:ℝ)*(3:ℝ)^(2:ℕ)*Δ^(3/4:ℝ):=by
  apply a1.cV
   (Nat.mul_pos (by norm_num) hn) hq
   (aj.d1 (4*n) (Nat.mul_pos (by norm_num) hn))
   eF (aj.c7 ⁻¹' a4.e6)
   Δ (3/4:ℝ) a4.aN mB (by norm_num) lv
   nJ mK nK
  ·intro p hp y hy;exact aj.dV
    (Nat.mul_pos (by norm_num) hn) hq
    aj.bG
    p hp y (oY p y hy)
  ·intro p y su hy;exact aj.dW
    (Nat.mul_pos (by norm_num) hn) hq
    aj.bG
    p y su (oY p y hy)
  ·simpa[a4.aN]using aj.gF (4*n) (Nat.mul_pos (by norm_num) hn)
  ·simpa[a4.aN]using aj.gG (4*n) (Nat.mul_pos (by norm_num) hn)
  ·exact aj.dA
    hn na
 have py : |a1.aL (fun p:a1.b8 2 (4*n) q↦aj.c7 (a1.bu eF p)∈a4.dm)-a4.aN|≤(2:ℝ)^(3/4:ℝ)*(3:ℝ)^(2:ℕ)*Δ^(3/4:ℝ):=by
  apply a1.cV
   (Nat.mul_pos (by norm_num) hn) hq
   (aj.bY
    (4*n) (Nat.mul_pos (by norm_num) hn))
   eF (aj.c7 ⁻¹' a4.dm)
   Δ (3/4:ℝ) a4.aN mB (by norm_num) lv
   nJ mK nK
  ·intro p hp y hy;exact aj.dV
    (Nat.mul_pos (by norm_num) hn) hq
    aj.bw
    p hp y (oY p y hy)
  ·intro p y su hy;exact aj.dW
    (Nat.mul_pos (by norm_num) hn) hq
    aj.bw
    p y su (oY p y hy)
  ·simpa[a4.aN]using aj.fm (4*n) (Nat.mul_pos (by norm_num) hn)
  ·simpa[a4.aN]using aj.fp (4*n) (Nat.mul_pos (by norm_num) hn)
  ·exact aj.d3 hn na
 constructor
 ·rw[a8.eA u v
   a4.d8 x iH j0]
  have ow:a1.aL (fun p:a1.b8 2 (4*n) q↦a8.bW (a1.bu eF p)∈a4.d8)=a1.aL (fun p:a1.b8 2 (4*n) q↦aj.c7 (a1.bu eF p)∈a4.e6):=by
   have hf:(Finset.univ.filter fun p:a1.b8 2 (4*n) q↦a8.bW (a1.bu eF p)∈a4.d8)=(Finset.univ.filter fun p:a1.b8 2 (4*n) q↦aj.c7 (a1.bu eF p)∈a4.e6):=by
    ext p;simp only[mem_filter,Finset.mem_univ,true_and];exact jf (ml p)
   simp only[a1.aL,hf]
  change |a1.aL
   (fun p:a1.b8 2 (4*n) q↦a8.bW (a1.bu eF p)∈a4.d8)-a4.aN|≤_
  rw[ow];exact qx
 ·rw[a8.eA u v
   a4.c4 x iH j0]
  have ow:a1.aL (fun p:a1.b8 2 (4*n) q↦a8.bW (a1.bu eF p)∈a4.c4)=a1.aL (fun p:a1.b8 2 (4*n) q↦aj.c7 (a1.bu eF p)∈a4.dm):=by
   have hf:(Finset.univ.filter fun p:a1.b8 2 (4*n) q↦a8.bW (a1.bu eF p)∈a4.c4)=(Finset.univ.filter fun p:a1.b8 2 (4*n) q↦aj.c7 (a1.bu eF p)∈a4.dm):=by
    ext p;simp only[mem_filter,Finset.mem_univ,true_and];exact iI (ml p)
   simp only[a1.aL,hf]
  change |a1.aL
   (fun p:a1.b8 2 (4*n) q↦a8.bW (a1.bu eF p)∈a4.c4)-a4.aN|≤_
  rw[ow];exact py
def aS(S t:ℕ):ℕ:=2^(2*t-S-2)
def gM(S t:ℕ):ℕ:=2^(30*t+S)
lemma e8(S t:ℕ)(hS:S+2≤2*t):4*aS S t=2^(2*t-S):=by
 rw[aS,show 4=2^2 by norm_num,←pow_add]
 congr 1;omega
lemma lf(S t:ℕ)(hS:S+2≤2*t):(4*aS S t)*gM S t=(2^t)^a8.a2:=by
 rw[e8 S t hS,gM,←pow_add,←pow_mul];congr 1;norm_num[a8.a2];omega
lemma gw(S t:ℕ)(hS:S+2≤2*t):(4*aS S t)*2^S=(2^t)^2:=by
 rw[e8 S t hS,←pow_add,←pow_mul];congr 1;omega
lemma dY(S t:ℕ):0 < aS S t:=by
 unfold aS;positivity
lemma mL(S t:ℕ):0 < gM S t:=by
 unfold gM;positivity
lemma np(S t:ℕ)(hS:S+10≤2*t):625≤4*aS S t:=by
 rw[e8 S t (by omega)]
 calc
  625≤2^10:=by norm_num
  _≤2^(2*t-S):=Nat.pow_le_pow_right (by norm_num) (by omega)
lemma eP(K:ℝ)(S t:ℕ)(hK:2*K≤((2^S:ℕ):ℝ))(hS:S+2≤2*t):K*(((2^t:ℕ):ℝ)^(-(2:ℝ)))≤(1/(((4*aS S t:ℕ):ℝ)))/2:=by
 have ox:(0:ℝ)<((4*aS S t:ℕ):ℝ):=by exact_mod_cast Nat.mul_pos (by norm_num) (dY S t)
 have pz:(0:ℝ)<((2^t:ℕ):ℝ):=by positivity
 have oR:(0:ℝ)<((2^S:ℕ):ℝ):=by positivity
 have hmul:((4*aS S t:ℕ):ℝ)*((2^S:ℕ):ℝ)=((2^t:ℕ):ℝ)^2:=by exact_mod_cast gw S t hS
 rw[rpow_neg pz.le,rpow_two];change K/(((2^t:ℕ):ℝ)^2)≤1/((4*aS S t:ℕ):ℝ)/2;rw[div_div];apply (div_le_div_iff₀ (sq_pos_of_pos pz)
  (mul_pos ox (by norm_num))).2
 have hbound:=mul_le_mul_of_nonneg_left hK ox.le;nlinarith
lemma jg(S t:ℕ)(hS:S+2≤2*t):(1/(((4*aS S t:ℕ):ℝ)))^(3/4:ℝ)=(((2^S:ℕ):ℝ)^(3/4:ℝ))*(((2^t:ℕ):ℝ)^(-(3/2:ℝ))):=by
 have ox:(0:ℝ)<((4*aS S t:ℕ):ℝ):=by exact_mod_cast Nat.mul_pos (by norm_num) (dY S t)
 have pz:(0:ℝ)<((2^t:ℕ):ℝ):=by positivity
 have oR:(0:ℝ)<((2^S:ℕ):ℝ):=by positivity
 have hmul:((4*aS S t:ℕ):ℝ)*((2^S:ℕ):ℝ)=((2^t:ℕ):ℝ)^2:=by exact_mod_cast gw S t hS
 have hinv:1/((4*aS S t:ℕ):ℝ)=((2^S:ℕ):ℝ)/(((2^t:ℕ):ℝ)^2):=by
  field_simp;nlinarith
 rw[hinv,div_rpow oR.le (sq_nonneg _)];have pd:((((2^t:ℕ):ℝ)^2)^(3/4:ℝ))=(((2^t:ℕ):ℝ)^(3/2:ℝ)):=by
  rw[←rpow_natCast,←rpow_mul pz.le];norm_num
 rw[pd,rpow_neg pz.le];ring
lemma fu
  {u:Fin a8.a2→a3}
  (hu:b2.aW u):a8.aW u:=by
 intro a b hab;apply hu;simpa[a8.aD,b2.aD]using hab
lemma du
  {u v:Fin a8.a2→a3}
  (hu:b2.aW u) (hv:b2.aW v)
  (Ku Kv:ℝ) (tC:0 < Ku) (_k:0 < Kv)
  (nm:∀ N:ℕ,0 < N→∀ z:a3,a0.au (a0.a5 u N z)≤Ku*(N:ℝ)^(-(2:ℝ)))
  (nn:∀ N:ℕ,0 < N→∀ z:a3,a0.au (a0.a5 v N z)≤Kv*(N:ℝ)^(-(2:ℝ))):∃ (mM:ℕ) (K:ℝ),0 < mM∧0 < K∧∀ t:ℕ,mM ≤ t→∀ x:a6.ax 2,|a6.aJ (a8.aq u v) a4.d8 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-(3/2:ℝ)))∧|a6.aJ (a8.aq u v) a4.c4 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-(3/2:ℝ))):=by
 let nT:ℝ:=max Ku Kv
 have r4:0 < nT:=tC.trans_le (le_max_left _ _);have hpow:Tendsto (fun S:ℕ↦(2:ℝ)^S) atTop atTop:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 obtain⟨S,hS⟩:∃ S:ℕ,2*nT≤(2:ℝ)^S:=by
  obtain⟨S,hS⟩:=(eventually_atTop.1 (hpow.eventually_ge_atTop (2*nT)));exact⟨S,hS S le_rfl⟩
 let C:ℝ:=(2:ℝ)^(3/4:ℝ)*(3:ℝ)^(2:ℕ)
 let K:ℝ:=C*((2^S:ℕ):ℝ)^(3/4:ℝ)
 refine⟨S+10,K,by omega,?_,?_⟩
 ·dsimp[K,C];positivity
 ·intro t ht x;have vP:S+10≤2*t:=by omega
  have rx:S+2≤2*t:=by omega
  have hN:0<2^t:=by positivity
  have ry:Ku≤nT:=le_max_left _ _;have rz:Kv≤nT:=le_max_right _ _;have r5:2*nT≤(((2^S:ℕ):ℝ)):=by simpa using hS
  have sI:∀ z:a3,a0.au (a0.a5 u (2^t) z)≤(1/(((4*aS S t:ℕ):ℝ)))/2:=by
   intro z;calc
    a0.au (a0.a5 u (2^t) z)≤Ku*(((2^t:ℕ):ℝ)^(-(2:ℝ))):=nm _ hN z
    _≤nT*(((2^t:ℕ):ℝ)^(-(2:ℝ))):=mul_le_mul_of_nonneg_right ry (rpow_nonneg (by positivity) _)
    _≤(1/(((4*aS S t:ℕ):ℝ)))/2:=eP nT S t r5 rx
  have sJ:∀ z:a3,a0.au (a0.a5 v (2^t) z)≤(1/(((4*aS S t:ℕ):ℝ)))/2:=by
   intro z;calc
    a0.au (a0.a5 v (2^t) z)≤Kv*(((2^t:ℕ):ℝ)^(-(2:ℝ))):=nn _ hN z
    _≤nT*(((2^t:ℕ):ℝ)^(-(2:ℝ))):=mul_le_mul_of_nonneg_right rz (rpow_nonneg (by positivity) _)
    _≤(1/(((4*aS S t:ℕ):ℝ)))/2:=eP nT S t r5 rx
  have lv:1/(2*(((4*aS S t:ℕ):ℝ)))≤1/(((4*aS S t:ℕ):ℝ)):=by
   have hm:(0:ℝ)<((4*aS S t:ℕ):ℝ):=by exact_mod_cast Nat.mul_pos (by norm_num) (dY S t)
   apply (div_le_div_iff₀ (mul_pos (by norm_num) hm) hm).2
   nlinarith
  have pA:=gL
   (dY S t) (mL S t)
   (lf S t rx) (np S t vP)
   hu hv (1/(((4*aS S t:ℕ):ℝ)))
   (one_div_pos.mpr (by exact_mod_cast Nat.mul_pos (by norm_num) (dY S t)))
   lv le_rfl sI sJ x
  rw[jg S t rx]at pA;simpa[K,C,mul_assoc]using pA
lemma nU{d k:ℕ}(u:Fin d→a6.ax k)(E:Set (a6.ax k))(N:ℕ)(x:a6.ax k):a6.iy u E N x≤N^d:=by
 classical
 let:=a6.aB u
 unfold a6.iy;calc
  (∑ a:Fin d→Fin N,if (-c3.bJ a +ᵥ x)∈E then 1 else 0)≤∑ _a:Fin d→Fin N,1:=by
   apply sum_le_sum;intro a _;split<;>omega
  _=N^d:=by simp[Fintype.card_fin]
lemma n5{d k:ℕ}(u:Fin d→a6.ax k)(E:Set (a6.ax k)){N:ℕ}(hN:0 < N)(x:a6.ax k):a6.aJ u E N x∈Set.Icc (0:ℝ) 1:=by
 have pd:(0:ℝ)<(N:ℝ)^d:=by positivity
 constructor
 ·unfold a6.aJ;positivity
 ·rw[a6.aJ,div_le_one pd];exact_mod_cast nU u E N x
lemma fF(u:Fin a8.b9→a6.ax 2)(E:Set (a6.ax 2)){N:ℕ}(hN:0 < N)(x:a6.ax 2) : |a6.aJ u E N x-a4.aN|≤2:=by
 obtain⟨wh,wj⟩:=n5 u E hN x;have wk:0≤a4.aN:=a4.lP.le;have wm:a4.aN≤1:=by
  unfold a4.aN;nlinarith[pi_lt_four]
 rw[abs_le];constructor<;>linarith
lemma dE
  {X:Type*} (f:ℕ→X→ℝ) (mM:ℕ) (K M δ:ℝ)
  (hK:0 < K) (hM:0≤M) (_c:0 < δ)
  (mW:∀ q:ℕ,mM ≤ q→∀ x:X,|f q x|≤K*((((2^q:ℕ):ℝ))^(-1-δ)))
  (r6:∀ q:ℕ,q < mM→∀ x:X,|f q x|≤M):∃ C:ℝ,0 < C∧∀ q:ℕ,∀ x:X,|f q x| ≤ C*((((2^q:ℕ):ℝ))^(-1-δ)):=by
 let C:ℝ:=K+(∑ q∈Finset.range mM,M*((((2^q:ℕ):ℝ))^(1+δ)))
 have nL:∀ q:ℕ,0≤M*((((2^q:ℕ):ℝ))^(1+δ)):=by
  intro q;exact mul_nonneg hM (rpow_nonneg (by positivity) _)
 have o4:0≤∑ q∈Finset.range mM,M*((((2^q:ℕ):ℝ))^(1+δ)):=sum_nonneg fun q _↦nL q
 have hC:0 < C:=lt_of_lt_of_le hK (le_add_of_nonneg_right o4);refine⟨C,hC,fun q x↦?_⟩
 by_cases hq:mM ≤ q
 ·refine(mW q hq x).trans ?_;exact mul_le_mul_of_nonneg_right
   (show K ≤ C by exact le_add_of_nonneg_right o4)
   (rpow_nonneg (by positivity) _)
 ·have v3:q < mM:=Nat.lt_of_not_ge hq;have oS:q∈Finset.range mM:=Finset.mem_range.mpr v3;have oZ:M*((((2^q:ℕ):ℝ))^(1+δ))≤∑ r∈Finset.range mM,M*((((2^r:ℕ):ℝ))^(1+δ)):=by exact single_le_sum (fun r _↦nL r) oS
  have q2:M*((((2^q:ℕ):ℝ))^(1+δ)) ≤ C:=oZ.trans (le_add_of_nonneg_left hK.le);have hmul:=mul_le_mul_of_nonneg_right q2
   (rpow_nonneg (by positivity:(0:ℝ)≤((2^q:ℕ):ℝ))
    (-1-δ))
  refine(r6 q v3 x).trans ?_;calc
   M=(M*((((2^q:ℕ):ℝ))^(1+δ)))*((((2^q:ℕ):ℝ))^(-1-δ)):=by
    rw[mul_assoc,←rpow_add (by positivity:(0:ℝ)<((2^q:ℕ):ℝ))]
    have uv:(1+δ)+(-1-δ)=0:=by ring
    rw[uv,rpow_zero,mul_one]
   _ ≤ C*((((2^q:ℕ):ℝ))^(-1-δ)):=hmul
lemma dx
  {u v:Fin a8.a2→a3}
  (hu:b2.aW u) (hv:b2.aW v)
  (Ku Kv:ℝ) (tC:0 < Ku) (uw:0 < Kv)
  (nm:∀ N:ℕ,0 < N→∀ z:a3,a0.au (a0.a5 u N z)≤Ku*(N:ℝ)^(-(2:ℝ)))
  (nn:∀ N:ℕ,0 < N→∀ z:a3,a0.au (a0.a5 v N z)≤Kv*(N:ℝ)^(-(2:ℝ))):∃ K:ℝ,0 < K∧∀ t:ℕ,∀ x:a6.ax 2,|a6.aJ (a8.aq u v) a4.d8 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-(3/2:ℝ)))∧|a6.aJ (a8.aq u v) a4.c4 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-(3/2:ℝ))):=by
 obtain⟨mM,nT,s0,r4,mW⟩:=du hu hv Ku Kv tC uw nm nn;obtain⟨Kd,vQ,rA⟩:=dE
  (fun t x↦a6.aJ (a8.aq u v)
   a4.d8 (2^t) x-a4.aN)
  mM nT 2 (1/2:ℝ) r4 (by norm_num) (by norm_num)
  (fun t ht x↦by simpa only[show (-(3/2:ℝ)) = -1-1/2 by norm_num]
   using (mW t ht x).1)
  (fun t _l x↦fF
   (a8.aq u v) a4.d8
   (by positivity) x)
 obtain⟨Ks,wq,rB⟩:=dE
  (fun t x↦a6.aJ (a8.aq u v)
   a4.c4 (2^t) x-a4.aN)
  mM nT 2 (1/2:ℝ) r4 (by norm_num) (by norm_num)
  (fun t ht x↦by simpa only[show (-(3/2:ℝ)) = -1-1/2 by norm_num]
   using (mW t ht x).2)
  (fun t _l x↦fF
   (a8.aq u v) a4.c4
   (by positivity) x)
 refine⟨max Kd Ks,vQ.trans_le (le_max_left _ _),fun t x↦?_⟩
 have hr:0≤(((2^t:ℕ):ℝ)^(-(3/2:ℝ))):=rpow_nonneg (by positivity) _
 constructor
 ·have hd : |a6.aJ (a8.aq u v) a4.d8 (2^t) x-a4.aN|≤Kd*(((2^t:ℕ):ℝ)^(-(3/2:ℝ))):=by simpa only[show (-1-1/2:ℝ) = -(3/2:ℝ) by norm_num]using rA t x
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left Kd Ks) hr)
 ·have hs : |a6.aJ (a8.aq u v) a4.c4 (2^t) x-a4.aN|≤Ks*(((2^t:ℕ):ℝ)^(-(3/2:ℝ))):=by simpa only[show (-1-1/2:ℝ) = -(3/2:ℝ) by norm_num]using rB t x
  exact hs.trans (mul_le_mul_of_nonneg_right (le_max_right Kd Ks) hr)
lemma da:∃ (w:Fin a8.b9→a6.ax 2) (K:ℝ),a6.Free w∧0 < K∧∀ t:ℕ,∀ x:a6.ax 2,|a6.aJ w a4.d8 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-(3/2:ℝ)))∧|a6.aJ w a4.c4 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-(3/2:ℝ))):=by
 obtain⟨u,v,cu,cv,hu,hv,tp,ui,sK,sL⟩:=g8.fL;have rC:∀ h:ℤ,h ≠ 0→cu * |(h:ℝ)| ^ (-(3:ℝ))≤a0.a9 u h:=by
  intro h hh;simpa[g8.a9,a0.a9]using sK h hh
 have rD:∀ h:ℤ,h ≠ 0→cv * |(h:ℝ)| ^ (-(3:ℝ))≤a0.a9 v h:=by
  intro h hh;simpa[g8.a9,a0.a9]using sL h hh
 obtain⟨Ku,tC,nm⟩:=a0.cb hu tp rC;obtain⟨Kv,uw,nn⟩:=a0.cb hv ui rD;obtain⟨K,hK,tD⟩:=dx hu hv Ku Kv tC uw nm nn;refine⟨a8.aq u v,K,?_,hK,?_⟩
 ·exact a8.me
   (fu hu) (fu hv)
 ·exact tD
lemma e9:∃ (w:Fin a8.b9→a6.ax 2) (K δ:ℝ),a6.Free w∧0 < K∧0 < δ∧∀ t:ℕ,∀ x:a6.ax 2,|a6.aJ w a4.d8 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-1-δ))∧|a6.aJ w a4.c4 (2^t) x-a4.aN|≤K*(((2^t:ℕ):ℝ)^(-1-δ)):=by
 obtain⟨w,K,hw,hK,hbound⟩:=da;refine⟨w,K,(1/2:ℝ),hw,hK,by norm_num,?_⟩
 intro t x;simpa only[show (-1-(1/2:ℝ)) = -(3/2:ℝ) by norm_num]using hbound t x
end
end Erdos1124.ki
end
section
open Equiv
namespace Erdos1124
open Finset
namespace j1
universe u v
namespace nM
variable {I J:Type*} [Fintype I] [Fintype J]
def nq(k:J→ℕ)(P:J→Prop)[DecidablePred P] : ↑(Finset.univ.filter (fun s:Σ j,Fin (k j)↦P s.1)) ≃ Σ j : ↑(Finset.univ.filter P),Fin (k j.1) where
 toFun s:=⟨⟨s.1.1,by simpa only[mem_filter,mem_univ,true_and]using s.2⟩,s.1.2⟩
 invFun s:=⟨⟨s.1.1,s.2⟩,by simpa only[mem_filter,mem_univ,true_and]using s.1.2⟩
 left_inv s:=by simp
 right_inv s:=by simp
lemma nr(k:J→ℕ)(P:J→Prop)[DecidablePred P] : #(Finset.univ.filter (fun s:Σ j,Fin (k j)↦P s.1))=∑ j∈Finset.univ.filter P,k j:=by
 classical
 rw[←Fintype.card_coe,Fintype.card_congr (nq k P)];simp only[Fintype.card_sigma,Fintype.card_fin];exact sum_attach _ _
lemma p0[DecidableEq J](w:I→J→ℝ)(k:J→ℕ)(hw:∀ i j,0≤w i j)(tE:∀ i,∑ j,w i j=1)(tF:∀ j,∑ i,w i j=k j):∃ f:I→J,(∀ i,0 < w i (f i))∧∀ j,#{i | f i=j}=k j:=by
 classical
 let Slot:=Σ j,Fin (k j)
 let r:I → Slot→Prop:=fun i s↦0 < w i s.1
 have sw:∀ A:Finset I,#A≤#{s | ∃ i∈A,r i s}:=by
  intro A;let N:Finset J:={j | ∃ i∈A,0 < w i j}
  have hz:∀ j∈Finset.univ,j ∉ N→∑ i∈A,w i j=0:=by
   intro j _ hj;apply sum_eq_zero;intro i hi;apply le_antisymm
   ·exact not_lt.mp (fun hp↦hj (by
     simp only[N,mem_filter,mem_univ,true_and];exact⟨i,hi,hp⟩))
   ·exact hw i j
  have rE:(A.card:ℝ)≤∑ j∈N,(k j:ℝ):=by
   calc
    (A.card:ℝ)=∑ i∈A,∑ j,w i j:=by simp[tE]
    _=∑ j,∑ i∈A,w i j:=by rw[sum_comm]
    _=∑ j∈N,∑ i∈A,w i j:=by exact(sum_subset (by simp) hz).symm
    _≤∑ j∈N,∑ i,w i j:=by exact sum_le_sum fun j _↦sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun i _ _↦hw i j)
    _=∑ j∈N,(k j:ℝ):=by simp[tF]
  have hn:A.card≤∑ j∈N,k j:=by exact_mod_cast rE
  rw[show #{s | ∃ i∈A,r i s}=∑ j∈N,k j by simpa only[r,N,Slot]using nr k (fun j↦∃ i∈A,0 < w i j)]
  exact hn
 obtain⟨g,hg,vR⟩:=(Fintype.all_card_le_filter_rel_iff_exists_injective r).mp sw;let f:I→J:=fun i↦(g i).1
 have n9:Fintype.card I=Fintype.card Slot:=by
  calc
   Fintype.card I=∑ j,k j:=by
    have vS:(Fintype.card I:ℝ)=∑ j,(k j:ℝ):=by
     calc
      (Fintype.card I:ℝ)=∑ i,∑ j,w i j:=by simp[tE]
      _=∑ j,∑ i,w i j:=by rw[sum_comm]
      _=∑ j,(k j:ℝ):=by simp[tF]
    exact_mod_cast vS
   _=Fintype.card Slot:=by simp[Slot]
 have tG:Function.Bijective g:=(Fintype.bijective_iff_injective_and_card g).2 ⟨hg,n9⟩;refine⟨f,fun i↦vR i,?_⟩
 intro j;let eg:I ≃ Slot:=ofBijective g tG
 let ep : ↑({i | f i=j}:Finset I) ≃ {i // f i=j}:=(Equiv.refl I).subtypeEquiv (fun i↦by simp)
 let e : ↑({i | f i=j}:Finset I) ≃ Fin (k j):=ep.trans ((eg.subtypeEquiv (fun _↦Iff.rfl)).trans (sigmaSubtype j))
 rw[←Fintype.card_coe];exact(Fintype.card_congr e).trans (Fintype.card_fin (k j))
end nM
open Set
structure bA (X:Type u) (ι:Type v) [Fintype ι] where
 move:ι→Perm X
variable {X:Type u} {ι:Type v} [Fintype ι]
def bA.aR{R:Type*}[AddCommGroup R](G:bA X ι)(flow:X→ι→R)(x:X):R:=∑ i,(flow ((G.move i).symm x) i-flow x i)
abbrev jC(b:ℕ):=Set.Icc (-(b:ℤ)) (b:ℤ)
noncomputable instance (b:ℕ):Fintype (jC b):=by infer_instance
@[simp] lemma jC.q3(b:ℕ)(z:jC b) : |(z:ℤ)| ≤ b:=by
 rw[abs_le];exact z.2
def o5(G:bA X ι)(rhs:X→ℤ)(s:Finset X)(flow:X→ι→ℤ):Prop:=∀ x∈s,G.aR flow x=rhs x
lemma jS(G:bA X ι)(rhs:X→ℤ)(b:ℕ)(sM:∀ s:Finset X,∃ flow:X→ι→ℤ,(∀ x i,|flow x i| ≤ b)∧o5 G rhs s flow):∃ flow:X→ι→ℤ,(∀ x i,|flow x i| ≤ b)∧∀ x,G.aR flow x=rhs x:=by
 classical
 let K:=X→ι→jC b
 let C (x:X):Set K:=
  {flow | G.aR (fun y i↦(flow y i:ℤ)) x=rhs x}
 have wt:CompactSpace K:=by infer_instance
 have p3 (x:X):IsClosed (C x):=by
  change IsClosed {flow:X→ι→jC b |
   (∑ i,((flow ((G.move i).symm x) i:ℤ)-(flow x i:ℤ)))=rhs x}
  exact isClosed_eq
   (continuous_finsetSum Finset.univ fun i _↦(continuous_subtype_val.comp (continuous_apply_apply ((G.move i).symm x) i)).sub (continuous_subtype_val.comp (continuous_apply_apply x i)))
   continuous_const
 have ux (s:Finset X):(⋂ x∈s,C x).Nonempty:=by
  obtain⟨flow,hbound,pB⟩:=sM s;let pC:K:=fun x i↦⟨flow x i,(abs_le.mp (hbound x i))⟩
  refine⟨pC,?_⟩;simp only[mem_iInter];intro x hx;exact pB x hx
 obtain⟨flow,pB⟩:=(isCompact_univ:IsCompact (Set.univ:Set K)).inter_iInter_nonempty C p3 (fun s↦by simpa using ux s)
 refine⟨fun x i↦(flow x i:ℤ),?_,?_⟩
 ·exact fun x i↦jC.q3 b (flow x i)
 ·intro x;exact(Set.mem_iInter.mp pB.2 x)
def aV{V E R:Type*}[Fintype E][DecidableEq V][AddCommGroup R](src dst:E→V)(flow:E→R)(v:V):R:=(∑ e,if dst e=v then flow e else 0)-∑ e,if src e=v then flow e else 0
noncomputable def dr{V E:Type*}[DecidableEq V](src dst:E→V)(flow:E→ℝ)(e:E)(v:V):ℝ:=(if dst e=v then Int.fract (flow e) else 0)+if src e=v then 1-Int.fract (flow e) else 0
lemma kk{V E:Type*}[DecidableEq V](src dst:E→V)(flow:E→ℝ)(e:E)(v:V):0 ≤ dr src dst flow e v:=by
 simp only[dr];exact add_nonneg (by split_ifs<;>positivity) (by split_ifs<;>simp_all only[sub_nonneg,Int.fract_lt_one,le_of_lt,le_refl])
lemma nV{V E:Type*}[Fintype V][DecidableEq V](src dst:E→V)(flow:E→ℝ)(e:E):∑ v,dr src dst flow e v=1:=by
 simp only[dr,sum_add_distrib];rw[Fintype.sum_ite_eq (dst e) (fun _↦Int.fract (flow e)),Fintype.sum_ite_eq (src e) (fun _↦1-Int.fract (flow e))]
 ring
lemma n6{V E:Type*}[Fintype E][DecidableEq V](src dst:E→V)(flow:E→ℝ)(rhs:V→ℤ)(hdiv:∀ v,aV src dst flow v=rhs v)(v:V):∑ e,dr src dst flow e v=((#{e | src e=v}:ℤ)+rhs v-aV src dst (fun e↦⌊flow e⌋) v:ℤ):=by
 push_cast;rw[←hdiv v];simp only[dr,aV,Int.fract,sum_add_distrib];simp only[sum_ite,sum_const_zero,card_filter];simp_rw[sum_sub_distrib];push_cast;ring
lemma lF{V E:Type*}[Finite V][Fintype E][DecidableEq V](src dst:E→V)(flow:E→ℝ)(rhs:V→ℤ)(hdiv:∀ v,aV src dst flow v=rhs v):∃ cU:E→ℤ,(∀ v,aV src dst cU v=rhs v)∧∀ e,cU e = ⌊flow e⌋ ∨(cU e = ⌊flow e⌋ + 1∧0 < Int.fract (flow e)):=by
 classical
 let:=Fintype.ofFinite V
 let p4:V→ℤ:=fun v↦(#{e | src e=v}:ℤ)+rhs v-aV src dst (fun e↦⌊flow e⌋) v
 have qi (v:V):∑ e,dr src dst flow e v=(p4 v:ℝ):=by simpa only[p4]using n6 src dst flow rhs hdiv v
 have s3 (v:V):0≤p4 v:=by
  have hr:(0:ℝ)≤(p4 v:ℝ):=by
   rw[←qi v];exact sum_nonneg fun e _↦kk src dst flow e v
  exact_mod_cast hr
 let capacity:V→ℕ:=fun v↦(p4 v).toNat
 have fZ (v:V):∑ e,dr src dst flow e v=capacity v:=by
  rw[qi];exact_mod_cast (Int.toNat_of_nonneg (s3 v)).symm
 obtain⟨fv,qy,ow⟩:=nM.p0 (dr src dst flow) capacity (kk src dst flow) (nV src dst flow) fZ;let bit:E→ℤ:=fun e↦if fv e=dst e∧0 < Int.fract (flow e) then 1 else 0
 have tH (e:E) (v:V):(if fv e=v then (1:ℤ) else 0)=(if dst e=v then bit e else 0)+(if src e=v then 1-bit e else 0):=by
  have hp:=qy e;have s4:fv e=dst e ∨ fv e=src e:=by
   by_contra h
   push Not at h
   simp[dr,Ne.symm h.1,Ne.symm h.2]at hp
  by_cases o6:src e=dst e
  ·have ha:fv e=dst e:=by rcases s4 with h | h<;>simpa[o6]using h
   by_cases uy:dst e=v
   ·subst v;simp[bit,ha,o6]
   ·have vT:fv e ≠ v:=by simpa[ha]using uy
    have vU:src e ≠ v:=by simpa[o6]using uy
    simp[bit,uy,vU,vT]
  ·rcases s4 with ha | ha
   ·have q4:0 < Int.fract (flow e):=by simpa[dr,ha,o6]using hp
    simp[bit,ha,q4]
   ·have wu:fv e ≠ dst e:=by
     intro h;exact o6 (ha.symm.trans h)
    simp[bit,ha,o6]
 have rF (v:V):aV src dst bit v=p4 v-(#{e | src e=v}:ℤ):=by
  have hc:(∑ e,if fv e=v then (1:ℤ) else 0)=p4 v:=by
   have rG:(∑ e,if fv e=v then (1:ℕ) else 0)=capacity v:=by rw[←card_filter,ow v]
   calc
    (∑ e,if fv e=v then (1:ℤ) else 0)=((∑ e,if fv e=v then (1:ℕ) else 0:ℕ):ℤ):=by push_cast; rfl
    _=capacity v:=by exact_mod_cast rG
    _=p4 v:=by exact_mod_cast Int.toNat_of_nonneg (s3 v)
  rw[show (∑ e,if fv e=v then (1:ℤ) else 0)=∑ e,((if dst e=v then bit e else 0)+if src e=v then 1-bit e else 0) by
   apply sum_congr rfl;intro e _;exact tH e v]at hc
  simp only[sum_add_distrib,sum_ite,sum_const_zero,aV]at hc ⊢;simp_rw[sum_sub_distrib]at hc;simp only[sum_const,nsmul_eq_mul,mul_one]at hc;omega
 let cU:E→ℤ:=fun e↦⌊flow e⌋ + bit e
 refine⟨cU,?_,?_⟩
 ·intro v;change aV src dst (fun e↦⌊flow e⌋ + bit e) v=rhs v
  rw[show aV src dst (fun e↦⌊flow e⌋ + bit e) v=aV src dst (fun e↦⌊flow e⌋) v+aV src dst bit v by
   simp only[aV,sum_ite,sum_const_zero,sum_add_distrib];ring]
  rw[rF v];simp only[p4];ring
 ·intro e;by_cases hb:fv e=dst e∧0 < Int.fract (flow e)
  ·right;exact⟨by simp[cU,bit,hb],hb.2⟩
  ·left;simp[cU,bit,hb]
lemma j2{V E:Type*}[Finite V][Fintype E][DecidableEq V](src dst:E→V)(flow:E→ℝ)(rhs:V→ℤ)(b:ℕ)(hdiv:∀ v,aV src dst flow v=rhs v)(hbound:∀ e,|flow e| ≤ b):∃ cU:E→ℤ,(∀ v,aV src dst cU v=rhs v)∧∀ e,|cU e| ≤ b:=by
 obtain⟨cU,r7,rH⟩:=lF src dst flow rhs hdiv;refine⟨cU,r7,fun e↦?_⟩
 have hb:=abs_le.mp (hbound e);have pD : -(b:ℤ)≤⌊flow e⌋:=by
  rw[Int.le_floor];exact_mod_cast hb.1
 have pE : ⌊flow e⌋≤(b:ℤ):=by exact_mod_cast (Int.floor_le (flow e)).trans hb.2
 rcases rH e with h | ⟨h,q4⟩
 ·rw[h,abs_le];exact⟨pD,pE⟩
 ·rw[h,abs_le];constructor
  ·omega
  ·have tn:((⌊flow e⌋ : ℤ):ℝ) < flow e:=by simpa only[Int.fract]using sub_pos.mp q4
   have vV : ⌊flow e⌋ < (b:ℤ):=by exact_mod_cast tn.trans_le hb.2
   omega
def bE[DecidableEq X][DecidableEq ι](G:bA X ι)(s:Finset X):Finset (X × ι):=(s ×ˢ Finset.univ)∪(s ×ˢ Finset.univ).image (fun p↦((G.move p.2).symm p.1,p.2))
@[simp] lemma kU[DecidableEq X][DecidableEq ι](G:bA X ι)(s:Finset X){x:X}(hx:x∈s)(i:ι):(x,i)∈bE G s:=by simp[bE,hx]
@[simp] lemma kV[DecidableEq X][DecidableEq ι](G:bA X ι)(s:Finset X){x:X}(hx:x∈s)(i:ι):((G.move i).symm x,i)∈bE G s:=by
 apply Finset.mem_union.mpr;right;exact Finset.mem_image.mpr ⟨(x,i),by simp[hx],by simp⟩
def eB(s:Finset X)[DecidableEq X](x:X):s ⊕ Unit:=if hx:x∈s then Sum.inl ⟨x,hx⟩ else Sum.inr ()
@[simp] lemma mx[DecidableEq X](s:Finset X)(x:s)(y:X):eB s y=Sum.inl x↔y=x:=by
 by_cases hy:y∈s
 ·simp[eB,hy,Subtype.ext_iff]
 ·simp only[eB,hy,↓reduceDIte];constructor
  ·intro h;cases h
  ·intro h;subst y;exact(hy x.2).elim
lemma hV{R:Type*}[AddCommGroup R][DecidableEq X][DecidableEq ι](G:bA X ι)(s:Finset X)(flow:X→ι→R)(x:s):aV (fun e:bE G s↦eB s e.1.1) (fun e:bE G s↦eB s (G.move e.1.2 e.1.1)) (fun e:bE G s↦flow e.1.1 e.1.2) (Sum.inl x)=G.aR flow x:=by
 classical
 simp only[aV,mx,bA.aR];have sm:(∑ e:bE G s,if G.move e.1.2 e.1.1=x then flow e.1.1 e.1.2 else 0)=∑ i,flow ((G.move i).symm x) i:=by
  have oI:=sum_subtype (F:=(bE G s).fintypeCoeSort)
   (bE G s) (fun _↦Iff.rfl)
   (fun e:X × ι↦if G.move e.2 e.1=x then flow e.1 e.2 else 0)
  rw[←oI];rw[←sum_filter];symm;apply sum_bij (s:=Finset.univ) (t:=(bE G s).filter (fun e↦G.move e.2 e.1=x)) (fun i _↦((G.move i).symm x,i))
  ·intro i _;simp[kV G s x.2 i]
  ·intro i _ j _ h;exact congrArg Prod.snd h
  ·intro e he;simp only[mem_filter]at he;refine⟨e.2,mem_univ _,?_⟩;apply Prod.ext
   ·simpa using (congrArg (G.move e.2).symm he.2).symm
   ·rfl
  ·intro i _;rfl
 have pQ:(∑ e:bE G s,if e.1.1=x then flow e.1.1 e.1.2 else 0)=∑ i,flow x i:=by
  have oI:=sum_subtype (F:=(bE G s).fintypeCoeSort)
   (bE G s) (fun _↦Iff.rfl)
   (fun e:X × ι↦if e.1=x then flow e.1 e.2 else 0)
  rw[←oI];rw[←sum_filter];symm;apply sum_bij (s:=Finset.univ)
   (t:=(bE G s).filter (fun e↦e.1=(x:X)))
   (fun i _↦(x,i))
  ·intro i _;simp[kU G s x.2 i]
  ·intro i _ j _ h;exact congrArg Prod.snd h
  ·intro e he;simp only[mem_filter]at he;exact⟨e.2,mem_univ _,Prod.ext he.2.symm rfl⟩
  ·intro i _;rfl
 rw[sm,pQ,←sum_sub_distrib]
lemma mN{V E R:Type*}[Fintype V][Fintype E][DecidableEq V][AddCommGroup R](src dst:E→V)(flow:E→R):∑ v,aV src dst flow v=0:=by
 simp only[aV,sum_sub_distrib];rw[sum_comm,sum_comm (f:=fun v e↦if src e=v then flow e else 0)]
 simp
lemma kW(G:bA X ι)(flow:X→ι→ℝ)(rhs:X→ℤ)(b:ℕ)(hdiv:∀ x,G.aR flow x=rhs x)(hbound:∀ x i,|flow x i| ≤ b)(s:Finset X):∃ cU:X→ι→ℤ,(∀ x i,|cU x i| ≤ b)∧o5 G rhs s cU:=by
 classical
 let E:=bE G s
 let V:=s ⊕ Unit
 let src:E→V:=fun e↦eB s e.1.1
 let dst:E→V:=fun e↦eB s (G.move e.1.2 e.1.1)
 let lV:E→ℝ:=fun e↦flow e.1.1 e.1.2
 let oy:V→ℤ
  | Sum.inl x=>rhs x
  | Sum.inr _=>-∑ x:s,rhs x
 have tI (x:s):aV src dst lV (Sum.inl x)=rhs x:=by exact(hV G s flow x).trans (hdiv x)
 have qz (v:V):aV src dst lV v=oy v:=by
  rcases v with x | u
  ·exact tI x
  ·have hsum:=mN src dst lV;rw[Fintype.sum_sum_type]at hsum;simp only[Fintype.sum_unique]at hsum;simp_rw[tI]at hsum;simp only[oy];push_cast;linarith
 have pF (e:E) : |lV e| ≤ b:=hbound e.1.1 e.1.2
 obtain⟨nN,oN,nt⟩:=j2 src dst lV oy b qz pF;let cU:X→ι→ℤ:=fun x i↦if h:(x,i)∈bE G s then nN ⟨(x,i),h⟩ else 0
 refine⟨cU,?_,?_⟩
 ·intro x i;by_cases h:(x,i)∈bE G s
  ·simpa[cU,h]using nt ⟨(x,i),h⟩
  ·simp[cU,h]
 ·intro x hx;let xs:s:=⟨x,hx⟩
  have qA:(fun e:E↦cU e.1.1 e.1.2)=nN:=by
   funext e;simp[cU]
  rw[←hV G s cU xs,qA];exact oN (Sum.inl xs)
lemma mO(G:bA X ι)(flow:X→ι→ℝ)(rhs:X→ℤ)(b:ℕ)(hdiv:∀ x,G.aR flow x=rhs x)(hbound:∀ x i,|flow x i| ≤ b):∃ cU:X→ι→ℤ,(∀ x i,|cU x i| ≤ b)∧∀ x,G.aR cU x=rhs x:=by
 classical
 apply jS G rhs b;intro s;exact kW G flow rhs b hdiv hbound s
end j1
end Erdos1124
end
section
namespace Erdos1124.lW
noncomputable section
open a6
def cO{d k:ℕ}(u:Fin d→ax k):j1.bA (ax k) (c3.aw d) where
 move g:=Equiv.addLeft (bq u (c3.bc g))
lemma nW{d k:ℕ}(u:Fin d→ax k)(n:c3.b6 d):bq u (-n) = -bq u n:=by
 apply eq_neg_of_add_eq_zero_left;rw[←jw,neg_add_cancel,iV]
@[simp] lemma nX{d k:ℕ}(u:Fin d→ax k)(g:c3.aw d)(x:ax k):(cO u).move g x=bq u (c3.bc g)+x:=rfl
@[simp] lemma ej{d k:ℕ}(u:Fin d→ax k)(g:c3.aw d)(x:ax k):((cO u).move g).symm x=bq u (-c3.bc g)+x:=by
 change -bq u (c3.bc g)+x=_;rw[nW]
lemma jT{d k:ℕ}(u:Fin d→ax k)(φ:c3.dS (d:=d) (X:=ax k) (dj:=ℝ))(x:ax k):letI:=aB u
  (cO u).aR (fun y g↦φ g y) x=c3.aR (d:=d) φ x:=by
 let:=aB u
 rw[j1.bA.aR,c3.aR];apply Finset.sum_congr rfl;intro g hg;rw[ej];rfl
noncomputable def lX{k:ℕ}(A B:Set (ax k))(x:ax k):ℤ:=by
 classical
 exact(if x∈B then 1 else 0)-if x∈A then 1 else 0
lemma oz{k:ℕ}(A B:Set (ax k))(x:ax k):(lX A B x:ℝ) = -a6.c9 A B x:=by
 classical
 unfold lX a6.c9;split_ifs<;>norm_num
lemma lY{d k:ℕ}(u:Fin d→ax k)(A B:Set (ax k))(φ:c3.dS (d:=d) (X:=ax k) (dj:=ℝ))(b:ℕ)(hdiv:letI:=aB u; ∀ x,c3.aR (d:=d) φ x = -a6.c9 A B x)(hbound:∀ g x,|φ g x| ≤ b):∃ ψ:ax k→c3.aw d→ℤ,(∀ x g,|ψ x g| ≤ b)∧∀ x,(cO u).aR ψ x=lX A B x:=by
 let:=aB u
 apply j1.mO (cO u)
  (fun x g↦φ g x) (lX A B) b
 ·intro x;rw[jT u φ x,hdiv x,←oz]
 ·intro x g;exact hbound g x
end
end Erdos1124.lW
end
section
open Real
open Filter
namespace Erdos1124.c3
noncomputable section
lemma kX(q:ℕ)(δ:ℝ):(((2^q:ℕ):ℝ)^(-δ))=((2:ℝ)^(-δ))^q:=by
 rw[Nat.cast_pow,Nat.cast_ofNat];calc
  ((2:ℝ)^q)^(-δ)=(2:ℝ)^((q:ℝ)*(-δ)):=by
   rw[←rpow_natCast];exact(rpow_mul (by norm_num:(0:ℝ)≤2) _ _).symm
  _=(2:ℝ)^((-δ)*(q:ℝ)):=by ring_nf
  _=((2:ℝ)^(-δ))^(q:ℝ):=rpow_mul (by norm_num:(0:ℝ)≤2) _ _
  _=((2:ℝ)^(-δ))^q:=rpow_natCast _ _
lemma mP(x δ:ℝ)(hx:0 < x):x*x^(-1-δ)=x^(-δ):=by
 rw[show -1-δ = -1 + -δ by ring,rpow_add hx]
 rw[rpow_neg_one];field_simp
lemma lZ(d:ℕ) : |e4 (d:=d) (dj:=ℝ)|≤1:=by
 unfold e4;have hp:0<(2:ℝ)^d:=pow_pos (by norm_num) _
 rw[abs_of_pos (inv_pos.mpr hp)];exact(inv_le_one₀ hp).2 (one_le_pow₀ (by norm_num))
variable {d:ℕ} {X:Type*} [AddAction (b6 d) X]
lemma iJ(f:X→ℝ)(n:ℕ)(g:aw d)(x:X)(C δ:ℝ)(hn:0 < n)(dd:∀ y:X,|b3 (d:=d) f n y| ≤ C*((n:ℝ)^(-1-δ))) : |d5 (d:=d) f n g x| ≤ C*((n:ℝ)^(-δ)):=by
 rw[d5,mD];have oQ:∀ m∈Finset.range n,|b3 (d:=d) f n (-(m•bc g) +ᵥ x)| ≤ C*((n:ℝ)^(-1-δ)):=by
  intro m hm;exact dd _
 calc
  |e4 (d:=d) (dj:=ℝ)*∑ m∈Finset.range n,b3 (d:=d) f n (-(m•bc g) +ᵥ x)| = |e4 (d:=d) (dj:=ℝ)| * |∑ m∈Finset.range n,b3 (d:=d) f n (-(m•bc g) +ᵥ x)|:=abs_mul _ _
  _≤1 * |∑ m∈Finset.range n,b3 (d:=d) f n (-(m•bc g) +ᵥ x)|:=by exact mul_le_mul_of_nonneg_right (lZ d) (abs_nonneg _)
  _≤∑ m∈Finset.range n,|b3 (d:=d) f n (-(m•bc g) +ᵥ x)|:=by
   simpa only[norm_eq_abs,one_mul]using norm_sum_le
    (s:=Finset.range n)
    (f:=fun m↦b3 (d:=d) f n (-(m•bc g) +ᵥ x))
  _≤∑ m∈Finset.range n,C*((n:ℝ)^(-1-δ)):=by exact Finset.sum_le_sum fun m hm↦oQ m hm
  _=C*((n:ℝ)*((n:ℝ)^(-1-δ))):=by
   simp;ring
  _=C*((n:ℝ)^(-δ)):=by rw[mP _ _ (by exact_mod_cast hn)]
def c8(f:X→ℝ)(C δ:ℝ):Prop:=0 ≤ C∧0 < δ∧∀ (q:ℕ) (x:X),|b3 (d:=d) f (2^q) x| ≤ C*((((2^q:ℕ):ℝ))^(-1-δ))
lemma fw(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(q:ℕ)(g:aw d)(x:X) : |d5 (d:=d) f (2^q) g x| ≤ C*(((2:ℝ)^(-δ))^q):=by
 have h:=iJ (d:=d) f (2^q) g x C δ
  (by positivity) (dd.2.2 q)
 rw[kX]at h;exact h
lemma ik{δ:ℝ}:0≤(2:ℝ)^(-δ):=rpow_nonneg (by norm_num) _
lemma il{δ:ℝ}(hδ:0 < δ):(2:ℝ)^(-δ)<1:=rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
lemma lg(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(g:aw d)(x:X):Summable (fun q:ℕ↦d5 (d:=d) f (2^q) g x):=by
 apply Summable.of_norm_bounded
  ((summable_geometric_of_lt_one ik
   (il dd.2.1)).mul_left C)
 intro q;simpa only[norm_eq_abs]using fw
  (d:=d) f C δ dd q g x
def f6(f:X→ℝ):dS (d:=d) (X:=X) (dj:=ℝ):=fun g x↦∑' q:ℕ,d5 (d:=d) f (2^q) g x
lemma jD(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(g:aw d)(x:X):Summable (fun q:ℕ↦‖d5 (d:=d) f (2^q) g x‖):=by
 apply Summable.of_nonneg_of_le (fun q↦norm_nonneg _)
  (fun q↦?_)
  ((summable_geometric_of_lt_one ik
   (il dd.2.1)).mul_left C)
 simpa only[norm_eq_abs]using fw (d:=d) f C δ dd q g x
def cZ(C δ:ℝ):ℝ:=C*(1-(2:ℝ)^(-δ))⁻¹
lemma h7(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(g:aw d)(x:X) : |f6 (d:=d) f g x|≤cZ C δ:=by
 let r:ℝ:=(2:ℝ)^(-δ)
 have t9:0 ≤ r:=ik;have tV:r<1:=il dd.2.1;have qe:Summable (fun q:ℕ↦C*r^q):=(summable_geometric_of_lt_one t9 tV).mul_left C
 have mj:=jD (d:=d) f C δ dd g x;calc
  |f6 (d:=d) f g x| = ‖∑' q:ℕ,d5 (d:=d) f (2^q) g x‖:=by simp only[f6,norm_eq_abs]
  _≤∑' q:ℕ,‖d5 (d:=d) f (2^q) g x‖:=norm_tsum_le_tsum_norm mj
  _≤∑' q:ℕ,C*r^q:=by
   apply Summable.tsum_le_tsum _ mj qe;intro q;simpa only[r,norm_eq_abs]using fw (d:=d) f C δ dd q g x
  _=cZ C δ:=by
   rw[tsum_mul_left,tsum_geometric_of_lt_one t9 tV];rfl
lemma gT(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(g:aw d)(x:X):Tendsto (fun m↦cP (d:=d) f m g x) atTop (nhds (f6 (d:=d) f g x)):=by simpa only[cP,f6]using (lg (d:=d) f C δ dd g x).hasSum.tendsto_sum_nat
lemma kc(q:ℕ)(δ:ℝ):((((2^q:ℕ):ℝ))^(-1-δ))=((2:ℝ)^(-1-δ))^q:=by
 rw[show -1-δ = -(1+δ) by ring]
 exact kX q (1+δ)
lemma jh(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(x:X):Tendsto (fun q↦b3 (d:=d) f (2^q) x) atTop (nhds 0):=by
 let r:ℝ:=(2:ℝ)^(-1-δ)
 have t9:0 ≤ r:=rpow_nonneg (by norm_num) _
 have tV:r<1:=by
  dsimp[r];apply rpow_lt_one_of_one_lt_of_neg (by norm_num)
  linarith[dd.2.1]
 have qe:Tendsto (fun q:ℕ↦C*r^q) atTop (nhds 0):=by simpa using (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one t9 tV))
 have r2:Tendsto (fun q↦|b3 (d:=d) f (2^q) x|) atTop (nhds 0):=by
  apply squeeze_zero (fun q↦abs_nonneg _)
   (fun q↦?_) qe
  simpa only[r,kc]using dd.2.2 q x
 rw[tendsto_iff_dist_tendsto_zero];simpa[dist_eq]using r2
lemma h8(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(x:X):Tendsto (fun m↦aR (d:=d) (cP (d:=d) f m) x) atTop (nhds (aR (d:=d) (f6 (d:=d) f) x)):=by
 unfold aR;apply tendsto_finsetSum;intro g hg;exact(gT (d:=d) f C δ dd g (-bc g +ᵥ x)).sub
  (gT (d:=d) f C δ dd g x)
lemma kd(f:X→ℝ)(C δ:ℝ)(dd:c8 (d:=d) f C δ)(x:X):aR (d:=d) (f6 (d:=d) f) x = -f x:=by
 have tJ:Tendsto (fun m↦aR (d:=d) (cP (d:=d) f m) x+f x) atTop (nhds (aR (d:=d) (f6 (d:=d) f) x+f x)):=(h8 (d:=d) f C δ dd x).add_const _
 have sN:Tendsto (fun m↦aR (d:=d) (cP (d:=d) f m) x+f x) atTop (nhds 0):=by
  convert jh (d:=d) f C δ dd x using 1
  funext m;exact iU (d:=d) f m x
 have hz:aR (d:=d) (f6 (d:=d) f) x+f x=0:=tendsto_nhds_unique tJ sN;linarith
end
end Erdos1124.c3
end
section
open Finset
open Function Set
namespace Erdos1124.hX
section pG
variable {X I:Type*} [AddGroup X]
noncomputable def bB(aG:I→Finset I)(s:Finset I):Finset I:=by
 classical
 exact s∪s.biUnion aG
@[simp] lemma ea{aG:I→Finset I}
  {s:Finset I} {j:I}:j∈bB aG s↔j∈s ∨∃ i∈s,j∈aG i:=by
 classical
 simp[bB]
structure cf (A B:Set X) (I:Type*) where
 g2:A→I
 g3:B→I
 g9:I→Finset A
 ga:I→Finset B
 gx:∀ (i:I) (a:A),a∈g9 i↔g2 a=i
 gy:∀ (i:I) (b:B),b∈ga i↔g3 b=i
namespace cf
omit [AddGroup X]
variable {A B:Set X} (P:cf A B I)
noncomputable def f0(s:Finset I):Finset A:=by
 classical
 exact s.biUnion P.g9
noncomputable def f1(s:Finset I):Finset B:=by
 classical
 exact s.biUnion P.ga
lemma lG(s:Finset I):(↑s:Set I).PairwiseDisjoint P.g9:=by
 classical
 intro i hi j hj hij;change Disjoint (P.g9 i) (P.g9 j);rw[Finset.disjoint_left];intro a sW vW;have vX:P.g2 a=i:=(P.gx i a).mp sW;have vY:P.g2 a=j:=(P.gx j a).mp vW;exact hij (vX.symm.trans vY)
lemma lH(s:Finset I):(↑s:Set I).PairwiseDisjoint P.ga:=by
 classical
 intro i hi j hj hij;change Disjoint (P.ga i) (P.ga j);rw[Finset.disjoint_left];intro b vZ tW;have tk:P.g3 b=i:=(P.gy i b).mp vZ;have uz:P.g3 b=j:=(P.gy j b).mp tW;exact hij (tk.symm.trans uz)
lemma jU(s:Finset I):(P.f0 s).card=∑ i∈s,(P.g9 i).card:=by
  classical
  rw[f0];exact card_biUnion (P.lG s)
lemma jV(s:Finset I):(P.f1 s).card=∑ i∈s,(P.ga i).card:=by
  classical
  rw[f1];exact card_biUnion (P.lH s)
end cf
lemma hY
  {A B:Set X} {D:Finset X} {aG:I→Finset I}
  (P:cf A B I)
  (r8:∀ t:Finset I,(P.f0 t).card≤(P.f1 (bB aG t)).card)
  (qB:∀ t:Finset I,(P.f1 t).card≤(P.f0 (bB aG t)).card)
  (ob:∀ {i j:I},j∈aG i → i∈aG j)
  (fT:∀ (a:A) (b:B),P.g3 b=P.g2 a ∨ P.g3 b∈aG (P.g2 a)→(b:X)-(a:X)∈D):cI A B D:=by
 classical
 constructor
 ·intro s;let t:Finset I:=s.image P.g2
  have w0:s⊆P.f0 t:=by
   intro a ha;rw[cf.f0];rw[Finset.mem_biUnion];exact⟨P.g2 a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,(P.gx (P.g2 a) a).mpr rfl⟩
  have pH:P.f1 (bB aG t)⊆s.biUnion (fun a↦fk B D (a:X)):=by
   intro b hb;rw[cf.f1]at hb;rw[Finset.mem_biUnion]at hb;obtain⟨j,hj,tW⟩:=hb;rw[ea]at hj;obtain uA | ⟨i,uB,sO⟩:=hj
   ·have p5:P.g3 b=j:=(P.gy j b).mp tW;obtain⟨a,ha,p6⟩:=Finset.mem_image.mp uA;rw[Finset.mem_biUnion];refine⟨a,ha,gh b |>.mpr ?_⟩
    exact fT a b (Or.inl (p5.trans p6.symm))
   ·obtain⟨a,ha,p6⟩:=Finset.mem_image.mp uB;have p5:P.g3 b=j:=(P.gy j b).mp tW;rw[Finset.mem_biUnion];refine⟨a,ha,gh b |>.mpr ?_⟩
    exact fT a b (Or.inr (p6 ▸ p5 ▸ sO))
  exact(Finset.card_le_card w0).trans ((r8 t).trans (Finset.card_le_card pH))
 ·intro s;let t:Finset I:=s.image P.g3
  have w1:s⊆P.f1 t:=by
   intro b hb;rw[cf.f1];rw[Finset.mem_biUnion];exact⟨P.g3 b,Finset.mem_image.mpr ⟨b,hb,rfl⟩,(P.gy (P.g3 b) b).mpr rfl⟩
  have pI:P.f0 (bB aG t)⊆s.biUnion (fun b↦eW A D (b:X)):=by
   intro a ha;rw[cf.f0]at ha;rw[Finset.mem_biUnion]at ha;obtain⟨i,hi,sW⟩:=ha;rw[ea]at hi;obtain uB | ⟨j,uA,hij⟩:=hi
   ·have p7:P.g2 a=i:=(P.gx i a).mp sW;obtain⟨b,hb,p8⟩:=Finset.mem_image.mp uB;rw[Finset.mem_biUnion];refine⟨b,hb,g0 a |>.mpr ?_⟩
    exact fT a b (Or.inl (p8.trans p7.symm))
   ·obtain⟨b,hb,p8⟩:=Finset.mem_image.mp uA;have p7:P.g2 a=i:=(P.gx i a).mp sW;rw[Finset.mem_biUnion];refine⟨b,hb,g0 a |>.mpr ?_⟩
    exact fT a b
     (Or.inr (ob (p8 ▸ p7 ▸ hij)))
  exact(Finset.card_le_card w1).trans ((qB t).trans (Finset.card_le_card pI))
end pG
section cL
variable {I:Type*}
structure cL (ke gA:I→ℕ) where
 aG:I→Finset I
 degree:ℕ
 capacity:ℕ
 flow:I→I→ℤ
 eC:∀ {i j:I},j∈aG i → i∈aG j
 degree_le:∀ i:I,(aG i).card ≤ degree
 antisymm:∀ i j:I,flow i j+flow j i=0
 od:∀ i j:I,flow i j≤capacity
 jG:∀ i:I,(ke i:ℤ)-(gA i:ℤ)=∑ j∈aG i,flow i j
def cG[DecidableEq I](aG:I→Finset I)(s:Finset I):Finset I:=s.biUnion aG \ s
@[simp] lemma eb[DecidableEq I]{aG:I→Finset I}
  {s:Finset I} {j:I}:j∈cG aG s↔j ∉ s∧∃ i∈s,j∈aG i:=by
 classical
 simp only[cG,Finset.mem_sdiff,Finset.mem_biUnion];tauto
namespace cL
variable {ke gA:I→ℕ} (F:cL ke gA)
def jH[DecidableEq I](s:Finset I):Finset (Sigma fun _:I↦I):=s.sigma fun i↦(F.aG i).filter (fun j↦j∈s)
def f7[DecidableEq I](s:Finset I):Finset (Sigma fun _:I↦I):=s.sigma fun i↦(F.aG i).filter (fun j↦j ∉ s)
def eG[DecidableEq I](s:Finset I):Finset (Sigma fun _:I↦I):=(cG F.aG s).sigma fun j↦(F.aG j).filter (fun i↦i∈s)
def m0(p:Sigma fun _:I↦I):Sigma fun _:I↦I:=⟨p.2,p.1⟩
lemma lh[DecidableEq I](s:Finset I):∑ p∈F.jH s,F.flow p.1 p.2=0:=by
 classical
 apply sum_involution (fun p _↦m0 p)
 ·intro p hp;exact F.antisymm p.1 p.2
 ·intro p hp pB om;have k4:p.1=p.2:=by
   have:=congrArg Sigma.fst om;exact this.symm
  have qf:=F.antisymm p.2 p.2;apply pB;rw[k4];omega
 ·intro p hp;simp only[jH,mem_sigma,mem_filter]at hp ⊢;simpa only[m0]using (show p.2∈s∧p.1∈F.aG p.2∧p.1∈s from ⟨hp.2.2,F.eC hp.2.1,hp.1⟩)
 ·intro p hp;rfl
lemma kY[DecidableEq I](s:Finset I):∑ i∈s,((ke i:ℤ)-(gA i:ℤ))=∑ p∈F.f7 s,F.flow p.1 p.2:=by
 classical
 simp_rw[F.jG];have sP:(∑ i∈s,∑ j∈F.aG i,F.flow i j)=(∑ p∈F.jH s,F.flow p.1 p.2)+∑ p∈F.f7 s,F.flow p.1 p.2:=by
  rw[jH,f7,sum_sigma,sum_sigma];rw[←sum_add_distrib];apply sum_congr rfl;intro i hi;exact(sum_filter_add_sum_filter_not
   (F.aG i) (fun j↦j∈s) (F.flow i)).symm
 rw[sP,F.lh s,zero_add]
lemma j3[DecidableEq I](s:Finset I):∑ p∈F.f7 s,F.flow p.1 p.2=∑ p∈F.eG s,F.flow p.2 p.1:=by
 classical
 apply sum_bij' (fun p _↦m0 p) (fun p _↦m0 p)
 ·intro p hp;simp only[f7,eG,mem_sigma,mem_filter]at hp ⊢;have sG:=hp.2;refine⟨?_,?_⟩
  ·rw[eb];exact⟨sG.2,⟨p.1,hp.1,sG.1⟩⟩
  ·simpa only[m0]using (show p.1∈F.aG p.2∧p.1∈s from ⟨F.eC sG.1,hp.1⟩)
 ·intro p hp;simp only[f7,eG,mem_sigma,mem_filter]at hp ⊢;have uY:=(eb.mp hp.1);have sG:=hp.2;refine⟨sG.2,?_⟩;simpa only[m0]using (show p.1∈F.aG p.2∧p.1 ∉ s from ⟨F.eC sG.1,uY.1⟩)
 ·intro p hp;rfl
 ·intro p hp;rfl
 ·intro p hp;rfl
lemma ji[DecidableEq I](ip:∀ i:I,F.degree*F.capacity ≤ gA i)(s:Finset I):∑ p∈F.f7 s,F.flow p.1 p.2≤∑ j∈cG F.aG s,(gA j:ℤ):=by
 classical
 rw[F.j3 s,eG,sum_sigma];apply sum_le_sum;intro j hj;calc
  (∑ i∈(F.aG j).filter (fun i↦i∈s),F.flow i j)≤∑ _i∈(F.aG j).filter (fun i↦i∈s),(F.capacity:ℤ):=by
      apply sum_le_sum;intro i hi;exact F.od i j
  _=(((F.aG j).filter (fun i↦i∈s)).card:ℤ)*(F.capacity:ℤ):=by simp
  _≤(F.degree:ℤ)*(F.capacity:ℤ):=by
   gcongr;exact_mod_cast
    ((card_filter_le (F.aG j) (fun i↦i∈s)).trans (F.degree_le j))
  _=(F.degree*F.capacity:ℕ):=by norm_num
  _ ≤ gA j:=by exact_mod_cast ip j
lemma f2(ip:∀ i:I,F.degree*F.capacity ≤ gA i)(s:Finset I):∑ i∈s,ke i≤∑ j∈bB F.aG s,gA j:=by
 classical
 have uC:∑ i∈s,((ke i:ℤ)-(gA i:ℤ))≤∑ j∈cG F.aG s,(gA j:ℤ):=by
  rw[F.kY s];exact F.ji ip s
 have p3:bB F.aG s=s∪cG F.aG s:=by
  ext j;simp only[ea,eb,Finset.mem_union];tauto
 have pq:Disjoint s (cG F.aG s):=by
  rw[Finset.disjoint_left];intro j w2 uz;exact(eb.mp uz).1 w2
 have tK:(∑ i∈s,(ke i:ℤ))≤(∑ i∈s,(gA i:ℤ))+∑ j∈cG F.aG s,(gA j:ℤ):=by
  rw[sum_sub_distrib]at uC;omega
 rw[p3,sum_union pq];exact_mod_cast tK
def reverse:cL gA ke where
 aG:=F.aG
 degree:=F.degree
 capacity:=F.capacity
 flow:=fun i j↦F.flow j i
 eC:=F.eC
 degree_le:=F.degree_le
 antisymm:=by
  intro i j;simpa[add_comm]using F.antisymm i j
 od:=by
  intro i j;exact F.od j i
 jG:=by
  intro i;have hdiv:=F.jG i;have po:∀ j∈F.aG i,F.flow j i = -F.flow i j:=by
   intro j hj;linarith[F.antisymm i j]
  calc
   (gA i:ℤ)-(ke i:ℤ) = -((ke i:ℤ)-(gA i:ℤ)):=by ring
   _ = -(∑ j∈F.aG i,F.flow i j):=by rw[←hdiv]
   _=∑ j∈F.aG i,F.flow j i:=by
    rw[←sum_neg_distrib];apply sum_congr rfl;intro j hj;exact(po j hj).symm
lemma j4(jE:∀ i:I,F.degree*F.capacity≤ke i)(s:Finset I):∑ i∈s,gA i≤∑ j∈bB F.aG s,ke j:=by simpa[reverse]using (F.reverse.f2 jE s)
end cL
end cL
section m1
variable {X I:Type*} [AddGroup X]
variable {A B:Set X} {D:Finset X}
lemma fN(P:cf A B I)(F:cL (fun i↦(P.g9 i).card) (fun i↦(P.ga i).card))(jE:∀ i:I,F.degree*F.capacity≤(P.g9 i).card)(ip:∀ i:I,F.degree*F.capacity≤(P.ga i).card)(fT:∀ (a:A) (b:B),P.g3 b=P.g2 a ∨ P.g3 b∈F.aG (P.g2 a)→(b:X)-(a:X)∈D):cI A B D:=by
 apply hY P
 ·intro t;rw[P.jU,P.jV];exact F.f2 ip t
 ·intro t;rw[P.jV,P.jU];exact F.j4 jE t
 ·exact F.eC
 ·exact fT
lemma gN(P:cf A B I)(F:cL (fun i↦(P.g9 i).card) (fun i↦(P.ga i).card))(jE:∀ i:I,F.degree*F.capacity≤(P.g9 i).card)(ip:∀ i:I,F.degree*F.capacity≤(P.ga i).card)(fT:∀ (a:A) (b:B),P.g3 b=P.g2 a ∨ P.g3 b∈F.aG (P.g2 a)→(b:X)-(a:X)∈D):∃ e:Equidecomp X (Multiplicative X),e.source=A∧e.target=B∧Equidecomp.IsDecompOn e A (b4 D):=l4
  (fN P F jE ip fT)
end m1
end Erdos1124.hX
end
section
open Equiv
open Int
open Finset
open Function Set
namespace Erdos1124.ek
noncomputable section
abbrev b6(d:ℕ):=c3.b6 d
section nY
variable {d:ℕ} {X:Type*} [AddAction (b6 d) X]
abbrev Orbit:=AddAction.orbitRel.Quotient (b6 d) X
def cH(x:X):Orbit (d:=d) (X:=X):=Quotient.mk'' x
def db(ω:Orbit (d:=d) (X:=X)):X:=ω.out
@[simp] lemma pL(ω:Orbit (d:=d) (X:=X)):cH (d:=d) (db (d:=d) ω)=ω:=by exact Quotient.out_eq' ω
lemma jW(x:X):∃ n:b6 d,n +ᵥ db (d:=d) (cH (d:=d) x)=x:=by
 have hq:cH (d:=d) x=cH (d:=d) (db (d:=d) (cH (d:=d) x)):=by simp
 have hr:=Quotient.exact hq;exact AddAction.mem_orbit_iff.mp hr
def bR(x:X):b6 d:=Classical.choose (jW (d:=d) x)
@[simp] lemma dG(x:X):bR (d:=d) x +ᵥ db (d:=d) (cH (d:=d) x)=x:=Classical.choose_spec (jW (d:=d) x)
def bx:Prop:=∀ x:X,Function.Injective (fun n:b6 d↦n +ᵥ x)
lemma fU(n:b6 d)(x:X):cH (d:=d) (n +ᵥ x)=cH (d:=d) x:=by exact AddAction.orbitRel.Quotient.quotient_vadd_eq
lemma i4(b7:bx (d:=d) (X:=X))(n:b6 d)(x:X):bR (d:=d) (n +ᵥ x)=n+bR (d:=d) x:=by
 apply b7 (db (d:=d) (cH (d:=d) x));change bR (d:=d) (n +ᵥ x) +ᵥ db (d:=d) (cH (d:=d) x)=(n+bR (d:=d) x) +ᵥ db (d:=d) (cH (d:=d) x);calc
  bR (d:=d) (n +ᵥ x) +ᵥ db (d:=d) (cH (d:=d) x)=bR (d:=d) (n +ᵥ x) +ᵥ db (d:=d) (cH (d:=d) (n +ᵥ x)):=by rw[fU (d:=d)]
  _=n +ᵥ x:=dG (d:=d) (n +ᵥ x)
  _=(n+bR (d:=d) x) +ᵥ db (d:=d) (cH (d:=d) x):=by rw[add_vadd,dG (d:=d)]
lemma kE(b7:bx (d:=d) (X:=X))(ω:Orbit (d:=d) (X:=X)):bR (d:=d) (db (d:=d) ω)=0:=by
 apply b7 (db (d:=d) ω);change bR (d:=d) (db (d:=d) ω) +ᵥ db (d:=d) ω=(0:b6 d) +ᵥ db (d:=d) ω;rw[zero_vadd];simpa using dG (d:=d) (db (d:=d) ω)
end nY
section oO
variable {d:ℕ} {X:Type*} [AddAction (b6 d) X]
def aY(M:ℕ)[NeZero M]:b6 d ≃ b6 d × (Fin d→Fin M) where
 toFun n:=(fun i↦((divModEquiv M) (n i)).1,fun i↦((divModEquiv M) (n i)).2)
 invFun p:=fun i↦(divModEquiv M).symm (p.1 i,p.2 i)
 left_inv n:=by
  funext i;exact(divModEquiv M).symm_apply_apply (n i)
 right_inv p:=by
  apply Prod.ext<;>funext i
  ·exact congrArg Prod.fst ((divModEquiv M).apply_symm_apply (p.1 i,p.2 i))
  ·exact congrArg Prod.snd ((divModEquiv M).apply_symm_apply (p.1 i,p.2 i))
abbrev aQ:=Orbit (d:=d) (X:=X) × b6 d
def bg(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(q:Fin d→Fin M):X:=(aY (d:=d) M).symm (i.2,q) +ᵥ
  db (d:=d) i.1
def el(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X)):Finset X:=by
 classical
 exact Finset.univ.image (bg (d:=d) M i)
def bZ(M:ℕ)[NeZero M](x:X):aQ (d:=d) (X:=X):=(cH (d:=d) x,((aY (d:=d) M) (bR (d:=d) x)).1)
def jX(M:ℕ)[NeZero M](x:X):Fin d→Fin M:=((aY (d:=d) M) (bR (d:=d) x)).2
lemma cQ(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(q:Fin d→Fin M):bR (d:=d) (bg (d:=d) M i q)=(aY (d:=d) M).symm (i.2,q):=by rw[bg,i4 (d:=d) b7,kE (d:=d) b7,add_zero]
@[simp] lemma my(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(q:Fin d→Fin M):cH (d:=d) (bg (d:=d) M i q)=i.1:=by simp[bg,fU (d:=d)]
@[simp] lemma nw(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(q:Fin d→Fin M):bZ (d:=d) M (bg (d:=d) M i q)=i:=by
 apply Prod.ext
 ·exact my (d:=d) M i q
 ·rw[bZ,cQ (d:=d) b7];simp
lemma eT(M:ℕ)[NeZero M](x:X):bg (d:=d) M (bZ (d:=d) M x) (jX (d:=d) M x)=x:=by
 rw[bg,bZ,jX];have w3:=(aY (d:=d) M).symm_apply_apply
  (bR (d:=d) x)
 change (aY (d:=d) M).symm (((aY (d:=d) M) (bR (d:=d) x)).1,((aY (d:=d) M) (bR (d:=d) x)).2) +ᵥ db (d:=d) (cH (d:=d) x)=x;rw[show (((aY (d:=d) M) (bR (d:=d) x)).1,((aY (d:=d) M) (bR (d:=d) x)).2)=(aY (d:=d) M) (bR (d:=d) x) from rfl,w3,dG]
lemma jY(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X)):Function.Injective (bg (d:=d) M i):=by
 intro q r w4;have hc:=congrArg (bR (d:=d)) w4;rw[cQ (d:=d) b7,cQ (d:=d) b7]at hc;exact congrArg Prod.snd ((aY (d:=d) M).symm.injective hc)
lemma kl(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(x:X):x∈el (d:=d) M i↔bZ (d:=d) M x=i:=by
 classical
 rw[el,Finset.mem_image];constructor
 ·rintro⟨q,hq,rfl⟩;exact nw (d:=d) b7 M i q
 ·intro hx;refine⟨jX (d:=d) M x,Finset.mem_univ _,?_⟩;rw[←hx];exact eT (d:=d) M x
def c0(E:Set X)(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X)):Finset E:=by
 classical
 exact(el (d:=d) M i).subtype (fun x↦x∈E)
lemma lu(b7:bx (d:=d) (X:=X))(E:Set X)(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(x:E):x∈c0 (d:=d) E M i↔bZ (d:=d) M (x:X)=i:=by
 classical
 rw[c0,mem_subtype];exact kl (d:=d) b7 M i x
def j5(b7:bx (d:=d) (X:=X))(A B:Set X)(M:ℕ)[NeZero M]:hX.cf A B (aQ (d:=d) (X:=X)) where
 g2 a:=bZ (d:=d) M a
 g3 b:=bZ (d:=d) M b
 g9 i:=c0 (d:=d) A M i
 ga i:=c0 (d:=d) B M i
 gx i a:=lu (d:=d) b7 A M i a
 gy i b:=lu (d:=d) b7 B M i b
end oO
section nZ
variable {X I:Type*}
structure ak (X I:Type*) where
 block:X→I
 points:I→Finset X
 f8:∀ (i:I) (x:X),x∈points i↔block x=i
def dZ{d:ℕ}[AddAction (b6 d) X](b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M]:ak X (aQ (d:=d) (X:=X)) where
 block:=bZ (d:=d) M
 points:=el (d:=d) M
 f8:=kl (d:=d) b7 M
end nZ
section pJ
variable {X I ι:Type*} [Fintype ι]
def kZ(P:ak X I)(move:ι→Perm X)(i:I):Finset I:=by
 classical
 exact(P.points i).biUnion fun x↦Finset.univ.image fun g↦P.block (move g x)
def l0(P:ak X I)(move:ι→Perm X)(i:I):Finset I:=by
 classical
 exact(P.points i).biUnion fun x↦Finset.univ.image fun g↦P.block ((move g).symm x)
def aX(P:ak X I)(move:ι→Perm X)(i:I):Finset I:=by
 classical
 exact(kZ P move i∪l0 P move i).erase i
lemma mg
  {P:ak X I} {move:ι→Perm X} {i j:I}:j∈kZ P move i↔∃ x∈P.points i,∃ g:ι,P.block (move g x)=j:=by
 classical
 simp[kZ]
lemma mh
  {P:ak X I} {move:ι→Perm X} {i j:I}:j∈l0 P move i↔∃ x∈P.points i,∃ g:ι,P.block ((move g).symm x)=j:=by
 classical
 simp[l0]
lemma ec
  {P:ak X I} {move:ι→Perm X} {i j:I}:j∈aX P move i↔j ≠ i∧((∃ x∈P.points i,∃ g:ι,P.block (move g x)=j) ∨∃ x∈P.points i,∃ g:ι,P.block ((move g).symm x)=j):=by
 classical
 simp only[aX,mem_erase,Finset.mem_union,mg,mh]
lemma n7(P:ak X I)(move:ι→Perm X)
  {i j:I} (sO:j∈aX P move i):i∈aX P move j:=by
 classical
 rw[ec]at sO ⊢;refine⟨sO.1.symm,?_⟩;rcases sO.2 with pQ | sm
 ·rcases pQ with ⟨x,uD,g,hg⟩
  right;refine⟨move g x,?_,g,?_⟩
  ·exact(P.f8 j (move g x)).mpr hg
  ·simpa using (P.f8 i x).mp uD
 ·rcases sm with ⟨x,uD,g,hg⟩
  left;refine⟨(move g).symm x,?_,g,?_⟩
  ·exact(P.f8 j ((move g).symm x)).mpr hg
  ·simpa using (P.f8 i x).mp uD
def dH[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i j:I):ℤ:=∑ x∈P.points i,∑ g:ι,if P.block (move g x)=j then φ x g else 0
def dc[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i j:I):ℤ:=∑ x∈P.points i,∑ g:ι,if P.block ((move g).symm x)=j then φ ((move g).symm x) g else 0
def ef[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i j:I):ℤ:=dH P move φ i j-dH P move φ j i
lemma mz[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i j:I):ef P move φ i j+ef P move φ j i=0:=by
 simp only[ef];ring
omit [Fintype ι] in
lemma nx[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i j:I)(g:ι):(∑ x∈P.points j,if P.block (move g x)=i then φ x g else 0)=∑ y∈P.points i,if P.block ((move g).symm y)=j then φ ((move g).symm y) g else 0:=by
 classical
 rw[←sum_filter,←sum_filter];apply sum_bij' (fun x _↦move g x) (fun y _↦(move g).symm y)
 ·intro x hx;simp only[mem_filter]at hx ⊢;refine⟨(P.f8 i (move g x)).mpr hx.2,?_⟩;simpa using (P.f8 j x).mp hx.1
 ·intro y hy;simp only[mem_filter]at hy ⊢;refine⟨(P.f8 j ((move g).symm y)).mpr hy.2,?_⟩;simpa using (P.f8 i y).mp hy.1
 ·intro x hx;exact(move g).symm_apply_apply x
 ·intro y hy;exact(move g).apply_symm_apply y
 ·intro x hx;simp
lemma hZ[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i j:I):dH P move φ j i=dc P move φ i j:=by
 classical
 rw[dH,dc];rw[sum_comm];conv_rhs=>rw[sum_comm]
 apply sum_congr rfl;intro g hg;convert nx P move φ i j g using 1
def fW(move:ι→Perm X)(φ:X→ι→ℤ)(x:X):ℤ:=∑ g:ι,(φ ((move g).symm x) g-φ x g)
lemma mQ[DecidableEq I](P:ak X I)(move:ι→Perm X)(i:I)(x:X)(hx:x∈P.points i)(g:ι)(z:ℤ):(∑ j∈aX P move i,if P.block (move g x)=j then z else 0)=z-if P.block (move g x)=i then z else 0:=by
 classical
 by_cases oA:P.block (move g x)=i
 ·have hnot:i ∉ aX P move i:=by simp[aX]
  simp[oA,hnot]
 ·have oS:P.block (move g x)∈aX P move i:=by
   rw[ec];exact⟨oA,Or.inl ⟨x,hx,g,rfl⟩⟩
  simp[oA,oS]
lemma n8[DecidableEq I](P:ak X I)(move:ι→Perm X)(i:I)(x:X)(hx:x∈P.points i)(g:ι)(z:ℤ):(∑ j∈aX P move i,if P.block ((move g).symm x)=j then z else 0)=z-if P.block ((move g).symm x)=i then z else 0:=by
 classical
 by_cases oA:P.block ((move g).symm x)=i
 ·have hnot:i ∉ aX P move i:=by simp[aX]
  simp[oA,hnot]
 ·have oS:P.block ((move g).symm x)∈aX P move i:=by
   rw[ec];exact⟨oA,Or.inr ⟨x,hx,g,rfl⟩⟩
  simp[oA,oS]
lemma lj[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i:I):(∑ j∈aX P move i,dH P move φ i j)=(∑ x∈P.points i,∑ g:ι,φ x g)-dH P move φ i i:=by
 classical
 simp only[dH];rw[sum_comm];simp_rw[sum_comm (s:=aX P move i)];rw[sum_comm];calc
  (∑ g:ι,∑ x∈P.points i,∑ j∈aX P move i,if P.block (move g x)=j then φ x g else 0)=∑ g:ι,∑ x∈P.points i,(φ x g-if P.block (move g x)=i then φ x g else 0):=by
   apply sum_congr rfl;intro g hg;apply sum_congr rfl;intro x hx;exact mQ P move i x hx g (φ x g)
  _=(∑ x∈P.points i,∑ g:ι,φ x g)-∑ x∈P.points i,∑ g:ι,if P.block (move g x)=i then φ x g else 0:=by
   rw[sum_comm];simp_rw[sum_sub_distrib]
lemma iK[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i:I):(∑ j∈aX P move i,dc P move φ i j)=(∑ x∈P.points i,∑ g:ι,φ ((move g).symm x) g)-dc P move φ i i:=by
 classical
 simp only[dc];rw[sum_comm];simp_rw[sum_comm (s:=aX P move i)];rw[sum_comm];calc
  (∑ g:ι,∑ x∈P.points i,∑ j∈aX P move i,if P.block ((move g).symm x)=j then φ ((move g).symm x) g else 0)=∑ g:ι,∑ x∈P.points i,(φ ((move g).symm x) g-if P.block ((move g).symm x)=i then φ ((move g).symm x) g else 0):=by
   apply sum_congr rfl;intro g hg;apply sum_congr rfl;intro x hx;exact n8 P move i x hx g (φ ((move g).symm x) g)
  _=(∑ x∈P.points i,∑ g:ι,φ ((move g).symm x) g)-∑ x∈P.points i,∑ g:ι,if P.block ((move g).symm x)=i then φ ((move g).symm x) g else 0:=by
   rw[sum_comm];simp_rw[sum_sub_distrib]
lemma lk[DecidableEq I](P:ak X I)(move:ι→Perm X)(φ:X→ι→ℤ)(i:I):(∑ j∈aX P move i,ef P move φ i j) = -∑ x∈P.points i,fW move φ x:=by
 classical
 simp only[ef,sum_sub_distrib];simp_rw[hZ P move φ i];rw[lj,iK];have o6:dH P move φ i i=dc P move φ i i:=hZ P move φ i i;rw[o6];simp only[fW,sum_sub_distrib];ring
def c1(P:ak X I)(E:Set X)(i:I):Finset E:=by
 classical
 exact(P.points i).subtype (fun x↦x∈E)
lemma jr(P:ak X I)(E:Set X)(i:I)(x:E):x∈c1 P E i↔P.block (x:X)=i:=by
 classical
 rw[c1,mem_subtype];exact P.f8 i x
def bt(P:ak X I)(A B:Set X):hX.cf A B I where
 g2 a:=P.block a
 g3 b:=P.block b
 g9 i:=c1 P A i
 ga i:=c1 P B i
 gx i a:=jr P A i a
 gy i b:=jr P B i b
def dI(E:Set X)(x:X):ℤ:=by
 classical
 exact if x∈E then 1 else 0
lemma i0(P:ak X I)(E:Set X)(i:I):∑ x∈P.points i,dI E x=((c1 P E i).card:ℤ):=by
 classical
 rw[c1,card_subtype,card_filter];simp only[dI];push_cast;rfl
def gO[DecidableEq I](P:ak X I)(move:ι→Perm X)(A B:Set X)(degree capacity:ℕ)(φ:X→ι→ℤ)(nO:∀ i,(aX P move i).card ≤ degree)(fZ:∀ i j,ef P move φ i j≤capacity)(hdiv:∀ x,fW move φ x=dI B x-dI A x):hX.cL (fun i↦((bt P A B).g9 i).card) (fun i↦((bt P A B).ga i).card) where
 aG:=aX P move
 degree:=degree
 capacity:=capacity
 flow:=ef P move φ
 eC:=n7 P move
 degree_le:=nO
 antisymm:=mz P move φ
 od:=fZ
 jG:=by
  intro i;rw[lk];simp_rw[hdiv];rw[sum_sub_distrib,i0,i0];change ((c1 P A i).card:ℤ)-((c1 P B i).card:ℤ) = -(((c1 P B i).card:ℤ)-((c1 P A i).card:ℤ));ring
section nP
variable [AddGroup X] [DecidableEq I]
lemma g4(P:ak X I)(move:ι→Perm X)(A B:Set X)(D:Finset X)(degree capacity:ℕ)(φ:X→ι→ℤ)(nO:∀ i,(aX P move i).card ≤ degree)(fZ:∀ i j,ef P move φ i j≤capacity)(hdiv:∀ x,fW move φ x=dI B x-dI A x)(jE:∀ i,degree*capacity≤((bt P A B).g9 i).card)(ip:∀ i,degree*capacity≤((bt P A B).ga i).card)(fT:∀ (a:A) (b:B),(bt P A B).g3 b=(bt P A B).g2 a ∨(bt P A B).g3 b∈aX P move ((bt P A B).g2 a)→(b:X)-(a:X)∈D):∃ e:Equidecomp X (Multiplicative X),e.source=A∧e.target=B∧Equidecomp.IsDecompOn e A (b4 D):=by
 let F:=gO P move A B degree capacity φ
  nO fZ hdiv
 exact hX.gN
  (bt P A B) F jE ip fT
end nP
section p9
variable {d:ℕ} [AddAction (b6 d) X]
def pK(n:b6 d):Perm X where
 toFun x:=n +ᵥ x
 invFun x:=-n +ᵥ x
 left_inv x:=by simp only[←add_vadd,neg_add_cancel,zero_vadd]
 right_inv x:=by simp only[←add_vadd,add_neg_cancel,zero_vadd]
def f3:c3.aw d→Perm X:=fun g↦pK (d:=d) (c3.bc g)
@[simp] lemma j6(g:c3.aw d)(x:X):f3 (d:=d) g x=c3.bc g +ᵥ x:=rfl
@[simp] lemma km(g:c3.aw d)(x:X):(f3 (d:=d) g).symm x = -c3.bc g +ᵥ x:=rfl
abbrev bD:=c3.aw d→X→ℤ
def i1(φ:bD (d:=d) (X:=X))(x:X):ℤ:=∑ g:c3.aw d,(φ g (-c3.bc g +ᵥ x)-φ g x)
lemma lI(φ:bD (d:=d) (X:=X))(x:X):fW (f3 (d:=d)) (fun x g↦φ g x) x=i1 (d:=d) φ x:=by rfl
def cq(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X)):Finset (aQ (d:=d) (X:=X)):=aX (dZ b7 M) (f3 (d:=d)) i
def gb(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](φ:bD (d:=d) (X:=X))(i j:aQ (d:=d) (X:=X)):ℤ:=by
 classical
 exact ef (dZ b7 M) (f3 (d:=d))
  (fun x g↦φ g x) i j
lemma c2(b7:bx (d:=d) (X:=X))(A B:Set X)(M:ℕ)[NeZero M]:bt (dZ b7 M) A B=j5 b7 A B M:=by rfl
section mi
variable [AddGroup X]
lemma iL(b7:bx (d:=d) (X:=X))(A B:Set X)(D:Finset X)(M:ℕ)[NeZero M](degree capacity:ℕ)(φ:bD (d:=d) (X:=X))(nO:∀ i,(cq b7 M i).card ≤ degree)(fZ:∀ i j,gb b7 M φ i j≤capacity)(hdiv:∀ x,i1 (d:=d) φ x=dI B x-dI A x)(jE:∀ i,degree*capacity≤(c0 (d:=d) A M i).card)(ip:∀ i,degree*capacity≤(c0 (d:=d) B M i).card)(fT:∀ (a:A) (b:B),bZ (d:=d) M (b:X)=bZ (d:=d) M (a:X) ∨ bZ (d:=d) M (b:X)∈cq b7 M (bZ (d:=d) M (a:X))→(b:X)-(a:X)∈D):∃ e:Equidecomp X (Multiplicative X),e.source=A∧e.target=B∧Equidecomp.IsDecompOn e A (b4 D):=by
 classical
 let P:=dZ b7 M
 apply g4 P (f3 (d:=d))
  A B D degree capacity (fun x g↦φ g x)
 ·simpa only[P,cq]using nO
 ·simpa only[P,gb]using fZ
 ·intro x;rw[lI];exact hdiv x
 ·simpa only[P,c2,j5]using jE
 ·simpa only[P,c2,j5]using ip
 ·intro a b hab;apply fT a b;simpa only[P,c2,j5,cq]using hab
end mi
end p9
end pJ
end
end Erdos1124.ek
end
section
open scoped NNReal
namespace Erdos1124.oB
lemma m2{x delta:ℝ}(hx:1≤x)(mJ:0 ≤ delta):x^(-(1+delta))≤x⁻¹:=by
 calc
  x^(-(1+delta))≤x^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  _=x⁻¹:=Real.rpow_neg_one x
lemma lJ{mu C K delta:ℝ}(sX:0 < mu)(hC:0 ≤ C)(mJ:0 ≤ delta):∃ k:ℕ,let M:ℕ:=2^k
   C*(M:ℝ)^(-(1+delta)) ≤ mu/2∧K≤(mu/2)*M:=by
 obtain⟨k,hk⟩:=pow_unbounded_of_one_lt
  (max (2*C/mu) (2*K/mu)) (by norm_num:(1:ℝ)<2)
 refine⟨k,?_,?_⟩
 ·have tL:0<((2^k:ℕ):ℝ):=by positivity
  have tM:1≤((2^k:ℕ):ℝ):=by exact_mod_cast (Nat.one_le_pow k 2 (by omega))
  have ny:2*C/mu<((2^k:ℕ):ℝ):=(le_max_left _ _).trans_lt (by exact_mod_cast hk)
  have rI:2*C<((2^k:ℕ):ℝ)*mu:=(div_lt_iff₀ sX).mp ny;have hdiv:C/((2^k:ℕ):ℝ) ≤ mu/2:=by
   apply (div_le_iff₀ tL).2;nlinarith
  calc
   C*(((2^k:ℕ):ℝ)^(-(1+delta))) ≤ C*(((2^k:ℕ):ℝ)⁻¹):=mul_le_mul_of_nonneg_left (m2 tM mJ) hC
   _=C/((2^k:ℕ):ℝ):=by rw[div_eq_mul_inv]
   _ ≤ mu/2:=hdiv
 ·have ny:2*K/mu<((2^k:ℕ):ℝ):=(le_max_right _ _).trans_lt (by exact_mod_cast hk)
  have rI:2*K<((2^k:ℕ):ℝ)*mu:=(div_lt_iff₀ sX).mp ny;nlinarith
lemma iq
  {mu error:ℝ} {D b d M count:ℕ}
  (hd:0 < d) (hM:0 < M)
  (oC : |(count:ℝ)/(M:ℝ)^d-mu|≤error)
  (oT:error ≤ mu/2)
  (fZ:((D*b:ℕ):ℝ)≤(mu/2)*M):D*(b*M^(d-1))≤count:=by
 have rJ:0<(M:ℝ)^d:=by positivity
 have ju:=(abs_le.mp oC).1;have oD:mu/2≤(count:ℝ)/(M:ℝ)^d:=by linarith
 have pa:(mu/2)*(M:ℝ)^d≤count:=(le_div_iff₀ rJ).mp oD;have hpow:(M:ℝ)^d=(M:ℝ)*(M:ℝ)^(d-1):=by
  obtain⟨e,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:d ≠ 0)
  simp[pow_succ,mul_comm]
 have r9:(((D*(b*M^(d-1))):ℕ):ℝ)≤(mu/2)*(M:ℝ)^d:=by
  rw[Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,hpow];calc
   (D:ℝ)*((b:ℝ)*(M:ℝ)^(d-1))=(((D*b:ℕ):ℝ))*(M:ℝ)^(d-1):=by norm_num[mul_assoc]
   _≤((mu/2)*(M:ℝ))*(M:ℝ)^(d-1):=by gcongr
   _=(mu/2)*((M:ℝ)*(M:ℝ)^(d-1)):=by ring
 exact_mod_cast r9.trans pa
lemma jj
  {mu C delta:ℝ} (D b:ℕ)
  (sX:0 < mu) (hC:0 ≤ C) (mJ:0 ≤ delta):∃ k:ℕ,let M:ℕ:=2^k
   ∀ {d count:ℕ},0 < d→|(count:ℝ)/(M:ℝ)^d-mu| ≤ C*(M:ℝ)^(-(1+delta))→D*(b*M^(d-1))≤count:=by
 obtain⟨k,oT,fZ⟩:=lJ
  (K:=((D*b:ℕ):ℝ)) sX hC mJ
 refine⟨k,?_⟩;dsimp;intro d count hd oC;exact iq hd (by positivity) oC
  oT fZ
end Erdos1124.oB
end
section
open Finset
open Set MeasureTheory
namespace Erdos1124.m3
noncomputable section
open a6 ek
def jI{d M:ℕ}:(Fin d→Fin M) ≃ (Fin d→Fin M) where
 toFun q i:=Fin.rev (q i)
 invFun q i:=Fin.rev (q i)
 left_inv q:=funext fun i↦Fin.rev_involutive (q i)
 right_inv q:=funext fun i↦Fin.rev_involutive (q i)
def o0{d M:ℕ}[NeZero M]:Fin d→Fin M:=fun _↦Fin.rev 0
lemma jk{d M:ℕ}[NeZero M](c:ek.b6 d)(q:Fin d→Fin M) : -c3.bJ q+(aY (d:=d) M).symm (c,o0 (d:=d) (M:=M))=(aY (d:=d) M).symm (c,jI (d:=d) (M:=M) q):=by
 funext j;simp[c3.bJ,aY,Int.divModEquiv,o0,jI,Fin.val_rev];omega
variable {d k:ℕ} (u:Fin d→ax k)
lemma nA(hu:Free u):letI:=aB u
  bx (d:=d) (X:=ax k):=by
 let:=aB u
 intro x m n h;apply hu;exact add_right_cancel h
def jZ(M:ℕ)[NeZero M]:letI:=aB u
  aQ (d:=d) (X:=ax k)→ax k:=by
 letI:=aB u;intro i;exact bg (d:=d) M i (o0 (d:=d) (M:=M))
lemma ll(M:ℕ)[NeZero M]:letI:=aB u
  ∀ (i:aQ (d:=d) (X:=ax k)) (q:Fin d→Fin M),(-c3.bJ q) +ᵥ jZ u M i=bg (d:=d) M i (jI (d:=d) (M:=M) q):=by
 let:=aB u
 intro i q;rw[jZ,bg,←add_vadd];rw[jk];rfl
lemma fc(hu:Free u)(E:Set (ax k))(M:ℕ)[NeZero M]:letI:=aB u
  ∀ i:aQ (d:=d) (X:=ax k),(c0 (d:=d) E M i).card=iy u E M (jZ u M i):=by
 let:=aB u
 intro i;classical
 let:DecidableEq (Fin d→Fin M):=Fintype.decidablePiFintype
 rw[c0,card_subtype,card_filter];have rK:el (d:=d) M i=Finset.univ.image (bg (d:=d) M i):=by
  ext x;simp[el]
 rw[rK];have hinj:InjOn (bg (d:=d) M i) (Finset.univ:Finset (Fin d→Fin M)):=injOn_of_injective (jY (d:=d) (nA u hu) M i);rw[sum_image hinj];unfold iy;rw[←(jI (d:=d) (M:=M)).sum_comp];apply sum_congr rfl;intro q hq;rw[ll]
lemma jl(hu:Free u)(A B:Set (ax k))(mu C delta:ℝ)(D b:ℕ)(hd:0 < d)(sX:0 < mu)(hC:0 ≤ C)(mJ:0 ≤ delta)(hA:∀ (q:ℕ) (x:ax k),|aJ u A (2^q) x-mu| ≤ C*(((2^q:ℕ):ℝ)^(-(1+delta))))(hB:∀ (q:ℕ) (x:ax k),|aJ u B (2^q) x-mu| ≤ C*(((2^q:ℕ):ℝ)^(-(1+delta)))):∃ q:ℕ,let M:ℕ:=2^q
   letI:NeZero M:=inferInstance;letI:=aB u
   (∀ i:aQ (d:=d) (X:=ax k),D*(b*M^(d-1))≤(c0 (d:=d) A M i).card)∧(∀ i:aQ (d:=d) (X:=ax k),D*(b*M^(d-1))≤(c0 (d:=d) B M i).card):=by
 obtain⟨q,s5⟩:=oB.jj
  D b sX hC mJ
 refine⟨q,?_,?_⟩
 ·intro i;apply s5 hd;rw[fc u hu A (2^q) i];simpa only[aJ]using hA q (jZ u (2^q) i)
 ·intro i;apply s5 hd;rw[fc u hu B (2^q) i];simpa only[aJ]using hB q (jZ u (2^q) i)
end
end Erdos1124.m3
end
section
open Int
open Finset
open Function Set
namespace Erdos1124.j7
noncomputable section
open ek
abbrev b6(d:ℕ):=c3.b6 d
lemma mR{M:ℕ}[NeZero M](k:ℤ)(q:Fin M)(g:Fin 2):((divModEquiv M) ((divModEquiv M).symm (k,q)+(g:ℕ))).1=k ∨((divModEquiv M) ((divModEquiv M).symm (k,q)+(g:ℕ))).1=k+1:=by
 change (k*(M:ℤ)+(q:ℕ)+(g:ℕ))/(M:ℤ)=k ∨(k*(M:ℤ)+(q:ℕ)+(g:ℕ))/(M:ℤ)=k+1;have ra:(M:ℤ) ∣ k*(M:ℤ):=⟨k,by ring⟩
 have tN:(k*(M:ℤ)+(q:ℕ)+(g:ℕ))/(M:ℤ)=k+((((q:ℕ):ℤ)+((g:ℕ):ℤ))/(M:ℤ)):=by
  rw[show k*(M:ℤ)+(q:ℕ)+(g:ℕ)=k*(M:ℤ)+(((q:ℕ):ℤ)+((g:ℕ):ℤ)) by ring,add_ediv_of_dvd_left ra]
  have tO:(M:ℤ) ≠ 0:=by exact_mod_cast NeZero.ne M
  rw[show k*(M:ℤ)=(M:ℤ)*k by ring,mul_ediv_cancel_left k tO]
 rw[tN];have hM:0<(M:ℤ):=by exact_mod_cast NeZero.pos M
 have tn:((q:ℕ):ℤ)+((g:ℕ):ℤ)<2*(M:ℤ):=by
  have hq:=q.isLt;have hg:=g.isLt;omega
 have uq:0≤(((q:ℕ):ℤ)+((g:ℕ):ℤ))/(M:ℤ):=ediv_nonneg (by omega) (by omega)
 have w5:(((q:ℕ):ℤ)+((g:ℕ):ℤ))/(M:ℤ)<2:=Int.ediv_lt_of_lt_mul hM (by simpa[mul_comm]using tn)
 omega
lemma oE{M:ℕ}[NeZero M](k:ℤ)(q:Fin M)(g:Fin 2):((divModEquiv M) ((divModEquiv M).symm (k,q)-(g:ℕ))).1=k ∨((divModEquiv M) ((divModEquiv M).symm (k,q)-(g:ℕ))).1=k-1:=by
 change (k*(M:ℤ)+(q:ℕ)-(g:ℕ))/(M:ℤ)=k ∨(k*(M:ℤ)+(q:ℕ)-(g:ℕ))/(M:ℤ)=k-1;have ra:(M:ℤ) ∣ k*(M:ℤ):=⟨k,by ring⟩
 have tN:(k*(M:ℤ)+(q:ℕ)-(g:ℕ))/(M:ℤ)=k+((((q:ℕ):ℤ)-((g:ℕ):ℤ))/(M:ℤ)):=by
  rw[show k*(M:ℤ)+(q:ℕ)-(g:ℕ)=k*(M:ℤ)+(((q:ℕ):ℤ)-((g:ℕ):ℤ)) by ring,add_ediv_of_dvd_left ra]
  have tO:(M:ℤ) ≠ 0:=by exact_mod_cast NeZero.ne M
  rw[show k*(M:ℤ)=(M:ℤ)*k by ring,mul_ediv_cancel_left k tO]
 rw[tN];have hM:0<(M:ℤ):=by exact_mod_cast NeZero.pos M
 have uq : -1≤((((q:ℕ):ℤ)-((g:ℕ):ℤ))/(M:ℤ)):=by
  rw[Int.le_ediv_iff_mul_le hM];have hq:=q.isLt;have hg:=g.isLt;omega
 have w5:((((q:ℕ):ℤ)-((g:ℕ):ℤ))/(M:ℤ))<1:=by
  apply Int.ediv_lt_of_lt_mul hM;have hq:=q.isLt;have hg:=g.isLt;omega
 omega
lemma k0{M:ℕ}[NeZero M](k:ℤ)(q:Fin M)(g:Fin 2)(sx:((divModEquiv M) ((divModEquiv M).symm (k,q)+(g:ℕ))).1 ≠ k):(q:ℕ)=M-1:=by
 have rb:=(mR k q g).resolve_left sx;change (k*(M:ℤ)+(q:ℕ)+(g:ℕ))/(M:ℤ)=k+1 at rb;have ra:(M:ℤ) ∣ k*(M:ℤ):=⟨k,by ring⟩
 have tN:(k*(M:ℤ)+(q:ℕ)+(g:ℕ))/(M:ℤ)=k+((((q:ℕ):ℤ)+((g:ℕ):ℤ))/(M:ℤ)):=by
  rw[show k*(M:ℤ)+(q:ℕ)+(g:ℕ)=k*(M:ℤ)+(((q:ℕ):ℤ)+((g:ℕ):ℤ)) by ring,add_ediv_of_dvd_left ra]
  have tO:(M:ℤ) ≠ 0:=by exact_mod_cast NeZero.ne M
  rw[show k*(M:ℤ)=(M:ℤ)*k by ring,mul_ediv_cancel_left k tO]
 rw[tN]at rb;have hM:0<(M:ℤ):=by exact_mod_cast NeZero.pos M
 have tP:1≤((((q:ℕ):ℤ)+((g:ℕ):ℤ))/(M:ℤ)):=by omega
 have hle:(M:ℤ)≤((q:ℕ):ℤ)+((g:ℕ):ℤ):=by
  have hm:=(Int.le_ediv_iff_mul_le hM).mp tP;simpa using hm
 have hq:=q.isLt;have hg:=g.isLt;omega
section Degree
variable {d:ℕ} {X:Type*} [AddAction (b6 d) X]
def bn(i:aQ (d:=d) (X:=X)):Finset (aQ (d:=d) (X:=X)):=by
 classical
 exact Finset.univ.image fun δ:Fin d→Fin 3↦(i.1,fun k↦i.2 k+(δ k:ℕ)-1)
lemma j8(i:aQ (d:=d) (X:=X)):(bn i).card≤3^d:=by
 classical
 calc
  (bn i).card≤(Finset.univ:Finset (Fin d→Fin 3)).card:=by exact card_image_le
  _=3^d:=by simp
lemma kF(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(x:X)(hx:x∈el (d:=d) M i)(g:c3.aw d):bZ (d:=d) M (f3 (d:=d) g x)∈bn i:=by
 classical
 obtain⟨q,-,rfl⟩:=Finset.mem_image.mp hx;let n:b6 d:=(aY (d:=d) M).symm (i.2,q)
 let c:b6 d:=((aY (d:=d) M) (c3.bc g+n)).1
 have hc (k:Fin d):c k=i.2 k ∨ c k=i.2 k+1:=by
  change ((divModEquiv M)
   (((g k:ℕ):ℤ)+(divModEquiv M).symm (i.2 k,q k))).1=i.2 k ∨((divModEquiv M)
   (((g k:ℕ):ℤ)+(divModEquiv M).symm (i.2 k,q k))).1=i.2 k+1
  simpa only[add_comm]using mR (i.2 k) (q k) (g k)
 let δ:Fin d→Fin 3:=fun k↦if c k=i.2 k then 1 else 2
 rw[bn,Finset.mem_image];refine⟨δ,Finset.mem_univ _,?_⟩;apply Prod.ext
 ·simp[bZ,j6,bg,fU]
 ·funext k;have k4:bR (d:=d) (c3.bc g +ᵥ bg (d:=d) M i q)=c3.bc g+n:=by rw[i4 (d:=d) b7,cQ (d:=d) b7]
  simp only[bZ,j6];rw[k4];change i.2 k+((δ k:Fin 3):ℕ)-1=c k;rcases hc k with hk | hk
  ·simp[δ,hk]
  ·have sx:c k ≠ i.2 k:=by omega
   simp[δ,sx];omega
lemma iu(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X))(x:X)(hx:x∈el (d:=d) M i)(g:c3.aw d):bZ (d:=d) M ((f3 (d:=d) g).symm x)∈bn i:=by
 classical
 obtain⟨q,-,rfl⟩:=Finset.mem_image.mp hx;let n:b6 d:=(aY (d:=d) M).symm (i.2,q)
 let c:b6 d:=((aY (d:=d) M) (-c3.bc g+n)).1
 have hc (k:Fin d):c k=i.2 k ∨ c k=i.2 k-1:=by
  change ((divModEquiv M)
   (-((g k:ℕ):ℤ)+(divModEquiv M).symm (i.2 k,q k))).1=i.2 k ∨((divModEquiv M)
   (-((g k:ℕ):ℤ)+(divModEquiv M).symm (i.2 k,q k))).1=i.2 k-1
  simpa only[sub_eq_add_neg,add_comm]using oE (i.2 k) (q k) (g k)
 let δ:Fin d→Fin 3:=fun k↦if c k=i.2 k then 1 else 0
 rw[bn,Finset.mem_image];refine⟨δ,Finset.mem_univ _,?_⟩;apply Prod.ext
 ·simp[bZ,km,bg,fU]
 ·funext k;simp only[bZ,km];rw[i4 (d:=d) b7,cQ (d:=d) b7];change i.2 k+((δ k:Fin 3):ℕ)-1=c k;rcases hc k with hk | hk
  ·simp[δ,hk]
  ·simp[δ,hk]
lemma cA(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X)):cq b7 M i⊆bn i:=by
 classical
 intro j hj;rw[cq,ec]at hj;rcases hj.2 with ⟨x,hx,g,rfl⟩ | ⟨x,hx,g,rfl⟩
 ·exact kF b7 M i x hx g
 ·exact iu b7 M i x hx g
lemma gP(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i:aQ (d:=d) (X:=X)):(cq b7 M i).card≤3^d:=by
 classical
 apply (Finset.card_le_card ?_).trans (j8 i);exact cA b7 M i
end Degree
section rf
variable {d:ℕ} {X:Type*} [AddAction (b6 d) X]
lemma mA[NeZero M](p:Fin d)(c:Fin M):Fintype.card {q:Fin d→Fin M // q p=c}=M^(d-1):=by
 let e:{q:Fin d→Fin M // q p=c} ≃ ({i:Fin d // i ≠ p}→Fin M):={
  toFun:=fun q i↦q.1 i
  invFun:=fun r↦⟨fun i↦if h:i=p then c else r ⟨i,h⟩,by simp⟩
  left_inv:=by
   intro q;ext i;by_cases h:i=p<;>simp[h,q.2]
  right_inv:=by
   intro r;funext i;change (if h:(i:Fin d)=p then c else r ⟨i,h⟩)=r i
   rw[dif_neg i.property]
 }
 rw[Fintype.card_congr e,Fintype.card_fun];simp
noncomputable def bH(M:ℕ)[NeZero M](i j:aQ (d:=d) (X:=X))(g:c3.aw d):Finset (Fin d→Fin M):=by
 classical
 exact(Finset.univ:Finset (Fin d→Fin M)).filter fun q↦bZ (d:=d) M (f3 (d:=d) g (bg (d:=d) M i q))=j
@[simp] lemma js(M:ℕ)[NeZero M](i j:aQ (d:=d) (X:=X))(g:c3.aw d)(q:Fin d→Fin M):q∈bH M i j g↔bZ (d:=d) M (f3 (d:=d) g (bg (d:=d) M i q))=j:=by
 classical
 rw[bH];simp only[mem_filter,Finset.mem_univ,true_and]
lemma l1(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](i j:aQ (d:=d) (X:=X))(hij:i ≠ j)(g:c3.aw d):(bH M i j g).card≤M^(d-1):=by
 classical
 let S:=bH M i j g
 by_cases hS:S = ∅
 ·rw[show bH M i j g = ∅ from hS]
  simp
 obtain⟨mM,s0⟩:=Finset.nonempty_iff_ne_empty.mpr hS;have rg:bZ (d:=d) M (f3 (d:=d) g (bg (d:=d) M i mM))=j:=(js M i j g mM).mp s0;have pM:i.1=j.1:=by
  rw[←rg];simp[bZ,j6,bg,fU]
 have rL:i.2 ≠ j.2:=by
  intro h;apply hij;exact Prod.ext pM h
 have rh:∃ p:Fin d,i.2 p ≠ j.2 p:=by
  by_contra h
  push Not at h
  exact rL (funext h)
 obtain⟨p,hp⟩:=rh;let last:Fin M:=⟨M-1,Nat.sub_lt (NeZero.pos M) (by omega)⟩
 have rM:S⊆(Finset.univ:Finset (Fin d→Fin M)).filter (fun q↦q p=last):=by
  intro q hq;rw[mem_filter];refine⟨Finset.mem_univ _,?_⟩;have tQ:bZ (d:=d) M
   (f3 (d:=d) g (bg (d:=d) M i q))=j:=(js M i j g q).mp hq
  let n:b6 d:=(aY (d:=d) M).symm (i.2,q)
  have k4:bR (d:=d) (c3.bc g +ᵥ bg (d:=d) M i q)=c3.bc g+n:=by rw[i4 (d:=d) b7,cQ (d:=d) b7]
  have i3:=congrArg (fun z↦z.2 p) tQ
  simp only[bZ,j6]at i3;rw[k4]at i3;have rN:((divModEquiv M) ((g p:ℕ)+(divModEquiv M).symm (i.2 p,q p))).1 ≠ i.2 p:=by
   intro heq;apply hp;change ((divModEquiv M)
    (((g p:ℕ):ℤ)+(divModEquiv M).symm (i.2 p,q p))).1=j.2 p at i3
   exact heq.symm.trans i3
  have hlast:=k0 (i.2 p) (q p) (g p)
   (by simpa only[add_comm]using rN)
  apply Fin.ext;exact hlast
 calc
  S.card≤((Finset.univ:Finset (Fin d→Fin M)).filter (fun q↦q p=last)).card:=Finset.card_le_card rM
  _=M^(d-1):=by
   rw[←Fintype.card_subtype];exact mA p last
noncomputable def bT(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](φ:bD (d:=d) (X:=X))(i j:aQ (d:=d) (X:=X)):ℤ:=by
 classical
 exact dH (dZ b7 M) (f3 (d:=d))
  (fun x g↦φ g x) i j
lemma mS(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](φ:bD (d:=d) (X:=X))(i j:aQ (d:=d) (X:=X)):bT b7 M φ i j=∑ g:c3.aw d,∑ q∈bH M i j g,φ g (bg (d:=d) M i q):=by
 classical
 rw[bT,dH];change (∑ x∈el (d:=d) M i,∑ g:c3.aw d,if bZ (d:=d) M (f3 (d:=d) g x)=j then φ g x else 0)=_
 rw[el,sum_image
  (jY (d:=d) b7 M i).injOn]
 rw[sum_comm];apply sum_congr rfl;intro g hg;rw[←sum_filter];rfl
lemma gU(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](φ:bD (d:=d) (X:=X))(b:ℕ)(hbound:∀ g x,|φ g x|≤(b:ℤ))(i j:aQ (d:=d) (X:=X))(hij:i ≠ j) : |bT b7 M φ i j|≤((2^d*b*M^(d-1):ℕ):ℤ):=by
 classical
 rw[mS b7];calc
  |∑ g:c3.aw d,∑ q∈bH M i j g,φ g (bg (d:=d) M i q)|≤∑ g:c3.aw d,|∑ q∈bH M i j g,φ g (bg (d:=d) M i q)|:=abs_sum_le_sum_abs _ _
  _≤∑ _g:c3.aw d,((M^(d-1)*b:ℕ):ℤ):=by
   apply sum_le_sum;intro g hg;calc
    |∑ q∈bH M i j g,φ g (bg (d:=d) M i q)|≤∑ q∈bH M i j g,|φ g (bg (d:=d) M i q)|:=abs_sum_le_sum_abs _ _
    _≤∑ _q∈bH M i j g,(b:ℤ):=by
     apply sum_le_sum;intro q hq;exact hbound g _
    _=(((bH M i j g).card*b:ℕ):ℤ):=by simp
    _≤((M^(d-1)*b:ℕ):ℤ):=by
     exact_mod_cast Nat.mul_le_mul_right b
      (l1 b7 M i j hij g)
  _=((2^d*b*M^(d-1):ℕ):ℤ):=by simp[mul_comm,mul_left_comm]
lemma fX(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](φ:bD (d:=d) (X:=X))(i j:aQ (d:=d) (X:=X)):gb b7 M φ i j=bT b7 M φ i j-bT b7 M φ j i:=by
 classical
 rfl
lemma mT(b7:bx (d:=d) (X:=X))(M:ℕ)[NeZero M](φ:bD (d:=d) (X:=X))(b:ℕ)(hbound:∀ g x,|φ g x|≤(b:ℤ))(i j:aQ (d:=d) (X:=X)):gb b7 M φ i j≤(2^(d+1)*b*M^(d-1):ℕ):=by
 by_cases hij:i=j
 ·subst j;rw[fX];simp only[sub_self,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat];positivity
 have hi:=gU b7 M φ b hbound i j hij;have hj:=gU b7 M φ b hbound j i (Ne.symm hij);rw[fX];calc
  bT b7 M φ i j-bT b7 M φ j i≤|bT b7 M φ i j| + |bT b7 M φ j i|:=by linarith[le_abs_self (bT b7 M φ i j),neg_le_abs (bT b7 M φ j i)]
  _≤((2^d*b*M^(d-1):ℕ):ℤ)+((2^d*b*M^(d-1):ℕ):ℤ):=add_le_add hi hj
  _=((2^(d+1)*b*M^(d-1):ℕ):ℤ):=by
   push_cast;rw[pow_succ];ring
end rf
section oP
variable {d:ℕ} {X:Type*} [AddGroup X] [AddAction (b6 d) X]
def iB(M:ℕ)(δ:Fin d→Fin 3)(q r:Fin d→Fin M):b6 d:=fun k↦(((δ k:ℕ):ℤ)-1)*(M:ℤ)+(r k:ℕ)-(q k:ℕ)
def eD(shift:b6 d →+ X)(M:ℕ):Finset X:=by
 classical
 exact Finset.univ.image fun p:(Fin d→Fin 3) × (Fin d→Fin M) × (Fin d→Fin M)↦shift (iB M p.1 p.2.1 p.2.2)
lemma l2(M:ℕ)[NeZero M](k:b6 d)(δ:Fin d→Fin 3)(q r:Fin d→Fin M):(aY (d:=d) M).symm ((fun p↦k p+(δ p:ℕ)-1),r)-(aY (d:=d) M).symm (k,q)=iB M δ q r:=by
 funext p;change (k p+((δ p:ℕ):ℤ)-1)*(M:ℤ)+(r p:ℕ)-(k p*(M:ℤ)+(q p:ℕ))=(((δ p:ℕ):ℤ)-1)*(M:ℤ)+(r p:ℕ)-(q p:ℕ);ring
lemma f9(b7:bx (d:=d) (X:=X))(shift:b6 d →+ X)(m6:∀ (n:b6 d) (x:X),n +ᵥ x=shift n+x)(M:ℕ)[NeZero M](a b:X)(hab:bZ (d:=d) M b=bZ (d:=d) M a ∨ bZ (d:=d) M b∈cq b7 M (bZ (d:=d) M a)):b-a∈eD shift M:=by
 classical
 let i:=bZ (d:=d) M a
 let j:=bZ (d:=d) M b
 have hj:j∈bn i:=by
  rcases hab with hs | ha
  ·rw[bn,Finset.mem_image];let δ:Fin d→Fin 3:=fun _↦1
   refine⟨δ,Finset.mem_univ _,?_⟩;rw[show j=i from hs]
   apply Prod.ext
   ·rfl
   ·funext p;simp[δ]
  ·exact cA b7 M i ha
 rw[bn,Finset.mem_image]at hj;obtain⟨δ,tX,hδ⟩:=hj;let q:=jX (d:=d) M a
 let r:=jX (d:=d) M b
 have ha:bg (d:=d) M i q=a:=eT (d:=d) M a;have hb:bg (d:=d) M j r=b:=eT (d:=d) M b;rw[eD,Finset.mem_image];refine⟨(δ,q,r),Finset.mem_univ _,?_⟩;rw[←ha,←hb];have sO:j=(i.1,fun p↦i.2 p+(δ p:ℕ)-1):=hδ.symm
 rw[sO];simp only[bg];rw[m6,m6];rw[show shift ((aY (d:=d) M).symm ((fun p↦i.2 p+(δ p:ℕ)-1),r))+db i.1-(shift ((aY (d:=d) M).symm (i.2,q))+db i.1)=shift ((aY (d:=d) M).symm ((fun p↦i.2 p+(δ p:ℕ)-1),r))-shift ((aY (d:=d) M).symm (i.2,q)) by simp[sub_eq_add_neg,neg_add_rev,add_assoc]]
 rw[←map_sub,l2]
end oP
section o1
open a6
def l3{d k:ℕ}(u:Fin d→ax k):c3.b6 d →+ ax k where
 toFun:=bq u
 map_zero':=iV u
 map_add':=jw u
@[simp] lemma qC{d k:ℕ}(u:Fin d→ax k)(n:c3.b6 d):l3 u n=bq u n:=rfl
lemma lK{d k:ℕ}(u:Fin d→ax k)(hu:Free u):letI:=aB u
  bx (d:=d) (X:=ax k):=by
 let:=aB u
 intro x m n tS;apply hu;exact add_right_cancel tS
lemma iM
  {d k:ℕ} (u:Fin d→ax k) (hu:Free u)
  (A B:Set (ax k)) (M:ℕ) [NeZero M]
  (φ:c3.aw d→ax k→ℤ) (b:ℕ)
  (hbound:∀ g x,|φ g x|≤(b:ℤ))
  (hdiv:∀ x,letI:=aB u
   i1 (d:=d) φ x=dI B x-dI A x)
  (jE:letI:=aB u
   ∀ i:aQ (d:=d) (X:=ax k),3^d*(2^(d+1)*b*M^(d-1))≤(c0 (d:=d) A M i).card)
  (ip:letI:=aB u
   ∀ i:aQ (d:=d) (X:=ax k),3^d*(2^(d+1)*b*M^(d-1))≤(c0 (d:=d) B M i).card):∃ e:Equidecomp (ax k) (Multiplicative (ax k)),e.source=A∧e.target=B∧Equidecomp.IsDecompOn e A (b4 (eD (l3 u) M)):=by
 let:=aB u
 have b7:bx (d:=d) (X:=ax k):=lK u hu;apply iL b7 A B
  (eD (l3 u) M) M (3^d)
  (2^(d+1)*b*M^(d-1)) φ
 ·exact gP b7 M
 ·exact mT b7 M φ b hbound
 ·exact hdiv
 ·exact jE
 ·exact ip
 ·intro a b hab;exact f9 b7
   (l3 u) (fun _ _↦rfl) M a b hab
end o1
end
end Erdos1124.j7
end
section
open Set MeasureTheory
namespace Erdos1124.i5
noncomputable section
open a6
def bo{d k:ℕ}(u:Fin d→ax k)(E:Set (ax k))(μ K δ:ℝ):Prop:=∀ (q:ℕ) (x:ax k),|aJ u E (2^q) x-μ|≤K*((((2^q:ℕ):ℝ))^(-1-δ))
lemma eU
  {d k:ℕ} (u:Fin d→ax k) (A B:Set (ax k))
  (μ K δ:ℝ) (hK:0≤K) (hδ:0 < δ)
  (hA:bo u A μ K δ)
  (hB:bo u B μ K δ):letI:=aB u
  c3.c8 (d:=d) (c9 A B) (2*K) δ:=by
 let:=aB u
 refine⟨by positivity,hδ,?_⟩
 intro q x;calc
  |c3.b3 (d:=d) (c9 A B) (2^q) x|≤2*(K*((((2^q:ℕ):ℝ))^(-1-δ))):=ia u A B (2^q) x μ (K*((((2^q:ℕ):ℝ))^(-1-δ))) (hA q x) (hB q x)
  _=(2*K)*((((2^q:ℕ):ℝ))^(-1-δ)):=by ring
lemma eE
  {d k:ℕ} (u:Fin d→ax k) (A B:Set (ax k))
  (μ K δ:ℝ) (hK:0≤K) (hδ:0 < δ)
  (hA:bo u A μ K δ)
  (hB:bo u B μ K δ):let b:=⌈c3.cZ (2*K) δ⌉₊
  ∃ ψ:ax k→c3.aw d→ℤ,(∀ x g,|ψ x g| ≤ b)∧∀ x,(lW.cO u).aR ψ x=lW.lX A B x:=by
 let b:=⌈c3.cZ (2*K) δ⌉₊
 let:=aB u
 have dd:=eU
  u A B μ K δ hK hδ hA hB
 let φ:=c3.f6 (d:=d) (c9 A B)
 apply lW.lY u A B φ b
 ·intro x;exact c3.kd
   (c9 A B) (2*K) δ dd x
 ·intro g x;exact(c3.h7
   (c9 A B) (2*K) δ dd g x).trans (Nat.le_ceil _)
lemma g5
  {d k:ℕ} (u:Fin d→ax k) (hu:Free u)
  (A B:Set (ax k)) (μ K δ:ℝ)
  (hd:0 < d) (hμ:0 < μ) (hK:0≤K) (hδ:0 < δ)
  (hA:bo u A μ K δ)
  (hB:bo u B μ K δ):let b:=⌈c3.cZ (2*K) δ⌉₊
  ∃ q:ℕ,let M:ℕ:=2^q
   letI:NeZero M:=inferInstance;letI:=aB u
   (∀ i:ek.aQ (d:=d) (X:=ax k),3^d*((2^(d+1)*b)*M^(d-1))≤(ek.c0 (d:=d) A M i).card)∧(∀ i:ek.aQ (d:=d) (X:=ax k),3^d*((2^(d+1)*b)*M^(d-1))≤(ek.c0 (d:=d) B M i).card):=by
 let b:=⌈c3.cZ (2*K) δ⌉₊
 apply m3.jl
  u hu A B μ K δ (3^d) (2^(d+1)*b)
  hd hμ hK hδ.le
 ·intro q x;simpa only[show -(1+δ) = -1-δ by ring]using hA q x
 ·intro q x;simpa only[show -(1+δ) = -1-δ by ring]using hB q x
lemma h9
  {d k:ℕ} (u:Fin d→ax k)
  (ψ:ax k→c3.aw d→ℤ) (x:ax k):letI:=aB u
  ek.i1 (d:=d) (fun g x↦ψ x g) x=(lW.cO u).aR ψ x:=by
 let:=aB u
 unfold ek.i1 j1.bA.aR;apply Finset.sum_congr rfl;intro g hg;rw[lW.ej];rfl
lemma fx
  {d k:ℕ} (u:Fin d→ax k) (hu:Free u)
  (A B:Set (ax k)) (μ K δ:ℝ)
  (hd:0 < d) (hμ:0 < μ) (hK:0≤K) (hδ:0 < δ)
  (hA:bo u A μ K δ)
  (hB:bo u B μ K δ):∃ (D:Finset (ax k))
   (e:Equidecomp (ax k) (Multiplicative (ax k))),e.source=A∧e.target=B∧Equidecomp.IsDecompOn e A (b4 D):=by
 let b:=⌈c3.cZ (2*K) δ⌉₊
 obtain⟨q,jE,ip⟩:=g5 u hu A B μ K δ hd hμ hK hδ hA hB;let M:ℕ:=2^q
 let:NeZero M:=inferInstance
 obtain⟨ψ,ri,sQ⟩:=eE u A B μ K δ hK hδ hA hB;refine⟨j7.eD (j7.l3 u) M,?_⟩;apply j7.iM
  u hu A B M (fun g x↦ψ x g) b
 ·exact fun g x↦ri x g
 ·intro x;rw[h9 u ψ x,sQ x];rfl
 ·simpa only[M,b,mul_assoc]using jE
 ·simpa only[M,b,mul_assoc]using ip
end
end Erdos1124.i5
end
section
open Set MeasureTheory Metric
namespace Erdos1124
noncomputable section
abbrev b1:=EuclideanSpace ℝ (Fin 2)
def disk(r:ℝ):Set b1:=closedBall 0 r
def cX(r:ℝ):ℝ:=Real.sqrt Real.pi*r
def square(r:ℝ):Set b1:=(@WithLp.ofLp 2 (Fin 2→ℝ)) ⁻¹'
  Icc (fun _↦-(cX r)/2) (fun _↦cX r/2)
def kG(A B:Set b1):Prop:=∃ e:Equidecomp b1 (Multiplicative b1),e.source=A∧e.target=B
lemma j9:kG (disk 1) (square 1):=by
 obtain⟨w,K,δ,hw,hK,hδ,hbound⟩:=ki.e9;have tR:i5.bo w a4.d8 a4.aN K δ:=by
  intro q x;exact(hbound q x).1
 have rO:i5.bo w a4.c4 a4.aN K δ:=by
  intro q x;exact(hbound q x).2
 obtain⟨D,e,rj,rk,_b⟩:=i5.fx w hw a4.d8 a4.c4 a4.aN K δ (by norm_num[a8.b9]) a4.lP hK.le hδ tR rO
 have qD:e.source=aA.quotientMap '' (aj.aE '' aj.bP):=by simpa[a4.d8,a4.e6]using rj
 have qE:e.target=aA.quotientMap '' (aj.aE '' aj.ao):=by simpa[a4.c4,a4.dm]using rk
 obtain⟨e',qF,qG⟩:=ni.iE e qD qE;refine⟨e',?_,?_⟩
 ·simpa[disk,aj.bP]using qF
 ·calc
   e'.target=aj.ao:=qG
   _=square 1:=by simpa[square,cX]using ni.gf.symm
end
end Erdos1124
end
section
open Erdos1124
theorem circle_trans : ∃ e : Equidecomp (EuclideanSpace ℝ (Fin 2)) (Multiplicative (EuclideanSpace ℝ (Fin 2))), e.source = Metric.closedBall 0 1 ∧ e.target = {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc 0 (Real.sqrt Real.pi)} := by
 classical
 obtain⟨e,h1,h2⟩:=j9;let t:EuclideanSpace ℝ (Fin 2):=WithLp.toLp 2 fun _↦Real.sqrt Real.pi/2
 refine⟨⟨e.toPartialEquiv.transEquiv (Equiv.addLeft t),e.witness.image (Multiplicative.ofAdd t * ·),?_⟩,h1,?_⟩
 ·intro x hx;obtain⟨g,hg,h⟩:=e.isDecompOn x hx;refine⟨_,Finset.mem_image_of_mem _ hg,?_⟩;change t+e x=_;rw[h,mul_smul];rfl
 ·ext x;change (-t+x)∈e.target↔_;rw[h2];have ht:∀ i,(-t+x) i = -(Real.sqrt Real.pi/2)+x i:=fun i↦rfl
  change ((∀ i,-(cX 1)/2≤(-t+x) i)∧∀ i,(-t+x) i≤cX 1/2)↔∀ i,0≤x i∧x i≤_;simp only[ht,cX,mul_one,←forall_and];refine forall_congr' fun i↦and_congr ?_ ?_<;>constructor<;>intro h<;>linarith
end

abbrev E3 := EuclideanSpace ℝ (Fin 3)
noncomputable def ee : E3 := EuclideanSpace.single 0 1
def Movable {E : Type*} [MetricSpace E] (g : E → E) : Prop :=
  ∃ γ : ℝ → E → E, (∀ t, Isometry (γ t)) ∧ Continuous (fun p : ℝ × E => γ p.1 p.2) ∧ γ 0 = id ∧ γ 1 = g
namespace BT
open Set Pointwise Function Matrix
universe u v w
section FG
open FreeGroup
scoped instance isometryAction (P : Type u) [PseudoEMetricSpace P] : MulAction (P ≃ᵢ P) P where
  smul e x := e x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def IsFreeAction (G : Type u) (X : Type v) [Group G] [MulAction G X] : Prop :=
  ∀ (g : G) (x : X), g • x = x → g = 1
section Defs
variable (G : Type u) {X : Type v} [Group G] [MulAction G X]
def Equidecomposable (A B : Set X) : Prop :=
  ∃ (k : ℕ) (P : Fin k → Set X) (g : Fin k → G),
    Pairwise (Disjoint on P) ∧ (⋃ i, P i) = A ∧
      Pairwise (Disjoint on fun i => g i • P i) ∧ (⋃ i, g i • P i) = B
def IsParadoxicalDecomp (E A A' : Set X) : Prop :=
  E.Nonempty ∧ A ⊆ E ∧ A' ⊆ E ∧ Disjoint A A' ∧ Equidecomposable G A E ∧ Equidecomposable G A' E
def HasParadoxicalDecomp (E : Set X) : Prop := ∃ A A' : Set X, IsParadoxicalDecomp G E A A'
end Defs
section Equidecomposable
variable {G : Type u} {X : Type v} [Group G] [MulAction G X] {A B C A' B' : Set X}
theorem equidecomposable_of_finite {ι : Type w} [Finite ι] (P : ι → Set X) (g : ι → G)
    (h1 : Pairwise (Disjoint on P)) (h2 : (⋃ i, P i) = A)
    (h3 : Pairwise (Disjoint on fun i => g i • P i)) (h4 : (⋃ i, g i • P i) = B) :
    Equidecomposable G A B := by
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨k, P ∘ e.symm, g ∘ e.symm, fun i j hij => h1 (e.symm.injective.ne hij), ?_,
    fun i j hij => h3 (e.symm.injective.ne hij), ?_⟩
  · rw [← h2]
    exact e.symm.surjective.iUnion_comp P
  · rw [← h4]
    exact e.symm.surjective.iUnion_comp (fun i => g i • P i)
theorem equidecomposable_restrict {k : ℕ} {P : Fin k → Set X} {g : Fin k → G}
    (h2 : (⋃ i, P i) = A) (h3 : Pairwise (Disjoint on fun i => g i • P i))
    (h1 : Pairwise (Disjoint on P)) {A₀ : Set X} (hA₀ : A₀ ⊆ A) :
    Equidecomposable G A₀ (⋃ i, g i • (A₀ ∩ P i)) := by
  refine equidecomposable_of_finite (fun i => A₀ ∩ P i) g ?_ ?_ ?_ rfl
  · intro i j hij
    exact (h1 hij).mono inter_subset_right inter_subset_right
  · rw [← inter_iUnion, h2, inter_eq_left.2 hA₀]
  · intro i j hij
    exact (h3 hij).mono (smul_set_mono inter_subset_right) (smul_set_mono inter_subset_right)
theorem Equidecomposable.refl (A : Set X) : Equidecomposable G A A :=
  ⟨1, fun _ => A, fun _ => 1, fun i j hij => absurd (Subsingleton.elim i j) hij,
    iUnion_const A, fun i j hij => absurd (Subsingleton.elim i j) hij,
    by simp only [one_smul]; exact iUnion_const A⟩
theorem Equidecomposable.symm (h : Equidecomposable G A B) : Equidecomposable G B A := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  refine ⟨k, fun i => g i • P i, fun i => (g i)⁻¹, h3, h4, ?_, ?_⟩
  · simpa only [inv_smul_smul] using h1
  · simpa only [inv_smul_smul] using h2
theorem Equidecomposable.trans (hAB : Equidecomposable G A B) (hBC : Equidecomposable G B C) :
    Equidecomposable G A C := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := hAB
  obtain ⟨l, Q, h, h1', h2', h3', h4'⟩ := hBC

  have himage : ∀ p : Fin k × Fin l, (h p.2 * g p.1) • (P p.1 ∩ (g p.1)⁻¹ • Q p.2) =
      h p.2 • (g p.1 • P p.1 ∩ Q p.2) := by
    intro p
    rw [mul_smul, smul_set_inter, smul_inv_smul]
  refine equidecomposable_of_finite (fun p : Fin k × Fin l => P p.1 ∩ (g p.1)⁻¹ • Q p.2)
    (fun p => h p.2 * g p.1) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    by_cases hi : i = i'
    · subst hi
      have hj : j ≠ j' := fun hj => hne (by rw [hj])
      exact (disjoint_smul_set.2 (h1' hj)).mono inter_subset_right inter_subset_right
    · exact (h1 hi).mono inter_subset_left inter_subset_left
  ·
    ext a
    simp only [mem_iUnion, mem_inter_iff, Prod.exists]
    constructor
    · rintro ⟨i, j, ha, -⟩
      exact h2 ▸ mem_iUnion.2 ⟨i, ha⟩
    · intro ha
      obtain ⟨i, hi⟩ := mem_iUnion.1 (h2.symm ▸ ha : a ∈ ⋃ i, P i)
      have hB : g i • a ∈ B := h4 ▸ mem_iUnion.2 ⟨i, smul_mem_smul_set hi⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 (h2'.symm ▸ hB : g i • a ∈ ⋃ j, Q j)
      exact ⟨i, j, hi, mem_smul_set_iff_inv_smul_mem.2 (by rwa [inv_inv])⟩
  · rintro ⟨i, j⟩ ⟨i', j'⟩ hne
    change Disjoint ((h j * g i) • (P i ∩ (g i)⁻¹ • Q j)) ((h j' * g i') • (P i' ∩ (g i')⁻¹ • Q j'))
    rw [himage (i, j), himage (i', j')]
    by_cases hj : j = j'
    · subst hj
      have hi : i ≠ i' := fun hi => hne (by rw [hi])
      exact disjoint_smul_set.2 ((h3 hi).mono inter_subset_left inter_subset_left)
    · exact (h3' hj).mono (smul_set_mono inter_subset_right) (smul_set_mono inter_subset_right)
  ·
    rw [← h4']
    ext c
    simp only [mem_iUnion, Prod.exists]
    constructor
    · rintro ⟨i, j, hc⟩
      rw [himage (i, j)] at hc
      exact ⟨j, smul_set_mono inter_subset_right hc⟩
    · rintro ⟨j, hc⟩
      obtain ⟨q, hq, rfl⟩ := mem_smul_set.1 hc
      have hqB : q ∈ B := h2' ▸ mem_iUnion.2 ⟨j, hq⟩
      rw [← h4] at hqB
      obtain ⟨i, hi⟩ := mem_iUnion.1 hqB
      refine ⟨i, j, ?_⟩
      rw [himage (i, j)]
      exact smul_mem_smul_set ⟨hi, hq⟩
theorem Equidecomposable.union (h : Equidecomposable G A B) (h' : Equidecomposable G A' B')
    (hA : Disjoint A A') (hB : Disjoint B B') : Equidecomposable G (A ∪ A') (B ∪ B') := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  obtain ⟨l, Q, f, h1', h2', h3', h4'⟩ := h'
  have hP : ∀ i, P i ⊆ A := fun i => h2 ▸ subset_iUnion P i
  have hQ : ∀ j, Q j ⊆ A' := fun j => h2' ▸ subset_iUnion Q j
  have hgP : ∀ i, g i • P i ⊆ B := fun i => h4 ▸ subset_iUnion (fun i => g i • P i) i
  have hfQ : ∀ j, f j • Q j ⊆ B' := fun j => h4' ▸ subset_iUnion (fun j => f j • Q j) j
  refine equidecomposable_of_finite (Sum.elim P Q) (Sum.elim g f) ?_ ?_ ?_ ?_
  · rintro (i | j) (i' | j') hne
    · exact h1 (fun h => hne (by rw [h]))
    · exact hA.mono (hP i) (hQ j')
    · exact hA.symm.mono (hQ j) (hP i')
    · exact h1' (fun h => hne (by rw [h]))
  · rw [iUnion_sum, ← h2, ← h2']
    rfl
  · rintro (i | j) (i' | j') hne
    · exact h3 (fun h => hne (by rw [h]))
    · exact hB.mono (hgP i) (hfQ j')
    · exact hB.symm.mono (hfQ j) (hgP i')
    · exact h3' (fun h => hne (by rw [h]))
  · rw [iUnion_sum, ← h4, ← h4']
    rfl
theorem HasParadoxicalDecomp.of_equidecomposable (h : Equidecomposable G A B)
    (hA : HasParadoxicalDecomp G A) : HasParadoxicalDecomp G B := by
  obtain ⟨A₁, A₂, hne, hA₁, hA₂, hdisj, hA₁A, hA₂A⟩ := hA
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have hAB : Equidecomposable G A B := ⟨k, P, g, h1, h2, h3, h4⟩

  set f : Set X → Set X := fun A₀ => ⋃ i, g i • (A₀ ∩ P i) with hf
  have hfsub : ∀ A₀, f A₀ ⊆ B := fun A₀ => by
    rw [← h4]
    exact iUnion_mono fun i => smul_set_mono inter_subset_right
  have hfdisj : ∀ A₀ A₀', Disjoint A₀ A₀' → Disjoint (f A₀) (f A₀') := by
    intro A₀ A₀' hd
    refine disjoint_iUnion_left.2 fun i => disjoint_iUnion_right.2 fun j => ?_
    by_cases hij : i = j
    · subst hij
      exact disjoint_smul_set.2 (hd.mono inter_subset_left inter_subset_left)
    · exact (h3 hij).mono (smul_set_mono inter_subset_right) (smul_set_mono inter_subset_right)
  refine ⟨f A₁, f A₂, ?_, hfsub A₁, hfsub A₂, hfdisj A₁ A₂ hdisj, ?_, ?_⟩
  ·
    obtain ⟨a, ha⟩ := hne
    obtain ⟨i, hi⟩ := mem_iUnion.1 (h2.symm ▸ ha : a ∈ ⋃ i, P i)
    exact ⟨g i • a, h4 ▸ mem_iUnion.2 ⟨i, smul_mem_smul_set hi⟩⟩
  ·
    exact ((equidecomposable_restrict h2 h3 h1 hA₁).symm.trans hA₁A).trans hAB
  · exact ((equidecomposable_restrict h2 h3 h1 hA₂).symm.trans hA₂A).trans hAB
end Equidecomposable
def ReducedWord (X : Type u) : Type u := {L : List (X × Bool) // FreeGroup.IsReduced L}
noncomputable def reducedWordEquiv (X : Type u) : ReducedWord X ≃ FreeGroup X := by
  classical
  exact
    { toFun := fun w => FreeGroup.mk w.1
      invFun := fun g => ⟨g.toWord, FreeGroup.isReduced_toWord⟩
      left_inv := fun w => Subtype.ext (by
        change (FreeGroup.mk w.1).toWord = w.1
        rw [FreeGroup.toWord_mk, w.2.reduce_eq])
      right_inv := fun _ => FreeGroup.mk_toWord }
noncomputable instance ReducedWord.instGroup (X : Type u) : Group (ReducedWord X) :=
  (reducedWordEquiv X).group
noncomputable def reducedWordMulEquiv (X : Type u) : ReducedWord X ≃* FreeGroup X :=
  { reducedWordEquiv X with
    map_mul' := fun _ _ => (reducedWordEquiv X).apply_symm_apply _ }
def ReducedWord.of {X : Type u} (x : X) : ReducedWord X := ⟨[(x, true)], FreeGroup.IsReduced.singleton⟩
abbrev F₂ : Type := ReducedWord (Fin 2)
def W {X : Type u} (x : X × Bool) : Set (ReducedWord X) := {w | w.1.head? = some x}
theorem of_mul_val_of_head {X : Type u} (x : X) (v : ReducedWord X)
    (h : v.1.head? = some (x, false)) : (ReducedWord.of x * v).1 = v.1.tail := by
  classical
  have h' : (ReducedWord.of x * v).1 =
      FreeGroup.toWord (FreeGroup.mk [(x, true)] * FreeGroup.mk v.1) := rfl
  rw [h', FreeGroup.mul_mk, toWord_mk, List.singleton_append, FreeGroup.reduce.cons,
    v.2.reduce_eq]
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 h
  rw [ht]
  simp
theorem W_pairwise_disjoint {X : Type u} :
    Pairwise (Disjoint on (W : X × Bool → Set (ReducedWord X))) := by
  intro x y hxy
  rw [Function.onFun, Set.disjoint_left]
  intro w hx hy
  exact hxy (Option.some_injective _ ((hx : w.1.head? = some x).symm.trans hy))
theorem of_smul_W (X : Type u) (x : X) :
    ReducedWord.of x • W (x, false) = (W (x, true))ᶜ := by
  ext v
  constructor
  ·
    rintro ⟨w, hw, rfl⟩
    change ¬ (ReducedWord.of x * w).1.head? = some (x, true)
    rw [of_mul_val_of_head x w hw]
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 (hw : w.1.head? = some (x, false))
    intro hcontra
    obtain ⟨t', rfl⟩ := List.head?_eq_some_iff.1 (by rwa [ht] at hcontra)
    have hred := w.2
    rw [ht, isReduced_cons_cons] at hred
    exact Bool.false_ne_true (hred.1 rfl)
  ·
    intro hv
    have hv' : v.1.head? ≠ some (x, true) := hv
    have hred : IsReduced ((x, false) :: v.1) := by
      obtain ⟨L, hL⟩ := v
      cases L with
      | nil => exact IsReduced.singleton
      | cons c L =>
        rw [isReduced_cons_cons]
        refine ⟨fun hc => ?_, hL⟩
        cases hc2 : c.2
        · rfl
        · have hcx : c = (x, true) := Prod.ext hc.symm hc2
          exact absurd (by rw [List.head?_cons, hcx]) hv'
    refine ⟨⟨(x, false) :: v.1, hred⟩, rfl, ?_⟩
    exact Subtype.ext ((of_mul_val_of_head x ⟨(x, false) :: v.1, hred⟩ rfl).trans rfl)
theorem W_union_of_smul_W {X : Type u} (x : X) :
    W (x, true) ∪ ReducedWord.of x • W (x, false) = univ ∧
      Disjoint (W (x, true)) (ReducedWord.of x • W (x, false)) := by
  rw [of_smul_W]
  exact ⟨union_compl_self _, disjoint_compl_right⟩
theorem equidecomposable_W {X : Type u} (x : X) :
    Equidecomposable (ReducedWord X) (W (x, true) ∪ W (x, false)) univ := by
  obtain ⟨hunion, hdisj⟩ := W_union_of_smul_W x
  refine equidecomposable_of_finite (fun b : Bool => W (x, b))
    (fun b => cond b 1 (ReducedWord.of x)) ?_ ?_ ?_ ?_
  · intro b b' hbb'
    exact W_pairwise_disjoint (fun h => hbb' (congrArg Prod.snd h))
  · ext w
    simp [Bool.exists_bool, or_comm]
  · rintro (_ | _) (_ | _) hbb'
    · exact absurd rfl hbb'
    · simpa [Function.onFun] using hdisj.symm
    · simpa [Function.onFun] using hdisj
    · exact absurd rfl hbb'
  · rw [← hunion]
    ext w
    simp [Bool.exists_bool, or_comm]
theorem freeGroup_paradoxical :
    IsParadoxicalDecomp F₂ (univ : Set F₂) (W (0, true) ∪ W (0, false))
      (W (1, true) ∪ W (1, false)) := by
  refine ⟨univ_nonempty, subset_univ _, subset_univ _, ?_, equidecomposable_W 0,
    equidecomposable_W 1⟩
  refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_) <;>
    exact W_pairwise_disjoint (by decide)
section Section
variable {X : Type u} [MulAction F₂ X]
theorem disjoint_smul_section {M : Set X} (hM : ∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x)
    {S S' : Set F₂} (h : Disjoint S S') : Disjoint (S • M) (S' • M) := by
  rw [Set.disjoint_left]
  rintro _ ⟨g, hg, m, hm, rfl⟩ ⟨g', hg', m', hm', heq⟩
  have := (hM (g • m)).unique (y₁ := (g, m)) (y₂ := (g', m')) ⟨hm, rfl⟩ ⟨hm', heq⟩
  rw [Prod.mk.injEq] at this
  exact Set.disjoint_left.1 h hg (this.1 ▸ hg')
theorem equidecomposable_smul_section {M : Set X}
    (hM : ∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x) {S : Set F₂}
    (h : Equidecomposable F₂ S univ) : Equidecomposable F₂ (S • M) (univ : Set X) := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have hassoc : ∀ i, g i • (P i • M) = (g i • P i) • M := fun i => (smul_assoc _ _ _).symm
  refine ⟨k, fun i => P i • M, g, fun i j hij => disjoint_smul_section hM (h1 hij), ?_,
    fun i j hij => ?_, ?_⟩
  · rw [← iUnion_smul, h2]
  · change Disjoint (g i • (P i • M)) (g j • (P j • M))
    rw [hassoc, hassoc]
    exact disjoint_smul_section hM (h3 hij)
  · simp only [hassoc]
    rw [← iUnion_smul, h4]

    refine eq_univ_of_forall fun x => ?_
    obtain ⟨⟨g, m⟩, ⟨hm, hx⟩, -⟩ := hM x
    exact ⟨g, mem_univ _, m, hm, hx⟩
theorem paradoxical_of_section [Nonempty X] (hfree : IsFreeAction F₂ X) (M : Set X)
    (hM : ∀ x : X, ∃! m, m ∈ M ∧ m ∈ MulAction.orbit F₂ x) :
    (∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x) ∧
      IsParadoxicalDecomp F₂ (univ : Set X) ((W (0, true) ∪ W (0, false) : Set F₂) • M)
        ((W (1, true) ∪ W (1, false) : Set F₂) • M) := by
  have hbij : ∀ x : X, ∃! p : F₂ × X, p.2 ∈ M ∧ p.1 • p.2 = x := by
    intro x

    obtain ⟨m, ⟨hm, g, hg⟩, huniq⟩ := hM x
    have hg : g • x = m := hg
    refine ⟨(g⁻¹, m), ⟨hm, by rw [← hg, inv_smul_smul]⟩, ?_⟩
    rintro ⟨g', m'⟩ ⟨hm', hx⟩
    have hx : g' • m' = x := hx

    have hm'm : m' = m := huniq m' ⟨hm', ⟨g'⁻¹, show g'⁻¹ • x = m' by rw [← hx, inv_smul_smul]⟩⟩
    subst hm'm
    have hfix : (g * g') • m' = m' := by
      rw [mul_smul, hx, hg]
    have h1 : g * g' = 1 := hfree _ _ hfix
    exact Prod.ext (eq_inv_of_mul_eq_one_right h1) rfl
  refine ⟨hbij, univ_nonempty, subset_univ _, subset_univ _, ?_,
    equidecomposable_smul_section hbij (equidecomposable_W 0),
    equidecomposable_smul_section hbij (equidecomposable_W 1)⟩
  exact disjoint_smul_section hbij (freeGroup_paradoxical.2.2.2.1)
theorem hasParadoxicalDecomp_of_free {X : Type u}
    [MulAction F₂ X] [Nonempty X] (hfree : IsFreeAction F₂ X) :
    HasParadoxicalDecomp F₂ (univ : Set X) := by
  let M : Set X := range fun q : MulAction.orbitRel.Quotient F₂ X => q.out
  have hM : ∀ x : X, ∃! m, m ∈ M ∧ m ∈ MulAction.orbit F₂ x := by
    intro x
    refine ⟨(Quotient.mk (MulAction.orbitRel F₂ X) x).out, ⟨⟨_, rfl⟩, ?_⟩, ?_⟩
    · exact MulAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq _))
    · rintro _ ⟨⟨q, rfl⟩, hq⟩
      have h : Quotient.mk (MulAction.orbitRel F₂ X) q.out = Quotient.mk _ x :=
        Quotient.sound (MulAction.orbitRel_apply.2 hq)
      rw [Quotient.out_eq] at h
      change q.out = _
      rw [h]
  exact ⟨_, _, (paradoxical_of_section hfree M hM).2⟩
end Section
abbrev SO3 : Type := specialOrthogonalGroup (Fin 3) ℝ
theorem rotation_smul_apply (A : SO3) (x : E3) (i : Fin 3) : (A • x) i = (A.1 *ᵥ WithLp.ofLp x) i :=
  rfl
def sphere2 : Set E3 := Metric.sphere 0 1
def ball3 : Set E3 := Metric.closedBall 0 1
noncomputable def σMat : Matrix (Fin 3) (Fin 3) ℝ := !![3/5, -4/5, 0; 4/5, 3/5, 0; 0, 0, 1]
noncomputable def τMat : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 3/5, -4/5; 0, 4/5, 3/5]
theorem σMat_mem : σMat ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [σMat, det_fin_three]
    norm_num
theorem τMat_mem : τMat ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [τMat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  · simp [τMat, det_fin_three]
    norm_num
noncomputable def σ : SO3 := ⟨σMat, σMat_mem⟩
noncomputable def τ : SO3 := ⟨τMat, τMat_mem⟩
noncomputable def genRot : Fin 2 → SO3 := ![σ, τ]
noncomputable def rotHom : F₂ →* SO3 :=
  (FreeGroup.lift genRot).comp (reducedWordMulEquiv (Fin 2)).toMonoidHom
noncomputable def wordRot (L : List (Fin 2 × Bool)) : SO3 :=
  (L.map fun x => cond x.2 (genRot x.1) (genRot x.1)⁻¹).prod
def TwoRotationsFree : Prop :=
  (∀ L : List (Fin 2 × Bool), IsReduced L → L ≠ [] → wordRot L ≠ 1) ∧
    Function.Injective rotHom ∧ rotHom.range = Subgroup.closure {σ, τ}
theorem SO3_inv_val (A : SO3) : (A⁻¹ : SO3).1 = A.1ᵀ := rfl
noncomputable def letterRot (x : Fin 2 × Bool) : SO3 := cond x.2 (genRot x.1) (genRot x.1)⁻¹
theorem wordRot_cons (x : Fin 2 × Bool) (L : List (Fin 2 × Bool)) :
    wordRot (x :: L) = letterRot x * wordRot L := by
  simp [wordRot, letterRot]
theorem wordRot_append (L₁ L₂ : List (Fin 2 × Bool)) :
    wordRot (L₁ ++ L₂) = wordRot L₁ * wordRot L₂ := by
  simp [wordRot]
def intMat : Fin 2 × Bool → Matrix (Fin 3) (Fin 3) ℤ
  | (0, true) => !![3, -4, 0; 4, 3, 0; 0, 0, 5]
  | (0, false) => !![3, 4, 0; -4, 3, 0; 0, 0, 5]
  | (1, true) => !![5, 0, 0; 0, 3, -4; 0, 4, 3]
  | (1, false) => !![5, 0, 0; 0, 3, 4; 0, -4, 3]
def intProd (L : List (Fin 2 × Bool)) : Matrix (Fin 3) (Fin 3) ℤ := (L.map intMat).prod
theorem five_smul_letterRot (x : Fin 2 × Bool) :
    (5 : ℝ) • (letterRot x).1 = (intMat x).map (Int.castRingHom ℝ) := by
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [letterRot, genRot, σ, τ, σMat, τMat, intMat, SO3_inv_val] <;> norm_num
theorem five_pow_smul_wordRot (L : List (Fin 2 × Bool)) :
    (5 : ℝ) ^ L.length • (wordRot L).1 = (intProd L).map (Int.castRingHom ℝ) := by
  induction L with
  | nil => simp [wordRot, intProd]
  | cons x L ih =>
    rw [wordRot_cons, List.length_cons, intProd, List.map_cons, List.prod_cons, ← intProd,
      Matrix.map_mul, ← ih, ← five_smul_letterRot, Submonoid.coe_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, ← pow_succ']
def m5 : Fin 2 × Bool → Matrix (Fin 3) (Fin 3) (ZMod 5)
  | (0, true) => !![3, 1, 0; 4, 3, 0; 0, 0, 0]
  | (0, false) => !![3, 4, 0; 1, 3, 0; 0, 0, 0]
  | (1, true) => !![0, 0, 0; 0, 3, 1; 0, 4, 3]
  | (1, false) => !![0, 0, 0; 0, 3, 4; 0, 1, 3]
theorem intMat_map_five (x : Fin 2 × Bool) :
    (intMat x).map (Int.castRingHom (ZMod 5)) = m5 x := by
  obtain ⟨i, b⟩ := x
  fin_cases i <;> cases b <;> ext r c <;> fin_cases r <;> fin_cases c <;> decide
theorem intProd_map_five (L : List (Fin 2 × Bool)) :
    (intProd L).map (Int.castRingHom (ZMod 5)) = (L.map m5).prod := by
  induction L with
  | nil => simp [intProd]
  | cons x L ih =>
    rw [intProd, List.map_cons, List.prod_cons, Matrix.map_mul, ← intProd, ih, intMat_map_five,
      List.map_cons, List.prod_cons]
def e1 : Fin 3 → ZMod 5 := ![1, 0, 0]
def gen : Fin 2 × Bool → Fin 3 → ZMod 5
  | (0, true) => ![1, 3, 0]
  | (0, false) => ![3, 1, 0]
  | (1, true) => ![0, 3, 4]
  | (1, false) => ![0, 3, 1]
def GoodVec (x : Fin 2 × Bool) (v : Fin 3 → ZMod 5) : Prop := ∃ c : ZMod 5, c ≠ 0 ∧ v = c • gen x
theorem m5_gen (x y : Fin 2 × Bool) (hxy : x.1 = y.1 → x.2 = y.2) :
    ∃ d : ZMod 5, d ≠ 0 ∧ m5 x *ᵥ gen y = d • gen x := by
  revert x y
  decide
theorem GoodVec.step {x y : Fin 2 × Bool} (hxy : x.1 = y.1 → x.2 = y.2) {v : Fin 3 → ZMod 5}
    (hv : GoodVec y v) : GoodVec x (m5 x *ᵥ v) := by
  obtain ⟨c, hc, rfl⟩ := hv
  obtain ⟨d, hd, hmul⟩ := m5_gen x y hxy
  have hcd : ∀ c d : ZMod 5, c ≠ 0 → d ≠ 0 → c * d ≠ 0 := by decide
  exact ⟨c * d, hcd c d hc hd, by rw [mulVec_smul, hmul, smul_smul]⟩
theorem goodVec_of_sigma_end : ∀ (L : List (Fin 2 × Bool)) (x : Fin 2 × Bool),
    IsReduced (x :: L) → ((x :: L).getLast (List.cons_ne_nil _ _)).1 = 0 →
      GoodVec x (((x :: L).map m5).prod *ᵥ e1)
  | [], x, hr, hlast => by
    clear hr
    simp only [List.getLast_singleton] at hlast
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    unfold GoodVec
    obtain ⟨i, b⟩ := x
    revert hlast
    revert i b
    decide
  | y :: L, x, hred, hlast => by
    rw [isReduced_cons_cons] at hred
    have ih := goodVec_of_sigma_end L y hred.2 (by rwa [List.getLast_cons_cons] at hlast)
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec]
    exact GoodVec.step hred.1 ih
theorem wordRot_ne_one_of_sigma_end (L : List (Fin 2 × Bool)) (hred : IsReduced L)
    (hne : L ≠ []) (hlast : (L.getLast hne).1 = 0) : wordRot L ≠ 1 := by
  intro h1
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨c, hc, hv⟩ := goodVec_of_sigma_end L' x hred hlast

  have hint : intProd (x :: L') = (5 : ℤ) ^ (L'.length + 1) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    have h := five_pow_smul_wordRot (x :: L')
    rw [h1, List.length_cons] at h
    ext i j
    have hij := congrArg (fun M => M i j) h
    simp only [OneMemClass.coe_one, Matrix.smul_apply, Matrix.map_apply, eq_intCast,
      smul_eq_mul, Matrix.one_apply] at hij
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs at hij ⊢ <;> exact_mod_cast hij.symm
  have hzero : ((x :: L').map m5).prod = 0 := by
    rw [← intProd_map_five, hint]
    ext i j
    have h5 : (Int.castRingHom (ZMod 5)) 5 = 0 := rfl
    change (Int.castRingHom (ZMod 5)) ((5 : ℤ) ^ (L'.length + 1) *
      (1 : Matrix (Fin 3) (Fin 3) ℤ) i j) = 0
    rw [_root_.map_mul, _root_.map_pow, h5, zero_pow (Nat.succ_ne_zero _), zero_mul]
  rw [hzero, zero_mulVec] at hv
  exact (by decide : ∀ c : ZMod 5, c ≠ 0 → ∀ x, (0 : Fin 3 → ZMod 5) ≠ c • gen x) c hc x hv
theorem wordRot_ne_one (L : List (Fin 2 × Bool)) (hred : IsReduced L) (hne : L ≠ []) :
    wordRot L ≠ 1 := by
  by_cases hlast : (L.getLast hne).1 = 0
  · exact wordRot_ne_one_of_sigma_end L hred hne hlast
  have hlast1 : (L.getLast hne).1 = 1 := by
    revert hlast
    generalize (L.getLast hne).1 = i
    revert i
    decide
  intro h1

  have happend : ∀ L₀ (h₀ : L₀ ≠ []), IsReduced L₀ → (L₀.getLast h₀).1 = 1 →
      IsReduced (L₀ ++ [((0 : Fin 2), true)]) := by
    intro L₀ h₀ hred₀ hl₀
    unfold FreeGroup.IsReduced
    rw [List.isChain_append]
    refine ⟨hred₀, List.isChain_singleton _, ?_⟩
    intro a ha b hb hab
    rw [List.getLast?_eq_some_getLast h₀, Option.mem_some_iff] at ha
    subst ha
    simp only [List.head?_cons, Option.mem_some_iff] at hb
    subst hb
    rw [hl₀] at hab
    exact absurd hab (by decide)
  obtain ⟨x, L', rfl⟩ := List.exists_cons_of_ne_nil hne
  by_cases hx : x = ((0 : Fin 2), true)
  ·
    subst hx
    have hL' : L' ≠ [] := by
      rintro rfl
      simp at hlast1
    have hred' : IsReduced L' := by
      cases L' with
      | nil => exact absurd rfl hL'
      | cons c L => exact (isReduced_cons_cons.1 hred).2
    have hlast' : (L'.getLast hL').1 = 1 := by rwa [List.getLast_cons hL'] at hlast1
    refine wordRot_ne_one_of_sigma_end (L' ++ [((0 : Fin 2), true)])
      (happend L' hL' hred' hlast') (by simp) (by simp) ?_
    have hw : wordRot L' = σ⁻¹ := by
      rw [wordRot_cons] at h1
      exact eq_inv_of_mul_eq_one_right h1
    rw [wordRot_append, hw]
    simp [wordRot, genRot]
  ·
    have hred' : IsReduced (((0 : Fin 2), false) :: x :: L') := by
      rw [isReduced_cons_cons]
      refine ⟨fun h0 => ?_, hred⟩
      obtain ⟨xi, xb⟩ := x
      cases xb
      · rfl
      · exact absurd (Prod.ext h0.symm rfl : ((xi, true) : Fin 2 × Bool) = (0, true)) hx
    have hlast' : ((((0 : Fin 2), false) :: x :: L').getLast (List.cons_ne_nil _ _)).1 = 1 := by
      rwa [List.getLast_cons (List.cons_ne_nil _ _)]
    refine wordRot_ne_one_of_sigma_end ((((0 : Fin 2), false) :: x :: L') ++ [((0 : Fin 2), true)])
      (happend _ (List.cons_ne_nil _ _) hred' hlast') (by simp) (by simp) ?_
    rw [wordRot_append, wordRot_cons, h1]
    simp [wordRot, letterRot, genRot]
theorem twoRotationsFree : TwoRotationsFree := by
  refine ⟨wordRot_ne_one, ?_, ?_⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    set h := reducedWordMulEquiv (Fin 2) g with hh
    have hh1 : h ≠ 1 := by
      rw [hh, Ne, MulEquiv.map_eq_one_iff]
      exact hne
    have hlift : FreeGroup.lift genRot h = 1 := hg
    rw [← FreeGroup.mk_toWord (x := h), FreeGroup.lift_mk] at hlift
    exact wordRot_ne_one h.toWord isReduced_toWord (by rwa [Ne, toWord_eq_nil_iff]) hlift
  · rw [rotHom, MonoidHom.range_comp, MonoidHom.range_eq_top.2 (MulEquiv.surjective _),
      ← MonoidHom.range_eq_map, FreeGroup.range_lift_eq_closure]
    congr 1
    ext g
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.exists_fin_two,
      genRot, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
end FG
theorem Equidecomposable.image {G H X Y : Type*} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (φ : G → H) (f : X → Y) (hf : Injective f)
    (hφ : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {A B : Set X}
    (h : Equidecomposable G A B) : Equidecomposable H (f '' A) (f '' B) := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have himg : ∀ i, f '' (g i • P i) = φ (g i) • (f '' P i) := by
    intro i
    rw [← image_smul, ← image_smul, image_image, image_image]
    simp only [hφ]
  refine ⟨k, fun i => f '' P i, fun i => φ (g i), fun i j hij => (disjoint_image_iff hf).2 (h1 hij),
    by rw [← image_iUnion, h2], fun i j hij => ?_, ?_⟩
  · change Disjoint (φ (g i) • (f '' P i)) (φ (g j) • (f '' P j))
    rw [← himg, ← himg]
    exact (disjoint_image_iff hf).2 (h3 hij)
  · simp only [← himg]
    rw [← image_iUnion, h4]
theorem IsParadoxicalDecomp.image {G H X Y : Type*} [Group G] [Group H] [MulAction G X]
    [MulAction H Y] (φ : G → H) (f : X → Y) (hf : Injective f)
    (hφ : ∀ (g : G) (x : X), f (g • x) = φ g • f x) {E A A' : Set X}
    (h : IsParadoxicalDecomp G E A A') : IsParadoxicalDecomp H (f '' E) (f '' A) (f '' A') := by
  obtain ⟨hne, hA, hA', hdisj, hAE, hA'E⟩ := h
  exact ⟨hne.image f, image_mono hA, image_mono hA', (disjoint_image_iff hf).2 hdisj,
    hAE.image φ f hf hφ, hA'E.image φ f hf hφ⟩
theorem SO3_transpose_mul (A : SO3) : A.1ᵀ * A.1 = 1 :=
  (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 A.2).1
theorem SO3_dot (A : SO3) (v w : Fin 3 → ℝ) : (A.1 *ᵥ v) ⬝ᵥ (A.1 *ᵥ w) = v ⬝ᵥ w := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, SO3_transpose_mul, vecMul_one]
theorem SO3_adjugate (A : SO3) : adjugate A.1 = A.1ᵀ := by
  have h1 : A.1 * adjugate A.1 = 1 := by
    rw [mul_adjugate, (mem_specialOrthogonalGroup_iff.1 A.2).2, one_smul]
  calc adjugate A.1 = (A.1ᵀ * A.1) * adjugate A.1 := by rw [SO3_transpose_mul, Matrix.one_mul]
    _ = A.1ᵀ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
theorem cross_mulVec (A : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    crossProduct (A *ᵥ u) (A *ᵥ v) = (adjugate A)ᵀ *ᵥ crossProduct u v := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring
theorem SO3_mulVec_cross (A : SO3) (u v : Fin 3 → ℝ) :
    A.1 *ᵥ crossProduct u v = crossProduct (A.1 *ᵥ u) (A.1 *ᵥ v) := by
  rw [cross_mulVec, SO3_adjugate, transpose_transpose]
theorem SO3_fix_unit (A : SO3) (u v : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hAu : A.1 *ᵥ u = u) (hAv : A.1 *ᵥ v = v) : A = 1 ∨ v = u ∨ v = -u := by
  set w := crossProduct u v with hw
  have hAw : A.1 *ᵥ w = w := by rw [hw, SO3_mulVec_cross, hAu, hAv]
  have hww : w ⬝ᵥ w = 1 - (u ⬝ᵥ v) ^ 2 := by
    rw [hw, cross_dot_cross, hu, hv, dotProduct_comm v u]
    ring
  by_cases hw0 : w ⬝ᵥ w = 0
  ·
    right
    have h2 : (u ⬝ᵥ v) ^ 2 = 1 := by linarith
    rcases (sq_eq_one_iff (a := u ⬝ᵥ v)).1 h2 with h | h
    · left
      have : (v - u) ⬝ᵥ (v - u) = 0 := by
        simp only [sub_dotProduct, dotProduct_sub, hu, hv, dotProduct_comm v u, h]
        ring
      exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 this)
    · right
      have : (v + u) ⬝ᵥ (v + u) = 0 := by
        simp only [add_dotProduct, dotProduct_add, hu, hv, dotProduct_comm v u, h]
        ring
      exact eq_neg_of_add_eq_zero_left (dotProduct_self_eq_zero.1 this)
  ·
    left
    let P : Matrix (Fin 3) (Fin 3) ℝ := of ![u, v, w]
    have hdet : P.det = w ⬝ᵥ w := by
      change det ![u, v, w] = w ⬝ᵥ w
      rw [← triple_product_eq_det, triple_product_permutation, triple_product_permutation]
    have hrow : ∀ i, A.1 *ᵥ P i = P i := by
      intro i
      fin_cases i
      · exact hAu
      · exact hAv
      · exact hAw
    have hPA : P * A.1ᵀ = P := by
      ext i j
      rw [mul_apply]
      conv_rhs => rw [← hrow i]
      simp only [mulVec, dotProduct, transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hunit : IsUnit P.det := by
      rw [hdet]
      exact Ne.isUnit hw0
    have hT : A.1ᵀ = 1 := by
      calc A.1ᵀ = (P⁻¹ * P) * A.1ᵀ := by rw [nonsing_inv_mul P hunit, Matrix.one_mul]
        _ = 1 := by rw [Matrix.mul_assoc, hPA, nonsing_inv_mul P hunit]
    apply Subtype.ext
    rw [← transpose_transpose A.1, hT, transpose_one]
    rfl
theorem norm_sq_E3 (x : E3) : ‖x‖ ^ 2 = WithLp.ofLp x ⬝ᵥ WithLp.ofLp x := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]
theorem mem_sphere2 (x : E3) : x ∈ sphere2 ↔ WithLp.ofLp x ⬝ᵥ WithLp.ofLp x = 1 := by
  rw [sphere2, mem_sphere_zero_iff_norm, ← norm_sq_E3]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    have h0 := norm_nonneg x
    nlinarith
theorem SO3_smul_mem_sphere (A : SO3) {x : E3} (hx : x ∈ sphere2) : A • x ∈ sphere2 := by
  rw [mem_sphere2] at hx ⊢
  change (A.1 *ᵥ WithLp.ofLp x) ⬝ᵥ (A.1 *ᵥ WithLp.ofLp x) = 1
  rw [SO3_dot, hx]
theorem fixedSphere_countable (A : SO3) (hA : A ≠ 1) :
    {x | x ∈ sphere2 ∧ A • x = x}.Countable := by
  rcases eq_empty_or_nonempty {x | x ∈ sphere2 ∧ A • x = x} with h | ⟨x₀, hx₀, hAx₀⟩
  · rw [h]
    exact countable_empty
  refine ((finite_singleton x₀).insert (-x₀)).countable.mono ?_
  rintro y ⟨hy, hAy⟩
  rcases SO3_fix_unit A _ _ ((mem_sphere2 x₀).1 hx₀) ((mem_sphere2 y).1 hy)
    (congrArg WithLp.ofLp hAx₀) (congrArg WithLp.ofLp hAy) with h | h | h
  · exact absurd h hA
  · exact Or.inr (WithLp.ofLp_injective 2 h)
  · exact Or.inl (WithLp.ofLp_injective 2 (by rw [h, WithLp.ofLp_neg]))
instance : Countable F₂ :=
  inferInstanceAs (Countable {L : List (Fin 2 × Bool) // FreeGroup.IsReduced L})
def fixedSet : Set E3 := {x | x ∈ sphere2 ∧ ∃ h ∈ rotHom.range, h ≠ 1 ∧ h • x = x}
theorem fixedSet_countable : fixedSet.Countable := by
  have hsub : fixedSet ⊆ ⋃ g : F₂, {x | x ∈ sphere2 ∧ rotHom g ≠ 1 ∧ rotHom g • x = x} := by
    rintro x ⟨hx, _, ⟨g, rfl⟩, hne, hfix⟩
    exact mem_iUnion.2 ⟨g, hx, hne, hfix⟩
  refine (countable_iUnion fun g => ?_).mono hsub
  by_cases hg : rotHom g = 1
  · simp [hg]
  · refine (fixedSphere_countable _ hg).mono ?_
    rintro x ⟨hx, -, hfix⟩
    exact ⟨hx, hfix⟩
theorem sphere2_diff_nonempty {D : Set E3} (hD : D.Countable) : (sphere2 \ D).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
  let f : ℝ → E3 := fun t => WithLp.toLp 2 ![t, √(1 - t ^ 2), 0]
  have hf : ∀ t ∈ Icc (-1 : ℝ) 1, f t ∈ sphere2 := by
    intro t ht
    rw [mem_sphere2]
    change ![t, √(1 - t ^ 2), 0] ⬝ᵥ ![t, √(1 - t ^ 2), 0] = 1
    have h1 : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [← sq, ← sq, Real.sq_sqrt h1]
    ring
  have hsub : Icc (-1 : ℝ) 1 ⊆ (fun x : E3 => WithLp.ofLp x 0) '' D :=
    fun t ht => ⟨f t, h (hf t ht), rfl⟩
  have hzero := ((hD.image _).mono hsub).measure_zero MeasureTheory.volume
  rw [Real.volume_Icc] at hzero
  norm_num at hzero
theorem rotHom_smul_mem (g : F₂) {x : E3} (hx : x ∈ sphere2 \ fixedSet) :
    rotHom g • x ∈ sphere2 \ fixedSet := by
  refine ⟨SO3_smul_mem_sphere _ hx.1, ?_⟩
  rintro ⟨-, _, ⟨g', rfl⟩, hne, hfix⟩

  apply hx.2
  refine ⟨hx.1, rotHom (g⁻¹ * g' * g), ⟨_, rfl⟩, fun h1 => hne ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv] at h1
    have := congrArg (fun k => rotHom g * k * (rotHom g)⁻¹) h1
    simpa [mul_assoc] using this
  · rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, hfix, inv_smul_smul]
noncomputable abbrev sphereAction : MulAction F₂ ↥(sphere2 \ fixedSet) where
  smul g y := ⟨rotHom g • y.1, rotHom_smul_mem g y.2⟩
  one_smul y := Subtype.ext (by
    change rotHom 1 • y.1 = y.1
    rw [map_one, one_smul])
  mul_smul g h y := Subtype.ext (by
    change rotHom (g * h) • y.1 = rotHom g • rotHom h • y.1
    rw [map_mul, mul_smul])
theorem SO3_norm_smul (A : SO3) (x : E3) : ‖A • x‖ = ‖x‖ := by
  have h : ‖A • x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_E3, norm_sq_E3]
    exact SO3_dot A _ _
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
theorem SO3_smul_comm (A : SO3) (t : ℝ) (x : E3) : A • (t • x) = t • (A • x) := by
  apply WithLp.ofLp_injective 2
  change A.1 *ᵥ WithLp.ofLp (t • x) = WithLp.ofLp (t • (A • x))
  rw [WithLp.ofLp_smul, WithLp.ofLp_smul, mulVec_smul]
  rfl
theorem SO3_smul_sub (A : SO3) (x y : E3) : A • (x - y) = A • x - A • y := by
  apply WithLp.ofLp_injective 2
  change A.1 *ᵥ WithLp.ofLp (x - y) = WithLp.ofLp (A • x - A • y)
  rw [WithLp.ofLp_sub, WithLp.ofLp_sub, mulVec_sub]
  rfl
noncomputable def SO3.toIsom (A : SO3) : E3 ≃ᵢ E3 where
  toFun x := A • x
  invFun x := A⁻¹ • x
  left_inv x := inv_smul_smul A x
  right_inv x := smul_inv_smul A x
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist (A • x) (A • y) = dist x y
    rw [dist_eq_norm, dist_eq_norm, ← SO3_smul_sub, SO3_norm_smul]
def radial (Y : Set E3) : Set E3 := {z | ∃ x ∈ Y, ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ z = t • x}
theorem radial_smul (A : SO3) (Y : Set E3) : radial (A • Y) = A • radial Y := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, t, ht0, ht1, rfl⟩
    exact ⟨t • x, ⟨x, hx, t, ht0, ht1, rfl⟩, SO3_smul_comm A t x⟩
  · rintro ⟨_, ⟨x, hx, t, ht0, ht1, rfl⟩, rfl⟩
    exact ⟨A • x, ⟨x, hx, rfl⟩, t, ht0, ht1, SO3_smul_comm A t x⟩
theorem radial_iUnion {ι : Type*} (Y : ι → Set E3) : radial (⋃ i, Y i) = ⋃ i, radial (Y i) := by
  ext z
  simp only [radial, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨i, hx⟩, t, ht⟩
    exact ⟨i, x, hx, t, ht⟩
  · rintro ⟨i, x, hx, t, ht⟩
    exact ⟨x, ⟨i, hx⟩, t, ht⟩
theorem radial_disjoint {Y Y' : Set E3} (hY : Y ⊆ sphere2) (hY' : Y' ⊆ sphere2)
    (h : Disjoint Y Y') : Disjoint (radial Y) (radial Y') := by
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, t, ht0, -, rfl⟩ ⟨x', hx', t', ht0', -, heq⟩
  have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 (hY hx)
  have hn' : ‖x'‖ = 1 := mem_sphere_zero_iff_norm.1 (hY' hx')

  have htt : t = t' := by
    have := congrArg norm heq
    rwa [norm_smul, norm_smul, hn, hn', Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg ht0'.le, mul_one, mul_one] at this
  subst htt
  have hxx : x = x' := smul_right_injective E3 ht0.ne' heq
  exact Set.disjoint_left.1 h hx (hxx ▸ hx')
theorem radial_sphere2 : radial sphere2 = ball3 \ {0} := by
  ext z
  constructor
  · rintro ⟨x, hx, t, ht0, ht1, rfl⟩
    have hn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    refine ⟨?_, ?_⟩
    · rw [ball3, mem_closedBall_zero_iff, norm_smul, hn, mul_one, Real.norm_of_nonneg ht0.le]
      exact ht1
    · intro h0
      have := congrArg norm (h0 : t • x = 0)
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg ht0.le, norm_zero] at this
      exact ht0.ne' this
  · rintro ⟨hz, hz0⟩
    have hz0' : z ≠ 0 := hz0
    have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz0'
    refine ⟨‖z‖⁻¹ • z, ?_, ‖z‖, hnz, mem_closedBall_zero_iff.1 hz, ?_⟩
    · rw [sphere2, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hnz.ne']
    · rw [smul_smul, mul_inv_cancel₀ hnz.ne', one_smul]
theorem equidecomposable_absorb {G X : Type*} [Group G] [MulAction G X] (ρ : G) {E D : Set X}
    (hsub : ∀ n : ℕ, ρ ^ n • D ⊆ E) (hdisj : ∀ n : ℕ, Disjoint (ρ ^ (n + 1) • D) D) :
    Equidecomposable G E (E \ D) := by
  set U := ⋃ n : ℕ, ρ ^ n • D with hU
  have hUE : U ⊆ E := iUnion_subset hsub
  have hDU : D ⊆ U := fun x hx => mem_iUnion.2 ⟨0, by simpa using hx⟩
  have hρU : ρ • U = ⋃ n : ℕ, ρ ^ (n + 1) • D := by
    rw [hU, smul_set_iUnion]
    refine iUnion_congr fun n => ?_
    rw [smul_smul, ← pow_succ']
  have hρUU : ρ • U ⊆ U := by
    rw [hρU]
    exact iUnion_subset fun n => subset_iUnion (fun m => ρ ^ m • D) (n + 1)
  refine equidecomposable_of_finite (fun b : Bool => cond b U (E \ U)) (fun b => cond b ρ 1)
    ?_ ?_ ?_ ?_
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · exact disjoint_sdiff_left
    · exact disjoint_sdiff_right
    · exact absurd rfl h
  · ext x
    simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, mem_sdiff]
    constructor
    · rintro (⟨hx, -⟩ | hx)
      · exact hx
      · exact hUE hx
    · intro hx
      by_cases hxU : x ∈ U
      · exact Or.inr hxU
      · exact Or.inl ⟨hx, hxU⟩
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · change Disjoint ((1 : G) • (E \ U)) (ρ • U)
      rw [one_smul]
      exact disjoint_sdiff_left.mono_right hρUU
    · change Disjoint (ρ • U) ((1 : G) • (E \ U))
      rw [one_smul]
      exact disjoint_sdiff_right.mono_left hρUU
    · exact absurd rfl h
  · ext x
    simp only [mem_iUnion, Bool.exists_bool, Bool.cond_false, Bool.cond_true, one_smul, mem_sdiff]
    constructor
    · rintro (⟨hx, hxU⟩ | hx)
      · exact ⟨hx, fun hxD => hxU (hDU hxD)⟩
      · rw [hρU] at hx
        obtain ⟨n, hn⟩ := mem_iUnion.1 hx
        exact ⟨hsub _ hn, fun hxD => Set.disjoint_left.1 (hdisj n) hn hxD⟩
    · rintro ⟨hx, hxD⟩
      by_cases hxU : x ∈ U
      · right
        obtain ⟨n, hn⟩ := mem_iUnion.1 hxU
        cases n with
        | zero => exact absurd (by simpa using hn) hxD
        | succ m => exact hρU ▸ mem_iUnion.2 ⟨m, hn⟩
      · exact Or.inl ⟨hx, hxU⟩
noncomputable def RxMat (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 0, 0; 0, Real.cos a, -Real.sin a; 0, Real.sin a, Real.cos a]
noncomputable def RzMat (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![Real.cos a, -Real.sin a, 0; Real.sin a, Real.cos a, 0; 0, 0, 1]
theorem RxMat_mem (a : ℝ) : RxMat a ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [RxMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination Real.cos_sq_add_sin_sq a
  · simp [RxMat, det_fin_three]
    linear_combination Real.cos_sq_add_sin_sq a
theorem RzMat_mem (a : ℝ) : RzMat a ∈ specialOrthogonalGroup (Fin 3) ℝ := by
  rw [mem_specialOrthogonalGroup_iff, mem_orthogonalGroup_iff']
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [RzMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first | ring1 | linear_combination Real.cos_sq_add_sin_sq a
  · simp [RzMat, det_fin_three]
    linear_combination Real.cos_sq_add_sin_sq a
noncomputable def Rx (a : ℝ) : SO3 := ⟨RxMat a, RxMat_mem a⟩
noncomputable def Rz (a : ℝ) : SO3 := ⟨RzMat a, RzMat_mem a⟩
theorem Rx_mul (a b : ℝ) : Rx a * Rx b = Rx (a + b) := by
  apply Subtype.ext
  change RxMat a * RxMat b = RxMat (a + b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RxMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring
theorem Rz_mul (a b : ℝ) : Rz a * Rz b = Rz (a + b) := by
  apply Subtype.ext
  change RzMat a * RzMat b = RzMat (a + b)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [RzMat, Matrix.mul_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add] <;> ring
theorem Rx_pow (a : ℝ) (n : ℕ) : Rx a ^ n = Rx (n * a) := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) = RxMat (((0 : ℕ) : ℝ) * a)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RxMat]
  | succ n ih => rw [pow_succ, ih, Rx_mul]; push_cast; ring_nf
theorem Rz_pow (a : ℝ) (n : ℕ) : Rz a ^ n = Rz (n * a) := by
  induction n with
  | zero =>
    apply Subtype.ext
    change (1 : Matrix (Fin 3) (Fin 3) ℝ) = RzMat (((0 : ℕ) : ℝ) * a)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [RzMat]
  | succ n ih => rw [pow_succ, ih, Rz_mul]; push_cast; ring_nf
theorem cos_nat_ne_one {n : ℕ} (hn : n ≠ 0) : Real.cos n ≠ 1 := by
  rw [Ne, Real.cos_eq_one_iff]
  rintro ⟨k, hk⟩
  have hk0 : (k : ℝ) ≠ 0 := by
    rintro h0
    rw [h0, zero_mul] at hk
    exact hn (by exact_mod_cast hk.symm)
  apply irrational_pi
  refine ⟨(n : ℚ) / (2 * k), ?_⟩
  push_cast
  rw [← hk]
  field_simp
noncomputable def e3 : E3 := WithLp.toLp 2 ![0, 0, 1]
theorem SO3_smul_neg (A : SO3) (x : E3) : A • (-x) = -(A • x) := by
  apply WithLp.ofLp_injective 2
  change A.1 *ᵥ WithLp.ofLp (-x) = WithLp.ofLp (-(A • x))
  rw [WithLp.ofLp_neg, WithLp.ofLp_neg, mulVec_neg]
  rfl
theorem Rz_fix {α : ℝ} {y : Fin 3 → ℝ} (hy : y 0 ≠ 0 ∨ y 1 ≠ 0) (h : RzMat α *ᵥ y = y) :
    Real.cos α = 1 := by
  have e0 := congrFun h 0
  have e1 := congrFun h 1
  simp [RzMat, mulVec, dotProduct, Fin.sum_univ_three] at e0 e1
  have hc : (Real.cos α - 1) * (y 0 ^ 2 + y 1 ^ 2) = 0 := by
    linear_combination y 0 * e0 + y 1 * e1
  have hpos : 0 < y 0 ^ 2 + y 1 ^ 2 := by
    rcases hy with h | h
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (y 1)]
    · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (y 0)]
  have := (mul_eq_zero.1 hc).resolve_right hpos.ne'
  linarith
theorem off_axis {y : E3} (hy : y ∈ sphere2) (h1 : y ≠ e3) (h2 : y ≠ -e3) :
    WithLp.ofLp y 0 ≠ 0 ∨ WithLp.ofLp y 1 ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨h0, h1'⟩ := h
  have hs := (mem_sphere2 y).1 hy
  simp only [dotProduct, Fin.sum_univ_three, h0, h1', mul_zero, zero_add] at hs
  have hz : WithLp.ofLp y 2 = 1 ∨ WithLp.ofLp y 2 = -1 := by
    have : (WithLp.ofLp y 2 - 1) * (WithLp.ofLp y 2 + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hz with hz | hz
  · apply h1
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [e3, h0, h1', hz]
  · apply h2
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i <;> simp [e3, h0, h1', hz]
theorem angles_countable (n : ℕ) (x : E3) {y : E3}
    (hy : WithLp.ofLp y 0 ≠ 0 ∨ WithLp.ofLp y 1 ≠ 0) :
    {θ : ℝ | Rz ((n + 1) * θ) • x = y}.Countable := by
  rcases eq_empty_or_nonempty {θ : ℝ | Rz ((n + 1) * θ) • x = y} with h | ⟨θ₁, hθ₁⟩
  · rw [h]
    exact countable_empty
  have hθ₁' : Rz ((n + 1) * θ₁) • x = y := hθ₁
  refine (countable_range fun k : ℤ => θ₁ + k * (2 * Real.pi) / (n + 1)).mono ?_
  intro θ hθ
  have hθ' : Rz ((n + 1) * θ) • x = y := hθ
  have hfix : Rz ((n + 1) * (θ - θ₁)) • y = y := by
    calc Rz ((n + 1) * (θ - θ₁)) • y = Rz ((n + 1) * (θ - θ₁)) • (Rz ((n + 1) * θ₁) • x) := by
          rw [hθ₁']
      _ = Rz ((n + 1) * (θ - θ₁) + (n + 1) * θ₁) • x := by rw [smul_smul, Rz_mul]
      _ = y := by rw [show (n + 1 : ℝ) * (θ - θ₁) + (n + 1) * θ₁ = (n + 1) * θ by ring]; exact hθ'
  obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 (Rz_fix hy (congrArg WithLp.ofLp hfix))
  refine ⟨k, ?_⟩
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  change θ₁ + k * (2 * Real.pi) / (n + 1) = θ
  rw [hk]
  field_simp
  ring
theorem Movable.id' {E : Type*} [MetricSpace E] : Movable (id : E → E) :=
  ⟨fun _ => id, fun _ => isometry_id, continuous_snd, rfl, rfl⟩
theorem Movable.comp' {E : Type*} [MetricSpace E] {f g : E → E} (hf : Movable f)
    (hg : Movable g) : Movable (f ∘ g) := by
  obtain ⟨a, a1, a2, a3, a4⟩ := hf
  obtain ⟨b, b1, b2, b3, b4⟩ := hg
  refine ⟨fun t => a t ∘ b t, fun t => (a1 t).comp (b1 t),
    a2.comp (continuous_fst.prodMk b2), ?_, ?_⟩
  · change a 0 ∘ b 0 = id
    rw [a3, b3]
    rfl
  · change a 1 ∘ b 1 = f ∘ g
    rw [a4, b4]
def Mov : Subgroup (E3 ≃ᵢ E3) where
  carrier := {g | Movable (fun x => g x) ∧ Movable (fun x => g⁻¹ x)}
  one_mem' := ⟨Movable.id', Movable.id'⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    have h1 := Movable.comp' ha hb
    have h2 := Movable.comp' hb' ha'
    refine ⟨h1, ?_⟩
    rw [_root_.mul_inv_rev]
    exact h2
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨ha', ?_⟩
    rw [inv_inv]
    exact ha
theorem movable_translate (v : E3) : Movable (fun x : E3 => x + v) := by
  refine ⟨fun t x => x + t • v, fun t => isometry_add_right _, by fun_prop, ?_, ?_⟩
  · funext x
    simp
  · funext x
    simp
theorem translate_mem (v : E3) : IsometryEquiv.addRight v ∈ Mov := by
  refine ⟨movable_translate v, ?_⟩
  have h : (fun x => (IsometryEquiv.addRight v)⁻¹ x) = fun x : E3 => x + -v := rfl
  rw [h]
  exact movable_translate (-v)
noncomputable def toIsomHom : SO3 →* (E3 ≃ᵢ E3) where
  toFun := SO3.toIsom
  map_one' := by
    ext1 x
    exact one_smul SO3 x
  map_mul' A B := by
    ext1 x
    exact mul_smul A B x
noncomputable def K : Subgroup SO3 := Mov.comap toIsomHom
noncomputable instance instMulActionK : MulAction K E3 := Subgroup.instMulAction
noncomputable instance instSMulK : SMul K (Set E3) := @Set.smulSet K E3 instMulActionK.toSMul
theorem mem_K {A : SO3} (h : Movable (fun x : E3 => A • x)) (h' : Movable (fun x : E3 => A⁻¹ • x)) :
    A ∈ K := ⟨h, h'⟩
theorem Rx_zero : Rx 0 = 1 := by simpa using (Rx_pow 1 0).symm
theorem Rz_zero : Rz 0 = 1 := by simpa using (Rz_pow 1 0).symm
theorem Rx_inv (a : ℝ) : (Rx a)⁻¹ = Rx (-a) := by
  rw [inv_eq_iff_mul_eq_one, Rx_mul, add_neg_cancel, Rx_zero]
theorem Rz_inv (a : ℝ) : (Rz a)⁻¹ = Rz (-a) := by
  rw [inv_eq_iff_mul_eq_one, Rz_mul, add_neg_cancel, Rz_zero]
theorem movable_Rx (a : ℝ) : Movable (fun x : E3 => Rx a • x) := by
  refine ⟨fun t x => Rx (t * a) • x, fun t => (SO3.toIsom (Rx (t * a))).isometry, ?_, ?_, ?_⟩
  · have h : (fun p : ℝ × E3 => Rx (p.1 * a) • p.2) = fun p : ℝ × E3 => WithLp.toLp 2
        ![p.2 0, Real.cos (p.1 * a) * p.2 1 - Real.sin (p.1 * a) * p.2 2,
          Real.sin (p.1 * a) * p.2 1 + Real.cos (p.1 * a) * p.2 2] := by
      funext p
      apply WithLp.ofLp_injective 2
      change RxMat (p.1 * a) *ᵥ WithLp.ofLp p.2 = _
      funext i
      fin_cases i <;> simp [RxMat, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [h]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · funext x
    simp [Rx_zero]
  · funext x
    simp
theorem movable_Rz (a : ℝ) : Movable (fun x : E3 => Rz a • x) := by
  refine ⟨fun t x => Rz (t * a) • x, fun t => (SO3.toIsom (Rz (t * a))).isometry, ?_, ?_, ?_⟩
  · have h : (fun p : ℝ × E3 => Rz (p.1 * a) • p.2) = fun p : ℝ × E3 => WithLp.toLp 2
        ![Real.cos (p.1 * a) * p.2 0 - Real.sin (p.1 * a) * p.2 1,
          Real.sin (p.1 * a) * p.2 0 + Real.cos (p.1 * a) * p.2 1, p.2 2] := by
      funext p
      apply WithLp.ofLp_injective 2
      change RzMat (p.1 * a) *ᵥ WithLp.ofLp p.2 = _
      funext i
      fin_cases i <;> simp [RzMat, mulVec, dotProduct, Fin.sum_univ_three]
      ring
    rw [h]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · funext x
    simp [Rz_zero]
  · funext x
    simp
theorem Rx_mem_K (a : ℝ) : Rx a ∈ K :=
  mem_K (movable_Rx a) (by rw [Rx_inv]; exact movable_Rx (-a))
theorem Rz_mem_K (a : ℝ) : Rz a ∈ K :=
  mem_K (movable_Rz a) (by rw [Rz_inv]; exact movable_Rz (-a))
theorem sin_arccos_three_fifths : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)
theorem cos_arccos_three_fifths : Real.cos (Real.arccos (3 / 5)) = 3 / 5 :=
  Real.cos_arccos (by norm_num) (by norm_num)
theorem σ_mem_K : σ ∈ K := by
  have h : σ = Rz (Real.arccos (3 / 5)) := by
    apply Subtype.ext
    change σMat = RzMat _
    rw [RzMat, sin_arccos_three_fifths, cos_arccos_three_fifths, σMat, neg_div]
  rw [h]
  exact Rz_mem_K _
theorem τ_mem_K : τ ∈ K := by
  have h : τ = Rx (Real.arccos (3 / 5)) := by
    apply Subtype.ext
    change τMat = RxMat _
    rw [RxMat, sin_arccos_three_fifths, cos_arccos_three_fifths, τMat, neg_div]
  rw [h]
  exact Rx_mem_K _
theorem rotHom_mem_K (g : F₂) : rotHom g ∈ K := by
  have h : rotHom g ∈ rotHom.range := ⟨g, rfl⟩
  rw [twoRotationsFree.2.2] at h
  refine (Subgroup.closure_le K).2 ?_ h
  rintro _ (rfl | rfl)
  · exact σ_mem_K
  · exact τ_mem_K
theorem radial_smul_K (A : K) (Y : Set E3) : radial (A • Y) = A • radial Y :=
  radial_smul A.1 Y
theorem Equidecomposable.radial {A B : Set E3} (hA : A ⊆ sphere2) (hB : B ⊆ sphere2)
    (h : Equidecomposable K A B) : Equidecomposable K (radial A) (radial B) := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  have hP : ∀ i, P i ⊆ sphere2 := fun i => (h2 ▸ subset_iUnion P i).trans hA
  have hgP : ∀ i, g i • P i ⊆ sphere2 :=
    fun i => (h4 ▸ subset_iUnion (fun i => g i • P i) i).trans hB
  refine ⟨k, fun i => BT.radial (P i), g,
    fun i j hij => radial_disjoint (hP i) (hP j) (h1 hij), by rw [← radial_iUnion, h2],
    fun i j hij => ?_, ?_⟩
  · change Disjoint (g i • BT.radial (P i)) (g j • BT.radial (P j))
    rw [← radial_smul_K, ← radial_smul_K]
    exact radial_disjoint (hgP i) (hgP j) (h3 hij)
  · simp only [← radial_smul_K]
    rw [← radial_iUnion, h4]
theorem hausdorffParadox : HasParadoxicalDecomp K (sphere2 \ fixedSet) := by
  let _ := sphereAction
  have : Nonempty ↥(sphere2 \ fixedSet) := (sphere2_diff_nonempty fixedSet_countable).to_subtype
  have hfree : IsFreeAction F₂ ↥(sphere2 \ fixedSet) := by
    intro g y hy
    by_contra hg
    apply y.2.2
    refine ⟨y.2.1, rotHom g, ⟨g, rfl⟩, fun h1 => hg ?_, congrArg Subtype.val hy⟩
    exact twoRotationsFree.2.1 (h1.trans (map_one rotHom).symm)
  obtain ⟨A, A', hA⟩ := hasParadoxicalDecomp_of_free hfree
  have h := hA.image (fun g => (⟨rotHom g, rotHom_mem_K g⟩ : K)) Subtype.val
    Subtype.val_injective (fun _ _ => rfl)
  rw [image_univ, Subtype.range_coe] at h
  exact ⟨_, _, h⟩
noncomputable def cvec : E3 := WithLp.toLp 2 ![0, 0, 1 / 2]
noncomputable def rhoCenter : E3 ≃ᵢ E3 :=
  IsometryEquiv.addRight cvec * SO3.toIsom (Rx 1) * IsometryEquiv.addRight (-cvec)
theorem rhoCenter_pow_zero (n : ℕ) : (rhoCenter ^ n) 0 = Rx n • (-cvec) + cvec := by
  induction n with
  | zero =>
    have h1 : Rx ((0 : ℕ) : ℝ) = 1 := by simpa using (Rx_pow 1 0).symm
    rw [pow_zero, h1, one_smul, neg_add_cancel]
    rfl
  | succ n ih =>
    rw [pow_succ', IsometryEquiv.mul_apply, ih]
    change Rx 1 • ((Rx n • (-cvec) + cvec) + -cvec) + cvec = Rx ((n + 1 : ℕ) : ℝ) • (-cvec) + cvec
    rw [add_neg_cancel_right, smul_smul, Rx_mul]
    push_cast
    ring_nf
theorem norm_cvec : ‖cvec‖ = 1 / 2 := by
  have h : ‖cvec‖ ^ 2 = (1 / 2) ^ 2 := by
    rw [norm_sq_E3]
    simp [cvec, dotProduct, Fin.sum_univ_three]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).1 h
theorem rhoCenter_mem : rhoCenter ∈ Mov :=
  Mov.mul_mem (Mov.mul_mem (translate_mem _) (Rx_mem_K 1)) (translate_mem _)
theorem absorbCenter : Equidecomposable Mov ball3 (ball3 \ {0}) := by
  have hpow : ∀ n : ℕ, (⟨rhoCenter, rhoCenter_mem⟩ : Mov) ^ n • ({0} : Set E3) =
      {(rhoCenter ^ n) 0} := by
    intro n
    rw [smul_set_singleton]
    rfl
  refine equidecomposable_absorb (⟨rhoCenter, rhoCenter_mem⟩ : Mov) (fun n => ?_) (fun n => ?_)
  ·
    rw [hpow, singleton_subset_iff, rhoCenter_pow_zero, ball3,
      mem_closedBall_zero_iff]
    calc ‖Rx n • (-cvec) + cvec‖ ≤ ‖Rx n • (-cvec)‖ + ‖cvec‖ := norm_add_le _ _
      _ = 1 := by rw [SO3_norm_smul, norm_neg, norm_cvec]; norm_num
  ·
    rw [hpow, disjoint_singleton]
    intro h0
    rw [rhoCenter_pow_zero] at h0
    have h2 := congrArg (fun z : E3 => WithLp.ofLp z 2) h0
    change (RxMat ((n + 1 : ℕ) : ℝ) *ᵥ WithLp.ofLp (-cvec)) 2 + WithLp.ofLp cvec 2 = 0 at h2
    simp [RxMat, cvec, mulVec, dotProduct, Fin.sum_univ_three] at h2
    exact cos_nat_ne_one (Nat.succ_ne_zero n) (by push_cast; linarith)
theorem absorbCountable (D : Set E3) (hDS : D ⊆ sphere2) (hDc : D.Countable) :
    Equidecomposable K sphere2 (sphere2 \ D) := by

  set T : Set ℝ := (fun z : E3 => WithLp.ofLp z 2) '' D ∪ (fun z : E3 => -WithLp.ofLp z 2) '' D
  have hT : T.Countable := (hDc.image _).union (hDc.image _)
  obtain ⟨s, hs, hsT⟩ : ∃ s ∈ Icc (-1 : ℝ) 1, s ∉ T := by
    by_contra h
    push Not at h
    have hzero := (hT.mono h).measure_zero MeasureTheory.volume
    rw [Real.volume_Icc] at hzero
    norm_num at hzero
  set Q := Rx (Real.arccos s) with hQ
  have hQe3 : WithLp.ofLp (Q • e3) 2 = s := by
    change (RxMat (Real.arccos s) *ᵥ WithLp.ofLp e3) 2 = s
    simp [RxMat, e3, mulVec, dotProduct, Fin.sum_univ_three, Real.cos_arccos hs.1 hs.2]
  have hp : Q • e3 ∉ D := fun h => hsT (Or.inl ⟨_, h, hQe3⟩)
  have hp' : -(Q • e3) ∉ D := fun h => hsT (Or.inr ⟨_, h, by simp [hQe3]⟩)

  set D' := Q⁻¹ • D with hD'
  have hD'c : D'.Countable := by
    rw [hD', ← image_smul]
    exact hDc.image _
  have hD'axis : ∀ y ∈ D', WithLp.ofLp y 0 ≠ 0 ∨ WithLp.ofLp y 1 ≠ 0 := by
    rintro y ⟨d, hd, hdy⟩
    have hdy' : Q⁻¹ • d = y := hdy
    subst hdy'
    refine off_axis (SO3_smul_mem_sphere _ (hDS hd)) (fun h => hp ?_) (fun h => hp' ?_)
    · rw [← h, smul_inv_smul]
      exact hd
    · rw [← SO3_smul_neg, ← h, smul_inv_smul]
      exact hd

  set Θ : Set ℝ := ⋃ n : ℕ, ⋃ x ∈ D', ⋃ y ∈ D', {θ : ℝ | Rz ((n + 1) * θ) • x = y}
  have hΘ : Θ.Countable :=
    countable_iUnion fun n => hD'c.biUnion fun x _ => hD'c.biUnion fun y hy =>
      angles_countable n x (hD'axis y hy)
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ ∉ Θ := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real (hΘ.mono fun θ _ => h θ)

  have hR : Q * Rz θ * Q⁻¹ ∈ K :=
    K.mul_mem (K.mul_mem (Rx_mem_K _) (Rz_mem_K θ)) (K.inv_mem (Rx_mem_K _))
  have hKpow : ∀ n : ℕ, (⟨Q * Rz θ * Q⁻¹, hR⟩ : K) ^ n • D = (Q * Rz θ * Q⁻¹) ^ n • D :=
    fun n => rfl
  refine equidecomposable_absorb (⟨Q * Rz θ * Q⁻¹, hR⟩ : K) (fun n => ?_) (fun n => ?_) <;>
    rw [hKpow]
  · rintro _ ⟨d, hd, rfl⟩
    exact SO3_smul_mem_sphere _ (hDS hd)
  · have hpow : (Q * Rz θ * Q⁻¹) ^ (n + 1) • D = Q • (Rz ((n + 1) * θ) • D') := by
      rw [conj_pow, Rz_pow, mul_smul, mul_smul, hD']
      push_cast
      rfl
    have hD : D = Q • D' := by rw [hD', smul_inv_smul]
    rw [hpow]
    conv_rhs => rw [hD]
    refine disjoint_smul_set.2 (Set.disjoint_left.2 ?_)
    rintro _ ⟨x, hx, rfl⟩ hy
    exact hθ (mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨x, hx, mem_iUnion₂.2 ⟨_, hy, rfl⟩⟩⟩)
theorem ballParadox : HasParadoxicalDecomp Mov ball3 := by
  have hS : HasParadoxicalDecomp K sphere2 :=
    hausdorffParadox.of_equidecomposable
      (absorbCountable fixedSet (fun x hx => hx.1) fixedSet_countable).symm
  obtain ⟨A₀, A₀', hne, hA₀, hA₀', hdisj, hA₀S, hA₀'S⟩ := hS
  have hball : IsParadoxicalDecomp K (ball3 \ {0}) (radial A₀) (radial A₀') := by
    rw [← radial_sphere2]
    obtain ⟨x, hx⟩ := hne
    refine ⟨⟨x, x, hx, 1, one_pos, le_rfl, (one_smul ℝ x).symm⟩, ?_, ?_,
      radial_disjoint hA₀ hA₀' hdisj, hA₀S.radial hA₀ le_rfl, hA₀'S.radial hA₀' le_rfl⟩
    · rintro _ ⟨y, hy, t, ht⟩
      exact ⟨y, hA₀ hy, t, ht⟩
    · rintro _ ⟨y, hy, t, ht⟩
      exact ⟨y, hA₀' hy, t, ht⟩
  have hiso := hball.image (fun A : K => (⟨SO3.toIsom A.1, A.2⟩ : Mov)) id injective_id
    (fun _ _ => rfl)
  simp only [image_id] at hiso
  exact HasParadoxicalDecomp.of_equidecomposable absorbCenter.symm ⟨_, _, hiso⟩
theorem Equidecomposable.lower {G X : Type*} [Group G] [MulAction G X] {A B A₀ : Set X}
    (h : Equidecomposable G A B) (hA₀ : A₀ ⊆ A) : ∃ B₀ ⊆ B, Equidecomposable G A₀ B₀ := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  refine ⟨_, ?_, equidecomposable_restrict h2 h3 h1 hA₀⟩
  rw [← h4]
  exact iUnion_mono fun i => smul_set_mono inter_subset_right
theorem Equidecomposable.squeeze {G X : Type*} [Group G] [MulAction G X] {A A₁ A₂ : Set X}
    (h : Equidecomposable G A A₂) (h21 : A₂ ⊆ A₁) (h1A : A₁ ⊆ A) : Equidecomposable G A A₁ := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := h
  let φ : Set X →o Set X := ⟨fun S => (A \ A₁) ∪ ⋃ i, g i • (S ∩ P i), fun S T hST =>
    union_subset_union_right _ (iUnion_mono fun i => smul_set_mono (inter_subset_inter_left _ hST))⟩
  have hsub : ∀ S : Set X, (⋃ i, g i • (S ∩ P i)) ⊆ A₂ := fun S => by
    rw [← h4]
    exact iUnion_mono fun i => smul_set_mono inter_subset_right
  obtain ⟨C, hC, hCA⟩ : ∃ C : Set X, φ C = C ∧ C ⊆ A :=
    ⟨OrderHom.lfp φ, OrderHom.map_lfp φ, OrderHom.lfp_le φ
      (union_subset (fun x hx => hx.1) ((hsub A).trans (h21.trans h1A)))⟩
  have e1 : Equidecomposable G C (⋃ i, g i • (C ∩ P i)) := equidecomposable_restrict h2 h3 h1 hCA
  have hF2 := hsub C
  have hC' : (A \ A₁) ∪ (⋃ i, g i • (C ∩ P i)) = C := hC
  generalize (⋃ i, g i • (C ∩ P i)) = F at e1 hF2 hC'
  have hFC : F ⊆ C := fun x hx => hC'.subset (Or.inr hx)
  have e2 := e1.union (Equidecomposable.refl (G := G) (A \ C))
    (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx)
    (Set.disjoint_left.2 fun x hx hx' => hx'.2 (hFC hx))
  have l1 : C ∪ (A \ C) = A := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hCA hx
      · exact hx.1
    · intro hx
      by_cases hxC : x ∈ C
      · exact Or.inl hxC
      · exact Or.inr ⟨hx, hxC⟩
  have l2 : F ∪ (A \ C) = A₁ := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact h21 (hF2 hx)
      · by_contra hx1
        exact hx.2 (hC'.subset (Or.inl ⟨hx.1, hx1⟩))
    · intro hx
      by_cases hxC : x ∈ C
      · rcases hC'.superset hxC with h | h
        · exact absurd hx h.2
        · exact Or.inl h
      · exact Or.inr ⟨h1A hx, hxC⟩
  rwa [l1, l2] at e2
theorem equidecomposable_ball (v : E3) : Equidecomposable Mov ball3 (Metric.closedBall v 1) := by
  have h : (⟨IsometryEquiv.addRight v, translate_mem v⟩ : Mov) • ball3 = Metric.closedBall v 1 := by
    change (fun x : E3 => x + v) '' Metric.closedBall 0 1 = Metric.closedBall v 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa [mem_closedBall_iff_norm] using hx
    · intro hy
      refine ⟨y - v, ?_, sub_add_cancel y v⟩
      rw [mem_closedBall_iff_norm] at hy ⊢
      rwa [sub_zero]
  refine ⟨1, fun _ => ball3, fun _ => ⟨IsometryEquiv.addRight v, translate_mem v⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, iUnion_const _,
    fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  rw [iUnion_const, h]
theorem ball_two (v w : E3) :
    Equidecomposable Mov ball3 (Metric.closedBall v 1 ∪ Metric.closedBall w 1) := by
  obtain ⟨A, A', -, hA, hA', hdisj, hAb, hA'b⟩ := ballParadox
  have hv := equidecomposable_ball v
  have hw := equidecomposable_ball w
  obtain ⟨A'', hA'', e2⟩ := (hw.symm.trans hA'b.symm).lower
    (A₀ := Metric.closedBall w 1 \ Metric.closedBall v 1) (fun x hx => hx.1)
  have e := (hv.symm.trans hAb.symm).union e2
    (Set.disjoint_left.2 fun x hx hx' => hx'.2 hx) (hdisj.mono_right hA'')
  have l : Metric.closedBall v 1 ∪ (Metric.closedBall w 1 \ Metric.closedBall v 1) =
      Metric.closedBall v 1 ∪ Metric.closedBall w 1 := by
    ext x
    simp only [mem_union, Set.mem_sdiff]
    tauto
  rw [l] at e
  obtain ⟨S, hS, e3⟩ := hv.lower (union_subset hA (hA''.trans hA'))
  exact hv.trans ((e.trans e3).squeeze hS subset_union_left).symm
end BT
section
open OMA.S_mo_431130
open Set
namespace Helper3
theorem hinged_of_fintype {E : Type*} [MetricSpace E] {A B : Set E} {ι κ : Type*}
    [Fintype ι] [Fintype κ] [Nonempty ι]
    (P : ι → Set E) (σ : ι → ℝ → E → E) (h : κ → E) (a b : κ → ι)
    (hne : ∀ i, (P i).Nonempty)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j)))
    (hA : (⋃ i, P i) = A)
    (hiso : ∀ i t, Isometry (σ i t))
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × E => σ i p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hcl : ∀ k, h k ∈ closure (P (a k)) ∩ closure (P (b k)))
    (h0 : ∀ i, σ i 0 = id)
    (hmove : ∀ t ∈ Icc (0 : ℝ) 1,
      Pairwise (fun i j => Disjoint (σ i t '' P i) (σ j t '' P j)))
    (hB : (⋃ i, σ i 1 '' P i) = B)
    (hfix : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, σ (a k) t (h k) = σ (b k) t (h k))
    (hconn : ∀ i j, Relation.EqvGen (fun i j => ∃ k, a k = i ∧ b k = j) i j) :
    HingedDissection A B := by
  classical
  let e := Fintype.equivFin ι
  let f := Fintype.equivFin κ
  refine ⟨Fintype.card ι, Fintype.card κ, fun i => P (e.symm i), fun i => σ (e.symm i),
    fun k => h (f.symm k), fun k => e (a (f.symm k)), fun k => e (b (f.symm k)),
    fun i => hne _, fun i j hij => hdis (e.symm.injective.ne hij),
    (e.symm.surjective.iUnion_comp P).trans hA, fun i => hiso _, fun i => hcont _,
    fun k => by simpa using hcl (f.symm k), fun i => h0 _,
    fun t ht i j hij => hmove t ht (e.symm.injective.ne hij),
    (e.symm.surjective.iUnion_comp (fun i => σ i 1 '' P i)).trans hB,
    fun k t ht => by simpa using hfix (f.symm k) t ht, ?_⟩
  have key : ∀ i j, Relation.EqvGen (fun i j => ∃ k, a k = i ∧ b k = j) i j →
      (SimpleGraph.fromRel (fun i j => ∃ k, e (a (f.symm k)) = i ∧
        e (b (f.symm k)) = j)).Reachable (e i) (e j) := by
    intro i j hij
    induction hij with
    | rel x y hk =>
      obtain ⟨k, rfl, rfl⟩ := hk
      by_cases heq : a k = b k
      · rw [heq]
      · refine SimpleGraph.Adj.reachable ?_
        rw [SimpleGraph.fromRel_adj]
        exact ⟨e.injective.ne heq, Or.inl ⟨f k, by simp, by simp⟩⟩
    | refl x => exact SimpleGraph.Reachable.refl _
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  have : Nonempty (Fin (Fintype.card ι)) := ⟨e (Classical.arbitrary ι)⟩
  exact ⟨fun i j => by simpa using key (e.symm i) (e.symm j) (hconn _ _)⟩
noncomputable def clamp (u : ℝ) : ℝ := max 0 (min 1 u)
lemma clamp_of_nonpos {u : ℝ} (h : u ≤ 0) : clamp u = 0 :=
  max_eq_left ((min_le_right _ _).trans h)
lemma continuous_clamp : Continuous clamp := by
  unfold clamp; fun_prop
section Moves
variable {E : Type*} [MetricSpace E]
variable {X : Type*}
open Classical in
noncomputable def move (J : E → X) (f : E → E) (C : Set X) (x : E) : E :=
  if J x ∈ C then f x else x
noncomputable def pos (I : ℕ → E → X) (ρ : ℕ → ℝ → E → E) (C : ℕ → Set X) : ℕ → E → E
  | 0, x => x
  | s + 1, x => move (I s) (ρ s 1) (C s) (pos I ρ C s x)
open Classical in
noncomputable def itin (I : ℕ → E → X) (ρ : ℕ → ℝ → E → E) (C : ℕ → Set X) (x : E) (s : ℕ) : Bool :=
  decide (I s (pos I ρ C s x) ∈ C s)
noncomputable def comp (ρ : ℕ → ℝ → E → E) (w : ℕ → Bool) (τ : ℝ) : ℕ → E → E
  | 0, x => x
  | s + 1, x => if w s = true then ρ s (clamp (τ - s)) (comp ρ w τ s x) else comp ρ w τ s x
variable {I : ℕ → E → X} {ρ : ℕ → ℝ → E → E} {C : ℕ → Set X}
lemma comp_continuous (hc : ∀ s, Continuous fun q : ℝ × E => ρ s q.1 q.2) (w : ℕ → Bool)
    (T : ℝ) (n : ℕ) : Continuous fun q : ℝ × E => comp ρ w (T * q.1) n q.2 := by
  induction n with
  | zero => exact continuous_snd
  | succ n ih =>
    by_cases hw : w n = true
    · simp only [comp, hw, if_true]
      have h1 : Continuous fun q : ℝ × E => clamp (T * q.1 - n) :=
        continuous_clamp.comp (by fun_prop)
      exact (hc n).comp (h1.prodMk ih)
    · simpa [comp, hw] using ih
def ext {N : ℕ} (w : Fin N → Bool) (s : ℕ) : Bool := if hs : s < N then w ⟨s, hs⟩ else false
def piece (I : ℕ → E → X) (ρ : ℕ → ℝ → E → E) (C : ℕ → Set X) (A : Set E) {N : ℕ}
    (w : Fin N → Bool) : Set E :=
  {x ∈ A | ∀ s : Fin N, itin I ρ C x s = w s}
end Moves
section Rotation
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
noncomputable def rot (u v : F) (θ : ℝ) (x : F) : F :=
  x + ((Real.cos θ - 1) * inner ℝ u x - Real.sin θ * inner ℝ v x) • u +
    (Real.sin θ * inner ℝ u x + (Real.cos θ - 1) * inner ℝ v x) • v
variable {u v : F}
@[simp] lemma rot_zero : rot u v 0 = id := by
  funext x; simp [rot]
@[simp] lemma rot_apply_zero (θ : ℝ) : rot u v θ 0 = 0 := by simp [rot]
variable {c : F}
end Rotation
section Wilson
end Wilson
section RotationMoves
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {c u v : ℕ → F} {ω : ℕ → ℝ}
end RotationMoves
section Compactness
variable {E : Type*} [MetricSpace E] {X : Type*} {I : ℕ → E → X} {ρ : ℕ → ℝ → E → E}
end Compactness
section Links
theorem hinged_of_links {E : Type*} [MetricSpace E] {A B : Set E} {ι κ μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Nonempty ι]
    (P : ι → Set E) (σ : ι → ℝ → E → E)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j))) (hA : (⋃ i, P i) = A)
    (hiso : ∀ i t, Isometry (σ i t))
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × E => σ i p.1 p.2) (Icc 0 1 ×ˢ univ))
    (h0 : ∀ i, σ i 0 = id)
    (hmove : ∀ t ∈ Icc (0 : ℝ) 1,
      Pairwise (fun i j => Disjoint (σ i t '' P i) (σ j t '' P j)))
    (hB : (⋃ i, σ i 1 '' P i) = B)
    (x y : κ → E) (a b : κ → ι) (hx : ∀ k, x k ∈ P (a k)) (hy : ∀ k, y k ∈ P (b k))
    (hinj : Function.Injective (Sum.elim x y)) (F : Set E) (hF : F = range x ∪ range y)
    (hne : ∀ i, (P i \ F).Nonempty)
    (hxF : ∀ k, x k ∈ closure (P (a k) \ F)) (hyF : ∀ k, y k ∈ closure (P (b k) \ F))
    (τ : κ → ℝ → E → E) (hτiso : ∀ k t, Isometry (τ k t))
    (hτcont : ∀ k, ContinuousOn (fun p : ℝ × E => τ k p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hτ0 : ∀ k, τ k 0 = id)
    (hτx : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, τ k t (x k) = σ (a k) t (x k))
    (hτy : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, τ k t (y k) = σ (b k) t (y k))
    (h : μ → E) (a' b' : μ → ι)
    (hcl : ∀ m, h m ∈ closure (P (a' m) \ F) ∩ closure (P (b' m) \ F))
    (hfix : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, σ (a' m) t (h m) = σ (b' m) t (h m))
    (hconn : ∀ i j, Relation.EqvGen
      (fun i j => (∃ k, a k = i ∧ b k = j) ∨ ∃ m, a' m = i ∧ b' m = j) i j) :
    HingedDissection A B := by
  classical
  let R : ι ⊕ κ → Set E := Sum.elim (fun i => P i \ F) (fun k => {x k, y k})
  let S : ι ⊕ κ → ℝ → E → E := Sum.elim σ τ
  have hxmem : ∀ k, x k ∈ F := fun k => hF ▸ Or.inl ⟨k, rfl⟩
  have hymem : ∀ k, y k ∈ F := fun k => hF ▸ Or.inr ⟨k, rfl⟩
  have huniq : ∀ i j e, e ∈ P i → e ∈ P j → i = j := fun i j e hi hj => by
    by_contra hij
    exact Set.disjoint_left.1 (hdis hij) hi hj
  have H : ∀ j, ∀ e ∈ R j, ∃ i, e ∈ P i ∧ ∀ t ∈ Icc (0 : ℝ) 1, S j t e = σ i t e := by
    rintro (i | k) e he
    · exact ⟨i, he.1, fun _ _ => rfl⟩
    · rcases he with rfl | he
      · exact ⟨a k, hx k, hτx k⟩
      · rw [mem_singleton_iff] at he
        subst he
        exact ⟨b k, hy k, hτy k⟩
  have hcover : ∀ i, ∀ e ∈ P i, ∃ j, e ∈ R j := by
    intro i e he
    by_cases heF : e ∈ F
    · rw [hF] at heF
      rcases heF with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨Sum.inr k, Or.inl rfl⟩
      · exact ⟨Sum.inr k, Or.inr rfl⟩
    · exact ⟨Sum.inl i, he, heF⟩
  have hlinkF : ∀ k, ∀ e ∈ R (Sum.inr k), e ∈ F := by
    intro k e he
    rcases he with rfl | he
    · exact hxmem k
    · rw [mem_singleton_iff] at he
      subst he; exact hymem k
  have hlabel : ∀ k, ∀ e ∈ R (Sum.inr k), ∃ q : κ ⊕ κ, Sum.elim x y q = e ∧
      Sum.elim id id q = k := by
    intro k e he
    rcases he with rfl | he
    · exact ⟨Sum.inl k, rfl, rfl⟩
    · rw [mem_singleton_iff] at he
      subst he; exact ⟨Sum.inr k, rfl, rfl⟩
  have hRuniq : ∀ i j e, e ∈ R i → e ∈ R j → i = j := by
    rintro (i | k) (j | l) e hi hj
    · rw [huniq i j e hi.1 hj.1]
    · exact absurd (hlinkF l e hj) hi.2
    · exact absurd (hlinkF k e hi) hj.2
    · obtain ⟨q, hq, rfl⟩ := hlabel k e hi
      obtain ⟨q', hq', rfl⟩ := hlabel l e hj
      rw [hinj (hq.trans hq'.symm)]
  refine hinged_of_fintype (κ := κ ⊕ κ ⊕ μ) R S (Sum.elim x (Sum.elim y h))
    (Sum.elim (fun k => Sum.inl (a k)) (Sum.elim (fun k => Sum.inl (b k))
      (fun m => Sum.inl (a' m))))
    (Sum.elim Sum.inr (Sum.elim Sum.inr (fun m => Sum.inl (b' m)))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_
  · rintro (i | k)
    · exact hne i
    · exact ⟨x k, Or.inl rfl⟩
  · intro i j hij
    exact Set.disjoint_left.2 fun e hi hj => hij (hRuniq i j e hi hj)
  · rw [← hA]
    ext e
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨i, hi, -⟩ := H j e hj
      exact ⟨i, hi⟩
    · rintro ⟨i, hi⟩
      exact hcover i e hi
  · rintro (i | k) t
    · exact hiso i t
    · exact hτiso k t
  · rintro (i | k)
    · exact hcont i
    · exact hτcont k
  · rintro (k | k | m)
    · exact ⟨hxF k, subset_closure (Or.inl rfl)⟩
    · exact ⟨hyF k, subset_closure (Or.inr rfl)⟩
    · exact hcl m
  · rintro (i | k)
    · exact h0 i
    · exact hτ0 k
  · intro t ht i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨e, he, rfl⟩ ⟨e', he', hee⟩
    obtain ⟨i₁, hi₁, hS₁⟩ := H i e he
    obtain ⟨j₁, hj₁, hS₂⟩ := H j e' he'
    rw [hS₁ t ht, hS₂ t ht] at hee
    by_cases hij₁ : i₁ = j₁
    · subst hij₁
      have := (hiso i₁ t).injective hee
      subst this
      exact hij (hRuniq i j _ he he')
    · exact Set.disjoint_left.1 (hmove t ht hij₁) ⟨e, hi₁, rfl⟩ ⟨e', hj₁, hee⟩
  · rw [← hB]
    ext z
    simp only [mem_iUnion]
    constructor
    · rintro ⟨j, e, he, rfl⟩
      obtain ⟨i, hi, hS⟩ := H j e he
      exact ⟨i, e, hi, (hS 1 (by simp)).symm⟩
    · rintro ⟨i, e, he, rfl⟩
      obtain ⟨j, hj⟩ := hcover i e he
      obtain ⟨i₁, hi₁, hS⟩ := H j e hj
      refine ⟨j, e, hj, ?_⟩
      rw [hS 1 (by simp), huniq i₁ i e hi₁ he]
  · rintro (k | k | m) t ht
    · exact (hτx k t ht).symm
    · exact (hτy k t ht).symm
    · exact hfix m t ht
  · have hak : ∀ k, Relation.EqvGen (fun i j => ∃ q : κ ⊕ κ ⊕ μ,
        Sum.elim (fun k => Sum.inl (a k)) (Sum.elim (fun k => Sum.inl (b k))
          (fun m => Sum.inl (a' m))) q = i ∧
        Sum.elim Sum.inr (Sum.elim Sum.inr (fun m => Sum.inl (b' m))) q = j)
        (Sum.inl (a k) : ι ⊕ κ) (Sum.inr k) := fun k =>
      Relation.EqvGen.rel _ _ ⟨Sum.inl k, rfl, rfl⟩
    have hbig : ∀ i j, Relation.EqvGen (fun i j => ∃ q : κ ⊕ κ ⊕ μ,
        Sum.elim (fun k => Sum.inl (a k)) (Sum.elim (fun k => Sum.inl (b k))
          (fun m => Sum.inl (a' m))) q = i ∧
        Sum.elim Sum.inr (Sum.elim Sum.inr (fun m => Sum.inl (b' m))) q = j)
        (Sum.inl i : ι ⊕ κ) (Sum.inl j) := by
      intro i j
      induction hconn i j with
      | rel i j hij =>
        rcases hij with ⟨k, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
        · exact (hak k).trans _ _ _
            ((Relation.EqvGen.rel _ _ ⟨Sum.inr (Sum.inl k), rfl, rfl⟩).symm _ _)
        · exact Relation.EqvGen.rel _ _ ⟨Sum.inr (Sum.inr m), rfl, rfl⟩
      | refl i => exact Relation.EqvGen.refl _
      | symm i j _ ih => exact ih.symm _ _
      | trans i j k _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
    rintro (i | k) (j | l)
    · exact hbig i j
    · exact (hbig i (a l)).trans _ _ _ (hak l)
    · exact ((hak k).symm _ _).trans _ _ _ (hbig (a k) j)
    · exact (((hak k).symm _ _).trans _ _ _ (hbig (a k) (a l))).trans _ _ _ (hak l)
end Links
section LinkPath
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
noncomputable def tilt (u w x : F) : F :=
  x - ((inner ℝ u x + inner ℝ w x) / (1 + inner ℝ u w)) • (u + w) + (2 * inner ℝ u x) • w
lemma tilt_self {u : F} (hu : ‖u‖ = 1) (x : F) : tilt u u x = x := by
  have h1 : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h2 : (inner ℝ u x + inner ℝ u x) / (1 + 1) = inner ℝ u x := by ring
  rw [tilt, h1, h2]
  module
lemma tilt_apply {u w : F} (hu : ‖u‖ = 1) (hc : 1 + inner ℝ u w ≠ 0) : tilt u w u = w := by
  have h1 : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  rw [tilt, h1, real_inner_comm u w, div_self hc]
  module
lemma tilt_sub (u w x y : F) : tilt u w x - tilt u w y = tilt u w (x - y) := by
  simp only [tilt, inner_sub_right, sub_div, add_div]
  module
lemma norm_tilt {u w : F} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hc : 1 + inner ℝ u w ≠ 0) (x : F) :
    ‖tilt u w x‖ = ‖x‖ := by
  have h1 : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have h2 : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hw]; norm_num
  have hsq : inner ℝ (tilt u w x) (tilt u w x) = inner ℝ x x := by
    unfold tilt
    obtain ⟨l, hl⟩ : ∃ l, l = (inner ℝ u x + inner ℝ w x) / (1 + inner ℝ u w) := ⟨_, rfl⟩
    have hl' : l * (1 + inner ℝ u w) = inner ℝ u x + inner ℝ w x := by
      rw [hl, div_mul_cancel₀ _ hc]
    rw [← hl]
    simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, h1, h2, real_inner_comm u w,
      real_inner_comm u x, real_inner_comm w x]
    linear_combination (2 * l - 4 * inner ℝ u x) * hl'
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq
lemma tilt_isometry {u w : F} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (hc : 1 + inner ℝ u w ≠ 0) :
    Isometry (tilt u w) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, tilt_sub, norm_tilt hu hw hc]
lemma one_add_inner_ne {u w : F} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (h : dist u w < 1) :
    1 + inner ℝ u w ≠ 0 := by
  have h1 := norm_sub_sq_real u w
  rw [dist_eq_norm] at h
  rw [hu, hw] at h1
  have h2 : ‖u - w‖ ^ 2 < 1 := by nlinarith [norm_nonneg (u - w)]
  intro h3
  nlinarith
noncomputable def stop (N k : ℕ) (t : ℝ) : ℝ := min (clamp t) ((k : ℝ) / N)
noncomputable def tiltPath (u : ℝ → F) (N : ℕ) : ℕ → ℝ → F → F
  | 0, _, x => x
  | k + 1, t, x => tilt (u (stop N k t)) (u (stop N (k + 1) t)) (tiltPath u N k t x)
lemma clamp_mem (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma clamp_of_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp t = t := by
  rw [clamp, min_eq_right ht.2, max_eq_right ht.1]
lemma stop_mem (N k : ℕ) (t : ℝ) : stop N k t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min (clamp_mem t).1 (by positivity), (min_le_left _ _).trans (clamp_mem t).2⟩
lemma stop_zero (N : ℕ) (t : ℝ) : stop N 0 t = 0 := by
  simp [stop, (clamp_mem t).1]
lemma stop_at_zero (N k : ℕ) : stop N k 0 = 0 := by
  have h : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
  rw [stop, clamp_of_nonpos le_rfl, min_eq_left h]
lemma stop_last {N : ℕ} (hN : 0 < N) (t : ℝ) : stop N N t = clamp t := by
  have h : ((N : ℝ) / N) = 1 := div_self (by positivity)
  rw [stop, h, min_eq_left (clamp_mem t).2]
lemma dist_stop (N k : ℕ) (t : ℝ) : dist (stop N k t) (stop N (k + 1) t) ≤ 1 / N := by
  have h := abs_min_sub_min_le_max (clamp t) ((k : ℝ) / N) (clamp t) (((k + 1 : ℕ) : ℝ) / N)
  have h2 : (k : ℝ) / N - ((k + 1 : ℕ) : ℝ) / N = -(1 / N) := by push_cast; ring
  rw [h2, sub_self, abs_zero, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / N),
    max_eq_right (by positivity)] at h
  exact h
lemma continuous_stop (N k : ℕ) : Continuous (stop N k) :=
  continuous_clamp.min continuous_const
theorem exists_link_path {X Y : ℝ → F} (hX : Continuous X) (hY : Continuous Y)
    (hne : X 0 ≠ Y 0) (hd : ∀ t, dist (X t) (Y t) = dist (X 0) (Y 0)) :
    ∃ τ : ℝ → F → F, (∀ t, Isometry (τ t)) ∧ (Continuous fun q : ℝ × F => τ q.1 q.2) ∧
      τ 0 = id ∧ ∀ t ∈ Icc (0 : ℝ) 1, τ t (X 0) = X t ∧ τ t (Y 0) = Y t := by
  have hL : 0 < dist (X 0) (Y 0) := dist_pos.2 hne
  obtain ⟨L, hLdef⟩ : ∃ L, L = dist (X 0) (Y 0) := ⟨_, rfl⟩
  rw [← hLdef] at hL hd
  let u : ℝ → F := fun t => L⁻¹ • (Y t - X t)
  have hu : ∀ t, ‖u t‖ = 1 := fun t => by
    have h1 : ‖Y t - X t‖ = L := by rw [← hd t, dist_comm, dist_eq_norm]
    rw [norm_smul, h1, norm_inv, Real.norm_of_nonneg hL.le, inv_mul_cancel₀ hL.ne']
  have huL : ∀ t, L • u t = Y t - X t := fun t => smul_inv_smul₀ hL.ne' _
  have hucont : Continuous u := (hY.sub hX).const_smul _
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0 : ℝ) 1) hucont.continuousOn)
    1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hstep : ∀ k t, 1 + inner ℝ (u (stop (n + 1) k t)) (u (stop (n + 1) (k + 1) t)) ≠ 0 :=
    fun k t => one_add_inner_ne (hu _) (hu _) (hδu _ (stop_mem _ _ _) _ (stop_mem _ _ _)
      ((dist_stop _ _ _).trans_lt (by push_cast; exact hn)))
  have hOiso : ∀ k t, Isometry (tiltPath u (n + 1) k t) := by
    intro k t
    induction k with
    | zero => exact isometry_id
    | succ k ih => exact (tilt_isometry (hu _) (hu _) (hstep k t)).comp ih
  have hOcont : ∀ k, Continuous fun q : ℝ × F => tiltPath u (n + 1) k q.1 q.2 := by
    intro k
    induction k with
    | zero => exact continuous_snd
    | succ k ih =>
      have h1 : Continuous fun q : ℝ × F => u (stop (n + 1) k q.1) :=
        hucont.comp ((continuous_stop _ _).comp continuous_fst)
      have h2 : Continuous fun q : ℝ × F => u (stop (n + 1) (k + 1) q.1) :=
        hucont.comp ((continuous_stop _ _).comp continuous_fst)
      simp only [tiltPath, tilt]
      exact (ih.sub ((((h1.inner ih).add (h2.inner ih)).div (continuous_const.add (h1.inner h2))
        (fun q => hstep k q.1)).smul (h1.add h2))).add
        ((continuous_const.mul (h1.inner ih)).smul h2)
  have hO0 : ∀ k x, tiltPath u (n + 1) k 0 x = x := by
    intro k x
    induction k with
    | zero => rfl
    | succ k ih => rw [tiltPath, ih, stop_at_zero, stop_at_zero, tilt_self (hu _)]
  have hOu : ∀ k t, tiltPath u (n + 1) k t (u 0) = u (stop (n + 1) k t) := by
    intro k t
    induction k with
    | zero => rw [stop_zero]; rfl
    | succ k ih => rw [tiltPath, ih, tilt_apply (hu _) (hstep k t)]
  have hOlin : ∀ k t (r : ℝ) (x : F),
      tiltPath u (n + 1) k t (r • x) = r • tiltPath u (n + 1) k t x := by
    intro k t r x
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tiltPath, tiltPath, ih]
      simp only [tilt, inner_smul_right, ← mul_add, mul_div_assoc]
      module
  refine ⟨fun t x => X (clamp t) + tiltPath u (n + 1) (n + 1) t (x - X 0), fun t => ?_, ?_, ?_,
    fun t ht => ⟨?_, ?_⟩⟩
  · exact Isometry.of_dist_eq fun x y => by
      rw [dist_add_left, (hOiso _ _).dist_eq, dist_sub_right]
  · exact (hX.comp (continuous_clamp.comp continuous_fst)).add
      ((hOcont (n + 1)).comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)))
  · funext x
    simp only [hO0, clamp_of_nonpos le_rfl, id, add_sub_cancel]
  · have h0 := hOlin (n + 1) t 0 0
    rw [zero_smul, zero_smul] at h0
    simp only [sub_self, h0, add_zero, clamp_of_mem ht]
  · simp only [← huL 0, hOlin, hOu, stop_last n.succ_pos, clamp_of_mem ht, huL t,
      add_sub_cancel]
theorem hinged_of_rigid_links {A B : Set F} {ι κ μ : Type*}
    [Fintype ι] [Fintype κ] [Fintype μ] [Nonempty ι]
    (P : ι → Set F) (σ : ι → ℝ → F → F)
    (hdis : Pairwise (fun i j => Disjoint (P i) (P j))) (hA : (⋃ i, P i) = A)
    (hiso : ∀ i t, Isometry (σ i t))
    (hcont : ∀ i, ContinuousOn (fun p : ℝ × F => σ i p.1 p.2) (Icc 0 1 ×ˢ univ))
    (h0 : ∀ i, σ i 0 = id)
    (hmove : ∀ t ∈ Icc (0 : ℝ) 1,
      Pairwise (fun i j => Disjoint (σ i t '' P i) (σ j t '' P j)))
    (hB : (⋃ i, σ i 1 '' P i) = B)
    (x y : κ → F) (a b : κ → ι) (hx : ∀ k, x k ∈ P (a k)) (hy : ∀ k, y k ∈ P (b k))
    (hinj : Function.Injective (Sum.elim x y)) (S : Set F) (hS : S = range x ∪ range y)
    (hne : ∀ i, (P i \ S).Nonempty)
    (hxS : ∀ k, x k ∈ closure (P (a k) \ S)) (hyS : ∀ k, y k ∈ closure (P (b k) \ S))
    (hrigid : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ (a k) t (x k)) (σ (b k) t (y k)) = dist (x k) (y k))
    (h : μ → F) (a' b' : μ → ι)
    (hcl : ∀ m, h m ∈ closure (P (a' m) \ S) ∩ closure (P (b' m) \ S))
    (hfix : ∀ m, ∀ t ∈ Icc (0 : ℝ) 1, σ (a' m) t (h m) = σ (b' m) t (h m))
    (hconn : ∀ i j, Relation.EqvGen
      (fun i j => (∃ k, a k = i ∧ b k = j) ∨ ∃ m, a' m = i ∧ b' m = j) i j) :
    HingedDissection A B := by
  have hpath : ∀ i (z : F), Continuous fun t => σ i (clamp t) z := fun i z =>
    (hcont i).comp_continuous (f := fun t : ℝ => (clamp t, z))
      (continuous_clamp.prodMk continuous_const) fun t => ⟨clamp_mem t, mem_univ _⟩
  have hc0 : clamp 0 = 0 := clamp_of_nonpos le_rfl
  have hex : ∀ k, ∃ τ : ℝ → F → F, (∀ t, Isometry (τ t)) ∧
      (Continuous fun q : ℝ × F => τ q.1 q.2) ∧ τ 0 = id ∧
      ∀ t ∈ Icc (0 : ℝ) 1, τ t (x k) = σ (a k) t (x k) ∧ τ t (y k) = σ (b k) t (y k) := by
    intro k
    have hxy : x k ≠ y k := fun he => by
      have := hinj (a₁ := Sum.inl k) (a₂ := Sum.inr k) he
      simp at this
    obtain ⟨τ, h1, h2, h3, h4⟩ := exists_link_path (hpath (a k) (x k)) (hpath (b k) (y k))
      (by simpa only [hc0, h0, id] using hxy) (fun t => by
        simp only [hc0, h0, id]; exact hrigid k _ (clamp_mem t))
    refine ⟨τ, h1, h2, h3, fun t ht => ?_⟩
    have h5 := h4 t ht
    simpa only [hc0, h0, id, clamp_of_mem ht] using h5
  choose τ h1 h2 h3 h4 using hex
  exact hinged_of_links P σ hdis hA hiso hcont h0 hmove hB x y a b hx hy hinj S hS hne hxS hyS
    τ h1 (fun k => (h2 k).continuousOn) h3 (fun k t ht => (h4 k t ht).1)
    (fun k t ht => (h4 k t ht).2) h a' b' hcl hfix hconn
end LinkPath
end Helper3
end
namespace Helper6
open Set
theorem exists_class_function {G K : Type*} [AddCommGroup G] [AddCommGroup K] (T : AddSubgroup G)
    (φ : T →+ K) (W : Set G) (hW : ∀ x ∈ W, ∀ y ∈ W, x - y ∈ T → x = y) (v : G → K) :
    ∃ s : G → K, (∀ x (τ : T), s (x + τ) = s x + φ τ) ∧ ∀ x ∈ W, s x = v x := by
  classical
  have hrep : ∀ q : G ⧸ T, ∃ r : G, (QuotientAddGroup.mk r : G ⧸ T) = q ∧
      ∀ x ∈ W, (QuotientAddGroup.mk x : G ⧸ T) = q → x = r := by
    intro q
    by_cases h : ∃ x ∈ W, (QuotientAddGroup.mk x : G ⧸ T) = q
    · obtain ⟨x, hx, hq⟩ := h
      refine ⟨x, hq, fun y hy hyq => hW y hy x hx ?_⟩
      have h1 : (QuotientAddGroup.mk x : G ⧸ T) = QuotientAddGroup.mk y := hq.trans hyq.symm
      have h2 := QuotientAddGroup.eq.1 h1
      rwa [neg_add_eq_sub] at h2
    · obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective q
      exact ⟨r, hr, fun x hx hxq => absurd ⟨x, hx, hxq⟩ h⟩
  choose r hr hrW using hrep
  have hmem : ∀ x : G, x - r (QuotientAddGroup.mk x) ∈ T := by
    intro x
    have h2 := QuotientAddGroup.eq.1 (hr (QuotientAddGroup.mk x))
    rwa [neg_add_eq_sub] at h2
  refine ⟨fun x => v (r (QuotientAddGroup.mk x)) + φ ⟨x - r (QuotientAddGroup.mk x), hmem x⟩, ?_, ?_⟩
  · intro x τ
    have hq : (QuotientAddGroup.mk (x + τ) : G ⧸ T) = QuotientAddGroup.mk x := by
      rw [QuotientAddGroup.eq]
      have h3 : -(x + (τ : G)) + x = -(τ : G) := by abel
      rw [h3]
      exact T.neg_mem τ.2
    have h4 : (⟨x + τ - r (QuotientAddGroup.mk (x + τ)), hmem _⟩ : T) =
        ⟨x - r (QuotientAddGroup.mk x), hmem x⟩ + τ := by
      ext
      simp only [hq, AddSubgroup.coe_add]
      abel
    change v (r (QuotientAddGroup.mk (x + τ))) + φ _ = _
    rw [h4, map_add, hq, add_assoc]
  · intro x hx
    have h5 : r (QuotientAddGroup.mk x) = x := (hrW _ x hx rfl).symm
    have h6 : (⟨x - r (QuotientAddGroup.mk x), hmem x⟩ : T) = 0 := by
      ext
      simp [h5]
    change v _ + φ _ = v x
    rw [h6, map_zero, add_zero, h5]
end Helper6
namespace Motion
open Set
structure Sys (E β κ μ : Type*) where
  P : β → Set E
  x : κ → E
  y : κ → E
  a : κ → β
  b : κ → β
  h : μ → E
  a' : μ → β
  b' : μ → β
variable {E β κ μ : Type*} [MetricSpace E]
def Good (S : Sys E β κ μ) (s : β → E → E) : Prop :=
  (∀ b, Isometry (s b)) ∧ (Pairwise fun i j => Disjoint (s i '' S.P i) (s j '' S.P j)) ∧
  (∀ k, dist (s (S.a k) (S.x k)) (s (S.b k) (S.y k)) = dist (S.x k) (S.y k)) ∧
  ∀ m, s (S.a' m) (S.h m) = s (S.b' m) (S.h m)
def Reach (S : Sys E β κ μ) (s s' : β → E → E) : Prop :=
  ∃ Φ : ℝ → β → E → E, (∀ b, Continuous fun p : ℝ × E => Φ p.1 b p.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, Good S (Φ t)) ∧ Φ 0 = s ∧ Φ 1 = s'
variable {S : Sys E β κ μ} {s s' s'' : β → E → E}
theorem Reach.symm (h : Reach S s s') : Reach S s' s := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun t => Φ (1 - t), fun b => ?_, fun t ht => h2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by simpa using h4, by simpa using h3⟩
  exact (h1 b).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
theorem Reach.trans (h : Reach S s s') (h' : Reach S s' s'') : Reach S s s'' := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  obtain ⟨Ψ, k1, k2, k3, k4⟩ := h'
  refine ⟨fun t => if t ≤ 1 / 2 then Φ (2 * t) else Ψ (2 * t - 1), fun b => ?_, fun t ht => ?_, ?_, ?_⟩
  · have : (fun p : ℝ × E => (if p.1 ≤ 1 / 2 then Φ (2 * p.1) else Ψ (2 * p.1 - 1)) b p.2) =
        fun p : ℝ × E => if p.1 ≤ 1 / 2 then Φ (2 * p.1) b p.2 else Ψ (2 * p.1 - 1) b p.2 := by
      funext p; split_ifs <;> rfl
    rw [this]
    refine Continuous.if_le ?_ ?_ continuous_fst continuous_const ?_
    · exact (h1 b).comp (f := fun p : ℝ × E => (2 * p.1, p.2)) (by fun_prop)
    · exact (k1 b).comp (f := fun p : ℝ × E => (2 * p.1 - 1, p.2)) (by fun_prop)
    · intro p hp
      rw [hp]
      norm_num [h4, k3]
  · dsimp only
    split_ifs with h
    · exact h2 _ ⟨by linarith [ht.1], by linarith⟩
    · exact k2 _ ⟨by linarith, by linarith [ht.2]⟩
  · simp [h3]
  · norm_num [k4]
theorem Reach.refl (h : Good S s) : Reach S s s :=
  ⟨fun _ => s, fun b => (h.1 b).continuous.comp continuous_snd, fun _ _ => h, rfl, rfl⟩
theorem Reach.of_path (Φ : ℝ → β → E → E)
    (hc : ∀ b, ContinuousOn (fun p : ℝ × E => Φ p.1 b p.2) (Icc 0 1 ×ˢ univ))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, Good S (Φ t)) : Reach S (Φ 0) (Φ 1) := by
  refine ⟨fun t => Φ (max 0 (min 1 t)), fun b => ?_, fun t _ => hg _ ?_, by simp, by simp⟩
  · exact (hc b).comp_continuous (f := fun p : ℝ × E => (max 0 (min 1 p.1), p.2)) (by fun_prop)
      fun p => ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem Reach.chain (f : ℕ → β → E → E) (n : ℕ) (h0 : Good S (f 0))
    (h : ∀ k < n, Reach S (f k) (f (k + 1))) : Reach S (f 0) (f n) := by
  induction n with
  | zero => exact Reach.refl h0
  | succ n ih => exact (ih fun k hk => h k (by omega)).trans (h n (by omega))
end Motion
namespace Motion
open Set
variable {E β : Type*} [MetricSpace E]
def RP (G : (β → E → E) → Prop) (s s' : β → E → E) : Prop :=
  ∃ Φ : ℝ → β → E → E, (∀ b, Continuous fun p : ℝ × E => Φ p.1 b p.2) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, G (Φ t)) ∧ Φ 0 = s ∧ Φ 1 = s'
variable {G G' : (β → E → E) → Prop} {s s' s'' : β → E → E}
theorem RP.mono (hG : ∀ s, G s → G' s) (h : RP G s s') : RP G' s s' := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  exact ⟨Φ, h1, fun t ht => hG _ (h2 t ht), h3, h4⟩
theorem RP.left (h : RP G s s') : G s := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  exact h3 ▸ h2 0 ⟨le_rfl, zero_le_one⟩
theorem RP.right (h : RP G s s') : G s' := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  exact h4 ▸ h2 1 ⟨zero_le_one, le_rfl⟩
theorem RP.symm (h : RP G s s') : RP G s' s := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun t => Φ (1 - t), fun b => ?_, fun t ht => h2 _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
    by simpa using h4, by simpa using h3⟩
  exact (h1 b).comp ((continuous_const.sub continuous_fst).prodMk continuous_snd)
theorem RP.trans (h : RP G s s') (h' : RP G s' s'') : RP G s s'' := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  obtain ⟨Ψ, k1, k2, k3, k4⟩ := h'
  refine ⟨fun t => if t ≤ 1 / 2 then Φ (2 * t) else Ψ (2 * t - 1), fun b => ?_, fun t ht => ?_, ?_, ?_⟩
  · have : (fun p : ℝ × E => (if p.1 ≤ 1 / 2 then Φ (2 * p.1) else Ψ (2 * p.1 - 1)) b p.2) =
        fun p : ℝ × E => if p.1 ≤ 1 / 2 then Φ (2 * p.1) b p.2 else Ψ (2 * p.1 - 1) b p.2 := by
      funext p; split_ifs <;> rfl
    rw [this]
    refine Continuous.if_le ?_ ?_ continuous_fst continuous_const ?_
    · exact (h1 b).comp (f := fun p : ℝ × E => (2 * p.1, p.2)) (by fun_prop)
    · exact (k1 b).comp (f := fun p : ℝ × E => (2 * p.1 - 1, p.2)) (by fun_prop)
    · intro p hp
      rw [hp]
      norm_num [h4, k3]
  · dsimp only
    split_ifs with h
    · exact h2 _ ⟨by linarith [ht.1], by linarith⟩
    · exact k2 _ ⟨by linarith, by linarith [ht.2]⟩
  · simp [h3]
  · norm_num [k4]
theorem RP.of_path (Φ : ℝ → β → E → E)
    (hc : ∀ b, ContinuousOn (fun p : ℝ × E => Φ p.1 b p.2) (Icc 0 1 ×ˢ univ))
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, G (Φ t)) : RP G (Φ 0) (Φ 1) := by
  refine ⟨fun t => Φ (max 0 (min 1 t)), fun b => ?_, fun t _ => hg _ ?_, by simp, by simp⟩
  · exact (hc b).comp_continuous (f := fun p : ℝ × E => (max 0 (min 1 p.1), p.2)) (by fun_prop)
      fun p => ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩, mem_univ _⟩
  · exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem RP.chain (f : ℕ → β → E → E) (n : ℕ) (h0 : RP G (f 0) (f 0))
    (h : ∀ k < n, RP G (f k) (f (k + 1))) : RP G (f 0) (f n) := by
  induction n with
  | zero => exact h0
  | succ n ih => exact (ih fun k hk => h k (by omega)).trans (h n (by omega))
theorem RP.conj {G : (β → E → E) → Prop} {G' : (β → E → E) → Prop} (s₁ : β → E → E) (h₁ : ∀ b, Continuous (s₁ b))
    (hG : ∀ s, G' s → G fun b x => s b (s₁ b x)) (h : RP G' s s') :
    RP G (fun b x => s b (s₁ b x)) fun b x => s' b (s₁ b x) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := h
  refine ⟨fun t b x => Φ t b (s₁ b x), fun b => ?_, fun t ht => hG _ (h2 t ht), by simp only [h3], by simp only [h4]⟩
  exact (h1 b).comp (f := fun p : ℝ × E => (p.1, s₁ b p.2)) (continuous_fst.prodMk ((h₁ b).comp continuous_snd))
end Motion
namespace Turn
open Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
noncomputable def trn (u v : F) (θ : ℝ) (x : F) : F :=
  x + ((Real.cos θ - 1) * inner ℝ u x - Real.sin θ * inner ℝ v x) • u
    + (Real.sin θ * inner ℝ u x + (Real.cos θ - 1) * inner ℝ v x) • v
lemma inner_u {u v : F} (hu : ‖u‖ = 1) (huv : inner ℝ u v = 0) (θ : ℝ) (x : F) :
    inner ℝ u (trn u v θ x) = Real.cos θ * inner ℝ u x - Real.sin θ * inner ℝ v x := by
  simp only [trn, inner_add_right, inner_smul_right, huv, real_inner_self_eq_norm_sq, hu]
  ring
lemma inner_v {u v : F} (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (θ : ℝ) (x : F) :
    inner ℝ v (trn u v θ x) = Real.sin θ * inner ℝ u x + Real.cos θ * inner ℝ v x := by
  have hvu : inner ℝ v u = 0 := by rw [real_inner_comm]; exact huv
  simp only [trn, inner_add_right, inner_smul_right, hvu, real_inner_self_eq_norm_sq, hv]
  ring
lemma trn_fix {u v : F} (θ : ℝ) {x : F} (h1 : inner ℝ u x = 0) (h2 : inner ℝ v x = 0) :
    trn u v θ x = x := by simp [trn, h1, h2]
theorem quarter_disjoint {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) {X Y : Set F}
    (hXY : Disjoint X Y) (hX : ∀ x ∈ X, 0 ≤ inner ℝ u x ∧ inner ℝ v x ≤ 0)
    (hY : ∀ y ∈ Y, 0 ≤ inner ℝ u y ∧ 0 ≤ inner ℝ v y) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 2) :
    Disjoint X (trn u v θ '' Y) := by
  rw [Set.disjoint_left]
  rintro _ hx ⟨y, hy, rfl⟩
  obtain ⟨hx1, hx2⟩ := hX _ hx
  obtain ⟨hy1, hy2⟩ := hY y hy
  rw [inner_u hu huv] at hx1
  rw [inner_v hv huv] at hx2
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1⟩
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hfix : trn u v θ y = y := by
    rcases h0.eq_or_lt with h | h
    · simp [trn, ← h]
    · have hs' : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h (by linarith [Real.pi_pos])
      have hy3 : inner ℝ u y = 0 := by
        have h3 := mul_nonneg hs'.le hy1
        have h4 := mul_nonneg hc hy2
        exact (mul_eq_zero.1 (by linarith : Real.sin θ * inner ℝ u y = 0)).resolve_left hs'.ne'
      have hy4 : inner ℝ v y = 0 := by
        rw [hy3] at hx1
        have h4 := mul_nonneg hs'.le hy2
        exact (mul_eq_zero.1 (by linarith : Real.sin θ * inner ℝ v y = 0)).resolve_left hs'.ne'
      exact trn_fix θ hy3 hy4
  rw [hfix] at hx
  exact Set.disjoint_left.1 hXY hx hy
theorem half_disjoint {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) {X Y : Set F}
    (hXY : Disjoint X Y) (hX : ∀ x ∈ X, 0 ≤ inner ℝ u x ∧ inner ℝ v x ≤ 0)
    (hY : ∀ y ∈ Y, 0 < inner ℝ u y ∧ 0 ≤ inner ℝ v y) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi) :
    Disjoint X (trn u v θ '' Y) := by
  rcases le_or_gt θ (Real.pi / 2) with h | h
  · exact quarter_disjoint hu hv huv hXY hX (fun y hy => ⟨(hY y hy).1.le, (hY y hy).2⟩) h0 h
  · rw [Set.disjoint_left]
    rintro _ hx ⟨y, hy, rfl⟩
    obtain ⟨hx1, -⟩ := hX _ hx
    obtain ⟨hy1, hy2⟩ := hY y hy
    rw [inner_u hu huv] at hx1
    have hc : Real.cos θ < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [Real.pi_pos])
    have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
    nlinarith [mul_pos (neg_pos.2 hc) hy1, mul_nonneg hs hy2]
end Turn
namespace World
open Set Motion
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
abbrev Jt (m : ℕ) := Bool ⊕ (Fin (m + 1) ⊕ Fin m)
abbrev Lk (m : ℕ) := Fin 4 ⊕ (Fin m ⊕ Fin m)
def emb (e z : F) (a : ℝ × ℝ) : F := a.1 • e + a.2 • z
def fst {m : ℕ} : Lk m → Option (Jt m)
  | .inl 0 => none
  | .inl 1 => some (.inl false)
  | .inl 2 => some (.inl true)
  | .inl 3 => none
  | .inr (.inl j) => some (.inr (.inl j.castSucc))
  | .inr (.inr j) => some (.inr (.inl j.succ))
def snd {m : ℕ} : Lk m → Jt m
  | .inl 0 => .inl false
  | .inl 1 => .inl true
  | .inl 2 => .inr (.inl (Fin.last m))
  | .inl 3 => .inr (.inl 0)
  | .inr (.inl j) => .inr (.inr j)
  | .inr (.inr j) => .inr (.inr j)
def kind {m : ℕ} : Lk m → Fin 6
  | .inl i => i.castLE (by omega)
  | .inr (.inl _) => 4
  | .inr (.inr _) => 5
structure Dat (F ι : Type*) (m : ℕ) where
  P : ι → Set F
  x : ι → F
  J : ι → Jt m → ℝ × ℝ
  c : ι → ℝ
  T : Set ℝ
  T₀ : Set ℝ
  o : Fin 6 → ℝ
variable {ι : Type*} {m : ℕ}
abbrev Bd (ι : Type*) (m : ℕ) := ι ⊕ ((ι × Jt m) ⊕ Unit)
def Dat.set (D : Dat F ι m) (e z : F) : Bd ι m → Set F
  | .inl i => D.P i
  | .inr (.inl a) => (fun τ : ℝ => emb e z (D.J a.1 a.2) + τ • e) '' D.T
  | .inr (.inr _) => (⋃ i, (fun τ : ℝ => (D.c i + τ) • e) '' D.T) ∪ (fun τ : ℝ => τ • e) '' D.T₀
def Dat.p1 (D : Dat F ι m) (e z : F) (k : ι × Lk m) : F :=
  match fst k.2 with
  | some j => emb e z (D.J k.1 j) + D.o (kind k.2) • e
  | none => if kind k.2 = 0 then D.x k.1 else (D.c k.1 + D.o (kind k.2)) • e
def Dat.b1 (k : ι × Lk m) : Bd ι m :=
  match fst k.2 with
  | some j => .inr (.inl (k.1, j))
  | none => if kind k.2 = 0 then .inl k.1 else .inr (.inr ())
def Dat.sys (D : Dat F ι m) (e z : F) : Sys F (Bd ι m) (ι × Lk m) Empty where
  P := D.set e z
  x := D.p1 e z
  y := fun k => emb e z (D.J k.1 (snd k.2)) + D.o (kind k.2) • e
  a := Dat.b1
  b := fun k => .inr (.inl (k.1, snd k.2))
  h := fun x => x.elim
  a' := fun x => x.elim
  b' := fun x => x.elim
def Dat.st (D : Dat F ι m) (e z : F) (σ : ι → F → F) (J : ι → Jt m → ℝ × ℝ) : Bd ι m → F → F
  | .inl i => σ i
  | .inr (.inl a) => fun y => y + (emb e z (J a.1 a.2) - emb e z (D.J a.1 a.2))
  | .inr (.inr _) => id
def Sep (T : Set ℝ) (a b : ℝ × ℝ) : Prop := ∀ τ ∈ T, ∀ τ' ∈ T, a.1 + τ = b.1 + τ' → a.2 ≠ b.2
lemma emb_inner_e {e z : F} (he : ‖e‖ = 1) (hez : inner ℝ e z = 0) (a : ℝ × ℝ) :
    inner ℝ e (emb e z a) = a.1 := by
  simp [emb, inner_add_right, inner_smul_right, hez, real_inner_self_eq_norm_sq, he]
lemma emb_inner_z {e z : F} (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) (a : ℝ × ℝ) :
    inner ℝ z (emb e z a) = a.2 := by
  have hze : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hez
  simp [emb, inner_add_right, inner_smul_right, hze, real_inner_self_eq_norm_sq, hz]
lemma emb_add (e z : F) (a : ℝ × ℝ) (τ : ℝ) : emb e z a + τ • e = emb e z (a.1 + τ, a.2) := by
  simp only [emb]; module
lemma emb_inj {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {a b : ℝ × ℝ}
    (h : emb e z a = emb e z b) : a = b :=
  Prod.ext (by rw [← emb_inner_e he hez a, h, emb_inner_e he hez])
    (by rw [← emb_inner_z hz hez a, h, emb_inner_z hz hez])
lemma emb_dist {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) (a b : ℝ × ℝ) :
    dist (emb e z a) (emb e z b) = Real.sqrt ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by
  rw [dist_eq_norm, show emb e z a - emb e z b = (a.1 - b.1) • e + (a.2 - b.2) • z by
    simp only [emb]; module, ← Real.sqrt_sq (norm_nonneg _), norm_add_sq_real]
  congr 1
  simp [norm_smul, he, hz, inner_smul_left, inner_smul_right, hez]
theorem Dat.good (D : Dat F ι m) {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0)
    (σ : ι → F → F) (J : ι → Jt m → ℝ × ℝ) (hσ : ∀ i, Isometry (σ i))
    (hdis : Pairwise fun i j => Disjoint (σ i '' D.P i) (σ j '' D.P j))
    (hJJ : Pairwise fun a b : ι × Jt m => Sep D.T (J a.1 a.2) (J b.1 b.2))
    (hJc : ∀ (a : ι × Jt m) (i : ι), Sep D.T (J a.1 a.2) (D.c i, 0))
    (hJh : ∀ (a : ι × Jt m), ∀ τ ∈ D.T, ∀ τ' ∈ D.T₀, (J a.1 a.2).1 + τ = τ' → (J a.1 a.2).2 ≠ 0)
    (hPJ : ∀ i, ∀ y ∈ D.P i, ∀ (a : ι × Jt m), ∀ τ ∈ D.T, σ i y ≠ emb e z ((J a.1 a.2).1 + τ, (J a.1 a.2).2))
    (hPc : ∀ i, ∀ y ∈ D.P i, ∀ r : ℝ, (∃ j, ∃ τ ∈ D.T, r = D.c j + τ) ∨ r ∈ D.T₀ → σ i y ≠ r • e)
    (hxp : ∀ i, dist (σ i (D.x i)) (emb e z ((J i (.inl false)).1 + D.o 0, (J i (.inl false)).2)) =
      dist (D.x i) (emb e z ((D.J i (.inl false)).1 + D.o 0, (D.J i (.inl false)).2)))
    (hl : ∀ i (l : Lk m) (j : Jt m), fst l = some j →
      ((J i j).1 - (J i (snd l)).1) ^ 2 + ((J i j).2 - (J i (snd l)).2) ^ 2 =
      ((D.J i j).1 - (D.J i (snd l)).1) ^ 2 + ((D.J i j).2 - (D.J i (snd l)).2) ^ 2)
    (hh : ∀ i, (D.c i - (J i (.inr (.inl 0))).1) ^ 2 + (J i (.inr (.inl 0))).2 ^ 2 =
      (D.c i - (D.J i (.inr (.inl 0))).1) ^ 2 + (D.J i (.inr (.inl 0))).2 ^ 2) :
    Good (D.sys e z) (D.st e z σ J) := by
  have hmv : ∀ (i : ι) (j : Jt m) (τ : ℝ), emb e z (D.J i j) + τ • e + (emb e z (J i j) - emb e z (D.J i j)) =
      emb e z ((J i j).1 + τ, (J i j).2) := fun i j τ => by simp only [emb]; module
  have hline : ∀ r : ℝ, r • e = emb e z (r, 0) := fun r => by simp [emb]
  have hS : ∀ a : ι × Jt m, D.st e z σ J (.inr (.inl a)) '' D.set e z (.inr (.inl a)) =
      (fun τ : ℝ => emb e z ((J a.1 a.2).1 + τ, (J a.1 a.2).2)) '' D.T := fun a => by
    simp only [Dat.st, Dat.set, image_image, hmv]
  have hK : D.st e z σ J (.inr (.inr ())) '' D.set e z (.inr (.inr ())) = D.set e z (.inr (.inr ())) := by
    simp only [Dat.st, image_id]
  have d1 : ∀ i a, Disjoint (σ i '' D.P i) (D.st e z σ J (.inr (.inl a)) '' D.set e z (.inr (.inl a))) := by
    intro i a
    rw [hS, Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ ⟨τ, hτ, h⟩
    exact hPJ i y hy a τ hτ h.symm
  have d2 : ∀ i, Disjoint (σ i '' D.P i) (D.set e z (.inr (.inr ()))) := by
    intro i
    rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ (h | ⟨τ, hτ, h⟩)
    · obtain ⟨j, τ, hτ, h⟩ := mem_iUnion.1 h
      exact hPc i y hy _ (Or.inl ⟨j, τ, hτ, rfl⟩) h.symm
    · exact hPc i y hy _ (Or.inr hτ) h.symm
  have d3 : ∀ a, Disjoint (D.st e z σ J (.inr (.inl a)) '' D.set e z (.inr (.inl a)))
      (D.set e z (.inr (.inr ()))) := by
    intro a
    rw [hS, Set.disjoint_left]
    rintro _ ⟨τ, hτ, rfl⟩ (h | ⟨τ', hτ', h⟩)
    · obtain ⟨j, τ', hτ', h⟩ := mem_iUnion.1 h
      have h2 := emb_inj he hz hez ((hline _).symm.trans h)
      rw [Prod.mk.injEq] at h2
      exact hJc a j τ hτ τ' hτ' h2.1.symm h2.2.symm
    · have h2 := emb_inj he hz hez ((hline _).symm.trans h)
      rw [Prod.mk.injEq] at h2
      exact hJh a τ hτ τ' hτ' h2.1.symm h2.2.symm
  refine ⟨?_, ?_, ?_, fun x => x.elim⟩
  · rintro (i | a | _)
    · exact hσ i
    · exact (IsometryEquiv.addRight _).isometry
    · exact isometry_id
  · rintro (i | a | ⟨⟩) (j | b | ⟨⟩) hij
    · exact hdis fun h => hij (by rw [h])
    · exact d1 i b
    · change Disjoint _ (D.st e z σ J (.inr (.inr ())) '' D.set e z (.inr (.inr ())))
      rw [hK]; exact d2 i
    · exact (d1 j a).symm
    · change Disjoint (D.st e z σ J (.inr (.inl a)) '' D.set e z (.inr (.inl a)))
        (D.st e z σ J (.inr (.inl b)) '' D.set e z (.inr (.inl b)))
      rw [hS, hS, Set.disjoint_left]
      rintro _ ⟨τ, hτ, rfl⟩ ⟨τ', hτ', h⟩
      have h2 := emb_inj he hz hez h
      rw [Prod.mk.injEq] at h2
      exact hJJ (fun h => hij (by rw [h])) τ hτ τ' hτ' h2.1.symm h2.2.symm
    · change Disjoint _ (D.st e z σ J (.inr (.inr ())) '' D.set e z (.inr (.inr ())))
      rw [hK]; exact d3 a
    · change Disjoint (D.st e z σ J (.inr (.inr ())) '' D.set e z (.inr (.inr ()))) _
      rw [hK]; exact (d2 j).symm
    · change Disjoint (D.st e z σ J (.inr (.inr ())) '' D.set e z (.inr (.inr ()))) _
      rw [hK]; exact (d3 b).symm
    · exact absurd rfl hij
  · have key : ∀ (i : ι) (l : Lk m) (j : Jt m), fst l = some j → ∀ τ : ℝ,
        dist (emb e z ((J i j).1 + τ, (J i j).2)) (emb e z ((J i (snd l)).1 + τ, (J i (snd l)).2)) =
        dist (emb e z ((D.J i j).1 + τ, (D.J i j).2)) (emb e z ((D.J i (snd l)).1 + τ, (D.J i (snd l)).2)) := by
      intro i l j hlj τ
      rw [emb_dist he hz hez, emb_dist he hz hez]
      simp only [add_sub_add_right_eq_sub]
      rw [hl i l j hlj]
    rintro ⟨i, l⟩
    have hy : D.st e z σ J ((D.sys e z).b (i, l)) ((D.sys e z).y (i, l)) =
        emb e z ((J i (snd l)).1 + D.o (kind l), (J i (snd l)).2) := hmv i (snd l) _
    have hy0 : (D.sys e z).y (i, l) = emb e z ((D.J i (snd l)).1 + D.o (kind l), (D.J i (snd l)).2) :=
      emb_add e z _ _
    rw [hy, hy0]
    rcases l with l | l | l
    · fin_cases l
      · exact hxp i
      · have := key i (.inl 1) (.inl false) rfl (D.o 1)
        rw [← hmv, ← emb_add e z (D.J i (.inl false))] at this
        exact this
      · have := key i (.inl 2) (.inl true) rfl (D.o 2)
        rw [← hmv, ← emb_add e z (D.J i (.inl true))] at this
        exact this
      · change dist ((D.c i + D.o 3) • e) (emb e z ((J i (.inr (.inl 0))).1 + D.o 3, (J i (.inr (.inl 0))).2)) =
          dist ((D.c i + D.o 3) • e) (emb e z ((D.J i (.inr (.inl 0))).1 + D.o 3, (D.J i (.inr (.inl 0))).2))
        rw [hline, emb_dist he hz hez, emb_dist he hz hez]
        simp only [add_sub_add_right_eq_sub, zero_sub, neg_sq]
        rw [hh i]
    · have := key i (.inr (.inl l)) _ rfl (D.o 4)
      rw [← hmv, ← emb_add e z (D.J i (.inr (.inl l.castSucc)))] at this
      exact this
    · have := key i (.inr (.inr l)) _ rfl (D.o 5)
      rw [← hmv, ← emb_add e z (D.J i (.inr (.inl l.succ)))] at this
      exact this
end World
namespace Chain
open Filter Topology
noncomputable def sq (a b : ℝ × ℝ) : ℝ := (a.1-b.1)^2 + (a.2-b.2)^2
noncomputable def gX (ρ b Y : ℝ) : ℝ := (Y^2 + ρ^2 - (ρ-b)^2) / (2*Y)
noncomputable def gZ (ρ b Y : ℝ) : ℝ := Real.sqrt (ρ^2 - gX ρ b Y ^2)
noncomputable def elb (κ₁ κ₂ : ℝ) (c h : ℝ) : ℝ × ℝ :=
  let d := c^2+h^2
  let t := (d + κ₁^2 - κ₂^2)/(2*d)
  let s := Real.sqrt (κ₁^2/d - t^2)
  (t*c - s*h, t*h + s*c)
abbrev Jt (m : ℕ) := Bool ⊕ (Fin (m+1) ⊕ Fin m)
noncomputable def jpos (m : ℕ) (b ρ κ₁ κ₂ : ℝ) (a : ℝ × ℝ) (Λ c h : ℝ) : Jt m → ℝ × ℝ
  | Sum.inl false => (a.1 + Λ + c, a.2 + h)
  | Sum.inl true => (a.1 + Λ, a.2) + elb κ₁ κ₂ c h
  | Sum.inr (Sum.inl j) => (a.1 + ((j : ℕ) : ℝ)*Λ/m, a.2)
  | Sum.inr (Sum.inr j) =>
      (a.1 + ((j : ℕ) : ℝ)*Λ/m, a.2) + (gX ρ b (Λ/m), gZ ρ b (Λ/m))
theorem rho_sub_gX {ρ b Y : ℝ} (hY : Y ≠ 0) :
    ρ - gX ρ b Y = (Y-b)*(2*ρ-b-Y)/(2*Y) := by
  unfold gX; field_simp; ring
theorem rho_add_gX {ρ b Y : ℝ} (hY : Y ≠ 0) :
    ρ + gX ρ b Y = (Y+b)*(2*ρ-b+Y)/(2*Y) := by
  unfold gX; field_simp; ring
theorem gX_nonneg {ρ b Y : ℝ} (hb : 0 < b) (hρ : b < ρ) (hY : b ≤ Y) : 0 ≤ gX ρ b Y := by
  have hY0 : 0 < Y := lt_of_lt_of_le hb hY
  unfold gX
  apply div_nonneg _ (by linarith)
  nlinarith [sq_nonneg Y, mul_pos hb (sub_pos.mpr hρ)]
theorem gX_le_rho {ρ b Y : ℝ} (hb : 0 < b) (hY : b ≤ Y) (hY' : Y ≤ 2*ρ-b) : gX ρ b Y ≤ ρ := by
  have hY0 : 0 < Y := lt_of_lt_of_le hb hY
  have h := rho_sub_gX (ρ := ρ) (b := b) hY0.ne'
  have : 0 ≤ (Y-b)*(2*ρ-b-Y)/(2*Y) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  linarith
theorem gZ_arg_nonneg {ρ b Y : ℝ} (hb : 0 < b) (hρ : b < ρ) (hY : b ≤ Y) (hY' : Y ≤ 2*ρ-b) :
    0 ≤ ρ^2 - gX ρ b Y ^2 := by
  have h1 := gX_nonneg hb hρ hY
  have h2 := gX_le_rho hb hY hY'
  nlinarith
theorem gX_sq_add_gZ_sq {ρ b Y : ℝ} (hb : 0 < b) (hρ : b < ρ) (hY : b ≤ Y) (hY' : Y ≤ 2*ρ-b) :
    gX ρ b Y ^2 + gZ ρ b Y ^2 = ρ^2 := by
  have h : gZ ρ b Y ^2 = ρ^2 - gX ρ b Y ^2 := Real.sq_sqrt (gZ_arg_nonneg hb hρ hY hY')
  linarith
theorem gX_sub_sq_add_gZ_sq {ρ b Y : ℝ} (hb : 0 < b) (hρ : b < ρ) (hY : b ≤ Y)
    (hY' : Y ≤ 2*ρ-b) : (gX ρ b Y - Y)^2 + gZ ρ b Y ^2 = (ρ-b)^2 := by
  have h := gX_sq_add_gZ_sq hb hρ hY hY'
  have hY0 : 0 < Y := lt_of_lt_of_le hb hY
  have h2 : gX ρ b Y * (2*Y) = Y^2 + ρ^2 - (ρ-b)^2 := by
    unfold gX; exact div_mul_cancel₀ _ (by positivity)
  linear_combination h - h2
theorem elb_arg {κ₁ κ₂ d : ℝ} (hd : d ≠ 0) :
    κ₁^2/d - ((d+κ₁^2-κ₂^2)/(2*d))^2 = ((d-(κ₁-κ₂)^2)*((κ₁+κ₂)^2-d))/(4*d^2) := by
  field_simp; ring
theorem elb_arg_nonneg {κ₁ κ₂ d : ℝ} (hd : 0 < d) (h1 : (κ₁-κ₂)^2 ≤ d) (h2 : d ≤ (κ₁+κ₂)^2) :
    0 ≤ κ₁^2/d - ((d+κ₁^2-κ₂^2)/(2*d))^2 := by
  rw [elb_arg hd.ne']
  exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
theorem elb_sq_zero {κ₁ κ₂ c h : ℝ} (hκ' : κ₂ < κ₁)
    (h1 : (κ₁-κ₂)^2 ≤ c^2+h^2) (h2 : c^2+h^2 ≤ (κ₁+κ₂)^2) :
    sq (elb κ₁ κ₂ c h) 0 = κ₁^2 := by
  have hd : 0 < c^2+h^2 := lt_of_lt_of_le (by have := sub_pos.mpr hκ'; positivity) h1
  have hs := Real.sq_sqrt (elb_arg_nonneg hd h1 h2)
  have h3 : κ₁^2/(c^2+h^2)*(c^2+h^2) = κ₁^2 := div_mul_cancel₀ _ hd.ne'
  simp only [sq, elb, Prod.fst_zero, Prod.snd_zero, sub_zero]
  linear_combination (c^2+h^2)*hs + h3
theorem elb_sq_end {κ₁ κ₂ c h : ℝ} (hκ' : κ₂ < κ₁)
    (h1 : (κ₁-κ₂)^2 ≤ c^2+h^2) (h2 : c^2+h^2 ≤ (κ₁+κ₂)^2) :
    sq (elb κ₁ κ₂ c h) (c, h) = κ₂^2 := by
  have hd : 0 < c^2+h^2 := lt_of_lt_of_le (by have := sub_pos.mpr hκ'; positivity) h1
  have hs := Real.sq_sqrt (elb_arg_nonneg hd h1 h2)
  have h3 : κ₁^2/(c^2+h^2)*(c^2+h^2) = κ₁^2 := div_mul_cancel₀ _ hd.ne'
  have h4 : (c^2+h^2+κ₁^2-κ₂^2)/(2*(c^2+h^2))*(2*(c^2+h^2)) = c^2+h^2+κ₁^2-κ₂^2 :=
    div_mul_cancel₀ _ (by positivity)
  simp only [sq, elb]
  linear_combination (c^2+h^2)*hs + h3 - h4
section dist
variable {m : ℕ} {b ρ κ₁ κ₂ Λ c h : ℝ} {a : ℝ × ℝ}
theorem jpos_p_w (hκ' : κ₂ < κ₁)
    (h1 : (κ₁-κ₂)^2 ≤ c^2+h^2) (h2 : c^2+h^2 ≤ (κ₁+κ₂)^2) :
    sq (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inl false)) (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inl true))
      = κ₂^2 := by
  have := elb_sq_end hκ' h1 h2
  simp only [sq] at this
  simp only [jpos, sq, Prod.fst_add, Prod.snd_add]
  linear_combination this
theorem jpos_w_q (hm : 0 < m) (hκ' : κ₂ < κ₁)
    (h1 : (κ₁-κ₂)^2 ≤ c^2+h^2) (h2 : c^2+h^2 ≤ (κ₁+κ₂)^2) :
    sq (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inl true))
      (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inr (Sum.inl (Fin.last m)))) = κ₁^2 := by
  have h3 := elb_sq_zero hκ' h1 h2
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h4 : (m : ℝ)*Λ/m = Λ := by field_simp
  simp only [sq, Prod.fst_zero, Prod.snd_zero, sub_zero] at h3
  simp only [jpos, sq, Prod.fst_add, Prod.snd_add, Fin.val_last, h4]
  linear_combination h3
theorem jpos_e_g (hb : 0 < b) (hρ : b < ρ) (hY : b ≤ Λ/m) (hY' : Λ/m ≤ 2*ρ-b) (j : Fin m) :
    sq (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inr (Sum.inl j.castSucc)))
      (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inr (Sum.inr j))) = ρ^2 := by
  have h3 := gX_sq_add_gZ_sq hb hρ hY hY'
  simp only [jpos, sq, Prod.fst_add, Prod.snd_add, Fin.val_castSucc]
  linear_combination h3
theorem jpos_g_e (hb : 0 < b) (hρ : b < ρ) (hY : b ≤ Λ/m) (hY' : Λ/m ≤ 2*ρ-b) (j : Fin m) :
    sq (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inr (Sum.inr j)))
      (jpos m b ρ κ₁ κ₂ a Λ c h (Sum.inr (Sum.inl j.succ))) = (ρ-b)^2 := by
  have h3 := gX_sub_sq_add_gZ_sq hb hρ hY hY'
  have h4 : (((j : ℕ) + 1 : ℕ) : ℝ)*Λ/m = (j : ℕ)*Λ/m + Λ/m := by push_cast; ring
  simp only [jpos, sq, Prod.fst_add, Prod.snd_add, Fin.val_succ, h4]
  linear_combination h3
end dist
theorem elb_continuousAt {κ₁ κ₂ : ℝ} {q₀ : ℝ × ℝ} (h : q₀.1^2+q₀.2^2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ => elb κ₁ κ₂ q.1 q.2) q₀ := by
  have hd : ContinuousAt (fun q : ℝ × ℝ => q.1^2+q.2^2) q₀ := by fun_prop
  have ht : ContinuousAt
      (fun q : ℝ × ℝ => (q.1^2+q.2^2+κ₁^2-κ₂^2)/(2*(q.1^2+q.2^2))) q₀ :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_ne_zero h)
  have hs : ContinuousAt (fun q : ℝ × ℝ =>
      Real.sqrt (κ₁^2/(q.1^2+q.2^2) - ((q.1^2+q.2^2+κ₁^2-κ₂^2)/(2*(q.1^2+q.2^2)))^2)) q₀ :=
    ((continuousAt_const.div hd h).sub (ht.pow 2)).sqrt
  exact ((ht.mul continuousAt_fst).sub (hs.mul continuousAt_snd)).prodMk
    ((ht.mul continuousAt_snd).add (hs.mul continuousAt_fst))
theorem gX_continuousAt {ρ b Y : ℝ} (hY : Y ≠ 0) : ContinuousAt (gX ρ b) Y := by
  unfold gX
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (mul_ne_zero two_ne_zero hY)
theorem gZ_continuousAt {ρ b Y : ℝ} (hY : Y ≠ 0) : ContinuousAt (gZ ρ b) Y := by
  unfold gZ
  exact (continuousAt_const.sub ((gX_continuousAt hY).pow 2)).sqrt
theorem jpos_continuousAt {m : ℕ} {b ρ κ₁ κ₂ : ℝ} (hm : 0 < m) {q₀ : (ℝ × ℝ) × ℝ × ℝ × ℝ}
    (hΛ : q₀.2.1 ≠ 0) (hd : q₀.2.2.1^2 + q₀.2.2.2^2 ≠ 0) (k : Jt m) :
    ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      jpos m b ρ κ₁ κ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 k) q₀ := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hY : q₀.2.1/(m : ℝ) ≠ 0 := div_ne_zero hΛ hm'
  have hL : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => q.2.1/(m : ℝ)) q₀ := by fun_prop
  rcases k with (_|_)|(j|j)
  · change ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (q.1.1 + q.2.1 + q.2.2.1, q.1.2 + q.2.2.2)) q₀
    fun_prop
  · change ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (q.1.1 + q.2.1, q.1.2) + elb κ₁ κ₂ q.2.2.1 q.2.2.2) q₀
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => (q.2.2.1, q.2.2.2)) q₀ := by fun_prop
    have h2 : ContinuousAt (fun q : ℝ × ℝ => elb κ₁ κ₂ q.1 q.2) (q₀.2.2.1, q₀.2.2.2) :=
      elb_continuousAt hd
    have h3 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => (q.1.1 + q.2.1, q.1.2)) q₀ := by
      fun_prop
    exact h3.add (ContinuousAt.comp (g := fun q : ℝ × ℝ => elb κ₁ κ₂ q.1 q.2) h2 h1)
  · change ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (q.1.1 + ((j : ℕ) : ℝ)*q.2.1/m, q.1.2)) q₀
    fun_prop
  · change ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
      (q.1.1 + ((j : ℕ) : ℝ)*q.2.1/m, q.1.2) + (gX ρ b (q.2.1/m), gZ ρ b (q.2.1/m))) q₀
    have h1 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => gX ρ b (q.2.1/m)) q₀ :=
      ContinuousAt.comp (g := gX ρ b) (gX_continuousAt hY) hL
    have h2 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => gZ ρ b (q.2.1/m)) q₀ :=
      ContinuousAt.comp (g := gZ ρ b) (gZ_continuousAt hY) hL
    have h3 : ContinuousAt (fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ =>
        (q.1.1 + ((j : ℕ) : ℝ)*q.2.1/m, q.1.2)) q₀ := by fun_prop
    exact h3.add (h1.prodMk h2)
theorem gZ_arg_eq {ρ b Y : ℝ} (hY : Y ≠ 0) :
    ρ^2 - gX ρ b Y ^2 = (Y^2-b^2)*((2*ρ-b)^2-Y^2)/(4*Y^2) := by
  have h1 := rho_sub_gX (ρ := ρ) (b := b) hY
  have h2 := rho_add_gX (ρ := ρ) (b := b) hY
  have h3 : ρ^2 - gX ρ b Y ^2 = (ρ - gX ρ b Y)*(ρ + gX ρ b Y) := by ring
  rw [h3, h1, h2]; field_simp; ring
theorem gZ_nonneg (ρ b Y : ℝ) : 0 ≤ gZ ρ b Y := Real.sqrt_nonneg _
theorem gZ_pos {ρ b Y : ℝ} (hb : 0 < b) (hY : b < Y) (hY' : Y < 2*ρ-b) : 0 < gZ ρ b Y := by
  have hY0 : 0 < Y := hb.trans hY
  apply Real.sqrt_pos.mpr
  rw [gZ_arg_eq hY0.ne']
  have h1 : 0 < Y^2-b^2 := by nlinarith
  have h2 : 0 < (2*ρ-b)^2-Y^2 := by nlinarith
  positivity
theorem gZ_lt_gZ {ρ ρ' b Y : ℝ} (hb : 0 < b) (hY : b < Y) (hY' : Y ≤ 2*ρ-b) (h : ρ < ρ') :
    gZ ρ b Y < gZ ρ' b Y := by
  have hY0 : 0 < Y := hb.trans hY
  have h1 : 0 < Y^2-b^2 := by nlinarith
  have h2 : 0 ≤ (2*ρ-b)^2-Y^2 := by nlinarith
  have h3 : (2*ρ-b)^2 < (2*ρ'-b)^2 := by nlinarith
  apply Real.sqrt_lt_sqrt
  · rw [gZ_arg_eq hY0.ne']; positivity
  · rw [gZ_arg_eq hY0.ne', gZ_arg_eq hY0.ne']
    apply div_lt_div_of_pos_right _ (by positivity)
    exact mul_lt_mul_of_pos_left (by linarith) h1
noncomputable def exF (r N zz σ u : ℝ) : ℝ :=
  σ*(Real.sqrt (r^2-N+2*zz*u-u^2) - Real.sqrt (r^2-N))
noncomputable def exC (D₀ ϱ : ℝ) (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  D₀ + f (θ^3) - ϱ*(1-Real.cos θ)
noncomputable def exH (ϱ θ : ℝ) : ℝ := θ^3 - ϱ*Real.sin θ
theorem exF_zero (r N zz σ : ℝ) : exF r N zz σ 0 = 0 := by simp [exF]
theorem exF_continuous (r N zz σ : ℝ) : Continuous (exF r N zz σ) := by
  unfold exF; fun_prop
theorem exC_zero (D₀ ϱ r N zz σ : ℝ) : exC D₀ ϱ (exF r N zz σ) 0 = D₀ := by
  simp [exC, exF_zero]
theorem exH_zero (ϱ : ℝ) : exH ϱ 0 = 0 := by simp [exH]
theorem exC_continuous (D₀ ϱ r N zz σ : ℝ) : Continuous (exC D₀ ϱ (exF r N zz σ)) := by
  have h : Continuous (fun θ : ℝ => exF r N zz σ (θ^3)) :=
    (exF_continuous r N zz σ).comp (continuous_pow 3)
  unfold exC
  fun_prop
theorem exH_continuous (ϱ : ℝ) : Continuous (exH ϱ) := by unfold exH; fun_prop
theorem tendsto_id0 : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
theorem exF_lim {r N zz σ : ℝ} (hN : N < r^2) :
    Tendsto (fun θ : ℝ => exF r N zz σ (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0) := by
  have hA : 0 < r^2-N := by linarith
  have hA' := Real.sqrt_pos.mpr hA
  have hg : Tendsto (fun θ : ℝ => σ*(θ*(2*zz-θ^3)) /
      (Real.sqrt (r^2-N+2*zz*θ^3-(θ^3)^2) + Real.sqrt (r^2-N))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun θ : ℝ => σ*(θ*(2*zz-θ^3)) /
        (Real.sqrt (r^2-N+2*zz*θ^3-(θ^3)^2) + Real.sqrt (r^2-N))) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop)
        (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hA').ne'
    have h2 := h1.tendsto
    simp only [zero_mul, mul_zero, zero_div] at h2
    exact tendsto_nhdsWithin_of_tendsto_nhds h2
  have hev : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < r^2-N+2*zz*θ^3-(θ^3)^2 := by
    have h1 : Continuous (fun θ : ℝ => r^2-N+2*zz*θ^3-(θ^3)^2) := by fun_prop
    have h2 : (0 : ℝ) < r^2-N+2*zz*0^3-(0^3)^2 := by simpa using hA
    exact (tendsto_nhdsWithin_of_tendsto_nhds (h1.tendsto 0)).eventually (lt_mem_nhds h2)
  refine hg.congr' ?_
  filter_upwards [hev, self_mem_nhdsWithin] with θ h1 h2
  have h2' : (0 : ℝ) < θ := h2
  have hB := Real.sq_sqrt h1.le
  have hC := Real.sq_sqrt hA.le
  have hB' := Real.sqrt_nonneg (r^2-N+2*zz*θ^3-(θ^3)^2)
  unfold exF
  rw [div_eq_div_iff (add_pos_of_nonneg_of_pos hB' hA').ne' (pow_ne_zero 2 h2'.ne')]
  linear_combination σ*hC - σ*hB
theorem tendsto_sin_div : Tendsto (fun θ : ℝ => Real.sin θ/θ) (𝓝[>] 0) (𝓝 1) := by
  have h := (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  simpa [div_eq_inv_mul] using h
theorem tendsto_cos_div :
    Tendsto (fun θ : ℝ => (1-Real.cos θ)/θ^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have hcos : Tendsto (fun θ : ℝ => 1 + Real.cos θ) (𝓝[>] 0) (𝓝 2) := by
    have h : Tendsto (fun θ : ℝ => 1 + Real.cos θ) (𝓝 0) (𝓝 (1 + Real.cos 0)) :=
      (continuous_const.add Real.continuous_cos).tendsto 0
    have e : (2 : ℝ) = 1 + Real.cos 0 := by rw [Real.cos_zero]; norm_num
    rw [e]
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  have h1 : Tendsto (fun θ : ℝ => (Real.sin θ/θ)^2/(1 + Real.cos θ)) (𝓝[>] 0) (𝓝 (1^2/2)) :=
    (tendsto_sin_div.pow 2).div hcos two_ne_zero
  have h2 : (1:ℝ)^2/2 = 1/2 := by norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hcos.eventually (lt_mem_nhds (show (0:ℝ) < 2 by norm_num)),
    self_mem_nhdsWithin] with θ h3 h4
  have h4' : θ^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h4)
  rw [div_pow, div_div, div_eq_div_iff (mul_ne_zero h4' h3.ne') h4']
  linear_combination θ^2 * Real.sin_sq_add_cos_sq θ
section exit
variable {κ₁ κ₂ ϱ D₀ D₁ : ℝ} {f : ℝ → ℝ}
theorem exC_sub_div (hf : Tendsto (fun θ : ℝ => f (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ => (exC D₀ ϱ f θ - D₀)/θ^2) (𝓝[>] 0) (𝓝 (-(ϱ/2))) := by
  have h := hf.sub (tendsto_cos_div.const_mul ϱ)
  have e : (0:ℝ) - ϱ*(1/2) = -(ϱ/2) := by ring
  rw [e] at h
  refine h.congr (fun θ => ?_)
  unfold exC; ring
theorem exH_div : Tendsto (fun θ => exH ϱ θ/θ) (𝓝[>] 0) (𝓝 (-ϱ)) := by
  have h := (tendsto_id0.pow 2).sub (tendsto_sin_div.const_mul ϱ)
  have e : (0:ℝ)^2 - ϱ*1 = -ϱ := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ ≠ 0 := ne_of_gt hθ
  unfold exH
  rw [eq_div_iff hθ', sub_mul, mul_assoc, div_mul_cancel₀ _ hθ']
  ring
theorem exC_tendsto (hf : Tendsto (fun θ : ℝ => f (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ => exC D₀ ϱ f θ) (𝓝[>] 0) (𝓝 D₀) := by
  have h := ((exC_sub_div (D₀ := D₀) (ϱ := ϱ) hf).mul (tendsto_id0.pow 2)).add_const D₀
  have e : -(ϱ/2)*(0:ℝ)^2 + D₀ = D₀ := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have hθ' : θ^2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hθ)
  rw [div_mul_cancel₀ _ hθ']
  ring
theorem exH_tendsto : Tendsto (fun θ => exH ϱ θ) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) ((exH_continuous ϱ).tendsto 0)
  rwa [exH_zero] at h
theorem exG_tendsto (hf : Tendsto (fun θ : ℝ => f (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ => (exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 - D₀^2)/θ^2) (𝓝[>] 0)
      (𝓝 (ϱ*(ϱ-D₀))) := by
  have h := ((exC_sub_div (D₀ := D₀) (ϱ := ϱ) hf).mul
    ((exC_tendsto (D₀ := D₀) (ϱ := ϱ) hf).add_const D₀)).add ((exH_div (ϱ := ϱ)).pow 2)
  have e : -(ϱ/2)*(D₀+D₀) + (-ϱ)^2 = ϱ*(ϱ-D₀) := by ring
  rw [e] at h
  refine h.congr (fun θ => ?_)
  ring
theorem exD_tendsto (hf : Tendsto (fun θ : ℝ => f (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun θ => exC D₀ ϱ f θ ^2 + exH ϱ θ ^2) (𝓝[>] 0) (𝓝 (D₀^2)) := by
  have h := ((exC_tendsto (D₀ := D₀) (ϱ := ϱ) hf).pow 2).add ((exH_tendsto (ϱ := ϱ)).pow 2)
  have e : D₀^2 + (0:ℝ)^2 = D₀^2 := by ring
  rwa [e] at h
theorem exS_tendsto (hf : Tendsto (fun θ : ℝ => f (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0)) (hD₀ : 0 < D₀)
    (hK : ∀ d : ℝ, (d-(κ₁-κ₂)^2)*((κ₁+κ₂)^2-d) = (d-D₀^2)*(D₁^2-d)) :
    Tendsto (fun θ => Real.sqrt (κ₁^2/(exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)
        - ((exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 + κ₁^2 - κ₂^2)
          /(2*(exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)))^2)/θ) (𝓝[>] 0)
      (𝓝 (Real.sqrt (ϱ*(ϱ-D₀)*(D₁^2-D₀^2)/(4*(D₀^2)^2)))) := by
  have hD := exD_tendsto (D₀ := D₀) (ϱ := ϱ) hf
  have h : Tendsto (fun θ => Real.sqrt ((exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 - D₀^2)/θ^2
      * (D₁^2 - (exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)) / (4*(exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)^2)))
      (𝓝[>] 0) (𝓝 (Real.sqrt (ϱ*(ϱ-D₀)*(D₁^2-D₀^2)/(4*(D₀^2)^2)))) :=
    (((exG_tendsto hf).mul (hD.const_sub (D₁^2))).div ((hD.pow 2).const_mul 4)
      (by positivity)).sqrt
  refine h.congr' ?_
  filter_upwards [hD.eventually (lt_mem_nhds (show 0 < D₀^2 by positivity)),
    self_mem_nhdsWithin] with θ h1 h2
  have h2' : (0:ℝ) < θ := h2
  rw [elb_arg h1.ne', hK]
  have e : (exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 - D₀^2)/θ^2
      * (D₁^2 - (exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)) / (4*(exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)^2)
      = (exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 - D₀^2)
      * (D₁^2 - (exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)) / (4*(exC D₀ ϱ f θ ^2 + exH ϱ θ ^2)^2)
      / θ^2 := by ring
  rw [e, Real.sqrt_div' _ (sq_nonneg θ), Real.sqrt_sq h2'.le]
theorem exHeight_tendsto (hf : Tendsto (fun θ : ℝ => f (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0))
    (hD₀ : 0 < D₀)
    (hK : ∀ d : ℝ, (d-(κ₁-κ₂)^2)*((κ₁+κ₂)^2-d) = (d-D₀^2)*(D₁^2-d)) :
    Tendsto (fun θ => (ϱ*Real.sin θ + (elb κ₁ κ₂ (exC D₀ ϱ f θ) (exH ϱ θ)).2)/θ) (𝓝[>] 0)
      (𝓝 (ϱ*1 + (D₀^2+κ₁^2-κ₂^2)/(2*D₀^2)*(-ϱ)
        + Real.sqrt (ϱ*(ϱ-D₀)*(D₁^2-D₀^2)/(4*(D₀^2)^2))*D₀)) := by
  have hD := exD_tendsto (D₀ := D₀) (ϱ := ϱ) hf
  have ht : Tendsto (fun θ => (exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 + κ₁^2 - κ₂^2)
      /(2*(exC D₀ ϱ f θ ^2 + exH ϱ θ ^2))) (𝓝[>] 0) (𝓝 ((D₀^2+κ₁^2-κ₂^2)/(2*D₀^2))) :=
    ((hD.add_const (κ₁^2)).sub_const (κ₂^2)).div (hD.const_mul 2) (by positivity)
  have h := ((tendsto_sin_div.const_mul ϱ).add (ht.mul (exH_div (ϱ := ϱ)))).add
    ((exS_tendsto (ϱ := ϱ) hf hD₀ hK).mul (exC_tendsto (D₀ := D₀) (ϱ := ϱ) hf))
  refine h.congr (fun θ => ?_)
  simp only [elb]
  ring
theorem exL_pos_stretched {X : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hϱ : 0 < ϱ) :
    0 < ϱ*1 + ((κ₁+κ₂)^2+κ₁^2-κ₂^2)/(2*(κ₁+κ₂)^2)*(-ϱ) + Real.sqrt X*(κ₁+κ₂) := by
  have e : ϱ*1 + ((κ₁+κ₂)^2+κ₁^2-κ₂^2)/(2*(κ₁+κ₂)^2)*(-ϱ) = ϱ*κ₂/(κ₁+κ₂) := by
    field_simp; ring
  rw [e]
  have := Real.sqrt_nonneg X
  positivity
theorem exL_pos_folded {E : ℝ} (hE : 0 < E) (hκ₂ : 0 < κ₂) (hϱ : E+κ₂ < ϱ) :
    0 < ϱ*1 + (E^2+(E+κ₂)^2-κ₂^2)/(2*E^2)*(-ϱ)
      + Real.sqrt (ϱ*(ϱ-E)*((E+κ₂+κ₂)^2-E^2)/(4*(E^2)^2))*E := by
  have hϱ0 : 0 < ϱ := by linarith
  have e : ϱ*1 + (E^2+(E+κ₂)^2-κ₂^2)/(2*E^2)*(-ϱ) = -(ϱ*κ₂/E^2*E) := by
    field_simp; ring
  have hs : ϱ*κ₂/E^2 < Real.sqrt (ϱ*(ϱ-E)*((E+κ₂+κ₂)^2-E^2)/(4*(E^2)^2)) := by
    apply Real.lt_sqrt_of_sq_lt
    have e2 : ϱ*(ϱ-E)*((E+κ₂+κ₂)^2-E^2)/(4*(E^2)^2) - (ϱ*κ₂/E^2)^2
        = ϱ*κ₂*E*(ϱ-(E+κ₂))/(E^2)^2 := by field_simp; ring
    have h3 : 0 < ϱ*κ₂*E*(ϱ-(E+κ₂))/(E^2)^2 := by
      have := sub_pos.mpr hϱ
      positivity
    linarith
  rw [e]
  have := mul_lt_mul_of_pos_right hs hE
  linarith
theorem exit_eventually (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁) (h1 : κ₁ < ϱ) (h2 : ϱ < κ₁+κ₂)
    (hD : D₀ = κ₁+κ₂ ∨ D₀ = κ₁-κ₂)
    (hf : Tendsto (fun θ : ℝ => f (θ^3)/θ^2) (𝓝[>] 0) (𝓝 0)) :
    ∀ᶠ θ in 𝓝[>] (0:ℝ), 0 < exC D₀ ϱ f θ ∧
      (κ₁-κ₂)^2 < exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 ∧
      exC D₀ ϱ f θ ^2 + exH ϱ θ ^2 < (κ₁+κ₂)^2 ∧
      0 < ϱ*Real.sin θ + (elb κ₁ κ₂ (exC D₀ ϱ f θ) (exH ϱ θ)).2 := by
  have hκ₁ : 0 < κ₁ := hκ.trans hκ'
  have hϱ : 0 < ϱ := hκ₁.trans h1
  have hD₀ : 0 < D₀ := by rcases hD with h | h <;> linarith
  have tC := exC_tendsto (D₀ := D₀) (ϱ := ϱ) hf
  have tG := exG_tendsto (D₀ := D₀) (ϱ := ϱ) hf
  have tD := exD_tendsto (D₀ := D₀) (ϱ := ϱ) hf
  have eC := tC.eventually (lt_mem_nhds hD₀)
  rcases hD with h | h
  · subst h
    have tL := exHeight_tendsto (κ₁ := κ₁) (κ₂ := κ₂) (D₁ := κ₁-κ₂) (ϱ := ϱ) hf hD₀
      (fun d => by ring)
    have eL := tL.eventually (lt_mem_nhds (exL_pos_stretched hκ₁ hκ hϱ))
    have eG := tG.eventually (gt_mem_nhds
      (show ϱ*(ϱ-(κ₁+κ₂)) < 0 from mul_neg_of_pos_of_neg hϱ (by linarith)))
    have eD := tD.eventually (lt_mem_nhds
      (show (κ₁-κ₂)^2 < (κ₁+κ₂)^2 by nlinarith [mul_pos hκ₁ hκ]))
    filter_upwards [eC, eL, eG, eD, self_mem_nhdsWithin] with θ a1 a2 a3 a4 a5
    have a5' : (0:ℝ) < θ := a5
    refine ⟨a1, a4, ?_, (div_pos_iff_of_pos_right a5').mp a2⟩
    have := lt_of_not_ge (fun hh => absurd a3 (not_lt.mpr (div_nonneg hh (sq_nonneg θ))))
    linarith
  · obtain rfl : κ₁ = D₀+κ₂ := by linarith
    have tL := exHeight_tendsto (κ₁ := D₀+κ₂) (κ₂ := κ₂) (D₁ := D₀+κ₂+κ₂) (ϱ := ϱ) hf hD₀
      (fun d => by ring)
    have eL := tL.eventually (lt_mem_nhds (exL_pos_folded hD₀ hκ h1))
    have eG := tG.eventually (lt_mem_nhds
      (show 0 < ϱ*(ϱ-D₀) from mul_pos hϱ (by linarith)))
    have eD := tD.eventually (gt_mem_nhds
      (show D₀^2 < (D₀+κ₂+κ₂)^2 by nlinarith))
    filter_upwards [eC, eL, eG, eD, self_mem_nhdsWithin] with θ a1 a2 a3 a4 a5
    have a5' : (0:ℝ) < θ := a5
    refine ⟨a1, ?_, a4, (div_pos_iff_of_pos_right a5').mp a2⟩
    have := (div_pos_iff_of_pos_right (show 0 < θ^2 by positivity)).mp a3
    rw [add_sub_cancel_right]
    linarith
theorem elb_flat (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁) (hD : D₀ = κ₁+κ₂ ∨ D₀ = κ₁-κ₂) :
    elb κ₁ κ₂ D₀ 0 = (κ₁, 0) := by
  have hD₀ : 0 < D₀ := by rcases hD with h | h <;> linarith
  have e0 : D₀^2 + κ₁^2 - κ₂^2 = 2*D₀*κ₁ := by rcases hD with h | h <;> (subst h; ring)
  have e1 : (D₀^2+0^2+κ₁^2-κ₂^2)/(2*(D₀^2+0^2)) = κ₁/D₀ := by
    rw [div_eq_div_iff (by positivity) hD₀.ne']
    linear_combination D₀*e0
  have e2 : κ₁^2/(D₀^2+0^2) - (κ₁/D₀)^2 = 0 := by
    rw [div_pow]; simp
  simp only [elb]
  rw [e1, e2]
  simp [hD₀.ne']
end exit
noncomputable def exPos (m : ℕ) (b ρ κ₁ κ₂ ϱ D₀ α : ℝ) (f : ℝ → ℝ) (φ : ℝ) (k : Jt m) :
    ℝ × ℝ :=
  jpos m b ρ κ₁ κ₂ (α + ϱ*(1-Real.cos φ), ϱ*Real.sin φ) (m*b) (exC D₀ ϱ f φ) (exH ϱ φ) k
theorem exPos_zero {m : ℕ} {b ρ κ₁ κ₂ ϱ D₀ α r N zz σ : ℝ} (k : Jt m) :
    exPos m b ρ κ₁ κ₂ ϱ D₀ α (exF r N zz σ) 0 k = jpos m b ρ κ₁ κ₂ (α, 0) (m*b) D₀ 0 k := by
  simp [exPos, exC_zero, exH_zero]
theorem exPos_continuousAt {m : ℕ} {b ρ κ₁ κ₂ ϱ D₀ α r N zz σ φ : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hc : 0 < exC D₀ ϱ (exF r N zz σ) φ) (k : Jt m) :
    ContinuousAt (fun φ => exPos m b ρ κ₁ κ₂ ϱ D₀ α (exF r N zz σ) φ k) φ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h1 : ContinuousAt (fun φ : ℝ => (((α + ϱ*(1-Real.cos φ), ϱ*Real.sin φ) : ℝ × ℝ),
      (m*b : ℝ), exC D₀ ϱ (exF r N zz σ) φ, exH ϱ φ)) φ := by
    have h2 : ContinuousAt (fun φ : ℝ => ((α + ϱ*(1-Real.cos φ), ϱ*Real.sin φ) : ℝ × ℝ)) φ := by
      fun_prop
    exact h2.prodMk (continuousAt_const.prodMk
      ((exC_continuous D₀ ϱ r N zz σ).continuousAt.prodMk (exH_continuous ϱ).continuousAt))
  exact ContinuousAt.comp
    (f := fun φ : ℝ => (((α + ϱ*(1-Real.cos φ), ϱ*Real.sin φ) : ℝ × ℝ),
      (m*b : ℝ), exC D₀ ϱ (exF r N zz σ) φ, exH ϱ φ))
    (g := fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => jpos m b ρ κ₁ κ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 k)
    (jpos_continuousAt hm (q₀ := (((α + ϱ*(1-Real.cos φ), ϱ*Real.sin φ) : ℝ × ℝ),
      (m*b : ℝ), exC D₀ ϱ (exF r N zz σ) φ, exH ϱ φ)) (mul_pos hm' hb).ne'
      (by positivity) k) h1
theorem exPos_height_pos {m : ℕ} {b ρ κ₁ κ₂ ϱ D₀ α φ : ℝ} {f : ℝ → ℝ} (hϱ : 0 < ϱ)
    (hφ : 0 < φ) (hφ' : φ < Real.pi)
    (hw : 0 < ϱ*Real.sin φ + (elb κ₁ κ₂ (exC D₀ ϱ f φ) (exH ϱ φ)).2) (k : Jt m) :
    0 < (exPos m b ρ κ₁ κ₂ ϱ D₀ α f φ k).2 := by
  have hs := mul_pos hϱ (Real.sin_pos_of_pos_of_lt_pi hφ hφ')
  rcases k with (_|_)|(j|j)
  · change 0 < ϱ*Real.sin φ + (φ^3 - ϱ*Real.sin φ)
    have : 0 < φ^3 := by positivity
    linarith
  · exact hw
  · exact hs
  · exact add_pos_of_pos_of_nonneg hs (gZ_nonneg _ _ _)
theorem exit_no_collision {ι : Type*} [Finite ι] {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b)
    {ρ κ₁ κ₂ ϱ D₀ α r N zz σ : ι → ℝ}
    (hκ : ∀ i, 0 < κ₂ i) (hκ' : ∀ i, κ₂ i < κ₁ i)
    (h1 : ∀ i, κ₁ i < ϱ i) (h2 : ∀ i, ϱ i < κ₁ i + κ₂ i)
    (hD : ∀ i, D₀ i = κ₁ i + κ₂ i ∨ D₀ i = κ₁ i - κ₂ i) (hN : ∀ i, N i < r i ^2)
    (hflat : Function.Injective (fun x : ι × Jt m =>
      jpos m b (ρ x.1) (κ₁ x.1) (κ₂ x.1) (α x.1, 0) (m*b) (D₀ x.1) 0 x.2)) :
    ∃ θ₀ > 0, (∀ i φ, 0 < φ → φ ≤ θ₀ →
        0 < exC (D₀ i) (ϱ i) (exF (r i) (N i) (zz i) (σ i)) φ ∧
        (κ₁ i - κ₂ i)^2 < exC (D₀ i) (ϱ i) (exF (r i) (N i) (zz i) (σ i)) φ ^2 + exH (ϱ i) φ ^2 ∧
        exC (D₀ i) (ϱ i) (exF (r i) (N i) (zz i) (σ i)) φ ^2 + exH (ϱ i) φ ^2 < (κ₁ i + κ₂ i)^2) ∧
      ∀ θ : ι → ℝ, (∀ i, 0 < θ i ∧ θ i ≤ θ₀) → ∀ τ ∈ Set.Icc (0:ℝ) 1,
        Function.Injective (fun x : ι × Jt m =>
          exPos m b (ρ x.1) (κ₁ x.1) (κ₂ x.1) (ϱ x.1) (D₀ x.1) (α x.1)
            (exF (r x.1) (N x.1) (zz x.1) (σ x.1)) (τ * θ x.1) x.2) ∧
        (0 < τ → ∀ x : ι × Jt m,
          0 < (exPos m b (ρ x.1) (κ₁ x.1) (κ₂ x.1) (ϱ x.1) (D₀ x.1) (α x.1)
            (exF (r x.1) (N x.1) (zz x.1) (σ x.1)) (τ * θ x.1) x.2).2) := by
  have hD₀ : ∀ i, 0 < D₀ i := fun i => by
    have := hκ i
    have := hκ' i
    rcases hD i with h | h <;> linarith
  have hϱ : ∀ i, 0 < ϱ i := fun i => ((hκ i).trans (hκ' i)).trans (h1 i)
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 0 ×ˢ 𝓝 0, ∀ x y : ι × Jt m, x ≠ y →
      exPos m b (ρ x.1) (κ₁ x.1) (κ₂ x.1) (ϱ x.1) (D₀ x.1) (α x.1)
          (exF (r x.1) (N x.1) (zz x.1) (σ x.1)) p.1 x.2 ≠
        exPos m b (ρ y.1) (κ₁ y.1) (κ₂ y.1) (ϱ y.1) (D₀ y.1) (α y.1)
          (exF (r y.1) (N y.1) (zz y.1) (σ y.1)) p.2 y.2 := by
    have hc : ∀ x : ι × Jt m, Tendsto (fun φ => exPos m b (ρ x.1) (κ₁ x.1) (κ₂ x.1) (ϱ x.1)
        (D₀ x.1) (α x.1) (exF (r x.1) (N x.1) (zz x.1) (σ x.1)) φ x.2) (𝓝 0)
        (𝓝 (jpos m b (ρ x.1) (κ₁ x.1) (κ₂ x.1) (α x.1, 0) (m*b) (D₀ x.1) 0 x.2)) := fun x => by
      have h := (exPos_continuousAt (ρ := ρ x.1) (κ₁ := κ₁ x.1) (κ₂ := κ₂ x.1) (α := α x.1)
        (φ := 0) hm hb
        (by rw [exC_zero (D₀ x.1) (ϱ x.1) (r x.1) (N x.1) (zz x.1) (σ x.1)]; exact hD₀ x.1)
        x.2).tendsto
      rwa [exPos_zero] at h
    rw [eventually_all]
    intro x
    rw [eventually_all]
    intro y
    by_cases hxy : x = y
    · exact Eventually.of_forall (fun _ h => absurd hxy h)
    · have t := ((hc x).comp tendsto_fst).sub ((hc y).comp (tendsto_snd (f := 𝓝 (0:ℝ))))
      have hne := sub_ne_zero.mpr (fun h => hxy (hflat h))
      filter_upwards [t.eventually_ne hne] with p hp _
      exact sub_ne_zero.mp hp
  obtain ⟨t, ht, Ht⟩ := eventually_prod_self_iff'.mp hev
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  obtain ⟨θ₁, hθ₁, H⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_all.mpr (fun i => exit_eventually (hκ i) (hκ' i) (h1 i) (h2 i) (hD i)
      (exF_lim (zz := zz i) (σ := σ i) (hN i))))
  have hθ₁' : 0 < θ₁ := hθ₁
  refine ⟨min (min θ₁ (ε/2)) 1, by positivity, ?_, ?_⟩
  · intro i φ a1 a2
    have h := H ⟨a1, a2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩ i
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro θ hθ τ hτ
    have hle : ∀ i, τ * θ i ≤ min (min θ₁ (ε/2)) 1 := fun i =>
      (mul_le_of_le_one_left (hθ i).1.le hτ.2).trans (hθ i).2
    have hnn : ∀ i, 0 ≤ τ * θ i := fun i => mul_nonneg hτ.1 (hθ i).1.le
    have hmem : ∀ i, τ * θ i ∈ t := fun i => by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (hnn i)]
      have := (hle i).trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    refine ⟨fun x y hxy => ?_, fun hτ0 x => ?_⟩
    · by_contra hne
      exact Ht _ (hmem x.1) _ (hmem y.1) x y hne hxy
    · have hpos : 0 < τ * θ x.1 := mul_pos hτ0 (hθ x.1).1
      have h := H ⟨hpos, (hle x.1).trans ((min_le_left _ _).trans (min_le_left _ _))⟩ x.1
      have h3 : τ * θ x.1 < Real.pi := by
        have := (hle x.1).trans (min_le_right _ _)
        linarith [Real.pi_gt_three]
      exact exPos_height_pos (hϱ x.1) hpos h3 h.2.2.2 x.2
end Chain
namespace Chain
open Filter Topology
def Sep (T : Set ℝ) (a b : ℝ × ℝ) : Prop := ∀ τ ∈ T, ∀ τ' ∈ T, a.1 + τ = b.1 + τ' → a.2 ≠ b.2
lemma Sep.symm {T : Set ℝ} {a b : ℝ × ℝ} (h : Sep T a b) : Sep T b a :=
  fun τ hτ τ' hτ' he hz => h τ' hτ' τ hτ he.symm hz.symm
lemma sep_of_ne {T : Set ℝ} {a b : ℝ × ℝ} (h : a.2 ≠ b.2) : Sep T a b := fun _ _ _ _ _ => h
lemma sep_of_sq {T : Set ℝ} {δ : ℝ} (hT : ∀ τ ∈ T, |τ| < δ) {a b : ℝ × ℝ} (h : (2 * δ) ^ 2 ≤ sq a b) :
    Sep T a b := by
  intro τ hτ τ' hτ' he hz
  have h1 := abs_lt.1 (hT τ hτ)
  have h2 := abs_lt.1 (hT τ' hτ')
  have h3 : a.1 - b.1 = τ' - τ := by linarith
  simp only [sq, h3, hz, sub_self] at h
  nlinarith
theorem exists_gap {ι : Type*} [Finite ι] (J : ι → ℝ → ℝ × ℝ) (hc : ∀ i, ContinuousOn (J i) (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i ≠ j → J i t ≠ J j t) :
    ∃ δ > 0, ∀ δ' ≤ δ, 0 < δ' → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j, i ≠ j → (2 * δ') ^ 2 ≤ sq (J i t) (J j t) := by
  classical
  have := Fintype.ofFinite ι
  have h1 : ∀ p : ι × ι, ∃ δ > 0, p.1 ≠ p.2 → ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ sq (J p.1 t) (J p.2 t) := by
    rintro ⟨i, j⟩
    by_cases hij : i = j
    · exact ⟨1, one_pos, fun h => absurd hij h⟩
    · have hcs : ContinuousOn (fun t => sq (J i t) (J j t)) (Set.Icc 0 1) := by
        have hi := hc i
        have hj := hc j
        unfold sq
        fun_prop
      obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 zero_le_one) hcs
      refine ⟨sq (J i t₀) (J j t₀), ?_, fun _ t ht => hmin ht⟩
      have h2 := hd t₀ ht₀ i j hij
      unfold sq
      rcases eq_or_ne (J i t₀).1 (J j t₀).1 with h3 | h3
      · have h4 : (J i t₀).2 ≠ (J j t₀).2 := fun h4 => h2 (Prod.ext h3 h4)
        have := pow_pos (abs_pos.2 (sub_ne_zero.2 h4)) 2
        rw [sq_abs] at this
        positivity
      · have := pow_pos (abs_pos.2 (sub_ne_zero.2 h3)) 2
        rw [sq_abs] at this
        positivity
  choose δ hδ h1 using h1
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε > 0, ∀ p, ε ≤ δ p := by
    rcases isEmpty_or_nonempty (ι × ι) with h | h
    · exact ⟨1, one_pos, fun p => h.elim p⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min δ
      exact ⟨δ p, hδ p, hp⟩
  refine ⟨Real.sqrt ε / 2, by positivity, fun δ' h h0 t ht i j hij => ?_⟩
  refine le_trans ?_ ((hεδ (i, j)).trans (h1 (i, j) hij t ht))
  calc (2 * δ') ^ 2 ≤ (Real.sqrt ε) ^ 2 := by
        apply pow_le_pow_left₀ (by positivity); linarith
    _ = ε := Real.sq_sqrt hε.le
lemma gX_bound {ρ b Y y₀ y₁ g : ℝ} (hb : 0 < b) (hρ : b < ρ) (hy₀ : 0 < y₀) (h0 : y₀ ≤ Y) (h1 : Y ≤ y₁)
    (hg : y₁ / 2 + ρ * b / y₀ ≤ g) : gX ρ b Y ≤ g := by
  have hY : 0 < Y := hy₀.trans_le h0
  have h2 : gX ρ b Y ≤ Y / 2 + ρ * b / Y := by
    unfold gX
    rw [div_add_div _ _ two_ne_zero hY.ne', div_le_div_iff_of_pos_right (by positivity)]
    nlinarith [sq_nonneg b]
  have h3 : ρ * b / Y ≤ ρ * b / y₀ := div_le_div_of_nonneg_left (by nlinarith) hy₀ h0
  linarith
lemma gZ_band {ρ b Y y₀ y₁ g : ℝ} (hb : 0 < b) (hρ : b < ρ) (hy₀ : 0 < y₀) (hby : b ≤ y₀) (h0 : y₀ ≤ Y)
    (h1 : Y ≤ y₁) (hg : y₁ / 2 + ρ * b / y₀ ≤ g) (hgρ : g < ρ) : ρ - g ≤ gZ ρ b Y ∧ gZ ρ b Y ≤ ρ := by
  have h2 := gX_bound hb hρ hy₀ h0 h1 hg
  have h3 := gX_nonneg hb hρ (hby.trans h0)
  constructor
  · refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  · refine Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
section Free
variable {ι : Type*} {m : ℕ}
theorem free_sep (hm : 0 < m) {T : Set ℝ} {δ b g y₀ y₁ : ℝ} (hT : ∀ τ ∈ T, |τ| < δ) (hδ : 0 < δ)
    (hb : 0 < b) (hδb : 2 * δ ≤ b) (hby : b ≤ y₀) {ρ κ₁ κ₂ c h : ι → ℝ} {a : ι → ℝ × ℝ} (Λ : ι → ℝ)
    (hg : ∀ i, y₁ / 2 + ρ i * b / y₀ ≤ g) (hg0 : 0 < g) (hgρ : ∀ i, 4 * g < ρ i) (hbρ : ∀ i, b < ρ i)
    (hρ : ∀ i k, i ≠ k → 3 * g < |ρ i - ρ k|)
    (hκ : ∀ i, 0 < κ₂ i) (hκ' : ∀ i, κ₂ i < κ₁ i) (hδκ : ∀ i, 2 * δ ≤ κ₂ i ∧ 2 * δ ≤ κ₁ i - κ₂ i)
    (hd1 : ∀ i, (κ₁ i - κ₂ i) ^ 2 ≤ c i ^ 2 + h i ^ 2) (hd2 : ∀ i, c i ^ 2 + h i ^ 2 ≤ (κ₁ i + κ₂ i) ^ 2)
    (hh : ∀ i, h i ≠ 0) (hw : ∀ i, 0 < (elb (κ₁ i) (κ₂ i) (c i) (h i)).1)
    (hlow : ∀ i, 0 < (a i).2 ∧ (a i).2 ≤ g ∧ (a i).2 + h i ≤ g ∧ (a i).2 + (elb (κ₁ i) (κ₂ i) (c i) (h i)).2 ≤ g)
    (hcross : ∀ i k, i ≠ k → ∀ u ∈ ({(a i).2, (a i).2 + h i, (a i).2 + (elb (κ₁ i) (κ₂ i) (c i) (h i)).2} : Set ℝ),
      ∀ v ∈ ({(a k).2, (a k).2 + h k, (a k).2 + (elb (κ₁ k) (κ₂ k) (c k) (h k)).2} : Set ℝ), u ≠ v)
    (hΛ0 : ∀ i, y₀ ≤ Λ i / m) (hΛ1 : ∀ i, Λ i / m ≤ y₁) :
    Pairwise fun p q : ι × Jt m =>
      Sep T (jpos m b (ρ p.1) (κ₁ p.1) (κ₂ p.1) (a p.1) (Λ p.1) (c p.1) (h p.1) p.2)
        (jpos m b (ρ q.1) (κ₁ q.1) (κ₂ q.1) (a q.1) (Λ q.1) (c q.1) (h q.1) q.2) := by
  have hy₀ : 0 < y₀ := hb.trans_le hby
  have hband : ∀ i, ρ i - g ≤ gZ (ρ i) b (Λ i / m) ∧ gZ (ρ i) b (Λ i / m) ≤ ρ i := fun i =>
    gZ_band hb (hbρ i) hy₀ hby (hΛ0 i) (hΛ1 i) (hg i) (by linarith [hgρ i])
  have hmΛ : ∀ i, (m : ℝ) * Λ i / m = Λ i := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have hsp : ∀ i (j j' : ℕ), j ≠ j' → (2 * δ) ^ 2 ≤ ((j : ℝ) * Λ i / m - (j' : ℝ) * Λ i / m) ^ 2 := by
    intro i j j' hjj
    have h1 : (1 : ℝ) ≤ ((j : ℝ) - j') ^ 2 := by
      have h2 : ((j : ℤ) - j') ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjj)
      have h3 : (1 : ℤ) ≤ ((j : ℤ) - j') ^ 2 := by
        have := sq_nonneg ((j : ℤ) - j')
        have h4 : ((j : ℤ) - j') ^ 2 ≠ 0 := pow_ne_zero 2 h2
        omega
      exact_mod_cast h3
    have h2 : ((j : ℝ) * Λ i / m - (j' : ℝ) * Λ i / m) ^ 2 = ((j : ℝ) - j') ^ 2 * (Λ i / m) ^ 2 := by ring
    have h3 : 2 * δ ≤ Λ i / m := hδb.trans (hby.trans (hΛ0 i))
    have h4 : (2 * δ) ^ 2 ≤ (Λ i / m) ^ 2 := pow_le_pow_left₀ (by linarith) h3 2
    rw [h2]
    nlinarith [sq_nonneg (Λ i / m)]
  have hwq : ∀ i, sq (elb (κ₁ i) (κ₂ i) (c i) (h i)) 0 = κ₁ i ^ 2 := fun i =>
    elb_sq_zero (hκ' i) (hd1 i) (hd2 i)
  have hwp : ∀ i, sq (elb (κ₁ i) (κ₂ i) (c i) (h i)) (c i, h i) = κ₂ i ^ 2 := fun i =>
    elb_sq_end (hκ' i) (hd1 i) (hd2 i)
  have hpw : ∀ i, Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl false))
      (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl true)) := by
    intro i
    refine sep_of_sq hT ?_
    have h1 := hwp i
    have h2 : (2 * δ) ^ 2 ≤ κ₂ i ^ 2 := pow_le_pow_left₀ (by linarith) (hδκ i).1 2
    simp only [sq] at h1
    simp only [jpos, sq, Prod.fst_add, Prod.snd_add]
    linarith
  have hpe : ∀ i (j : Fin (m + 1)), Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl false))
      (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inr (.inl j))) := fun i j =>
    sep_of_ne (by simpa [jpos] using hh i)
  have hpg : ∀ i k (j : Fin m), Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl false))
      (jpos m b (ρ k) (κ₁ k) (κ₂ k) (a k) (Λ k) (c k) (h k) (.inr (.inr j))) := fun i k j =>
    sep_of_ne (by
      simp only [jpos, Prod.snd_add]
      have := (hband k).1; have := (hlow i).2.2.1; have := (hlow k).1; have := hgρ k
      linarith)
  have hwg : ∀ i k (j : Fin m), Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl true))
      (jpos m b (ρ k) (κ₁ k) (κ₂ k) (a k) (Λ k) (c k) (h k) (.inr (.inr j))) := fun i k j =>
    sep_of_ne (by
      simp only [jpos, Prod.snd_add]
      have := (hband k).1; have := (hlow i).2.2.2; have := (hlow k).1; have := hgρ k
      linarith)
  have heg : ∀ i k (j' : Fin (m + 1)) (j : Fin m),
      Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inr (.inl j')))
      (jpos m b (ρ k) (κ₁ k) (κ₂ k) (a k) (Λ k) (c k) (h k) (.inr (.inr j))) := fun i k j' j =>
    sep_of_ne (by
      simp only [jpos, Prod.snd_add]
      have := (hband k).1; have := (hlow i).2.1; have := (hlow k).1; have := hgρ k
      linarith)
  have hwe : ∀ i (j : Fin (m + 1)), Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl true))
      (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inr (.inl j))) := by
    intro i j τ hτ τ' hτ' he hz
    have h1 := hwq i
    simp only [sq, Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
    simp only [jpos, Prod.fst_add, Prod.snd_add, add_eq_left] at he hz
    rw [hz] at h1
    have h2 : (elb (κ₁ i) (κ₂ i) (c i) (h i)).1 = κ₁ i := by
      have h3 : (elb (κ₁ i) (κ₂ i) (c i) (h i)).1 ^ 2 = κ₁ i ^ 2 := by linarith
      exact (sq_eq_sq₀ (hw i).le ((hκ i).trans (hκ' i)).le).1 h3
    have h4 : (j : ℕ) * Λ i / m ≤ Λ i := by
      have h5 : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      have h6 : 0 ≤ Λ i / m := hy₀.le.trans (hΛ0 i)
      calc ((j : ℕ) : ℝ) * Λ i / m = (j : ℕ) * (Λ i / m) := by ring
        _ ≤ m * (Λ i / m) := mul_le_mul_of_nonneg_right h5 h6
        _ = Λ i := by rw [← mul_div_assoc, hmΛ]
    have h7 := abs_lt.1 (hT τ hτ)
    have h8 := abs_lt.1 (hT τ' hτ')
    have h9 := (hδκ i).2
    have h10 := hκ i
    rw [h2] at he
    linarith
  rintro ⟨i, u⟩ ⟨k, v⟩ hne
  by_cases hik : i = k
  · subst hik
    have huv : u ≠ v := fun h => hne (by rw [h])
    rcases u with (_ | _) | (j | j) <;> rcases v with (_ | _) | (j' | j')
    · exact absurd rfl huv
    · exact hpw i
    · exact hpe i j'
    · exact hpg i i j'
    · exact (hpw i).symm
    · exact absurd rfl huv
    · exact hwe i j'
    · exact hwg i i j'
    · exact (hpe i j).symm
    · exact (hwe i j).symm
    · refine sep_of_sq hT ?_
      have := hsp i j j' fun h => huv (by rw [Fin.ext h])
      simp only [jpos, sq, sub_self]
      ring_nf at this ⊢
      linarith
    · exact heg i i j j'
    · exact (hpg i i j).symm
    · exact (hwg i i j).symm
    · exact (heg i i j' j).symm
    · refine sep_of_sq hT ?_
      have := hsp i j j' fun h => huv (by rw [Fin.ext h])
      simp only [jpos, sq, Prod.fst_add, Prod.snd_add, sub_self]
      ring_nf at this ⊢
      linarith
  · have hc := hcross i k hik
    rcases u with (_ | _) | (j | j) <;> rcases v with (_ | _) | (j' | j')
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact hpg i k j'
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact hwg i k j'
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
    · exact heg i k j j'
    · exact (hpg k i j).symm
    · exact (hwg k i j).symm
    · exact (heg k i j' j).symm
    · refine sep_of_ne ?_
      simp only [jpos, Prod.snd_add]
      intro he
      have h1 := hband i
      have h2 := hband k
      have h3 := hlow i
      have h4 := hlow k
      have h5 := hρ i k hik
      rcases abs_cases (ρ i - ρ k) with h6 | h6 <;> linarith
end Free
end Chain
namespace Run
open Set Motion World
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
structure Ch where
  X : ℝ
  zz : ℝ
  N : ℝ
  r : ℝ
  σ : ℝ
  D : ℝ
  κ₁ : ℝ
  κ₂ : ℝ
  ρ : ℝ
  D₀ : ℝ
noncomputable def Ch.f (C : Ch) (u : ℝ) : ℝ :=
  C.σ * (Real.sqrt (C.r ^ 2 - C.N + 2 * C.zz * u - u ^ 2) - Real.sqrt (C.r ^ 2 - C.N))
noncomputable def Ch.v (C : Ch) : ℝ := C.κ₁ + C.κ₂ / 2
noncomputable def Ch.c (C : Ch) (θ : ℝ) : ℝ := C.D₀ + C.f (θ ^ 3) - C.v * (1 - Real.cos θ)
noncomputable def Ch.h (C : Ch) (θ : ℝ) : ℝ := θ ^ 3 - C.v * Real.sin θ
noncomputable def Ch.a (C : Ch) (m : ℕ) (b θ : ℝ) : ℝ × ℝ :=
  (C.D - C.D₀ - m * b + C.v * (1 - Real.cos θ), C.v * Real.sin θ)
noncomputable def Ch.Λ (C : Ch) (m : ℕ) (b θ x y : ℝ) : ℝ := m * b + x + (C.f (θ ^ 3 + y) - C.f (θ ^ 3))
noncomputable def Ch.J (C : Ch) (m : ℕ) (b θ x y : ℝ) : Chain.Jt m → ℝ × ℝ :=
  Chain.jpos m b C.ρ C.κ₁ C.κ₂ (C.a m b θ) (C.Λ m b θ x y) (C.c θ) (C.h θ)
lemma Ch.f_zero (C : Ch) : C.f 0 = 0 := by simp [Ch.f]
lemma Ch.J_p (C : Ch) (m : ℕ) (b θ x y : ℝ) :
    C.J m b θ x y (.inl false) = (C.D + x + C.f (θ ^ 3 + y), θ ^ 3) := by
  simp only [Ch.J, Chain.jpos, Ch.a, Ch.Λ, Ch.c, Ch.h]
  ext <;> simp <;> ring
structure Ch.Ok (C : Ch) (m : ℕ) (b θ x y : ℝ) : Prop where
  hb : 0 < b
  hρ : b < C.ρ
  hκ : 0 < C.κ₂
  hκ' : C.κ₂ < C.κ₁
  h1 : b ≤ C.Λ m b θ x y / m
  h2 : C.Λ m b θ x y / m ≤ 2 * C.ρ - b
  h3 : (C.κ₁ - C.κ₂) ^ 2 ≤ C.c θ ^ 2 + C.h θ ^ 2
  h4 : C.c θ ^ 2 + C.h θ ^ 2 ≤ (C.κ₁ + C.κ₂) ^ 2
  h5 : 0 ≤ C.r ^ 2 - C.N + 2 * C.zz * (θ ^ 3 + y) - (θ ^ 3 + y) ^ 2
structure Ch.Mark (C : Ch) (e z x : F) : Prop where
  hX : inner ℝ x e = C.X
  hz : inner ℝ x z = C.zz
  hN : ‖x‖ ^ 2 = C.X ^ 2 + C.N
  hD : C.D = C.X + C.σ * Real.sqrt (C.r ^ 2 - C.N)
  hσ : C.σ ^ 2 = 1
  hr : 0 < C.r
theorem Ch.Mark.dist {C : Ch} {e z p : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0)
    (hC : C.Mark e z p) {m : ℕ} {b θ x y : ℝ} (h5 : 0 ≤ C.r ^ 2 - C.N + 2 * C.zz * (θ ^ 3 + y) - (θ ^ 3 + y) ^ 2) :
    Dist.dist (p + (x • e - y • z)) (emb e z (C.J m b θ x y (.inl false))) = C.r := by
  rw [C.J_p, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hC.hr.le]
  congr 1
  set s := Real.sqrt (C.r ^ 2 - C.N + 2 * C.zz * (θ ^ 3 + y) - (θ ^ 3 + y) ^ 2) with hs
  have hs2 : s ^ 2 = C.r ^ 2 - C.N + 2 * C.zz * (θ ^ 3 + y) - (θ ^ 3 + y) ^ 2 := Real.sq_sqrt h5
  have hA : C.D + C.f (θ ^ 3 + y) = C.X + C.σ * s := by
    rw [hC.hD]; simp only [Ch.f, ← hs]; ring
  have h1 : p + (x • e - y • z) - emb e z (C.D + x + C.f (θ ^ 3 + y), θ ^ 3) =
      p - ((C.X + C.σ * s) • e + (θ ^ 3 + y) • z) := by
    rw [show C.D + x + C.f (θ ^ 3 + y) = C.X + C.σ * s + x by rw [← hA]; ring]
    simp only [emb]; module
  have h2 : ‖(C.X + C.σ * s) • e + (θ ^ 3 + y) • z‖ ^ 2 = (C.X + C.σ * s) ^ 2 + (θ ^ 3 + y) ^ 2 := by
    rw [norm_add_sq_real]
    simp [norm_smul, he, hz, inner_smul_left, inner_smul_right, hez]
  rw [h1, norm_sub_sq_real, h2, inner_add_right, inner_smul_right, inner_smul_right, hC.hX, hC.hz, hC.hN]
  linear_combination (C.σ ^ 2) * hs2 + (C.r ^ 2 - C.N + 2 * C.zz * (θ ^ 3 + y) - (θ ^ 3 + y) ^ 2) * hC.hσ
theorem good_state {ι : Type*} {m : ℕ} (hm : 0 < m) (D : Dat F ι m) {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1)
    (hez : inner ℝ e z = 0) {b : ℝ} (C : ι → Ch) (hJ : ∀ i, D.J i = (C i).J m b 0 0 0)
    (hc : ∀ i, D.c i = (C i).D - (C i).D₀ - m * b + (C i).v) (ho : D.o 0 = 0)
    (hM : ∀ i, (C i).Mark e z (D.x i)) (hlow : ∀ i, ∀ p ∈ D.P i, inner ℝ z p ≤ 0)
    (hP0 : ∀ i, ∀ p ∈ D.P i, ∀ r : ℝ, (∃ j, ∃ τ ∈ D.T, r = D.c j + τ) ∨ r ∈ D.T₀ → p ≠ r • e)
    (hok0 : ∀ i, (C i).Ok m b 0 0 0)
    (θ x y : ι → ℝ) (hok : ∀ i, (C i).Ok m b (θ i) (x i) (y i)) (hy : ∀ i, 0 ≤ y i)
    (hxy : (∀ i, x i = 0 ∧ y i = 0) ∨ ∀ i, 0 < y i)
    (hpos : ∀ i k, 0 < ((C i).J m b (θ i) (x i) (y i) k).2)
    (hdis : Pairwise fun i j => Disjoint ((fun p => p + (x i • e - y i • z)) '' D.P i)
      ((fun p => p + (x j • e - y j • z)) '' D.P j))
    (hJJ : Pairwise fun p q : ι × Jt m => World.Sep D.T ((C p.1).J m b (θ p.1) (x p.1) (y p.1) p.2)
      ((C q.1).J m b (θ q.1) (x q.1) (y q.1) q.2)) :
    Good (D.sys e z) (D.st e z (fun i p => p + (x i • e - y i • z)) fun i => (C i).J m b (θ i) (x i) (y i)) := by
  have hze : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hez
  have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hht : ∀ i, ∀ p ∈ D.P i, inner ℝ z (p + (x i • e - y i • z)) ≤ - y i := by
    intro i p hp
    rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hze, hzz]
    have := hlow i p hp
    linarith
  have hbar : ∀ (θ x y : ι → ℝ), (∀ i, (C i).Ok m b (θ i) (x i) (y i)) → ∀ i (l : Lk m) (j : Jt m),
      World.fst l = some j → (((C i).J m b (θ i) (x i) (y i) j).1 - ((C i).J m b (θ i) (x i) (y i) (World.snd l)).1) ^ 2 +
      (((C i).J m b (θ i) (x i) (y i) j).2 - ((C i).J m b (θ i) (x i) (y i) (World.snd l)).2) ^ 2 =
      match kind l with
        | 1 => (C i).κ₂ ^ 2
        | 2 => (C i).κ₁ ^ 2
        | 4 => (C i).ρ ^ 2
        | _ => ((C i).ρ - b) ^ 2 := by
    intro θ x y hok i l j hl
    have h := hok i
    rcases l with l | l | l
    · fin_cases l
      · exact absurd hl (by simp [World.fst])
      · obtain rfl : Sum.inl false = j := Option.some.inj hl
        exact Chain.jpos_p_w h.hκ' h.h3 h.h4
      · obtain rfl : Sum.inl true = j := Option.some.inj hl
        exact Chain.jpos_w_q hm h.hκ' h.h3 h.h4
      · exact absurd hl (by simp [World.fst])
    · obtain rfl : Sum.inr (Sum.inl l.castSucc) = j := Option.some.inj hl
      exact Chain.jpos_e_g h.hb h.hρ h.h1 h.h2 l
    · obtain rfl : Sum.inr (Sum.inl l.succ) = j := Option.some.inj hl
      have := Chain.jpos_g_e (a := (C i).a m b (θ i)) (c := (C i).c (θ i)) (h := (C i).h (θ i))
        (κ₁ := (C i).κ₁) (κ₂ := (C i).κ₂) h.hb h.hρ h.h1 h.h2 l
      simp only [Chain.sq] at this
      change _ = ((C i).ρ - b) ^ 2
      rw [← this]
      simp only [Ch.J, World.snd]
      ring
  refine D.good he hz hez _ _ (fun i => (IsometryEquiv.addRight _).isometry) hdis hJJ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro a i τ _ τ' _ _
    exact (hpos a.1 a.2).ne'
  · intro a τ _ τ' _ _
    exact (hpos a.1 a.2).ne'
  · intro i p hp a τ _ h
    have h1 := hht i p hp
    rw [h, emb_inner_z hz hez] at h1
    have := hpos a.1 a.2
    have := hy i
    linarith
  · intro i p hp r hr h
    rcases hxy with h0 | h0
    · rw [(h0 i).1, (h0 i).2] at h
      exact hP0 i p hp r hr (by simpa using h)
    · have h1 := hht i p hp
      rw [h, inner_smul_right, hze] at h1
      have := h0 i
      linarith
  · intro i
    have h1 := (hM i).dist he hz hez (m := m) (b := b) (x := x i) (hok i).h5
    have h2 := (hM i).dist he hz hez (m := m) (b := b) (x := 0) (hok0 i).h5
    simp only [ho, add_zero, hJ]
    simp only [zero_smul, sub_zero, add_zero] at h2
    exact h1.trans h2.symm
  · intro i l j hl
    rw [hJ i, hbar θ x y hok i l j hl, hbar (fun _ => 0) (fun _ => 0) (fun _ => 0) hok0 i l j hl]
  · intro i
    rw [hc i, hJ i]
    simp only [Ch.J, Chain.jpos, Ch.a]
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, add_zero, Real.cos_zero, Real.sin_zero, sub_self,
      mul_zero]
    linear_combination (C i).v ^ 2 * Real.sin_sq_add_cos_sq (θ i)
end Run
section
open Set
namespace Helper6
section Staircase
open Filter Topology
noncomputable def cut (x : ℝ) : ℝ := max 0 (min 1 x)
lemma cut_nonneg (x : ℝ) : 0 ≤ cut x := le_max_left _ _
lemma cut_le_one (x : ℝ) : cut x ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma cut_zero {x : ℝ} (h : x ≤ 0) : cut x = 0 := max_eq_left ((min_le_right _ _).trans h)
lemma cut_one {x : ℝ} (h : 1 ≤ x) : cut x = 1 := by
  rw [cut, min_eq_left h]
  exact max_eq_right zero_le_one
lemma ramps {τ p q : ℕ → ℝ} (hanti : StrictAnti τ) (h0 : Tendsto τ atTop (𝓝 0))
    (hp : ∀ n, τ (n + 1) ≤ p n) (hpq : ∀ n, p n < q n) (hq : ∀ n, q n ≤ τ n) :
    ∃ F : ℝ → ℝ, Continuous F ∧ F 0 = 0 ∧ ∀ N u, τ (N + 1) ≤ u → u ≤ τ N →
      F u = τ (N + 1) + (τ N - τ (N + 1)) * cut ((u - p N) / (q N - p N)) := by
  have hpos : ∀ n, 0 ≤ τ n := fun n => hanti.antitone.le_of_tendsto h0 n
  have hd : ∀ n, 0 ≤ τ n - τ (n + 1) := fun n => sub_nonneg.2 (hanti (Nat.lt_succ_self n)).le
  have hw : ∀ n, 0 < q n - p n := fun n => sub_pos.2 (hpq n)
  have hsum : HasSum (fun n => τ n - τ (n + 1)) (τ 0) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hd]
    simp only [Finset.sum_range_sub']
    simpa using h0.const_sub (τ 0)
  refine ⟨fun u => ∑' n, (τ n - τ (n + 1)) * cut ((u - p n) / (q n - p n)), ?_, ?_, ?_⟩
  · refine continuous_tsum (fun n => ?_) hsum.summable fun n u => ?_
    · unfold cut
      fun_prop
    · rw [Real.norm_of_nonneg (mul_nonneg (hd n) (cut_nonneg _))]
      exact mul_le_of_le_one_right (hd n) (cut_le_one _)
  · have hz : ∀ n, (τ n - τ (n + 1)) * cut ((0 - p n) / (q n - p n)) = 0 := fun n => by
      rw [cut_zero (div_nonpos_of_nonpos_of_nonneg (by linarith [hp n, hpos (n + 1)]) (hw n).le),
        mul_zero]
    simp only [hz, tsum_zero]
  · intro N u hu hu'
    refine HasSum.tsum_eq ?_
    rw [hasSum_iff_tendsto_nat_of_nonneg fun n => mul_nonneg (hd n) (cut_nonneg _)]
    rw [← tendsto_add_atTop_iff_nat (N + 1)]
    have hpart : ∀ j, ∑ i ∈ Finset.range (j + (N + 1)),
        (τ i - τ (i + 1)) * cut ((u - p i) / (q i - p i)) =
        τ (N + 1) + (τ N - τ (N + 1)) * cut ((u - p N) / (q N - p N)) - τ (j + (N + 1)) := by
      intro j
      induction j with
      | zero =>
        rw [zero_add, Finset.sum_range_succ, Finset.sum_eq_zero]
        · ring
        · intro i hi
          have h1 : τ N ≤ τ (i + 1) := hanti.antitone (Finset.mem_range.1 hi)
          rw [cut_zero (div_nonpos_of_nonpos_of_nonneg (by linarith [hp i]) (hw i).le), mul_zero]
      | succ j ih =>
        have h1 : j + 1 + (N + 1) = j + (N + 1) + 1 := by ring
        rw [h1, Finset.sum_range_succ, ih]
        have h2 : τ (j + (N + 1)) ≤ τ (N + 1) := hanti.antitone (Nat.le_add_left _ _)
        rw [cut_one (x := (u - p (j + (N + 1))) / (q (j + (N + 1)) - p (j + (N + 1))))
          ((one_le_div (hw _)).2 (by linarith [hq (j + (N + 1))]))]
        ring
    simp only [hpart]
    simpa using ((tendsto_add_atTop_iff_nat (N + 1)).2 h0).const_sub
      (τ (N + 1) + (τ N - τ (N + 1)) * cut ((u - p N) / (q N - p N)))
theorem staircase {τ : ℕ → ℝ} (hanti : StrictAnti τ) (h0 : Tendsto τ atTop (𝓝 0)) {μ : ℝ}
    (hμ : ∀ n, τ n - τ (n + 1) ≤ μ) :
    ∃ a b : ℝ → ℝ, Continuous a ∧ Continuous b ∧ a 0 = 0 ∧ b 0 = 0 ∧ a (τ 0) = τ 0 ∧ b (τ 0) = τ 0 ∧
      ∀ u ∈ Ioc 0 (τ 0), (a u ∈ range τ ∨ b u ∈ range τ) ∧ |a u - b u| ≤ μ := by
  have hd : ∀ n, 0 < τ n - τ (n + 1) := fun n => sub_pos.2 (hanti (Nat.lt_succ_self n))
  obtain ⟨a, ha, ha0, haN⟩ := ramps (p := fun n => (τ n + τ (n + 1)) / 2) (q := τ) hanti h0
    (fun n => by linarith [hd n]) (fun n => by linarith [hd n]) (fun n => le_rfl)
  obtain ⟨b, hb, hb0, hbN⟩ := ramps (p := fun n => τ (n + 1)) (q := fun n => (τ n + τ (n + 1)) / 2)
    hanti h0 (fun n => le_rfl) (fun n => by linarith [hd n]) (fun n => by linarith [hd n])
  refine ⟨a, b, ha, hb, ha0, hb0, ?_, ?_, ?_⟩
  · rw [haN 0 (τ 0) (by linarith [hd 0]) le_rfl, div_self (by linarith [hd 0]), cut_one le_rfl]
    ring
  · rw [hbN 0 (τ 0) (by linarith [hd 0]) le_rfl,
      cut_one ((one_le_div (by linarith [hd 0])).2 (by linarith [hd 0]))]
    ring
  · intro u hu
    have hex : ∃ n, τ n < u := ((tendsto_order.1 h0).2 u hu.1).exists
    classical
    obtain ⟨N, hN⟩ : ∃ N, Nat.find hex = N + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h => ?_
      have := Nat.find_spec hex
      rw [h] at this
      exact absurd hu.2 (not_le.2 this)
    have h1 : τ (N + 1) < u := hN ▸ Nat.find_spec hex
    have h2 : u ≤ τ N := not_lt.1 (Nat.find_min hex (by omega))
    rw [haN N u h1.le h2, hbN N u h1.le h2]
    constructor
    · rcases le_total u ((τ N + τ (N + 1)) / 2) with h | h
      · left
        rw [cut_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hd N]))]
        exact ⟨N + 1, by ring⟩
      · right
        rw [cut_one ((one_le_div (by linarith [hd N])).2 (by linarith))]
        exact ⟨N, by ring⟩
    · set x := cut ((u - (τ N + τ (N + 1)) / 2) / (τ N - (τ N + τ (N + 1)) / 2))
      set y := cut ((u - τ (N + 1)) / ((τ N + τ (N + 1)) / 2 - τ (N + 1)))
      have x0 : 0 ≤ x := cut_nonneg _
      have x1 : x ≤ 1 := cut_le_one _
      have y0 : 0 ≤ y := cut_nonneg _
      have y1 : y ≤ 1 := cut_le_one _
      have h3 := hd N
      have h4 := hμ N
      rw [abs_le]
      constructor <;> nlinarith
theorem exists_steps {H : Set ℝ} (hH : Dense H) {R μ : ℝ} (hR : 0 < R) (hμ : 0 < μ) :
    ∃ τ : ℕ → ℝ, (∀ n, τ n ∈ H) ∧ StrictAnti τ ∧ Tendsto τ atTop (𝓝 0) ∧
      (∀ n, τ n - τ (n + 1) ≤ μ) ∧ R ≤ τ 0 := by
  obtain ⟨L, hL⟩ := exists_nat_gt (2 * R / μ)
  have hL0 : (0 : ℝ) < L := (by positivity : (0 : ℝ) < 2 * R / μ).trans hL
  have hL1 : 2 * R < L * μ := (div_lt_iff₀ hμ).1 hL
  set g : ℕ → ℝ := fun n => R * (L + 1) / (n + L) with hg
  have hpos : ∀ n : ℕ, (0 : ℝ) < n + L := fun n => by positivity
  have hanti : ∀ n, g (n + 1) < g n := fun n => by
    simp only [hg]
    refine div_lt_div_of_pos_left (by positivity) (hpos n) ?_
    push_cast
    linarith
  have hlim : Tendsto g atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hstep : ∀ n, g n - g (n + 2) ≤ μ := fun n => by
    have h1 := hpos n
    have h2 := hpos (n + 2)
    have h3 : g n - g (n + 2) = 2 * R * (L + 1) / ((n + L) * ((n + 2 : ℕ) + L)) := by
      simp only [hg]
      field_simp
      push_cast
      ring
    rw [h3, div_le_iff₀ (by positivity)]
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h4 : (L : ℝ) * (L + 1) ≤ (n + L) * (n + 2 + L) := by nlinarith
    calc 2 * R * (L + 1) ≤ L * μ * (L + 1) := by nlinarith
      _ = μ * (L * (L + 1)) := by ring
      _ ≤ μ * ((n + L) * (n + 2 + L)) := by nlinarith
  choose τ hτH hτ using fun n => hH.exists_between (hanti n)
  refine ⟨τ, hτH, strictAnti_nat_of_succ_lt fun n => (hτ (n + 1)).2.trans (hτ n).1, ?_, ?_, ?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le (hlim.comp (tendsto_add_atTop_nat 1)) hlim
      (fun n => (hτ n).1.le) fun n => (hτ n).2.le
  · intro n
    have := (hτ n).2
    have := (hτ (n + 1)).1
    have := hstep n
    linarith
  · have h5 : g 1 = R := by
      simp only [hg]
      have : (L : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      rw [add_comm (1 : ℝ) L]
      field_simp
    have := (hτ 0).1
    rw [zero_add, h5] at this
    exact this.le
end Staircase
end Helper6
namespace Extract
open Filter Topology
structure Rules {ι : Type*} (M : ℝ) (T : AddSubgroup ℝ) (φ : T →+ ZMod 2) (c₁ c₂ : ι → ZMod 2)
    (S : ι → ι → ℝ × ℝ → ℝ × ℝ → Prop) : Prop where
  symm : ∀ i j p q, S i j p q → S j i q p
  far : ∀ i j p q, 2 * M < |p.1 - q.1| → S i j p q
  one : ∀ i j p q (τ : T), (p.1 - p.2) - (q.1 - q.2) = (τ : ℝ) → c₁ i + φ τ ≠ c₁ j → S i j p q
  two : ∀ i j p q (τ : T), (p.1 - 2 * p.2) - (q.1 - 2 * q.2) = (τ : ℝ) → c₂ i + φ τ ≠ c₂ j → S i j p q
  same : ∀ i j p, i ≠ j → S i j p p
abbrev Box (L R H : ℝ) : Set (ℝ × ℝ) := Icc L R ×ˢ Icc 0 H
def Conf {ι : Type*} (S : ι → ι → ℝ × ℝ → ℝ × ℝ → Prop) (B : Set (ℝ × ℝ)) : Set (ι → ℝ × ℝ) :=
  {u | (∀ i, u i ∈ B) ∧ ∀ i j, i ≠ j → S i j (u i) (u j)}
def Free {ι : Type*} (S : ι → ι → ℝ × ℝ → ℝ × ℝ → Prop) (B : Set (ℝ × ℝ)) (m : ι) (u : ι → ℝ × ℝ) :
    Set (ℝ × ℝ) :=
  {p | p ∈ B ∧ ∀ j, j ≠ m → S m j p (u j)}
def Spaced {ι : Type*} (M : ℝ) (c₁ c₂ : ι → ZMod 2) (u : ι → ℝ × ℝ) : Prop :=
  ∀ j k, (u j = u k ∧ c₁ j = c₁ k ∧ c₂ j = c₂ k) ∨ 5 * M ≤ |(u j).1 - (u k).1|
theorem mover {ι : Type*} [DecidableEq ι] {S : ι → ι → ℝ × ℝ → ℝ × ℝ → Prop} {B : Set (ℝ × ℝ)}
    (hs : ∀ i j p q, S i j p q → S j i q p) {m : ι} {u : ι → ℝ × ℝ} (hu : u ∈ Conf S B) {q : ℝ × ℝ}
    (h : JoinedIn (Free S B m u) (u m) q) : JoinedIn (Conf S B) u (Function.update u m q) := by
  have h1 := h.map (f := fun r => Function.update u m r) (continuous_const.update m continuous_id)
  rw [Function.update_eq_self] at h1
  refine h1.mono ?_
  rintro _ ⟨r, hr, rfl⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · by_cases hi : i = m
    · subst hi
      simpa using hr.1
    · simpa [Function.update_of_ne hi] using hu.1 i
  · by_cases hi : i = m
    · subst hi
      simpa [Function.update_of_ne hij.symm] using hr.2 j hij.symm
    · by_cases hj : j = m
      · subst hj
        simpa [Function.update_of_ne hi] using hs _ _ _ _ (hr.2 i hi)
      · simpa [Function.update_of_ne hi, Function.update_of_ne hj] using hu.2 i j hij
section Plane
variable {ι : Type*} {M : ℝ} {T : AddSubgroup ℝ} {φ : T →+ ZMod 2} {c₁ c₂ : ι → ZMod 2}
  {S : ι → ι → ℝ × ℝ → ℝ × ℝ → Prop} {L R H : ℝ} {m : ι} {u : ι → ℝ × ℝ}
theorem cross_free (hS : Rules M T φ c₁ c₂ S) {p q : ℝ × ℝ} (hp : p ∈ Box L R H) (hq : q ∈ Box L R H)
    (hpq : p.1 ≤ q.1) (fp : ∀ j, j ≠ m → 2 * M < |p.1 - (u j).1|)
    (fq : ∀ j, j ≠ m → 2 * M < |q.1 - (u j).1|)
    (hn : ∀ j, j ≠ m → p.1 < (u j).1 → (u j).1 < q.1 → False) :
    JoinedIn (Free S (Box L R H) m u) p q := by
  refine JoinedIn.ofLine (f := fun t : ℝ => p + t • (q - p)) (by fun_prop) (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨((convex_Icc L R).prod (convex_Icc 0 H)).add_smul_sub_mem hp hq ht, fun j hj =>
    hS.far _ _ _ _ ?_⟩
  have h1 : 0 ≤ t * (q.1 - p.1) := mul_nonneg ht.1 (sub_nonneg.2 hpq)
  have h2 : t * (q.1 - p.1) ≤ q.1 - p.1 := mul_le_of_le_one_left (sub_nonneg.2 hpq) ht.2
  change 2 * M < |p.1 + t * (q.1 - p.1) - (u j).1|
  have h3 := fp j hj
  have h4 := fq j hj
  rcases lt_or_ge p.1 (u j).1 with h | h
  · have h5 : q.1 ≤ (u j).1 := not_lt.1 fun h6 => hn j hj h h6
    rw [abs_of_nonpos (by linarith)] at h4
    exact lt_abs.2 (Or.inr (by linarith))
  · rw [abs_of_nonneg (by linarith)] at h3
    exact lt_abs.2 (Or.inl (by linarith))
theorem cross_one (hS : Rules M T φ c₁ c₂ S) (hM : 0 < M) {τ₁ : T} (h0 : 0 ≤ (τ₁ : ℝ))
    (h1 : (τ₁ : ℝ) ≤ M) (hφ : φ τ₁ = 1) (hsp : Spaced M c₁ c₂ u) {j : ι}
    (hh : 5 * M ≤ (u j).2 ∧ (u j).2 ≤ 35 * M) {d : ℝ} (hd : 2 * M < d) (hd' : d ≤ 5 / 2 * M)
    (hL : L ≤ (u j).1 - d) (hR : (u j).1 + d ≤ R) :
    ∃ h ∈ Icc (0 : ℝ) (40 * M), ∃ h' ∈ Icc (0 : ℝ) (40 * M),
      JoinedIn (Free S (Box L R (40 * M)) m u) ((u j).1 - d, h) ((u j).1 + d, h') := by
  obtain ⟨hh1, hh2⟩ := hh
  obtain ⟨τ, t0, t1, hne⟩ : ∃ τ : T, 0 ≤ (τ : ℝ) ∧ (τ : ℝ) ≤ M ∧ c₁ m + φ τ ≠ c₁ j := by
    by_cases h : c₁ m = c₁ j
    · refine ⟨τ₁, h0, h1, ?_⟩
      rw [hφ, h]
      simp
    · exact ⟨0, by simp, by simpa using hM.le, by simpa using h⟩
  refine ⟨(u j).2 - d - τ, ⟨by linarith, by linarith⟩, (u j).2 + d - τ,
    ⟨by linarith, by linarith⟩, ?_⟩
  refine JoinedIn.ofLine
    (f := fun t : ℝ => ((u j).1 - d + t * (2 * d), (u j).2 - d - τ + t * (2 * d)))
    (by fun_prop) (by simp) (by ext <;> dsimp only <;> ring) ?_
  rintro _ ⟨t, ht, rfl⟩
  have a1 : 0 ≤ t * (2 * d) := mul_nonneg ht.1 (by linarith)
  have a2 : t * (2 * d) ≤ 2 * d := mul_le_of_le_one_left (by linarith) ht.2
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, fun k _ => ?_⟩
  · dsimp only
    linarith
  · dsimp only
    linarith
  · dsimp only
    linarith
  · dsimp only
    linarith
  rcases hsp j k with ⟨e, e1, -⟩ | e
  · refine hS.one _ _ _ _ τ ?_ (e1 ▸ hne)
    rw [← e]
    dsimp only
    ring
  · refine hS.far _ _ _ _ ?_
    dsimp only
    rcases le_abs.1 e with e | e
    · exact lt_abs.2 (Or.inl (by linarith))
    · exact lt_abs.2 (Or.inr (by linarith))
theorem cross [Finite ι] (hS : Rules M T φ c₁ c₂ S) (hM : 0 < M) {τ₁ : T} (h0 : 0 ≤ (τ₁ : ℝ))
    (h1 : (τ₁ : ℝ) ≤ M) (hφ : φ τ₁ = 1) (hsp : Spaced M c₁ c₂ u)
    (hh : ∀ j, 5 * M ≤ (u j).2 ∧ (u j).2 ≤ 35 * M) (n : ℕ) :
    ∀ p q : ℝ × ℝ, p ∈ Box L R (40 * M) → q ∈ Box L R (40 * M) → p.1 ≤ q.1 →
      (∀ j, j ≠ m → 2 * M < |p.1 - (u j).1|) → (∀ j, j ≠ m → 2 * M < |q.1 - (u j).1|) →
      {j | p.1 < (u j).1 ∧ (u j).1 < q.1}.ncard ≤ n →
      JoinedIn (Free S (Box L R (40 * M)) m u) p q := by
  induction n with
  | zero =>
    intro p q hp hq hpq fp fq hc
    exact cross_free hS hp hq hpq fp fq fun j _ h2 h3 =>
      ((Set.ncard_pos (Set.toFinite {j | p.1 < (u j).1 ∧ (u j).1 < q.1})).2 ⟨j, h2, h3⟩).ne' (Nat.le_zero.1 hc)
  | succ n ih =>
    intro p q hp hq hpq fp fq hc
    by_cases hex : ∃ j, j ≠ m ∧ p.1 < (u j).1 ∧ (u j).1 < q.1
    · obtain ⟨j, hj, j1, j2⟩ := hex
      have f1 := fp j hj
      have f2 := fq j hj
      rw [abs_of_neg (by linarith)] at f1
      rw [abs_of_pos (by linarith)] at f2
      obtain ⟨d, hd, d1, d2, d3⟩ : ∃ d, 2 * M < d ∧ d ≤ 5 / 2 * M ∧ d ≤ (u j).1 - p.1 ∧
          d ≤ q.1 - (u j).1 :=
        ⟨min (5 / 2 * M) (min ((u j).1 - p.1) (q.1 - (u j).1)),
          lt_min (by linarith) (lt_min (by linarith) (by linarith)), min_le_left _ _,
          (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
      have p1 := hp.1.1
      have q1 := hq.1.2
      obtain ⟨h, hh1, h', hh2, J⟩ := cross_one (L := L) (R := R) (m := m) hS hM h0 h1 hφ hsp (hh j) hd d1
        (by linarith) (by linarith)
      refine (ih p ((u j).1 - d, h) hp ⟨⟨?_, ?_⟩, hh1⟩ ?_ fp ?_ ?_).trans
        (J.trans (ih ((u j).1 + d, h') q ⟨⟨?_, ?_⟩, hh2⟩ hq ?_ ?_ fq ?_))
      · dsimp only
        linarith
      · dsimp only
        linarith
      · dsimp only
        linarith
      · intro k _
        dsimp only
        rcases hsp j k with ⟨e, -⟩ | e
        · rw [← e]
          exact lt_abs.2 (Or.inr (by linarith))
        · rcases le_abs.1 e with e | e
          · exact lt_abs.2 (Or.inl (by linarith))
          · exact lt_abs.2 (Or.inr (by linarith))
      · refine Nat.le_of_lt_succ ((Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (Set.toFinite _)).trans_le hc)
        · rintro k ⟨k1, k2⟩
          dsimp only at k2
          exact ⟨k1, by linarith⟩
        · have := (hsub (show j ∈ _ from ⟨j1, j2⟩)).2
          dsimp only at this
          linarith
      · dsimp only
        linarith
      · dsimp only
        linarith
      · dsimp only
        linarith
      · intro k _
        dsimp only
        rcases hsp j k with ⟨e, -⟩ | e
        · rw [← e]
          exact lt_abs.2 (Or.inl (by linarith))
        · rcases le_abs.1 e with e | e
          · exact lt_abs.2 (Or.inl (by linarith))
          · exact lt_abs.2 (Or.inr (by linarith))
      · refine Nat.le_of_lt_succ ((Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩ (Set.toFinite _)).trans_le hc)
        · rintro k ⟨k1, k2⟩
          dsimp only at k1
          exact ⟨by linarith, k2⟩
        · have := (hsub (show j ∈ _ from ⟨j1, j2⟩)).1
          dsimp only at this
          linarith
    · exact cross_free hS hp hq hpq fp fq fun j hj h2 h3 => hex ⟨j, hj, h2, h3⟩
theorem stair (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1}) {D μ : ℝ} (hD : 0 < D) (hμ : 0 < μ) :
    ∃ x h : ℝ → ℝ, Continuous x ∧ Continuous h ∧ x 0 = 0 ∧ h 0 = 0 ∧ x 1 = D ∧
      ∀ t ∈ Icc (0 : ℝ) 1, -(2 * μ) ≤ x t ∧ x t ≤ D ∧ |h t| ≤ μ ∧
        (t = 0 ∨ (∃ τ : T, x t - h t = (τ : ℝ) ∧ φ τ = 1) ∨
          ∃ τ : T, x t - 2 * h t = (τ : ℝ) ∧ φ τ = 1) := by
  obtain ⟨τ, hτ, hanti, h0, hstep, hτR⟩ := Helper6.exists_steps hd hD hμ
  obtain ⟨a, b, ha, hb, ha0, hb0, ha1, hb1, hab⟩ := Helper6.staircase hanti h0 hstep
  have hpos : 0 < τ 0 := hD.trans_le hτR
  have τ0 : ∀ n, 0 ≤ τ n := fun n => hanti.antitone.le_of_tendsto h0 n
  have hg : Continuous fun u => 2 * a u - b u := by fun_prop
  have h00 : 2 * a 0 - b 0 = 0 := by
    rw [ha0, hb0]
    ring
  obtain ⟨t₀, ⟨ht, hDt⟩, hleast⟩ :=
    (isCompact_Icc.inter_right (isClosed_le continuous_const hg)).exists_isLeast
      (s := Icc 0 (τ 0) ∩ {u | D ≤ 2 * a u - b u}) ⟨τ 0, ⟨hpos.le, le_rfl⟩, show D ≤ 2 * a (τ 0) - b (τ 0) by
        rw [ha1, hb1]
        linarith⟩
  have heq : 2 * a t₀ - b t₀ = D := by
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc ht.1 hg.continuousOn
      (show D ∈ Icc (2 * a 0 - b 0) (2 * a t₀ - b t₀) from ⟨by rw [h00]; exact hD.le, hDt⟩)
    have := hleast ⟨⟨hu.1, hu.2.trans ht.2⟩, hu'.ge⟩
    rwa [le_antisymm hu.2 this] at hu'
  have hlt : 0 < t₀ := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, h00] at heq
      linarith
    · exact h
  refine ⟨fun t => 2 * a (t * t₀) - b (t * t₀), fun t => a (t * t₀) - b (t * t₀), by fun_prop,
    by fun_prop, by simp [ha0, hb0], by simp [ha0, hb0], by simpa using heq, fun t ht' => ?_⟩
  have hu1 : t * t₀ ≤ t₀ := mul_le_of_le_one_left hlt.le ht'.2
  have hle : 2 * a (t * t₀) - b (t * t₀) ≤ D := by
    by_contra hc
    have h5 := hleast ⟨⟨mul_nonneg ht'.1 hlt.le, hu1.trans ht.2⟩, (not_le.1 hc).le⟩
    rw [le_antisymm hu1 h5] at hc
    exact hc heq.le
  rcases ht'.1.eq_or_lt with h | h
  · subst h
    refine ⟨?_, hle, ?_, Or.inl rfl⟩ <;> simp [ha0, hb0, hμ.le]
  · obtain ⟨h1, h2⟩ := hab (t * t₀) ⟨mul_pos h hlt, hu1.trans ht.2⟩
    have h3 := abs_le.1 h2
    refine ⟨?_, hle, h2, Or.inr ?_⟩
    · rcases h1 with ⟨n, hn⟩ | ⟨n, hn⟩
      · have := τ0 n
        dsimp only
        linarith
      · have := τ0 n
        dsimp only
        linarith
    · rcases h1 with ⟨n, hn⟩ | ⟨n, hn⟩
      · obtain ⟨k1, k2⟩ := hτ n
        exact Or.inl ⟨⟨τ n, k1⟩, by dsimp only; linarith, k2⟩
      · obtain ⟨k1, k2⟩ := hτ n
        exact Or.inr ⟨⟨τ n, k1⟩, by dsimp only; linarith, k2⟩
theorem exit (hS : Rules M T φ c₁ c₂ S) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) (hL : L ≤ -ε)
    (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1}) (hsp : Spaced M c₁ c₂ u) (h1 : 0 ≤ (u m).1)
    (h2 : (u m).1 + 5 / 2 * M ≤ R) (h3 : 5 * M ≤ (u m).2) (h4 : (u m).2 ≤ 35 * M) :
    ∃ h ∈ Icc (0 : ℝ) (40 * M),
      JoinedIn (Free S (Box L R (40 * M)) m u) (u m) ((u m).1 + 5 / 2 * M, h) := by
  have m1 : min ε M ≤ ε := min_le_left _ _
  have m2 : min ε M ≤ M := min_le_right _ _
  obtain ⟨x, h, hx, hh, x0, h0, x1, H⟩ := stair (D := 5 / 2 * M) (μ := min ε M / 2) hd (by linarith)
    (half_pos (lt_min hε hM))
  have hb : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (u m).2 + h t ∧ (u m).2 + h t ≤ 40 * M := fun t ht => by
    have := abs_le.1 (H t ht).2.2.1
    constructor <;> linarith
  refine ⟨(u m).2 + h 1, hb 1 (by simp), JoinedIn.ofLine
    (f := fun t : ℝ => ((u m).1 + x t, (u m).2 + h t)) (by fun_prop) (by simp [x0, h0])
    (by simp [x1]) ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨H1, H2, -, H4⟩ := H t ht
  refine ⟨⟨⟨?_, ?_⟩, hb t ht⟩, fun k hk => ?_⟩
  · dsimp only
    linarith
  · dsimp only
    linarith
  rcases hsp m k with ⟨e, e1, e2⟩ | e
  · rw [← e]
    rcases H4 with rfl | ⟨τ, hτ, hφ⟩ | ⟨τ, hτ, hφ⟩
    · simpa [x0, h0] using hS.same m k (u m) hk.symm
    · refine hS.one _ _ _ _ τ ?_ ?_
      · rw [← hτ]
        dsimp only
        ring
      · rw [hφ, e1]
        simp
    · refine hS.two _ _ _ _ τ ?_ ?_
      · rw [← hτ]
        dsimp only
        ring
      · rw [hφ, e2]
        simp
  · refine hS.far _ _ _ _ ?_
    dsimp only
    rcases le_abs.1 e with e | e
    · exact lt_abs.2 (Or.inl (by linarith))
    · exact lt_abs.2 (Or.inr (by linarith))
noncomputable def kap (c : ZMod 2) : ℝ := if c = 0 then 0 else 1
theorem kap_cases (c d : ZMod 2) : (c = d ∧ kap c = kap d) ∨ (c ≠ d ∧ kap c = 0 ∧ kap d = 1) ∨
    (c ≠ d ∧ kap c = 1 ∧ kap d = 0) := by
  have h : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  rcases h c with rfl | rfl <;> rcases h d with rfl | rfl <;> simp [kap]
theorem kap_nonneg (c : ZMod 2) : 0 ≤ kap c := by
  unfold kap
  split_ifs <;> norm_num
theorem kap_le_one (c : ZMod 2) : kap c ≤ 1 := by
  unfold kap
  split_ifs <;> norm_num
noncomputable def cl (M : ℝ) (c d : ZMod 2) : ℝ × ℝ :=
  (10 * M * kap c + 5 * M * kap d, 20 * M + 10 * M * kap c + 5 / 2 * M * kap d)
theorem slide_one (hS : Rules M T φ c₁ c₂ S) (hM : 0 < M) (hL : L ≤ 0) (hR : 10 * M ≤ R) :
    JoinedIn (Conf S (Box L R (40 * M))) (fun _ => ((0 : ℝ), 20 * M))
      (fun i => (10 * M * kap (c₁ i), 20 * M + 10 * M * kap (c₁ i))) := by
  refine JoinedIn.ofLine
    (f := fun (t : ℝ) (i : ι) => (10 * M * (kap (c₁ i) * t), 20 * M + 10 * M * (kap (c₁ i) * t)))
    (by fun_prop) (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h1 : 0 ≤ M * (kap (c₁ i) * t) := mul_nonneg hM.le (mul_nonneg (kap_nonneg _) ht.1)
    have h2 : M * (kap (c₁ i) * t) ≤ M :=
      mul_le_of_le_one_right hM.le (mul_le_one₀ (kap_le_one _) ht.1 ht.2)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith
  · by_cases h : c₁ i = c₁ j
    · dsimp only
      rw [h]
      exact hS.same i j _ hij
    · exact hS.one _ _ _ _ 0 (by simp) (by simpa using h)
theorem slide_two (hS : Rules M T φ c₁ c₂ S) (hM : 0 < M) (hL : L ≤ 0) (hR : 15 * M ≤ R) :
    JoinedIn (Conf S (Box L R (40 * M)))
      (fun i => (10 * M * kap (c₁ i), 20 * M + 10 * M * kap (c₁ i)))
      (fun i => cl M (c₁ i) (c₂ i)) := by
  refine JoinedIn.ofLine
    (f := fun (t : ℝ) (i : ι) => (10 * M * kap (c₁ i) + 5 * M * (kap (c₂ i) * t),
      20 * M + 10 * M * kap (c₁ i) + 5 / 2 * M * (kap (c₂ i) * t)))
    (by fun_prop) (by simp) (by simp [cl]) ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · have h1 : 0 ≤ M * (kap (c₂ i) * t) := mul_nonneg hM.le (mul_nonneg (kap_nonneg _) ht.1)
    have h2 : M * (kap (c₂ i) * t) ≤ M :=
      mul_le_of_le_one_right hM.le (mul_le_one₀ (kap_le_one _) ht.1 ht.2)
    have h3 : 0 ≤ M * kap (c₁ i) := mul_nonneg hM.le (kap_nonneg _)
    have h4 : M * kap (c₁ i) ≤ M := mul_le_of_le_one_right hM.le (kap_le_one _)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> dsimp only <;> linarith
  · have h1 : 0 ≤ M * t := mul_nonneg hM.le ht.1
    have h2 : M * t ≤ M := mul_le_of_le_one_right hM.le ht.2
    rcases kap_cases (c₁ i) (c₁ j) with ⟨h, h'⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩
    · by_cases k : c₂ i = c₂ j
      · dsimp only
        rw [h, k]
        exact hS.same i j _ hij
      · refine hS.two _ _ _ _ 0 ?_ (by simpa using k)
        dsimp only
        rw [h', ZeroMemClass.coe_zero]
        ring
    · refine hS.far _ _ _ _ (lt_abs.2 (Or.inr ?_))
      dsimp only
      rw [a, b]
      rcases kap_cases (c₂ i) (c₂ j) with ⟨-, k⟩ | ⟨-, k, l⟩ | ⟨-, k, l⟩
      · rw [k]
        linarith
      · rw [k, l]
        linarith
      · rw [k, l]
        linarith
    · refine hS.far _ _ _ _ (lt_abs.2 (Or.inl ?_))
      dsimp only
      rw [a, b]
      rcases kap_cases (c₂ i) (c₂ j) with ⟨-, k⟩ | ⟨-, k, l⟩ | ⟨-, k, l⟩
      · rw [k]
        linarith
      · rw [k, l]
        linarith
      · rw [k, l]
        linarith
theorem cl_bounds (hM : 0 < M) (c d : ZMod 2) : 0 ≤ (cl M c d).1 ∧ (cl M c d).1 ≤ 15 * M ∧
    20 * M ≤ (cl M c d).2 ∧ (cl M c d).2 ≤ 35 * M := by
  have h1 : 0 ≤ M * kap c := mul_nonneg hM.le (kap_nonneg _)
  have h2 : M * kap c ≤ M := mul_le_of_le_one_right hM.le (kap_le_one _)
  have h3 : 0 ≤ M * kap d := mul_nonneg hM.le (kap_nonneg _)
  have h4 : M * kap d ≤ M := mul_le_of_le_one_right hM.le (kap_le_one _)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold cl <;> dsimp only <;> linarith
theorem cl_spaced (hM : 0 < M) : Spaced M c₁ c₂ fun i => cl M (c₁ i) (c₂ i) := by
  intro j k
  dsimp only [cl]
  rcases kap_cases (c₁ j) (c₁ k) with ⟨h, h'⟩ | ⟨-, a, b⟩ | ⟨-, a, b⟩
  · rcases kap_cases (c₂ j) (c₂ k) with ⟨l, l'⟩ | ⟨-, l, l'⟩ | ⟨-, l, l'⟩
    · exact Or.inl ⟨by rw [h', l'], h, l⟩
    · refine Or.inr (le_abs.2 (Or.inr ?_))
      rw [h', l, l']
      linarith
    · refine Or.inr (le_abs.2 (Or.inl ?_))
      rw [h', l, l']
      linarith
  · refine Or.inr (le_abs.2 (Or.inr ?_))
    rw [a, b]
    have h1 : 0 ≤ M * kap (c₂ k) := mul_nonneg hM.le (kap_nonneg _)
    have h2 : M * kap (c₂ j) ≤ M := mul_le_of_le_one_right hM.le (kap_le_one _)
    linarith
  · refine Or.inr (le_abs.2 (Or.inl ?_))
    rw [a, b]
    have h1 : 0 ≤ M * kap (c₂ j) := mul_nonneg hM.le (kap_nonneg _)
    have h2 : M * kap (c₂ k) ≤ M := mul_le_of_le_one_right hM.le (kap_le_one _)
    linarith
noncomputable def stage [DecidableEq ι] (M : ℝ) (c₁ c₂ : ι → ZMod 2) (X : ι → ℝ) (A : Finset ι) (i : ι) :
    ℝ × ℝ :=
  if i ∈ A then (X i, 20 * M) else cl M (c₁ i) (c₂ i)
theorem stage_spaced [DecidableEq ι] (hM : 0 < M) {X : ι → ℝ} (hX : ∀ i, 20 * M ≤ X i)
    (hXX : ∀ i j, i ≠ j → 10 * M ≤ |X i - X j|) (A : Finset ι) :
    Spaced M c₁ c₂ (stage M c₁ c₂ X A) := by
  intro j k
  by_cases hj : j ∈ A
  · by_cases hk : k ∈ A
    · by_cases hjk : j = k
      · subst hjk
        exact Or.inl ⟨rfl, rfl, rfl⟩
      · refine Or.inr ?_
        simp only [stage, hj, hk, if_true]
        linarith [hXX j k hjk]
    · refine Or.inr (le_abs.2 (Or.inl ?_))
      simp only [stage, hj, hk, if_true, if_false]
      linarith [hX j, (cl_bounds hM (c₁ k) (c₂ k)).2.1]
  · by_cases hk : k ∈ A
    · refine Or.inr (le_abs.2 (Or.inr ?_))
      simp only [stage, hj, hk, if_true, if_false]
      linarith [hX k, (cl_bounds hM (c₁ j) (c₂ j)).2.1]
    · simp only [stage, hj, hk, if_false]
      exact cl_spaced hM j k
theorem park [Finite ι] [DecidableEq ι] (hS : Rules M T φ c₁ c₂ S) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε)
    (hL : L ≤ -ε) (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1}) {X : ι → ℝ}
    (hX : ∀ i, 20 * M ≤ X i) (hXR : ∀ i, X i ≤ R)
    (hXX : ∀ i j, i ≠ j → 10 * M ≤ |X i - X j|)
    (hC : (fun i => cl M (c₁ i) (c₂ i)) ∈ Conf S (Box L R (40 * M))) (A : Finset ι) :
    JoinedIn (Conf S (Box L R (40 * M))) (fun i => cl M (c₁ i) (c₂ i)) (stage M c₁ c₂ X A) := by
  induction A using Finset.induction_on with
  | empty =>
    have h0 : stage M c₁ c₂ X ∅ = fun i => cl M (c₁ i) (c₂ i) := by
      funext i
      simp [stage]
    rw [h0]
    exact JoinedIn.refl hC
  | insert m A hm ih =>
    obtain ⟨τ₁, ⟨hτ, hφ⟩, t0, t1⟩ := hd.exists_between hM
    have hsp : Spaced M c₁ c₂ (stage M c₁ c₂ X A) := stage_spaced hM hX hXX A
    have um : stage M c₁ c₂ X A m = cl M (c₁ m) (c₂ m) := if_neg hm
    obtain ⟨b1, b2, b3, b4⟩ := cl_bounds hM (c₁ m) (c₂ m)
    have Xm := hX m
    have XR := hXR m
    obtain ⟨h, hh, J⟩ := exit (R := R) (m := m) hS hM hε hL hd hsp (by rw [um]; exact b1)
      (by rw [um]; linarith) (by rw [um]; linarith) (by rw [um]; exact b4)
    have hall : ∀ j, 5 * M ≤ (stage M c₁ c₂ X A j).2 ∧ (stage M c₁ c₂ X A j).2 ≤ 35 * M := by
      intro j
      by_cases hj : j ∈ A
      · simp only [stage, hj, if_true]
        constructor <;> linarith
      · simp only [stage, hj, if_false]
        obtain ⟨-, -, b5, b6⟩ := cl_bounds hM (c₁ j) (c₂ j)
        constructor <;> linarith
    have J2 := cross (L := L) (R := R) (m := m) hS hM (τ₁ := ⟨τ₁, hτ⟩) t0.le t1.le hφ hsp hall _
      ((stage M c₁ c₂ X A m).1 + 5 / 2 * M, h) (X m, 20 * M)
      ⟨⟨by rw [um]; dsimp only; linarith, by rw [um]; dsimp only; linarith⟩, hh⟩
      ⟨⟨by dsimp only; linarith, XR⟩, ⟨by dsimp only; linarith, by dsimp only; linarith⟩⟩
      (by rw [um]; dsimp only; linarith) ?_ ?_ le_rfl
    · have J3 := ih.trans (mover hS.symm ih.target_mem (J.trans J2))
      convert J3 using 1
      funext i
      by_cases hi : i = m
      · subst hi
        simp [stage]
      · simp [stage, hi]
    · intro j _
      dsimp only
      rcases hsp m j with ⟨e, -⟩ | e
      · rw [← e]
        exact lt_abs.2 (Or.inl (by linarith))
      · rcases le_abs.1 e with e | e
        · exact lt_abs.2 (Or.inl (by linarith))
        · exact lt_abs.2 (Or.inr (by linarith))
    · intro j hj
      dsimp only
      by_cases hjA : j ∈ A
      · simp only [stage, hjA, if_true]
        linarith [hXX m j hj.symm]
      · simp only [stage, hjA, if_false]
        exact lt_abs.2 (Or.inl (by linarith [(cl_bounds hM (c₁ j) (c₂ j)).2.1]))
theorem plan [Finite ι] (hS : Rules M T φ c₁ c₂ S) (hM : 0 < M) {ε : ℝ} (hε : 0 < ε) (hL : L ≤ -ε)
    (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1}) (hR : 15 * M ≤ R) {X : ι → ℝ}
    (hX : ∀ i, 20 * M ≤ X i) (hXR : ∀ i, X i ≤ R) (hXX : ∀ i j, i ≠ j → 10 * M ≤ |X i - X j|) :
    JoinedIn (Conf S (Box L R (40 * M))) (fun _ => ((0 : ℝ), (0 : ℝ))) (fun i => (X i, (0 : ℝ))) := by
  classical
  have := Fintype.ofFinite ι
  have hL0 : L ≤ 0 := by linarith
  have J0 : JoinedIn (Conf S (Box L R (40 * M))) (fun _ => ((0 : ℝ), (0 : ℝ)))
      (fun _ => ((0 : ℝ), 20 * M)) := by
    refine JoinedIn.ofLine (f := fun (t : ℝ) (_ : ι) => ((0 : ℝ), 20 * M * t)) (by fun_prop) (by simp)
      (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 : 0 ≤ M * t := mul_nonneg hM.le ht.1
    have h2 : M * t ≤ M := mul_le_of_le_one_right hM.le ht.2
    refine ⟨fun i => ⟨⟨hL0, ?_⟩, ⟨?_, ?_⟩⟩, fun i j hij => hS.same i j _ hij⟩ <;> dsimp only <;> linarith
  have J1 := slide_one (L := L) (R := R) hS hM hL0 (by linarith)
  have J2 := slide_two (L := L) (R := R) hS hM hL0 hR
  have J3 := park hS hM hε hL hd hX hXR hXX J2.target_mem Finset.univ
  have J4 : JoinedIn (Conf S (Box L R (40 * M))) (stage M c₁ c₂ X Finset.univ)
      (fun i => (X i, (0 : ℝ))) := by
    refine JoinedIn.ofLine (f := fun (t : ℝ) (i : ι) => (X i, 20 * M * (1 - t))) (by fun_prop)
      (by funext i; simp [stage]) (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    have h1 : 0 ≤ M * t := mul_nonneg hM.le ht.1
    have h2 : M * t ≤ M := mul_le_of_le_one_right hM.le ht.2
    refine ⟨fun i => ⟨⟨?_, hXR i⟩, ⟨?_, ?_⟩⟩, fun i j hij => hS.far i j _ _ ?_⟩
    · have := hX i
      dsimp only
      linarith
    · dsimp only
      linarith
    · dsimp only
      linarith
    · have := hXX i j hij
      dsimp only
      linarith
  exact J0.trans (J1.trans (J2.trans (J3.trans J4)))
end Plane
section Space
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}
noncomputable def disp (e z : F) (K : ℝ) (p : ℝ × ℝ) : F := p.1 • e - (p.2 / K) • z
def Apart (e z : F) (K : ℝ) (P : ι → Set F) (i j : ι) (p q : ℝ × ℝ) : Prop :=
  Disjoint ((fun x => x + disp e z K p) '' P i) ((fun x => x + disp e z K q) '' P j)
theorem rules {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {M K : ℝ} (hK : K ≠ 0)
    {T : AddSubgroup ℝ} {φ : T →+ ZMod 2} {s : ℝ → ZMod 2} (hs : ∀ x (τ : T), s (x + τ) = s x + φ τ)
    {P : ι → Set F} {c₁ c₂ : ι → ZMod 2} (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hPM : ∀ i, ∀ x ∈ P i, ‖x‖ ≤ M ∧ s (inner ℝ x e + K * inner ℝ x z) = c₁ i ∧
      s (inner ℝ x e + 2 * K * inner ℝ x z) = c₂ i) :
    Rules M T φ c₁ c₂ (Apart e z K P) := by
  have hze : inner ℝ z e = 0 := by
    rw [real_inner_comm]
    exact hez
  have k1 : ∀ x p, inner ℝ (x + disp e z K p) e = inner ℝ x e + p.1 := fun x p => by
    simp [disp, inner_add_left, inner_sub_left, inner_smul_left, he, hze]
  have k2 : ∀ x p, inner ℝ (x + disp e z K p) z = inner ℝ x z - p.2 / K := fun x p => by
    simp [disp, inner_add_left, inner_smul_left, hz, hez, sub_eq_add_neg]
  have hx1 : ∀ x y p q, y + disp e z K q = x + disp e z K p →
      inner ℝ y e = inner ℝ x e + p.1 - q.1 := fun x y p q h => by
    have h1 := congrArg (fun v => inner ℝ v e) h
    rw [k1, k1] at h1
    linarith
  have hx2 : ∀ x y p q, y + disp e z K q = x + disp e z K p →
      K * inner ℝ y z = K * inner ℝ x z - p.2 + q.2 := fun x y p q h => by
    have h1 := congrArg (fun v => K * inner ℝ v z) h
    rw [k2, k2, mul_sub, mul_sub, mul_div_cancel₀ _ hK, mul_div_cancel₀ _ hK] at h1
    linarith
  refine ⟨fun i j p q h => h.symm, fun i j p q h => ?_, fun i j p q τ hτ hne => ?_,
    fun i j p q τ hτ hne => ?_, fun i j p hij => ?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := hx1 x y p q hxy
    have h2 := (abs_real_inner_le_norm x e).trans (show ‖x‖ * ‖e‖ ≤ M by rw [he, mul_one]; exact (hPM i x hx).1)
    have h3 := (abs_real_inner_le_norm y e).trans (show ‖y‖ * ‖e‖ ≤ M by rw [he, mul_one]; exact (hPM j y hy).1)
    rw [abs_le] at h2 h3
    refine absurd h (not_lt.2 (abs_le.2 ⟨?_, ?_⟩)) <;> linarith
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := hx1 x y p q hxy
    have h2 := hx2 x y p q hxy
    have h3 : inner ℝ y e + K * inner ℝ y z = inner ℝ x e + K * inner ℝ x z + τ := by linarith
    refine hne ?_
    rw [← (hPM i x hx).2.1, ← (hPM j y hy).2.1, h3, hs]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 := hx1 x y p q hxy
    have h2 := hx2 x y p q hxy
    have h3 : inner ℝ y e + 2 * K * inner ℝ y z = inner ℝ x e + 2 * K * inner ℝ x z + τ := by linarith
    refine hne ?_
    rw [← (hPM i x hx).2.2, ← (hPM j y hy).2.2, h3, hs]
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    exact Set.disjoint_left.1 (hP hij) hx (add_right_cancel hxy ▸ hy)
theorem extraction_of_labels [Finite ι] {T : AddSubgroup ℝ} {φ : T →+ ZMod 2}
    (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1})
    {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {M ε R : ℝ} (hM : 0 < M)
    (hε : 0 < ε) (hR : 15 * M ≤ R) {s : ℝ → ZMod 2} (hs : ∀ x (τ : T), s (x + τ) = s x + φ τ)
    {P : ι → Set F} {c₁ c₂ : ι → ZMod 2} (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hPM : ∀ i, ∀ x ∈ P i, ‖x‖ ≤ M ∧ s (inner ℝ x e + 40 * M / ε * inner ℝ x z) = c₁ i ∧
      s (inner ℝ x e + 2 * (40 * M / ε) * inner ℝ x z) = c₂ i)
    {X : ι → ℝ} (hX : ∀ i, 20 * M ≤ X i ∧ X i ≤ R) (hXX : ∀ i j, i ≠ j → 10 * M ≤ |X i - X j|) :
    ∃ v : ι → ℝ → F, (∀ i, Continuous (v i)) ∧ (∀ i, v i 0 = 0) ∧ (∀ i, v i 1 = X i • e) ∧
      (∀ i t, ∃ x y : ℝ, v i t = x • e - y • z ∧ -ε ≤ x ∧ x ≤ R ∧ 0 ≤ y ∧ y ≤ ε) ∧
      ∀ t, Pairwise fun i j =>
        Disjoint ((fun p => p + v i t) '' P i) ((fun p => p + v j t) '' P j) := by
  have hK : 0 < 40 * M / ε := by positivity
  obtain ⟨γ, hγ⟩ := plan (L := -ε) (rules he hz hez hK.ne' hs hP hPM) hM hε le_rfl hd hR
    (fun i => (hX i).1) (fun i => (hX i).2) hXX
  have hmem : ∀ t : ℝ, γ.extend t ∈ Conf (Apart e z (40 * M / ε) P) (Box (-ε) R (40 * M)) :=
    fun t => hγ (Set.projIcc 0 1 zero_le_one t)
  have hc := γ.continuous_extend
  refine ⟨fun i t => disp e z (40 * M / ε) (γ.extend t i), fun i => ?_, fun i => ?_, fun i => ?_,
    fun i t => ?_, fun t i j hij => (hmem t).2 i j hij⟩
  · have := (continuous_apply i).comp hc
    unfold disp
    fun_prop
  · simp [disp]
  · simp [disp]
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := (hmem t).1 i
    refine ⟨_, _, rfl, h1, h2, div_nonneg h3 hK.le, ?_⟩
    rw [div_le_iff₀ hK]
    have : ε * (40 * M / ε) = 40 * M := by field_simp
    rw [this]
    exact h4
end Space
end Extract
end
namespace Slot
theorem elb_cross {κ₁ κ₂ c h : ℝ} :
    0 ≤ c*(Chain.elb κ₁ κ₂ c h).2 - h*(Chain.elb κ₁ κ₂ c h).1 := by
  have e : c*(Chain.elb κ₁ κ₂ c h).2 - h*(Chain.elb κ₁ κ₂ c h).1
      = Real.sqrt (κ₁^2/(c^2+h^2) - ((c^2+h^2+κ₁^2-κ₂^2)/(2*(c^2+h^2)))^2)*(c^2+h^2) := by
    simp only [Chain.elb]; ring
  rw [e]
  exact mul_nonneg (Real.sqrt_nonneg _) (by positivity)
theorem elb_fst_pos {κ₁ κ₂ c h : ℝ} (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁) (hc : 0 < c) (hh : h ≤ 0) :
    0 < (Chain.elb κ₁ κ₂ c h).1 := by
  have h1 : 0 < κ₁^2 - κ₂^2 := by nlinarith
  have h2 : 0 < (c^2+h^2+κ₁^2-κ₂^2)/(2*(c^2+h^2)) :=
    div_pos (by nlinarith [sq_nonneg h, sq_nonneg c]) (by positivity)
  have h3 := Real.sqrt_nonneg (κ₁^2/(c^2+h^2) - ((c^2+h^2+κ₁^2-κ₂^2)/(2*(c^2+h^2)))^2)
  have h4 := mul_pos h2 hc
  have h5 := mul_nonneg h3 (neg_nonneg.2 hh)
  simp only [Chain.elb]
  linarith
theorem elb_snd_abs {κ₁ κ₂ c h : ℝ} (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁)
    (h1 : (κ₁-κ₂)^2 ≤ c^2+h^2) (h2 : c^2+h^2 ≤ (κ₁+κ₂)^2) :
    |(Chain.elb κ₁ κ₂ c h).2| ≤ κ₁ := by
  have h3 := Chain.elb_sq_zero hκ' h1 h2
  simp only [Chain.sq, Prod.fst_zero, Prod.snd_zero, sub_zero] at h3
  have h4 : (Chain.elb κ₁ κ₂ c h).2^2 ≤ κ₁^2 := by
    linarith [sq_nonneg (Chain.elb κ₁ κ₂ c h).1]
  have h5 := sq_le_sq.mp h4
  rwa [abs_of_pos (hκ.trans hκ')] at h5
theorem elbow_core {c₀ c h x y x₀ y₀ κ₁ κ₂ : ℝ} (hc₀ : 0 < c₀) (hcc : c₀ ≤ c) (hh : h < 0)
    (hx : 0 < x) (hx₀ : 0 < x₀) (e1 : x^2+y^2 = κ₁^2) (e0 : x₀^2+y₀^2 = κ₁^2)
    (f1 : (x-c)^2+(y-h)^2 = κ₂^2) (f0 : (x₀-c₀)^2+(y₀-h)^2 = κ₂^2)
    (g1 : 0 ≤ c*y-h*x) (hy : y < h) : y₀ ≤ y := by
  by_contra hlt
  have hlt' : 0 < y₀ - y := by linarith [not_le.1 hlt]
  have hh' : 0 < -h := by linarith
  have hc : 0 < c := by linarith
  have h1 : c < x := by
    by_contra hxc
    have a1 := mul_pos hc (sub_pos.2 hy)
    have a2 := mul_nonneg hh'.le (sub_nonneg.2 (not_lt.1 hxc))
    linarith
  have h2 : (x-c)^2 ≤ (x-c₀)^2 := by
    have a1 := mul_nonneg (sub_nonneg.2 hcc) (show 0 ≤ 2*x-c-c₀ by linarith)
    linarith
  have h3 : 2*((x₀-x)*c₀+(y₀-y)*h)
      = ((x-c₀)^2+(y-h)^2) - ((x₀-c₀)^2+(y₀-h)^2) := by linear_combination e0 - e1
  have h4 : 0 ≤ (x₀-x)*c₀+(y₀-y)*h := by linarith
  have h5 : 0 < x₀ - x := by
    by_contra hn
    have a1 := mul_nonneg (show 0 ≤ x - x₀ by linarith [not_lt.1 hn]) hc₀.le
    have a2 := mul_pos hlt' hh'
    linarith
  have h6 : (x₀-x)*(x₀+x)+(y₀-y)*(y₀+y) = 0 := by linear_combination e0 - e1
  have h7 : 0 ≤ (y₀-y)*(h*(x₀+x)-c₀*(y₀+y)) := by
    have a1 := mul_nonneg h4 (add_pos hx₀ hx).le
    have a2 : ((x₀-x)*c₀+(y₀-y)*h)*(x₀+x) = (y₀-y)*(h*(x₀+x)-c₀*(y₀+y)) := by
      linear_combination c₀*h6
    rwa [a2] at a1
  have h8 : 0 ≤ h*(x₀+x)-c₀*(y₀+y) := (mul_nonneg_iff_of_pos_left hlt').1 h7
  have h9 : 0 ≤ (c-c₀)*(-y) := mul_nonneg (sub_nonneg.2 hcc) (by linarith)
  have h10 := mul_pos hc₀ hlt'
  have h11 := mul_pos hh' h5
  linarith
theorem elb_height_mono {κ₁ κ₂ h A c₀ c : ℝ} (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁) (hh : h < 0)
    (hc₀ : 0 < c₀) (hcc : c₀ ≤ c)
    (h0 : (κ₁-κ₂)^2 ≤ c₀^2+h^2) (h0' : c₀^2+h^2 ≤ (κ₁+κ₂)^2)
    (h1 : (κ₁-κ₂)^2 ≤ c^2+h^2) (h1' : c^2+h^2 ≤ (κ₁+κ₂)^2)
    (hA : 0 < A + h) (hw : 0 < A + (Chain.elb κ₁ κ₂ c₀ h).2) :
    0 < A + (Chain.elb κ₁ κ₂ c h).2 := by
  by_contra hn
  have e1 := Chain.elb_sq_zero hκ' h1 h1'
  have e0 := Chain.elb_sq_zero hκ' h0 h0'
  have f1 := Chain.elb_sq_end hκ' h1 h1'
  have f0 := Chain.elb_sq_end hκ' h0 h0'
  simp only [Chain.sq, Prod.fst_zero, Prod.snd_zero, sub_zero] at e1 e0 f1 f0
  have := elbow_core hc₀ hcc hh (elb_fst_pos hκ hκ' (hc₀.trans_le hcc) hh.le)
    (elb_fst_pos hκ hκ' hc₀ hh.le) e1 e0 f1 f0 elb_cross (by linarith)
  linarith
theorem slot_elbow {κ₁ κ₂ h A c₀ c₁ : ℝ} (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁) (hh : h < 0)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : (κ₁-κ₂)^2 < c₀^2+h^2 ∧ c₀^2+h^2 < (κ₁+κ₂)^2)
    (h1 : (κ₁-κ₂)^2 < c₁^2+h^2 ∧ c₁^2+h^2 < (κ₁+κ₂)^2)
    (hA : 0 < A + h) (hw₀ : 0 < A + (Chain.elb κ₁ κ₂ c₀ h).2)
    (hw₁ : 0 < A + (Chain.elb κ₁ κ₂ c₁ h).2) :
    ∀ c ∈ Set.uIcc c₀ c₁, 0 < c ∧ (κ₁-κ₂)^2 < c^2+h^2 ∧ c^2+h^2 < (κ₁+κ₂)^2 ∧
      0 < A + (Chain.elb κ₁ κ₂ c h).2 ∧ 0 < (Chain.elb κ₁ κ₂ c h).1 ∧
      |(Chain.elb κ₁ κ₂ c h).2| ≤ κ₁ := by
  have main : ∀ {u v : ℝ}, 0 < u → (κ₁-κ₂)^2 < u^2+h^2 → u^2+h^2 < (κ₁+κ₂)^2 →
      v^2+h^2 < (κ₁+κ₂)^2 → 0 < A + (Chain.elb κ₁ κ₂ u h).2 → ∀ c, u ≤ c → c ≤ v →
      0 < c ∧ (κ₁-κ₂)^2 < c^2+h^2 ∧ c^2+h^2 < (κ₁+κ₂)^2 ∧
      0 < A + (Chain.elb κ₁ κ₂ c h).2 ∧ 0 < (Chain.elb κ₁ κ₂ c h).1 ∧
      |(Chain.elb κ₁ κ₂ c h).2| ≤ κ₁ := by
    intro u v hu a1 a2 a3 a4 c huc hcv
    have hc : 0 < c := hu.trans_le huc
    have b1 : u^2 ≤ c^2 := pow_le_pow_left₀ hu.le huc 2
    have b2 : c^2 ≤ v^2 := pow_le_pow_left₀ hc.le hcv 2
    have b3 : (κ₁-κ₂)^2 < c^2+h^2 := by linarith
    have b4 : c^2+h^2 < (κ₁+κ₂)^2 := by linarith
    exact ⟨hc, b3, b4, elb_height_mono hκ hκ' hh hu huc a1.le a2.le b3.le b4.le hA a4,
      elb_fst_pos hκ hκ' hc hh.le, elb_snd_abs hκ hκ' b3.le b4.le⟩
  intro c hc
  rcases le_total c₀ c₁ with hle | hle
  · rw [Set.uIcc_of_le hle] at hc
    exact main hc₀ h0.1 h0.2 h1.2 hw₀ c hc.1 hc.2
  · rw [Set.uIcc_of_ge hle] at hc
    exact main hc₁ h1.1 h1.2 h0.2 hw₁ c hc.1 hc.2
end Slot
namespace Slot
noncomputable abbrev cfg {ι : Type*} (m : ℕ) (b : ℝ) (ρ κ₁ κ₂ : ι → ℝ) (a : ι → ℝ × ℝ)
    (Λ c h : ι → ℝ) (x : ι × Chain.Jt m) : ℝ × ℝ :=
  Chain.jpos m b (ρ x.1) (κ₁ x.1) (κ₂ x.1) (a x.1) (Λ x.1) (c x.1) (h x.1) x.2
def low {m : ℕ} : Bool ⊕ Fin (m+1) → Chain.Jt m
  | Sum.inl s => Sum.inl s
  | Sum.inr j => Sum.inr (Sum.inl j)
theorem ring_lt {κ δ x e f : ℝ} (he : 0 < e) (hκ : 0 < κ) (hef : e^2+f^2 = κ^2)
    (hx : |x| < 2*δ) : |(e+x)^2+f^2-κ^2| < 4*κ*δ+4*δ^2 := by
  have h0 : (e+x)^2+f^2-κ^2 = 2*e*x+x^2 := by linear_combination hef
  have hδ : 0 < δ := by linarith [abs_nonneg x]
  have h1 : e ≤ κ := by
    by_contra hn
    nlinarith [sq_nonneg f, not_le.1 hn]
  obtain ⟨h2, h3⟩ := abs_lt.1 hx
  have h4 := mul_nonneg (sub_nonneg.2 h1) hδ.le
  have h5 := mul_pos he (show 0 < x + 2*δ by linarith)
  have h6 := mul_pos he (show 0 < 2*δ - x by linarith)
  have h7 := mul_pos (show 0 < x + 2*δ by linarith) (show 0 < 2*δ - x by linarith)
  have h8 : 0 < δ^2 := by positivity
  rw [h0, abs_lt]
  constructor
  · linarith [sq_nonneg x]
  · linarith
theorem slot_sep {ι : Type*} {m : ℕ} (hm : 0 < m) {T : Set ℝ} {δ γ b : ℝ}
    (hT : ∀ τ ∈ T, |τ| < δ) {ρ κ₁ κ₂ c h Λ : ι → ℝ} {a : ι → ℝ × ℝ} (i : ι)
    (hκ : 0 < κ₂ i) (hκ' : κ₂ i < κ₁ i) (hδ0 : 0 < δ) (hδ1 : 2*δ ≤ κ₂ i)
    (hδ2 : 2*δ ≤ κ₁ i - κ₂ i) (hδ3 : 4*κ₁ i*δ + 4*δ^2 ≤ γ)
    (hΛ : 0 ≤ Λ i) (hh : h i < 0) (hE : 0 < (Chain.elb (κ₁ i) (κ₂ i) (c i) (h i)).1)
    (hd1 : (κ₁ i - κ₂ i)^2 ≤ c i^2 + h i^2) (hd2 : c i^2 + h i^2 ≤ (κ₁ i + κ₂ i)^2)
    (hG : ∀ k, (a i).2 + κ₁ i < (a k).2 + Chain.gZ (ρ k) b (Λ k/m))
    (hgen : ∀ k, k ≠ i → ∀ l : Bool ⊕ Fin (m+1),
      γ ≤ |Chain.sq (cfg m b ρ κ₁ κ₂ a Λ c h (k, low l)) ((a i).1 + Λ i, (a i).2) - κ₁ i^2|)
    (hp : ∀ k, k ≠ i → ∀ l : Bool ⊕ Fin (m+1),
      (cfg m b ρ κ₁ κ₂ a Λ c h (k, low l)).2 ≠ (a i).2 + h i)
    (hrest : ∀ x y : ι × Chain.Jt m, x ≠ y → (x.1 = i → x.2.isRight = true) →
      (y.1 = i → y.2.isRight = true) →
      Chain.Sep T (cfg m b ρ κ₁ κ₂ a Λ c h x) (cfg m b ρ κ₁ κ₂ a Λ c h y)) :
    Pairwise fun x y : ι × Chain.Jt m =>
      Chain.Sep T (cfg m b ρ κ₁ κ₂ a Λ c h x) (cfg m b ρ κ₁ κ₂ a Λ c h y) := by
  have hκ₁ : 0 < κ₁ i := hκ.trans hκ'
  have hw := Chain.elb_sq_zero hκ' hd1 hd2
  have hwp := Chain.elb_sq_end hκ' hd1 hd2
  simp only [Chain.sq, Prod.fst_zero, Prod.snd_zero, sub_zero] at hw hwp
  have hE2 : (Chain.elb (κ₁ i) (κ₂ i) (c i) (h i)).2 ≤ κ₁ i := by
    by_contra hn
    nlinarith [not_le.1 hn, sq_nonneg (Chain.elb (κ₁ i) (κ₂ i) (c i) (h i)).1]
  have hwlow : ∀ k, k ≠ i → ∀ l : Bool ⊕ Fin (m+1),
      Chain.Sep T (cfg m b ρ κ₁ κ₂ a Λ c h (i, Sum.inl true))
        (cfg m b ρ κ₁ κ₂ a Λ c h (k, low l)) := by
    intro k hk l τ hτ τ' hτ' he hz
    have h1 := hgen k hk l
    generalize cfg m b ρ κ₁ κ₂ a Λ c h (k, low l) = u at h1 he hz
    simp only [cfg, Chain.jpos, Prod.fst_add, Prod.snd_add] at he hz
    have h2 : |τ - τ'| < 2*δ := by
      have := abs_lt.1 (hT τ hτ)
      have := abs_lt.1 (hT τ' hτ')
      rw [abs_lt]; constructor <;> linarith
    have h3 := ring_lt hE hκ₁ hw h2
    have h4 : u.1 - ((a i).1 + Λ i)
        = (Chain.elb (κ₁ i) (κ₂ i) (c i) (h i)).1 + (τ - τ') := by linarith
    have h5 : u.2 - (a i).2 = (Chain.elb (κ₁ i) (κ₂ i) (c i) (h i)).2 := by linarith
    simp only [Chain.sq, h4, h5] at h1
    linarith
  have key : ∀ (s : Bool) (y : ι × Chain.Jt m), y ≠ (i, Sum.inl s) →
      Chain.Sep T (cfg m b ρ κ₁ κ₂ a Λ c h (i, Sum.inl s)) (cfg m b ρ κ₁ κ₂ a Λ c h y) := by
    have hpw : Chain.Sep T (cfg m b ρ κ₁ κ₂ a Λ c h (i, Sum.inl false))
        (cfg m b ρ κ₁ κ₂ a Λ c h (i, Sum.inl true)) := by
      refine Chain.sep_of_sq hT ?_
      have h2 : (2 * δ) ^ 2 ≤ κ₂ i ^ 2 := pow_le_pow_left₀ (by linarith) hδ1 2
      simp only [cfg, Chain.jpos, Chain.sq, Prod.fst_add, Prod.snd_add]
      linarith
    rintro s ⟨k, v⟩ hne
    rcases v with s' | (j | j)
    · by_cases hk : k = i
      · rw [hk] at hne ⊢
        cases s <;> cases s'
        · exact absurd rfl hne
        · exact hpw
        · exact hpw.symm
        · exact absurd rfl hne
      · cases s
        · exact Chain.sep_of_ne (hp k hk (Sum.inl s')).symm
        · exact hwlow k hk (Sum.inl s')
    · by_cases hk : k = i
      · rw [hk]
        cases s
        · refine Chain.sep_of_ne ?_
          simp only [cfg, Chain.jpos]
          linarith
        · intro τ hτ τ' hτ' he hz
          simp only [cfg, Chain.jpos, Prod.fst_add, Prod.snd_add, add_eq_left] at he hz
          have h1 := hw
          rw [hz] at h1
          have h2 : (Chain.elb (κ₁ i) (κ₂ i) (c i) (h i)).1 = κ₁ i := by
            have h3 : (Chain.elb (κ₁ i) (κ₂ i) (c i) (h i)).1 ^ 2 = κ₁ i ^ 2 := by linarith
            exact (sq_eq_sq₀ hE.le hκ₁.le).1 h3
          have hm' : (0 : ℝ) < m := by exact_mod_cast hm
          have h4 : ((j : ℕ) : ℝ) * Λ i / m ≤ Λ i := by
            have h5 : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.2
            rw [div_le_iff₀ hm']
            nlinarith
          have h7 := abs_lt.1 (hT τ hτ)
          have h8 := abs_lt.1 (hT τ' hτ')
          rw [h2] at he
          linarith
      · cases s
        · exact Chain.sep_of_ne (hp k hk (Sum.inr j)).symm
        · exact hwlow k hk (Sum.inr j)
    · have h1 := hG k
      refine Chain.sep_of_ne (ne_of_lt ?_)
      cases s
      · simp only [cfg, Chain.jpos, Prod.snd_add]
        linarith
      · simp only [cfg, Chain.jpos, Prod.snd_add]
        linarith
  have mv : ∀ y : ι × Chain.Jt m, ¬ (y.1 = i → y.2.isRight = true) →
      ∃ s, y = (i, Sum.inl s) := by
    rintro ⟨k, s | v⟩ hy
    · have hk : k = i := by
        by_contra hk
        exact hy (fun h => absurd h hk)
      exact ⟨s, by rw [hk]⟩
    · exact absurd (fun _ => rfl) hy
  intro x y hne
  by_cases hx : x.1 = i → x.2.isRight = true
  · by_cases hy : y.1 = i → y.2.isRight = true
    · exact hrest x y hne hx hy
    · obtain ⟨s, rfl⟩ := mv y hy
      exact (key s x hne).symm
  · obtain ⟨s, rfl⟩ := mv x hx
    exact key s y hne.symm
theorem cfg_update {ι : Type*} [DecidableEq ι] {m : ℕ} {b : ℝ} {ρ κ₁ κ₂ c h Λ : ι → ℝ}
    {a : ι → ℝ × ℝ} (i : ι) (s : ℝ) (x : ι × Chain.Jt m) (hx : x.1 = i → x.2.isRight = true) :
    cfg m b ρ κ₁ κ₂ a Λ (Function.update c i s) h x = cfg m b ρ κ₁ κ₂ a Λ c h x := by
  obtain ⟨k, v⟩ := x
  by_cases hk : k = i
  · rcases v with s' | (j | j)
    · exact absurd (hx hk) (by simp)
    · rfl
    · rfl
  · simp only [cfg, Function.update_of_ne hk]
end Slot
namespace Slot
theorem slot_path {ι : Type*} [DecidableEq ι] {m : ℕ} (hm : 0 < m) {T : Set ℝ} {δ γ b : ℝ}
    (hT : ∀ τ ∈ T, |τ| < δ) {ρ κ₁ κ₂ c h Λ : ι → ℝ} {a : ι → ℝ × ℝ} (i : ι) {c₀ c₁ : ℝ}
    (hκ : 0 < κ₂ i) (hκ' : κ₂ i < κ₁ i) (hδ0 : 0 < δ) (hδ1 : 2*δ ≤ κ₂ i)
    (hδ2 : 2*δ ≤ κ₁ i - κ₂ i) (hδ3 : 4*κ₁ i*δ + 4*δ^2 ≤ γ)
    (hΛ : 0 ≤ Λ i) (hh : h i < 0) (hA : 0 < (a i).2 + h i) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : (κ₁ i - κ₂ i)^2 < c₀^2 + h i^2 ∧ c₀^2 + h i^2 < (κ₁ i + κ₂ i)^2)
    (h1 : (κ₁ i - κ₂ i)^2 < c₁^2 + h i^2 ∧ c₁^2 + h i^2 < (κ₁ i + κ₂ i)^2)
    (hw₀ : 0 < (a i).2 + (Chain.elb (κ₁ i) (κ₂ i) c₀ (h i)).2)
    (hw₁ : 0 < (a i).2 + (Chain.elb (κ₁ i) (κ₂ i) c₁ (h i)).2)
    (hG : ∀ k, (a i).2 + κ₁ i < (a k).2 + Chain.gZ (ρ k) b (Λ k/m))
    (hgen : ∀ k, k ≠ i → ∀ l : Bool ⊕ Fin (m+1),
      γ ≤ |Chain.sq (cfg m b ρ κ₁ κ₂ a Λ c h (k, low l)) ((a i).1 + Λ i, (a i).2) - κ₁ i^2|)
    (hp : ∀ k, k ≠ i → ∀ l : Bool ⊕ Fin (m+1),
      (cfg m b ρ κ₁ κ₂ a Λ c h (k, low l)).2 ≠ (a i).2 + h i)
    (hrest : ∀ x y : ι × Chain.Jt m, x ≠ y → (x.1 = i → x.2.isRight = true) →
      (y.1 = i → y.2.isRight = true) →
      Chain.Sep T (cfg m b ρ κ₁ κ₂ a Λ c h x) (cfg m b ρ κ₁ κ₂ a Λ c h y)) :
    ∀ s ∈ Set.uIcc c₀ c₁, 0 < s ∧ (κ₁ i - κ₂ i)^2 < s^2 + h i^2 ∧
      s^2 + h i^2 < (κ₁ i + κ₂ i)^2 ∧
      0 < (a i).2 + (Chain.elb (κ₁ i) (κ₂ i) s (h i)).2 ∧
      0 < (Chain.elb (κ₁ i) (κ₂ i) s (h i)).1 ∧
      Pairwise fun x y : ι × Chain.Jt m =>
        Chain.Sep T (cfg m b ρ κ₁ κ₂ a Λ (Function.update c i s) h x)
          (cfg m b ρ κ₁ κ₂ a Λ (Function.update c i s) h y) := by
  intro s hs
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := slot_elbow hκ hκ' hh hc₀ hc₁ h0 h1 hA hw₀ hw₁ s hs
  refine ⟨a1, a2, a3, a4, a5, ?_⟩
  have hkl : ∀ k, k ≠ i → ∀ l : Bool ⊕ Fin (m+1),
      cfg m b ρ κ₁ κ₂ a Λ (Function.update c i s) h (k, low l)
        = cfg m b ρ κ₁ κ₂ a Λ c h (k, low l) := fun k hk l =>
    cfg_update i s (k, low l) (fun h => absurd h hk)
  refine slot_sep hm hT i hκ hκ' hδ0 hδ1 hδ2 hδ3 hΛ hh ?_ ?_ ?_ hG ?_ ?_ ?_
  · rw [Function.update_self]; exact a5
  · rw [Function.update_self]; exact a2.le
  · rw [Function.update_self]; exact a3.le
  · intro k hk l
    rw [hkl k hk l]; exact hgen k hk l
  · intro k hk l
    rw [hkl k hk l]; exact hp k hk l
  · intro x y hxy hx hy
    rw [cfg_update i s x hx, cfg_update i s y hy]
    exact hrest x y hxy hx hy
end Slot
namespace Slot
theorem exists_avoid {ι : Type*} [Finite ι] {I : ι → Set ℝ} (hI : ∀ i, (I i).Infinite)
    (B : ι → ι → ℝ → ℝ → Prop)
    (h1 : ∀ i k, i ≠ k → ∀ y ∈ I k, {x | B i k x y}.Finite)
    (h2 : ∀ i k, i ≠ k → ∀ x ∈ I i, {y | B i k x y}.Finite) :
    ∃ X : ι → ℝ, (∀ i, X i ∈ I i) ∧ ∀ i k, i ≠ k → ¬ B i k (X i) (X k) := by
  classical
  have := Fintype.ofFinite ι
  have step : ∀ s : Finset ι, ∃ X : ι → ℝ, (∀ i, X i ∈ I i) ∧
      ∀ i ∈ s, ∀ k ∈ s, i ≠ k → ¬ B i k (X i) (X k) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      choose X hX using fun i => (hI i).nonempty
      exact ⟨X, hX, by simp⟩
    | insert j s hj ih =>
      obtain ⟨X, hX, hB⟩ := ih
      have hfin : (⋃ k ∈ s, ({x | B j k x (X k)} ∪ {x | B k j (X k) x})).Finite := by
        refine s.finite_toSet.biUnion (fun k hk => ?_)
        have hjk : j ≠ k := fun h => hj (h ▸ hk)
        exact (h1 j k hjk _ (hX k)).union (h2 k j hjk.symm _ (hX k))
      obtain ⟨x, hx, hx'⟩ := ((hI j).sdiff hfin).nonempty
      simp only [Set.mem_iUnion, not_exists, Set.mem_union, Set.mem_ofPred_eq, not_or] at hx'
      refine ⟨Function.update X j x, fun i => ?_, ?_⟩
      · by_cases hij : i = j
        · rw [hij, Function.update_self]; exact hx
        · rw [Function.update_of_ne hij]; exact hX i
      · intro i hi k hk hik
        rcases Finset.mem_insert.1 hi with hi' | hi' <;> rcases Finset.mem_insert.1 hk with hk' | hk'
        · exact absurd (hi'.trans hk'.symm) hik
        · have hkj : k ≠ j := fun h => hj (h ▸ hk')
          rw [hi', Function.update_self, Function.update_of_ne hkj]
          exact (hx' k hk').1
        · have hij : i ≠ j := fun h => hj (h ▸ hi')
          rw [hk', Function.update_self, Function.update_of_ne hij]
          exact (hx' i hi').2
        · have hkj : k ≠ j := fun h => hj (h ▸ hk')
          have hij : i ≠ j := fun h => hj (h ▸ hi')
          rw [Function.update_of_ne hkj, Function.update_of_ne hij]
          exact hB i hi' k hk' hik
  obtain ⟨X, hX, hB⟩ := step Finset.univ
  exact ⟨X, hX, fun i k => hB i (Finset.mem_univ _) k (Finset.mem_univ _)⟩
theorem finite_quad {p : ℝ} (hp : p ≠ 0) (r s K : ℝ) : {x : ℝ | (p*x+r)^2 + s = K}.Finite := by
  refine (Set.toFinite {(Real.sqrt (K-s) - r)/p, (-Real.sqrt (K-s) - r)/p}).subset ?_
  intro x hx
  have h1 : (p*x+r)^2 = K-s := by
    have : (p*x+r)^2 + s = K := hx
    linarith
  have h2 : 0 ≤ K-s := by rw [← h1]; positivity
  have h3 : (p*x+r)^2 = Real.sqrt (K-s)^2 := by rw [Real.sq_sqrt h2, h1]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h4 | h4
  · left
    rw [eq_div_iff hp]; linarith
  · right
    rw [Set.mem_singleton_iff, eq_div_iff hp]; linarith
theorem slot_generic {ι L : Type*} [Finite ι] [Finite L] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).Infinite) (q : ι → ℝ × ℝ) (u : ι → L → ℝ × ℝ) (be : ι → L → ℝ) (K : ι → ℝ) :
    ∃ X : ι → ℝ, (∀ i, X i ∈ I i) ∧ ∃ γ > 0, ∀ i k, k ≠ i → ∀ l,
      γ ≤ |((u k l).1 + be k l * X k - ((q i).1 + X i))^2 + ((u k l).2 - (q i).2)^2 - K i| := by
  classical
  have hF : ∀ i, {x : ℝ | ∃ k l, be k l = 0 ∧
      ((u k l).1 - ((q i).1 + x))^2 + ((u k l).2 - (q i).2)^2 = K i}.Finite := by
    intro i
    have h : (⋃ z : ι × L, {x : ℝ | ((-1)*x + ((u z.1 z.2).1 - (q i).1))^2
        + ((u z.1 z.2).2 - (q i).2)^2 = K i}).Finite :=
      Set.finite_iUnion (fun z => finite_quad (by norm_num) _ _ _)
    refine h.subset ?_
    rintro x ⟨k, l, -, hx⟩
    refine Set.mem_iUnion.2 ⟨(k, l), ?_⟩
    simp only [Set.mem_ofPred_eq]
    rw [← hx]; ring
  obtain ⟨X, hX, hB⟩ := exists_avoid (fun i => (hI i).sdiff (hF i))
    (fun i k x y => ∃ l, ((u k l).1 + be k l * y - ((q i).1 + x))^2
      + ((u k l).2 - (q i).2)^2 = K i)
    (by
      intro i k _ y _
      have h : (⋃ l : L, {x : ℝ | ((-1)*x + ((u k l).1 + be k l * y - (q i).1))^2
          + ((u k l).2 - (q i).2)^2 = K i}).Finite :=
        Set.finite_iUnion (fun l => finite_quad (by norm_num) _ _ _)
      refine h.subset ?_
      rintro x ⟨l, hx⟩
      refine Set.mem_iUnion.2 ⟨l, ?_⟩
      simp only [Set.mem_ofPred_eq]
      rw [← hx]; ring)
    (by
      intro i k _ x hx
      have h : (⋃ l : {l : L // be k l ≠ 0}, {y : ℝ | (be k l.1 * y + ((u k l.1).1 - ((q i).1 + x)))^2
          + ((u k l.1).2 - (q i).2)^2 = K i}).Finite :=
        Set.finite_iUnion (fun l => finite_quad l.2 _ _ _)
      refine h.subset ?_
      rintro y ⟨l, hy⟩
      by_cases hl : be k l = 0
      · refine absurd ⟨k, l, hl, ?_⟩ hx.2
        rw [← hy, hl]; ring
      · refine Set.mem_iUnion.2 ⟨⟨l, hl⟩, ?_⟩
        simp only [Set.mem_ofPred_eq]
        rw [← hy]; ring)
  refine ⟨X, fun i => (hX i).1, ?_⟩
  have hpos : ∀ z : {z : ι × ι × L // z.2.1 ≠ z.1},
      0 < |((u z.1.2.1 z.1.2.2).1 + be z.1.2.1 z.1.2.2 * X z.1.2.1 - ((q z.1.1).1 + X z.1.1))^2
        + ((u z.1.2.1 z.1.2.2).2 - (q z.1.1).2)^2 - K z.1.1| := fun z =>
    abs_pos.2 (sub_ne_zero.2 (fun h => hB z.1.1 z.1.2.1 z.2.symm ⟨z.1.2.2, h⟩))
  rcases isEmpty_or_nonempty {z : ι × ι × L // z.2.1 ≠ z.1} with he | hne
  · exact ⟨1, one_pos, fun i k hik l => he.elim ⟨(i, k, l), hik⟩⟩
  · obtain ⟨z, hz⟩ := Finite.exists_min (fun z : {z : ι × ι × L // z.2.1 ≠ z.1} =>
      |((u z.1.2.1 z.1.2.2).1 + be z.1.2.1 z.1.2.2 * X z.1.2.1 - ((q z.1.1).1 + X z.1.1))^2
        + ((u z.1.2.1 z.1.2.2).2 - (q z.1.1).2)^2 - K z.1.1|)
    exact ⟨_, hpos z, fun i k hik l => hz ⟨(i, k, l), hik⟩⟩
end Slot
namespace Slot
noncomputable def lowRate {m : ℕ} : Bool ⊕ Fin (m+1) → ℝ
  | Sum.inl _ => 1
  | Sum.inr j => ((j : ℕ) : ℝ)/m
theorem cfg_low_shift {ι : Type*} {m : ℕ} {b : ℝ} {ρ κ₁ κ₂ c h Λ X : ι → ℝ} {a : ι → ℝ × ℝ}
    (k : ι) (l : Bool ⊕ Fin (m+1)) :
    cfg m b ρ κ₁ κ₂ a (fun j => Λ j + X j) c h (k, low l)
      = ((cfg m b ρ κ₁ κ₂ a Λ c h (k, low l)).1 + lowRate l * X k,
          (cfg m b ρ κ₁ κ₂ a Λ c h (k, low l)).2) := by
  rcases l with (_ | _) | j
  · refine Prod.ext ?_ rfl
    change (a k).1 + (Λ k + X k) + c k = (a k).1 + Λ k + c k + 1 * X k
    ring
  · refine Prod.ext ?_ rfl
    change (a k).1 + (Λ k + X k) + (Chain.elb (κ₁ k) (κ₂ k) (c k) (h k)).1
      = (a k).1 + Λ k + (Chain.elb (κ₁ k) (κ₂ k) (c k) (h k)).1 + 1 * X k
    ring
  · refine Prod.ext ?_ rfl
    change (a k).1 + ((j : ℕ) : ℝ) * (Λ k + X k) / m
      = (a k).1 + ((j : ℕ) : ℝ) * Λ k / m + ((j : ℕ) : ℝ) / m * X k
    ring
theorem slot_generic_cfg {ι V : Type*} [Finite ι] [Finite V] {m : ℕ} {b : ℝ} {I : ι → Set ℝ}
    (hI : ∀ i, (I i).Infinite) (ρ κ₁ κ₂ h Λ : ι → ℝ) (a : ι → ℝ × ℝ) (c : V → ι → ℝ) :
    ∃ X : ι → ℝ, (∀ i, X i ∈ I i) ∧ ∃ γ > 0, ∀ i k, k ≠ i → ∀ (v : V) (l : Bool ⊕ Fin (m+1)),
      γ ≤ |Chain.sq (cfg m b ρ κ₁ κ₂ a (fun j => Λ j + X j) (c v) h (k, low l))
        ((a i).1 + (Λ i + X i), (a i).2) - κ₁ i^2| := by
  obtain ⟨X, hX, γ, hγ, H⟩ := slot_generic hI (fun i => ((a i).1 + Λ i, (a i).2))
    (fun k (z : V × (Bool ⊕ Fin (m+1))) => cfg m b ρ κ₁ κ₂ a Λ (c z.1) h (k, low z.2))
    (fun _ z => lowRate z.2) (fun i => κ₁ i^2)
  refine ⟨X, hX, γ, hγ, fun i k hik v l => ?_⟩
  have h1 := H i k hik (v, l)
  rw [cfg_low_shift]
  simp only [Chain.sq]
  rw [← add_assoc]
  exact h1
end Slot
namespace Turn
open Set
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
lemma trn_def (u v : F) (θ : ℝ) (x : F) : trn u v θ x =
    x + ((Real.cos θ - 1) * inner ℝ u x - Real.sin θ * inner ℝ v x) • u
      + (Real.sin θ * inner ℝ u x + (Real.cos θ - 1) * inner ℝ v x) • v := rfl
lemma trn_zero (u v x : F) : trn u v 0 x = x := by simp [trn_def]
lemma trn_origin (u v : F) (θ : ℝ) : trn u v θ 0 = 0 := by simp [trn_def]
lemma trn_trn {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (a b : ℝ) (x : F) :
    trn u v a (trn u v b x) = trn u v (a + b) x := by
  rw [trn_def u v a (trn u v b x), inner_u hu huv, inner_v hv huv, trn_def u v b x,
    trn_def u v (a + b) x, Real.cos_add, Real.sin_add]
  module
lemma trn_continuous (u v : F) : Continuous fun p : ℝ × F => trn u v p.1 p.2 := by
  unfold trn
  fun_prop
lemma trn_sub (u v : F) (θ : ℝ) (x y : F) : trn u v θ x - trn u v θ y = trn u v θ (x - y) := by
  simp only [trn_def, inner_sub_right]
  module
lemma trn_norm {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (θ : ℝ) (x : F) :
    ‖trn u v θ x‖ = ‖x‖ := by
  have h1 : inner ℝ (trn u v θ x) (trn u v θ x) = inner ℝ x x := by
    have h2 : inner ℝ x (trn u v θ x) = inner ℝ x x +
        ((Real.cos θ - 1) * inner ℝ u x - Real.sin θ * inner ℝ v x) * inner ℝ u x +
        (Real.sin θ * inner ℝ u x + (Real.cos θ - 1) * inner ℝ v x) * inner ℝ v x := by
      rw [trn_def, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right,
        real_inner_comm u x, real_inner_comm v x]
    have h3 : ∀ w : F, inner ℝ (trn u v θ x) w = inner ℝ x w +
        ((Real.cos θ - 1) * inner ℝ u x - Real.sin θ * inner ℝ v x) * inner ℝ u w +
        (Real.sin θ * inner ℝ u x + (Real.cos θ - 1) * inner ℝ v x) * inner ℝ v w := by
      intro w
      rw [trn_def, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    rw [h3, h2, inner_u hu huv, inner_v hv huv]
    linear_combination (inner ℝ u x ^ 2 + inner ℝ v x ^ 2) * Real.sin_sq_add_cos_sq θ
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
lemma trn_isometry {u v : F} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : inner ℝ u v = 0) (θ : ℝ) :
    Isometry (trn u v θ) :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm, trn_sub, trn_norm hu hv huv]
end Turn
namespace Two
open Set Motion Turn
section Metric
variable {E : Type*} [MetricSpace E] {β β' κ κ' μ : Type*}
def img (S : Sys E β κ μ) (g : E → E) : Sys E β κ μ where
  P := fun b => g '' S.P b
  x := fun k => g (S.x k)
  y := fun k => g (S.y k)
  a := S.a
  b := S.b
  h := fun m => g (S.h m)
  a' := S.a'
  b' := S.b'
theorem good_img {S : Sys E β κ μ} {g : E → E} (hg : Isometry g) {s : β → E → E}
    (h : Good (img S g) s) : Good S fun b x => s b (g x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun b => (h1 b).comp hg, fun i j hij => ?_, fun k => ?_, h4⟩
  · have := h2 hij
    simp only [img, image_image] at this
    exact this
  · exact (h3 k).trans (hg.dist_eq _ _)
theorem good_rigid {S : Sys E β κ μ} {g : E → E} (hg : Isometry g) {s : β → E → E}
    (h : Good S s) : Good S fun b x => g (s b x) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun b => hg.comp (h1 b), fun i j hij => ?_, fun k => (hg.dist_eq _ _).trans (h3 k),
    fun m => congrArg g (h4 m)⟩
  have := (disjoint_image_iff hg.injective).2 (h2 hij)
  simp only [image_image] at this
  exact this
def join (SR : Sys E β κ Empty) (SL : Sys E β' κ' Empty) (kr : β) (kl : β') (o : E) :
    Sys E (β ⊕ β') (κ ⊕ κ') Unit where
  P := Sum.elim SR.P SL.P
  x := Sum.elim SR.x SL.x
  y := Sum.elim SR.y SL.y
  a := Sum.elim (fun k => .inl (SR.a k)) fun k => .inr (SL.a k)
  b := Sum.elim (fun k => .inl (SR.b k)) fun k => .inr (SL.b k)
  h := fun _ => o
  a' := fun _ => .inl kr
  b' := fun _ => .inr kl
variable {SR : Sys E β κ Empty} {SL : Sys E β' κ' Empty} {kr : β} {kl : β'} {o : E}
theorem good_join {r : β → E → E} {l : β' → E → E} (hr : Good SR r) (hl : Good SL l)
    (hd : ∀ b b', Disjoint (r b '' SR.P b) (l b' '' SL.P b')) (ho : r kr o = l kl o) :
    Good (join SR SL kr kl o) (Sum.elim r l) := by
  refine ⟨?_, ?_, ?_, fun _ => ho⟩
  · rintro (b | b)
    · exact hr.1 b
    · exact hl.1 b
  · rintro (i | i) (j | j) hij
    · exact hr.2.1 fun h => hij (by rw [h])
    · exact hd i j
    · exact (hd j i).symm
    · exact hl.2.1 fun h => hij (by rw [h])
  · rintro (k | k)
    · exact hr.2.2.1 k
    · exact hl.2.2.1 k
theorem run_left {G : (β' → E → E) → Prop} {H : (β ⊕ β' → E → E) → Prop} {l l' : β' → E → E}
    (r : β → E → E) (hr : ∀ b, Continuous (r b)) (hG : ∀ s, G s → H (Sum.elim r s))
    (h : RP G l l') : RP H (Sum.elim r l) (Sum.elim r l') := by
  obtain ⟨Φ, h1, h2, rfl, rfl⟩ := h
  refine ⟨fun t => Sum.elim r (Φ t), ?_, fun t ht => hG _ (h2 t ht), rfl, rfl⟩
  rintro (b | b)
  · exact (hr b).comp continuous_snd
  · exact h1 b
theorem run_right {G : (β → E → E) → Prop} {H : (β ⊕ β' → E → E) → Prop} {r r' : β → E → E}
    (l : β' → E → E) (hl : ∀ b, Continuous (l b)) (hG : ∀ s, G s → H (Sum.elim s l))
    (h : RP G r r') : RP H (Sum.elim r l) (Sum.elim r' l) := by
  obtain ⟨Φ, h1, h2, rfl, rfl⟩ := h
  refine ⟨fun t => Sum.elim (Φ t) l, ?_, fun t ht => hG _ (h2 t ht), rfl, rfl⟩
  rintro (b | b)
  · exact h1 b
  · exact (hl b).comp continuous_snd
end Metric
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {β β' κ κ' : Type*}
  {SR : Sys F β κ Empty} {SL : Sys F β' κ' Empty} {kr : β} {kl : β'} {e z : F}
def Av {β κ μ : Type*} (S : Sys F β κ μ) (k : β) (s : β → F → F) : Prop :=
  Good S s ∧ (∀ b, ∀ p ∈ S.P b, s b p ≠ 0) ∧ s k 0 = 0
theorem turn_left (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {r : β → F → F}
    {l : β' → F → F} (hr : Good SR r) (hl : Good SL l) (r0 : r kr 0 = 0) (l0 : l kl 0 = 0)
    (r1 : ∀ b, ∀ p ∈ SR.P b, r b p ≠ 0) (l1 : ∀ b, ∀ p ∈ SL.P b, l b p ≠ 0) (α γ : ℝ)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ b b', Disjoint (r b '' SR.P b)
      ((fun x => trn e z (α + t * (γ - α)) (l b' x)) '' SL.P b')) :
    RP (Av (join SR SL kr kl 0) (.inl kr)) (Sum.elim r fun b x => trn e z α (l b x))
      (Sum.elim r fun b x => trn e z γ (l b x)) := by
  have h := RP.of_path (G := Av (join SR SL kr kl 0) (.inl kr))
    (fun t : ℝ => Sum.elim r fun b x => trn e z (α + t * (γ - α)) (l b x)) ?_ ?_
  · have e0 : α + 0 * (γ - α) = α := by ring
    have e1 : α + 1 * (γ - α) = γ := by ring
    simp only [e0, e1] at h
    exact h
  · rintro (b | b)
    · exact ((hr.1 b).continuous.comp continuous_snd).continuousOn
    · have hlb := (hl.1 b).continuous
      exact ((trn_continuous e z).comp (f := fun p : ℝ × F => (α + p.1 * (γ - α), l b p.2))
        (by fun_prop)).continuousOn
  · intro t ht
    refine ⟨good_join hr (good_rigid (trn_isometry he hz hez _) hl) (hd t ht) ?_, ?_, r0⟩
    · rw [r0, l0, trn_origin]
    · rintro (b | b) p hp
      · exact r1 b p hp
      · exact fun h => l1 b p hp ((trn_isometry he hz hez _).injective (h.trans (trn_origin e z _).symm))
theorem two_worlds (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0)
    (hXR : ∀ b, ∀ p ∈ SR.P b, 0 < inner ℝ e p ∧ inner ℝ z p ≤ 0)
    (hXL : ∀ b, ∀ p ∈ SL.P b, 0 < inner ℝ e p ∧ 0 ≤ inner ℝ z p)
    (hRL : ∀ b b', Disjoint (SR.P b) (SL.P b')) {sR : β → F → F} {sL : β' → F → F}
    (hR : RP (fun s => Good SR s ∧ (∀ b, ∀ p ∈ SR.P b, 0 < inner ℝ e (s b p) ∨
      (inner ℝ e (s b p) = 0 ∧ inner ℝ z (s b p) < 0)) ∧ s kr 0 = 0) (fun _ => id) sR)
    (hRe : ∀ b, ∀ p ∈ SR.P b, 0 ≤ inner ℝ e (sR b p) ∧ inner ℝ z (sR b p) ≤ 0)
    (hL : RP (fun s => Good (img SL (trn e z Real.pi)) s ∧
      (∀ b, ∀ p ∈ (img SL (trn e z Real.pi)).P b, inner ℝ e (s b p) ≤ 0 ∧ s b p ≠ 0) ∧ s kl 0 = 0) (fun _ => id) sL)
    (hLe : ∀ b, ∀ p ∈ (img SL (trn e z Real.pi)).P b, inner ℝ e (sL b p) ≤ 0 ∧ inner ℝ z (sL b p) ≤ 0)
    (hfin : ∀ b b', Disjoint (sR b '' SR.P b)
      (trn e z (-Real.pi) '' (sL b' '' (img SL (trn e z Real.pi)).P b'))) :
    RP (Av (join SR SL kr kl 0) (.inl kr)) (fun _ => id)
      (Sum.elim sR fun b p => trn e z (-Real.pi) (sL b (trn e z Real.pi p))) := by
  have hπ := Real.pi_pos
  have iso := trn_isometry he hz hez
  have tt := trn_trn he hz hez
  have GR : Good SR fun _ => id := hR.left.1
  have GL0 : Good SL fun _ x => trn e z Real.pi x := good_img (iso _) hL.left.1
  have GL1 : Good SL fun b x => sL b (trn e z Real.pi x) := good_img (iso _) hL.right.1
  have hL0 : sL kl (trn e z Real.pi 0) = 0 := by
    rw [trn_origin]
    exact hL.right.2.2
  have hLm : ∀ b, ∀ x ∈ SL.P b, inner ℝ e (sL b (trn e z Real.pi x)) ≤ 0 ∧
      inner ℝ z (sL b (trn e z Real.pi x)) ≤ 0 := fun b x hx => hLe b _ (mem_image_of_mem _ hx)
  have nz : ∀ p : F, 0 < inner ℝ e p → p ≠ 0 := fun p h h0 => by
    rw [h0, inner_zero_right] at h
    exact lt_irrefl _ h
  have nt : ∀ (θ : ℝ) (p : F), p ≠ 0 → trn e z θ p ≠ 0 := fun θ p hp h =>
    hp ((iso _).injective (h.trans (trn_origin e z _).symm))
  have nR : ∀ b, ∀ p ∈ SR.P b, id p ≠ 0 := fun b p hp => nz p (hXR b p hp).1
  have nS : ∀ s : β → F → F, (∀ b, ∀ p ∈ SR.P b, 0 < inner ℝ e (s b p) ∨
      (inner ℝ e (s b p) = 0 ∧ inner ℝ z (s b p) < 0)) → ∀ b, ∀ p ∈ SR.P b, s b p ≠ 0 := fun s hs b p hp h0 => by
    have h := hs b p hp
    rw [h0, inner_zero_right, inner_zero_right] at h
    rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  have nL0 : ∀ b, ∀ p ∈ SL.P b, trn e z Real.pi p ≠ 0 := fun b p hp => nt _ _ (nz p (hXL b p hp).1)
  have nL1 : ∀ b, ∀ p ∈ SL.P b, sL b (trn e z Real.pi p) ≠ 0 := fun b p hp =>
    (hL.right.2.1 b _ (mem_image_of_mem _ hp)).2
  have P0 := turn_left (kr := kr) (kl := kl) he hz hez GR GL0 rfl (trn_origin e z _) nR nL0 (-Real.pi) 0 <| by
    intro t ht b b'
    have h1 : 0 ≤ t * Real.pi := mul_nonneg ht.1 hπ.le
    have h2 : t * Real.pi ≤ Real.pi := mul_le_of_le_one_left hπ.le ht.2
    have h := half_disjoint he hz hez (hRL b b') (fun x hx => ⟨(hXR b x hx).1.le, (hXR b x hx).2⟩)
      (hXL b') h1 h2
    rw [image_id]
    have h3 : (fun x => trn e z (-Real.pi + t * (0 - -Real.pi)) (trn e z Real.pi x)) =
        trn e z (t * Real.pi) := by
      funext x
      rw [tt]
      congr 1
      ring
    rw [h3]
    exact h
  have P1 := run_left (H := Av (join SR SL kr kl 0) (.inl kr)) (fun _ => id) (fun _ => continuous_id)
    (fun s hs => hs) (RP.conj (G := fun l => Av (join SR SL kr kl 0) (.inl kr) (Sum.elim (fun _ => id) l))
      (fun _ => trn e z Real.pi) (fun _ => (iso _).continuous) (fun s hs => by
        refine ⟨good_join GR (good_img (iso _) hs.1) (fun b b' => ?_) ?_, ?_, rfl⟩
        · rw [Set.disjoint_left]
          rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
          have h1 := (hs.2.1 b' _ (mem_image_of_mem _ hq)).1
          have h2 := (hXR b p hp).1
          dsimp only [id] at h
          rw [h] at h1
          linarith
        · dsimp only [id]
          rw [trn_origin]
          exact hs.2.2.symm
        · rintro (b | b) p hp
          · exact nR b p hp
          · exact (hs.2.1 b _ (mem_image_of_mem _ hp)).2) hL)
  have P2 := turn_left (kr := kr) (kl := kl) he hz hez GR GL1 rfl hL0 nR nL1 0 (-(Real.pi / 2)) <| by
    intro t ht b b'
    have h1 : 0 ≤ t * (Real.pi / 2) := mul_nonneg ht.1 (by linarith)
    have h2 : t * (Real.pi / 2) ≤ Real.pi / 2 := mul_le_of_le_one_left (by linarith) ht.2
    have h3 : 0 + t * (-(Real.pi / 2) - 0) = -(t * (Real.pi / 2)) := by ring
    rw [h3, Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain ⟨k1, k2⟩ := hLm b' q hq
    have k3 := (hXR b p hp).1
    dsimp only [id] at h
    rw [← h, inner_u he hez, Real.cos_neg, Real.sin_neg] at k3
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h2⟩
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi h1 (by linarith)
    linarith [mul_nonneg hc (neg_nonneg.2 k1), mul_nonneg hs (neg_nonneg.2 k2)]
  have GL2 : Good SL fun b x => trn e z (-(Real.pi / 2)) (sL b (trn e z Real.pi x)) :=
    good_rigid (iso _) GL1
  have P3 := run_right (H := Av (join SR SL kr kl 0) (.inl kr))
    (fun b x => trn e z (-(Real.pi / 2)) (sL b (trn e z Real.pi x))) (fun b => (GL2.1 b).continuous)
    (fun s hs => by
      refine ⟨good_join hs.1 GL2 (fun b b' => ?_) ?_, ?_, hs.2.2⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
        obtain ⟨k1, k2⟩ := hLm b' q hq
        have k3 := hs.2.1 b p hp
        rw [← h, inner_u he hez, inner_v hz hez, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two,
          Real.sin_pi_div_two] at k3
        rcases k3 with k3 | ⟨-, k3⟩ <;> linarith
      · rw [hL0, trn_origin]
        exact hs.2.2
      · rintro (b | b) p hp
        · exact nS _ hs.2.1 b p hp
        · exact nt _ _ (nL1 b p hp)) hR
  have P4 := turn_left (kr := kr) (kl := kl) he hz hez hR.right.1 GL1 hR.right.2.2 hL0 (nS _ hR.right.2.1) nL1
    (-(Real.pi / 2)) (-Real.pi) <| by
    intro t ht b b'
    have h1 : 0 ≤ t * (Real.pi / 2) := mul_nonneg ht.1 (by linarith)
    have h2 : t * (Real.pi / 2) ≤ Real.pi / 2 := mul_le_of_le_one_left (by linarith) ht.2
    have h := quarter_disjoint (θ := Real.pi / 2 - t * (Real.pi / 2)) he hz hez (hfin b b')
      (by rintro _ ⟨p, hp, rfl⟩; exact hRe b p hp)
      (by
        rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        obtain ⟨k1, k2⟩ := hLe b' q hq
        rw [inner_u he hez, inner_v hz hez, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
        constructor <;> linarith) (by linarith) (by linarith)
    simp only [img, image_image, tt] at h
    have h3 : -(Real.pi / 2) + t * (-Real.pi - -(Real.pi / 2)) =
        Real.pi / 2 - t * (Real.pi / 2) + -Real.pi := by ring
    rw [h3]
    simpa only [image_image] using h
  have s0 : (Sum.elim (fun _ => id) fun _ x => trn e z (-Real.pi) (trn e z Real.pi x) :
      β ⊕ β' → F → F) = fun _ => id := by
    funext b x
    rcases b with b | b
    · rfl
    · simp only [Sum.elim_inr, tt, neg_add_cancel, trn_zero, id]
  rw [s0] at P0
  simp only [trn_zero] at P0 P2
  exact P0.trans (P1.trans (P2.trans (P3.trans P4)))
end Two
namespace World
open Set Motion
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ}
abbrev Dat.mv (D : Dat F ι m) (g : ι → F → F) (J' : ι → Jt m → ℝ × ℝ) : Dat F ι m :=
  { D with P := fun i => g i '' D.P i, x := fun i => g i (D.x i), J := J' }
lemma joint_mv (e z : F) (a a' : ℝ × ℝ) (o : ℝ) :
    emb e z a' + o • e = emb e z a + o • e + (emb e z a' - emb e z a) := by abel
lemma Dat.mv_set (D : Dat F ι m) (e z : F) (g : ι → F → F) (J' : ι → Jt m → ℝ × ℝ) (b : Bd ι m) :
    (D.mv g J').set e z b = D.st e z g J' b '' D.set e z b := by
  rcases b with i | a | u
  · rfl
  · change (fun τ : ℝ => emb e z (J' a.1 a.2) + τ • e) '' D.T =
      (fun y => y + (emb e z (J' a.1 a.2) - emb e z (D.J a.1 a.2))) ''
        ((fun τ : ℝ => emb e z (D.J a.1 a.2) + τ • e) '' D.T)
    rw [image_image]
    exact image_congr fun τ _ => joint_mv e z _ _ τ
  · exact (image_id _).symm
lemma Dat.mv_x (D : Dat F ι m) (e z : F) (g : ι → F → F) (J' : ι → Jt m → ℝ × ℝ) (k : ι × Lk m) :
    (D.mv g J').p1 e z k = D.st e z g J' (Dat.b1 k) (D.p1 e z k) := by
  obtain ⟨i, l⟩ := k
  rcases l with l | l | l
  · fin_cases l
    · rfl
    · exact joint_mv e z _ _ _
    · exact joint_mv e z _ _ _
    · rfl
  · exact joint_mv e z _ _ _
  · exact joint_mv e z _ _ _
theorem dat_conj (D : Dat F ι m) (e z : F) (g : ι → F → F) (J' : ι → Jt m → ℝ × ℝ)
    (h : Good (D.sys e z) (D.st e z g J')) (s : Bd ι m → F → F)
    (hs : Good ((D.mv g J').sys e z) s) :
    Good (D.sys e z) fun b p => s b (D.st e z g J' b p) := by
  obtain ⟨h1, -, h3, -⟩ := h
  obtain ⟨k1, k2, k3, -⟩ := hs
  refine ⟨fun b => (k1 b).comp (h1 b), fun i j hij => ?_, fun k => ?_, fun x => x.elim⟩
  · have := k2 hij
    change Disjoint (s i '' (D.mv g J').set e z i) (s j '' (D.mv g J').set e z j) at this
    rw [D.mv_set, D.mv_set, image_image, image_image] at this
    exact this
  · have h5 := k3 k
    change dist (s (Dat.b1 k) ((D.mv g J').p1 e z k)) _ = dist ((D.mv g J').p1 e z k) _ at h5
    rw [D.mv_x] at h5
    have h6 : ((D.mv g J').sys e z).y k =
        D.st e z g J' ((D.sys e z).b k) ((D.sys e z).y k) := joint_mv e z _ _ _
    rw [h6] at h5
    exact h5.trans (h3 k)
theorem st_comp (D : Dat F ι m) (e z : F) (g k : ι → F → F) (J' J'' : ι → Jt m → ℝ × ℝ) :
    (fun b p => (D.mv g J').st e z k J'' b (D.st e z g J' b p)) =
      D.st e z (fun i p => k i (g i p)) J'' := by
  funext b p
  rcases b with i | a | u
  · rfl
  · change p + (emb e z (J' a.1 a.2) - emb e z (D.J a.1 a.2)) +
      (emb e z (J'' a.1 a.2) - emb e z (J' a.1 a.2)) = p + (emb e z (J'' a.1 a.2) - emb e z (D.J a.1 a.2))
    abel
  · rfl
end World
namespace Lock
open Set Filter Topology Motion World Run
variable {ι : Type*} {m : ℕ} {b : ℝ}
lemma f_continuous (C : Ch) : Continuous C.f := by unfold Ch.f; fun_prop
lemma J_continuousAt (hm : 0 < m) (C : Ch) (u : Chain.Jt m) {q₀ : ℝ × ℝ × ℝ}
    (hΛ : C.Λ m b q₀.2.1 q₀.1 q₀.2.2 ≠ 0) (hd : C.c q₀.2.1 ^ 2 + C.h q₀.2.1 ^ 2 ≠ 0) :
    ContinuousAt (fun q : ℝ × ℝ × ℝ => C.J m b q.2.1 q.1 q.2.2 u) q₀ := by
  have hf := f_continuous C
  have h1 : Continuous (fun q : ℝ × ℝ × ℝ => ((C.a m b q.2.1, C.Λ m b q.2.1 q.1 q.2.2, C.c q.2.1, C.h q.2.1) :
      (ℝ × ℝ) × ℝ × ℝ × ℝ)) := by
    unfold Ch.a Ch.Λ Ch.c Ch.h
    fun_prop
  exact ContinuousAt.comp
    (f := fun q : ℝ × ℝ × ℝ => ((C.a m b q.2.1, C.Λ m b q.2.1 q.1 q.2.2, C.c q.2.1, C.h q.2.1) : (ℝ × ℝ) × ℝ × ℝ × ℝ))
    (g := fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => Chain.jpos m b C.ρ C.κ₁ C.κ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 u)
    (Chain.jpos_continuousAt hm (q₀ := (C.a m b q₀.2.1, C.Λ m b q₀.2.1 q₀.1 q₀.2.2, C.c q₀.2.1, C.h q₀.2.1)) hΛ hd u)
    h1.continuousAt
structure Nums (C : ι → Ch) : Prop where
  hκ : ∀ i, 0 < (C i).κ₂
  hκ' : ∀ i, (C i).κ₂ < (C i).κ₁
  hD : ∀ i, (C i).D₀ = (C i).κ₁ + (C i).κ₂ ∨ (C i).D₀ = (C i).κ₁ - (C i).κ₂
  hN : ∀ i, (C i).N < (C i).r ^ 2
lemma Nums.pos {C : ι → Ch} (h : Nums C) (i : ι) : 0 < (C i).D₀ := by
  have := h.hκ i
  have := h.hκ' i
  rcases h.hD i with h | h <;> linarith
theorem lock_distinct [Finite ι] (hm : 0 < m) (hb : 0 < b) {C : ι → Ch} (hC : Nums C)
    (hY : ∀ i, b + 1 / m < 2 * (C i).ρ - b) (hρ : Function.Injective fun i => (C i).ρ)
    (hflat : Function.Injective fun x : ι × Chain.Jt m => (C x.1).J m b 0 0 0 x.2) :
    ∃ ε > 0, ∀ θ y : ι → ℝ, (∀ i, 0 ≤ θ i ∧ θ i < ε) → (∀ i, 0 ≤ y i ∧ y i < ε) → ∀ Δ ∈ Icc (0 : ℝ) 1,
      ∀ i k u (j : Fin m), (i, u) ≠ (k, (.inr (.inr j) : Chain.Jt m)) →
        (C i).J m b (θ i) Δ (y i) u ≠ (C k).J m b (θ k) Δ (y k) (.inr (.inr j)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ i k u (j : Fin m), (i, u) ≠ (k, (.inr (.inr j) : Chain.Jt m)) →
      (C i).J m b 0 Δ 0 u ≠ (C k).J m b 0 Δ 0 (.inr (.inr j)) := by
    intro Δ hΔ i k u j hne
    rcases hΔ.1.eq_or_lt with h | h
    · rw [← h]
      exact fun h => hne (hflat h)
    · have hY0 : ∀ i, (C i).Λ m b 0 Δ 0 / m = b + Δ / m := fun i => by
        simp only [Ch.Λ]; field_simp; simp
      have hY1 : b < b + Δ / m := by have := div_pos h hm'; linarith
      have hY2 : ∀ i, b + Δ / m < 2 * (C i).ρ - b := fun i => by
        have : Δ / m ≤ 1 / m := div_le_div_of_nonneg_right hΔ.2 hm'.le
        linarith [hY i]
      have hg : 0 < Chain.gZ (C k).ρ b (b + Δ / m) := Chain.gZ_pos hb hY1 (hY2 k)
      have hz : ∀ i, ((C i).J m b 0 Δ 0 (.inr (.inr j))).2 = Chain.gZ (C i).ρ b (b + Δ / m) := fun i => by
        simp [Ch.J, Chain.jpos, Ch.a, hY0]
      intro he
      have he2 := congrArg Prod.snd he
      rw [hz k] at he2
      rcases u with (_ | _) | (j' | j')
      · have : ((C i).J m b 0 Δ 0 (.inl false)).2 = 0 := by simp [Ch.J, Chain.jpos, Ch.a, Ch.h]
        linarith
      · have : ((C i).J m b 0 Δ 0 (.inl true)).2 = 0 := by
          have h1 : (C i).c 0 = (C i).D₀ := by simp [Ch.c, Ch.f]
          have h2 : (C i).h 0 = 0 := by simp [Ch.h]
          simp only [Ch.J, Chain.jpos, Ch.a, h1, h2, Chain.elb_flat (hC.hκ i) (hC.hκ' i) (hC.hD i)]
          simp
        linarith
      · have : ((C i).J m b 0 Δ 0 (.inr (.inl j'))).2 = 0 := by simp [Ch.J, Chain.jpos, Ch.a]
        linarith
      · have h3 : ((C i).J m b 0 Δ 0 (.inr (.inr j'))).2 = Chain.gZ (C i).ρ b (b + Δ / m) := by
          simp [Ch.J, Chain.jpos, Ch.a, hY0]
        rw [h3] at he2
        have hik : i = k := by
          by_contra hik
          rcases lt_or_gt_of_ne (hρ.ne hik) with h4 | h4
          · exact (Chain.gZ_lt_gZ hb hY1 (hY2 i).le h4).ne he2
          · exact (Chain.gZ_lt_gZ hb hY1 (hY2 k).le h4).ne he2.symm
        subst hik
        have he1 := congrArg Prod.fst he
        simp only [Ch.J, Chain.jpos, Prod.fst_add] at he1
        have h5 : ((j' : ℕ) : ℝ) * (C i).Λ m b 0 Δ 0 / m = ((j : ℕ) : ℝ) * (C i).Λ m b 0 Δ 0 / m := by linarith
        rw [mul_div_assoc, mul_div_assoc, hY0] at h5
        have h6 : ((j' : ℕ) : ℝ) = ((j : ℕ) : ℝ) := mul_right_cancel₀ (by linarith : b + Δ / m ≠ 0) h5
        exact hne (by rw [Fin.ext (by exact_mod_cast h6 : (j' : ℕ) = j)])
  have h1 : ∀ i k u (j : Fin m), (i, u) ≠ (k, (.inr (.inr j) : Chain.Jt m)) →
      ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((0, 0), (0, 0)), ∀ Δ ∈ Icc (0 : ℝ) 1,
        (C i).J m b p.1.1 Δ p.1.2 u ≠ (C k).J m b p.2.1 Δ p.2.2 (.inr (.inr j)) := by
    intro i k u j hne
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun Δ hΔ => ?_
    have hc : ∀ i (u : Chain.Jt m), ContinuousAt (fun q : ℝ × ℝ × ℝ => (C i).J m b q.2.1 q.1 q.2.2 u) (Δ, 0, 0) := by
      intro i u
      refine J_continuousAt hm (C i) u ?_ ?_
      · have := mul_pos hm' hb
        have h : (C i).Λ m b 0 Δ 0 = m * b + Δ := by simp [Ch.Λ]
        change (C i).Λ m b 0 Δ 0 ≠ 0
        rw [h]
        have := hΔ.1
        positivity
      · have h : (C i).c 0 = (C i).D₀ := by simp [Ch.c, Ch.f]
        change (C i).c 0 ^ 2 + (C i).h 0 ^ 2 ≠ 0
        rw [h]
        have := hC.pos i
        positivity
    have h2 : ContinuousAt (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (C i).J m b q.1.1.1 q.2 q.1.1.2 u) (((0, 0), (0, 0)), Δ) :=
      ContinuousAt.comp (f := fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (q.2, q.1.1))
        (g := fun q : ℝ × ℝ × ℝ => (C i).J m b q.2.1 q.1 q.2.2 u) (hc i u) (by fun_prop)
    have h3 : ContinuousAt (fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (C k).J m b q.1.2.1 q.2 q.1.2.2 (.inr (.inr j)))
        (((0, 0), (0, 0)), Δ) :=
      ContinuousAt.comp (f := fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℝ => (q.2, q.1.2))
        (g := fun q : ℝ × ℝ × ℝ => (C k).J m b q.2.1 q.1 q.2.2 (.inr (.inr j))) (hc k _) (by fun_prop)
    exact (h2.ne_iff_eventually_ne h3).1 (h0 Δ hΔ i k u j hne)
  have h2 : ∀ᶠ p : (ℝ × ℝ) × (ℝ × ℝ) in 𝓝 ((0, 0), (0, 0)), ∀ i k u (j : Fin m),
      (i, u) ≠ (k, (.inr (.inr j) : Chain.Jt m)) → ∀ Δ ∈ Icc (0 : ℝ) 1,
        (C i).J m b p.1.1 Δ p.1.2 u ≠ (C k).J m b p.2.1 Δ p.2.2 (.inr (.inr j)) := by
    simp only [eventually_all]
    exact fun i k u j hne => h1 i k u j hne
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ε, hε, fun θ y hθ hy Δ hΔ i k u j hne => h3 (y := ((θ i, y i), (θ k, y k))) ?_ i k u j hne Δ hΔ⟩
  have h4 : ∀ i, |θ i| < ε ∧ |y i| < ε := fun i =>
    ⟨by rw [abs_of_nonneg (hθ i).1]; exact (hθ i).2, by rw [abs_of_nonneg (hy i).1]; exact (hy i).2⟩
  simp [Prod.dist_eq, Real.dist_eq, h4 i, h4 k]
theorem exists_angles [Finite ι] {l : Type*} [Finite l] (H : ι → l → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε)
    (hpos : ∀ i s θ, 0 < θ → θ ≤ ε → 0 < H i s θ) (hlim : ∀ i s, Tendsto (H i s) (𝓝[>] 0) (𝓝 0)) :
    ∃ θ : ι → ℝ, (∀ i, 0 < θ i ∧ θ i ≤ ε) ∧ ∀ i k, i ≠ k → ∀ s s', H i s (θ i) ≠ H k s' (θ k) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ S : Finset ι, ∃ θ : ι → ℝ, (∀ i, 0 < θ i ∧ θ i ≤ ε) ∧
      ∀ i ∈ S, ∀ k ∈ S, i ≠ k → ∀ s s', H i s (θ i) ≠ H k s' (θ k) by
    obtain ⟨θ, h1, h2⟩ := h Finset.univ
    exact ⟨θ, h1, fun i k hik => h2 i (Finset.mem_univ _) k (Finset.mem_univ _) hik⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ε, fun _ => ⟨hε, le_rfl⟩, by simp⟩
  | insert a S ha ih =>
    obtain ⟨θ, h1, h2⟩ := ih
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i s s', H a s' t < H i s (θ i) := by
      simp only [eventually_all]
      exact fun i s s' => (hlim a s').eventually_lt_const (hpos i s _ (h1 i).1 (h1 i).2)
    obtain ⟨t, h4, h5⟩ := (h3.and (Ioc_mem_nhdsGT hε)).exists
    have hu : ∀ i ∈ S, Function.update θ a t i = θ i := fun i hi =>
      Function.update_of_ne (fun h : i = a => ha (h ▸ hi)) _ _
    refine ⟨Function.update θ a t, fun i => ?_, fun i hi k hk hik s s' => ?_⟩
    · by_cases h : i = a
      · subst h; simpa using h5
      · rw [Function.update_of_ne h]; exact h1 i
    · rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hk with rfl | hk'
      · exact absurd rfl hik
      · rw [Function.update_self, hu k hk']; exact (h4 k s' s).ne
      · rw [Function.update_self, hu i hi']; exact (h4 i s s').ne'
      · rw [hu i hi', hu k hk']; exact h2 i hi' k hk' hik s s'
end Lock
namespace Chain
variable {ι : Type*} {m : ℕ}
theorem low_sep (hm : 0 < m) {T : Set ℝ} {δ b : ℝ} (hT : ∀ τ ∈ T, |τ| < δ) (hδ : 0 < δ)
    {ρ κ₁ κ₂ c h : ι → ℝ} {a : ι → ℝ × ℝ} (Λ : ι → ℝ)
    (hκ : ∀ i, 0 < κ₂ i) (hκ' : ∀ i, κ₂ i < κ₁ i) (hδκ : ∀ i, 2 * δ ≤ κ₂ i ∧ 2 * δ ≤ κ₁ i - κ₂ i)
    (hd1 : ∀ i, (κ₁ i - κ₂ i) ^ 2 ≤ c i ^ 2 + h i ^ 2) (hd2 : ∀ i, c i ^ 2 + h i ^ 2 ≤ (κ₁ i + κ₂ i) ^ 2)
    (hh : ∀ i, h i ≠ 0) (hw : ∀ i, 0 < (elb (κ₁ i) (κ₂ i) (c i) (h i)).1)
    (hcross : ∀ i k, i ≠ k → ∀ u ∈ ({(a i).2, (a i).2 + h i, (a i).2 + (elb (κ₁ i) (κ₂ i) (c i) (h i)).2} : Set ℝ),
      ∀ v ∈ ({(a k).2, (a k).2 + h k, (a k).2 + (elb (κ₁ k) (κ₂ k) (c k) (h k)).2} : Set ℝ), u ≠ v)
    (hΛ : ∀ i, 2 * δ ≤ Λ i / m) {p q : ι × Jt m} (hpq : p ≠ q) (hp : ∀ j, p.2 ≠ .inr (.inr j))
    (hq : ∀ j, q.2 ≠ .inr (.inr j)) :
      Sep T (jpos m b (ρ p.1) (κ₁ p.1) (κ₂ p.1) (a p.1) (Λ p.1) (c p.1) (h p.1) p.2)
        (jpos m b (ρ q.1) (κ₁ q.1) (κ₂ q.1) (a q.1) (Λ q.1) (c q.1) (h q.1) q.2) := by
  have hmΛ : ∀ i, (m : ℝ) * Λ i / m = Λ i := fun i => by
    have : (m : ℝ) ≠ 0 := by positivity
    field_simp
  have hsp : ∀ i (j j' : ℕ), j ≠ j' → (2 * δ) ^ 2 ≤ ((j : ℝ) * Λ i / m - (j' : ℝ) * Λ i / m) ^ 2 := by
    intro i j j' hjj
    have h1 : (1 : ℝ) ≤ ((j : ℝ) - j') ^ 2 := by
      have h2 : ((j : ℤ) - j') ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hjj)
      have h3 : (1 : ℤ) ≤ ((j : ℤ) - j') ^ 2 := by
        have := sq_nonneg ((j : ℤ) - j')
        have h4 : ((j : ℤ) - j') ^ 2 ≠ 0 := pow_ne_zero 2 h2
        omega
      exact_mod_cast h3
    have h2 : ((j : ℝ) * Λ i / m - (j' : ℝ) * Λ i / m) ^ 2 = ((j : ℝ) - j') ^ 2 * (Λ i / m) ^ 2 := by ring
    have h4 : (2 * δ) ^ 2 ≤ (Λ i / m) ^ 2 := pow_le_pow_left₀ (by linarith) (hΛ i) 2
    rw [h2]
    nlinarith [sq_nonneg (Λ i / m)]
  have hpw : ∀ i, Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl false))
      (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl true)) := by
    intro i
    refine sep_of_sq hT ?_
    have h1 := elb_sq_end (hκ' i) (hd1 i) (hd2 i)
    have h2 : (2 * δ) ^ 2 ≤ κ₂ i ^ 2 := pow_le_pow_left₀ (by linarith) (hδκ i).1 2
    simp only [sq] at h1
    simp only [jpos, sq, Prod.fst_add, Prod.snd_add]
    linarith
  have hpe : ∀ i (j : Fin (m + 1)), Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl false))
      (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inr (.inl j))) := fun i j =>
    sep_of_ne (by simpa [jpos] using hh i)
  have hwe : ∀ i (j : Fin (m + 1)), Sep T (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inl true))
      (jpos m b (ρ i) (κ₁ i) (κ₂ i) (a i) (Λ i) (c i) (h i) (.inr (.inl j))) := by
    intro i j τ hτ τ' hτ' he hz
    have h1 := elb_sq_zero (hκ' i) (hd1 i) (hd2 i)
    simp only [sq, Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
    simp only [jpos, Prod.fst_add, Prod.snd_add, add_eq_left] at he hz
    rw [hz] at h1
    have h2 : (elb (κ₁ i) (κ₂ i) (c i) (h i)).1 = κ₁ i := by
      have h3 : (elb (κ₁ i) (κ₂ i) (c i) (h i)).1 ^ 2 = κ₁ i ^ 2 := by linarith
      exact (sq_eq_sq₀ (hw i).le ((hκ i).trans (hκ' i)).le).1 h3
    have h4 : (j : ℕ) * Λ i / m ≤ Λ i := by
      have h5 : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.2
      have h6 : 0 ≤ Λ i / m := by linarith [hΛ i]
      calc ((j : ℕ) : ℝ) * Λ i / m = (j : ℕ) * (Λ i / m) := by ring
        _ ≤ m * (Λ i / m) := mul_le_mul_of_nonneg_right h5 h6
        _ = Λ i := by rw [← mul_div_assoc, hmΛ]
    have h7 := abs_lt.1 (hT τ hτ)
    have h8 := abs_lt.1 (hT τ' hτ')
    have h9 := (hδκ i).2
    have h10 := hκ i
    rw [h2] at he
    linarith
  obtain ⟨i, u⟩ := p
  obtain ⟨k, v⟩ := q
  by_cases hik : i = k
  · subst hik
    have huv : u ≠ v := fun h => hpq (by rw [h])
    rcases u with (_ | _) | (j | j) <;> rcases v with (_ | _) | (j' | j')
    · exact absurd rfl huv
    · exact hpw i
    · exact hpe i j'
    · exact absurd rfl (hq j')
    · exact (hpw i).symm
    · exact absurd rfl huv
    · exact hwe i j'
    · exact absurd rfl (hq j')
    · exact (hpe i j).symm
    · exact (hwe i j).symm
    · refine sep_of_sq hT ?_
      have := hsp i j j' fun h => huv (by rw [Fin.ext h])
      simp only [jpos, sq, sub_self]
      ring_nf at this ⊢
      linarith
    · exact absurd rfl (hq j')
    all_goals exact absurd rfl (hp j)
  · have hc := hcross i k hik
    rcases u with (_ | _) | (j | j) <;> rcases v with (_ | _) | (j' | j') <;>
      first
      | exact absurd rfl (hq j')
      | exact absurd rfl (hp j)
      | exact sep_of_ne (hc _ (by simp [jpos]) _ (by simp [jpos]))
end Chain
namespace HalfRun
open Set Filter Topology Motion World Run Lock
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ} {b : ℝ}
noncomputable def St (D : Dat F ι m) (e z : F) (C : ι → Ch) (b : ℝ) (θ x y : ι → ℝ) : Bd ι m → F → F :=
  D.st e z (fun i p => p + (x i • e - y i • z)) fun i => (C i).J m b (θ i) (x i) (y i)
theorem path_reach (hm : 0 < m) {D : Dat F ι m} {e z : F} {C : ι → Ch} {G : (Bd ι m → F → F) → Prop}
    (θ x y : ι → ℝ → ℝ) (hθ : ∀ i, ContinuousOn (θ i) (Icc 0 1)) (hx : ∀ i, ContinuousOn (x i) (Icc 0 1))
    (hy : ∀ i, ContinuousOn (y i) (Icc 0 1))
    (hΛ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (C i).Λ m b (θ i t) (x i t) (y i t) ≠ 0)
    (hd : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (C i).c (θ i t) ^ 2 + (C i).h (θ i t) ^ 2 ≠ 0)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, G (St D e z C b (fun i => θ i t) (fun i => x i t) fun i => y i t)) :
    RP G (St D e z C b (fun i => θ i 0) (fun i => x i 0) fun i => y i 0)
      (St D e z C b (fun i => θ i 1) (fun i => x i 1) fun i => y i 1) := by
  refine RP.of_path (fun t => St D e z C b (fun i => θ i t) (fun i => x i t) fun i => y i t) ?_ hG
  rintro (i | a | _)
  · change ContinuousOn (fun p : ℝ × F => p.2 + (x i p.1 • e - y i p.1 • z)) _
    have h1 : ContinuousOn (fun p : ℝ × F => x i p.1) (Icc 0 1 ×ˢ univ) := (hx i).comp continuousOn_fst fun p hp => hp.1
    have h2 : ContinuousOn (fun p : ℝ × F => y i p.1) (Icc 0 1 ×ˢ univ) := (hy i).comp continuousOn_fst fun p hp => hp.1
    exact continuousOn_snd.add ((h1.smul continuousOn_const).sub (h2.smul continuousOn_const))
  · change ContinuousOn (fun p : ℝ × F => p.2 + (emb e z ((C a.1).J m b (θ a.1 p.1) (x a.1 p.1) (y a.1 p.1) a.2) -
      emb e z (D.J a.1 a.2))) _
    have h1 : ContinuousOn (fun t => (C a.1).J m b (θ a.1 t) (x a.1 t) (y a.1 t) a.2) (Icc 0 1) := by
      intro t ht
      exact ContinuousAt.comp_continuousWithinAt (f := fun t => (x a.1 t, θ a.1 t, y a.1 t))
        (g := fun q : ℝ × ℝ × ℝ => (C a.1).J m b q.2.1 q.1 q.2.2 a.2)
        (J_continuousAt hm (C a.1) a.2 (hΛ a.1 t ht) (hd a.1 t ht))
        ((hx a.1 t ht).prodMk ((hθ a.1 t ht).prodMk (hy a.1 t ht)))
    have h2 : ContinuousOn (fun p : ℝ × F => (C a.1).J m b (θ a.1 p.1) (x a.1 p.1) (y a.1 p.1) a.2)
        (Icc 0 1 ×ˢ univ) := h1.comp continuousOn_fst fun p hp => hp.1
    exact continuousOn_snd.add (((h2.fst.smul continuousOn_const).add (h2.snd.smul continuousOn_const)).sub
      continuousOn_const)
  · exact continuousOn_snd
theorem depth (C : Ch) (hN : C.N < C.r ^ 2) : ∃ η > 0, ∃ L > 0,
    (∀ u, 0 ≤ u → u ≤ η → 0 ≤ C.r ^ 2 - C.N + 2 * C.zz * u - u ^ 2 ∧ |C.f u| ≤ 1 / 8) ∧
    ∀ u u', 0 ≤ u → u ≤ η → 0 ≤ u' → u' ≤ η → |C.f u - C.f u'| ≤ L * |u - u'| := by
  set w := C.r ^ 2 - C.N with hw
  have hw0 : 0 < w := by rw [hw]; linarith
  set s := Real.sqrt (w / 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  set L := |C.σ| * ((2 * |C.zz| + 2) / s) + 1 with hL
  have hL0 : 0 < L := by positivity
  have hz := abs_nonneg C.zz
  have hz1 := neg_abs_le C.zz
  have hz2 := le_abs_self C.zz
  set η := min (min 1 (w / (2 * (2 * |C.zz| + 1)))) (1 / (8 * L)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : (2 * |C.zz| + 1) * η ≤ w / 2 := by
    have h1 : η ≤ w / (2 * (2 * |C.zz| + 1)) := (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hη3 : L * η ≤ 1 / 8 := by
    have h1 : η ≤ 1 / (8 * L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have hrad : ∀ u, 0 ≤ u → u ≤ η → w / 2 ≤ w + 2 * C.zz * u - u ^ 2 := by
    intro u h0 h1
    have h2 : u ^ 2 ≤ u := by nlinarith
    have h3 : (2 * |C.zz| + 1) * u ≤ (2 * |C.zz| + 1) * η := mul_le_mul_of_nonneg_left h1 (by positivity)
    nlinarith
  have hlip : ∀ u u', 0 ≤ u → u ≤ η → 0 ≤ u' → u' ≤ η → |C.f u - C.f u'| ≤ L * |u - u'| := by
    intro u u' h0 h1 h0' h1'
    have h2 := hrad u h0 h1
    have h3 := hrad u' h0' h1'
    set A := Real.sqrt (w + 2 * C.zz * u - u ^ 2) with hA
    set B := Real.sqrt (w + 2 * C.zz * u' - u' ^ 2) with hB
    have hA2 : A ^ 2 = w + 2 * C.zz * u - u ^ 2 := Real.sq_sqrt (by linarith)
    have hB2 : B ^ 2 = w + 2 * C.zz * u' - u' ^ 2 := Real.sq_sqrt (by linarith)
    have hA1 : s ≤ A := Real.sqrt_le_sqrt h2
    have hB0 : 0 ≤ B := Real.sqrt_nonneg _
    have h4 : C.f u - C.f u' = C.σ * (A - B) := by simp only [Ch.f, ← hw, ← hA, ← hB]; ring
    have h5 : |A - B| * s ≤ (2 * |C.zz| + 2) * |u - u'| := by
      have h6 : |A - B| * s ≤ |A - B| * (A + B) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      have h7 : |A - B| * (A + B) = abs ((2 * C.zz - u - u') * (u - u')) := by
        rw [← abs_of_nonneg (by linarith : 0 ≤ A + B), ← abs_mul]
        congr 1
        linear_combination hA2 - hB2
      rw [h7, abs_mul] at h6
      have h8 : |2 * C.zz - u - u'| ≤ 2 * |C.zz| + 2 := abs_le.2 ⟨by linarith, by linarith⟩
      exact h6.trans (mul_le_mul_of_nonneg_right h8 (abs_nonneg _))
    have h6 : |A - B| ≤ (2 * |C.zz| + 2) / s * |u - u'| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs0]; exact h5
    rw [h4, abs_mul, hL]
    have h7 := mul_le_mul_of_nonneg_left h6 (abs_nonneg C.σ)
    nlinarith [abs_nonneg (u - u')]
  refine ⟨η, hη0, L, hL0, fun u h0 h1 => ⟨by linarith [hrad u h0 h1], ?_⟩, hlip⟩
  have h2 := hlip u 0 h0 h1 le_rfl hη0.le
  rw [C.f_zero, sub_zero, sub_zero, abs_of_nonneg h0] at h2
  exact h2.trans ((mul_le_mul_of_nonneg_left h1 hL0.le).trans hη3)
structure Ang (C : Ch) (g η θ : ℝ) : Prop where
  pos : 0 < θ
  one : θ ≤ 1
  hc : 0 < C.c θ
  d1 : (C.κ₁ - C.κ₂) ^ 2 ≤ C.c θ ^ 2 + C.h θ ^ 2
  d2 : C.c θ ^ 2 + C.h θ ^ 2 ≤ (C.κ₁ + C.κ₂) ^ 2
  hh : C.h θ < 0
  hw : 0 < (Chain.elb C.κ₁ C.κ₂ (C.c θ) (C.h θ)).1
  s0 : 0 < C.v * Real.sin θ
  s1 : C.v * Real.sin θ ≤ g
  w0 : 0 < C.v * Real.sin θ + (Chain.elb C.κ₁ C.κ₂ (C.c θ) (C.h θ)).2
  w1 : C.v * Real.sin θ + (Chain.elb C.κ₁ C.κ₂ (C.c θ) (C.h θ)).2 ≤ g
  p1 : θ ^ 3 ≤ g
  p2 : θ ^ 3 ≤ η
  e1 : (C.κ₁ - C.κ₂) ^ 2 < C.c θ ^ 2 + C.h θ ^ 2
  e2 : C.c θ ^ 2 + C.h θ ^ 2 < (C.κ₁ + C.κ₂) ^ 2
lemma c_zero (C : Ch) : C.c 0 = C.D₀ := by simp [Ch.c, Ch.f]
lemma h_zero (C : Ch) : C.h 0 = 0 := by simp [Ch.h]
theorem ang_eventually {C : ι → Ch} (hC : Nums C) (i : ι) {g η : ℝ} (hg : 0 < g) (hη : 0 < η) :
    ∀ᶠ θ in 𝓝[>] (0 : ℝ), Ang (C i) g η θ := by
  have hκ := hC.hκ i
  have hκ' := hC.hκ' i
  have hv : 0 < (C i).v := by unfold Ch.v; linarith
  have hD := hC.pos i
  have h1 := Chain.exit_eventually (f := (C i).f) (ϱ := (C i).v) hκ hκ' (by unfold Ch.v; linarith)
    (by unfold Ch.v; linarith) (hC.hD i) (Chain.exF_lim (r := (C i).r) (N := (C i).N) (zz := (C i).zz) (σ := (C i).σ) (hC.hN i))
  have hcc : Continuous (C i).c := by have := f_continuous (C i); unfold Ch.c; fun_prop
  have hch : Continuous (C i).h := by unfold Ch.h; fun_prop
  have h2 : ContinuousAt (fun θ => Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c θ) ((C i).h θ)) 0 := by
    refine ContinuousAt.comp (f := fun θ => ((C i).c θ, (C i).h θ))
      (g := fun q : ℝ × ℝ => Chain.elb (C i).κ₁ (C i).κ₂ q.1 q.2) (Chain.elb_continuousAt ?_)
      (hcc.prodMk hch).continuousAt
    simp only [c_zero, h_zero]
    positivity
  have h3 : Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c 0) ((C i).h 0) = ((C i).κ₁, 0) := by
    rw [c_zero, h_zero]; exact Chain.elb_flat hκ hκ' (hC.hD i)
  have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
  have h4 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), 0 < (Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c θ) ((C i).h θ)).1 :=
    hle (h2.fst.eventually_const_lt (by simp only [h3]; linarith))
  have h5 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (C i).v * Real.sin θ +
      (Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c θ) ((C i).h θ)).2 < g := by
    have : ContinuousAt (fun θ => (C i).v * Real.sin θ +
      (Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c θ) ((C i).h θ)).2) 0 :=
      ContinuousAt.add (by fun_prop) h2.snd
    exact hle (this.eventually_lt_const (by simp only [h3]; simpa using hg))
  have h6 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (C i).v * Real.sin θ < g :=
    hle ((by fun_prop : ContinuousAt (fun θ => (C i).v * Real.sin θ) 0).eventually_lt_const (by simpa using hg))
  have h7 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ^ 3 < min g η :=
    hle ((by fun_prop : ContinuousAt (fun θ : ℝ => θ ^ 3) 0).eventually_lt_const (by simpa using ⟨hg, hη⟩))
  have h8 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), Chain.exH (C i).v θ / θ < 0 :=
    (Chain.exH_div (ϱ := (C i).v)).eventually_lt_const (by linarith)
  have h9 : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  filter_upwards [h1, h4, h5, h6, h7, h8, h9] with θ k1 k4 k5 k6 k7 k8 k9
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi k9.1 (by linarith [k9.2, Real.pi_gt_three])
  refine ⟨k9.1, k9.2, k1.1, k1.2.1.le, k1.2.2.1.le, ?_, k4, mul_pos hv hs, k6.le, k1.2.2.2, k5.le,
    (k7.trans_le (min_le_left _ _)).le, (k7.trans_le (min_le_right _ _)).le, k1.2.1, k1.2.2.1⟩
  change Chain.exH (C i).v θ < 0
  by_contra hcon
  exact absurd (div_nonneg (not_lt.1 hcon) k9.1.le) (not_le.2 k8)
lemma J_exit (C : Ch) (φ : ℝ) (k : Chain.Jt m) : C.J m b φ 0 0 k =
    Chain.exPos m b C.ρ C.κ₁ C.κ₂ C.v C.D₀ (C.D - C.D₀ - m * b) (Chain.exF C.r C.N C.zz C.σ) φ k := by
  have h : C.Λ m b φ 0 0 = m * b := by simp [Ch.Λ]
  simp only [Ch.J, h]
  rfl
theorem angles_small [Finite ι] {C : ι → Ch} (hC : Nums C) {g : ℝ} (hg : 0 < g) {η : ι → ℝ} (hη : ∀ i, 0 < η i)
    {ε : ℝ} (hε : 0 < ε) : ∃ θ₀ > 0, θ₀ < ε ∧ ∀ i θ, 0 < θ → θ ≤ θ₀ → Ang (C i) g (η i) θ := by
  have h : ∀ᶠ θ in 𝓝[>] (0 : ℝ), θ ∈ Ioo 0 ε ∧ ∀ i, Ang (C i) g (η i) θ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hε) (eventually_all.2 fun i => ang_eventually hC i hg (hη i)))
  obtain ⟨θ₀, h0, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  exact ⟨θ₀, h0, (h1 ⟨h0, le_rfl⟩).1.2, fun i θ h2 h3 => (h1 ⟨h2, h3⟩).2 i⟩
structure Setup (D : Dat F ι m) (e z : F) (C : ι → Ch) (b : ℝ) : Prop where
  he : ‖e‖ = 1
  hz : ‖z‖ = 1
  hez : inner ℝ e z = 0
  hJ : ∀ i, D.J i = (C i).J m b 0 0 0
  hc : ∀ i, D.c i = (C i).D - (C i).D₀ - m * b + (C i).v
  ho : D.o 0 = 0
  hM : ∀ i, (C i).Mark e z (D.x i)
  hlow : ∀ i, ∀ p ∈ D.P i, inner ℝ z p ≤ 0
  hP0 : ∀ i, ∀ p ∈ D.P i, ∀ r : ℝ, (∃ j, ∃ τ ∈ D.T, r = D.c j + τ) ∨ r ∈ D.T₀ → p ≠ r • e
  hdis : Pairwise fun i j => Disjoint (D.P i) (D.P j)
  hid : Good (D.sys e z) fun _ => id
  hreg : ∀ i, ∀ p ∈ D.P i, 0 < inner ℝ e p ∨ (inner ℝ e p = 0 ∧ inner ℝ z p < 0)
  hT₀ : ∀ τ ∈ D.T₀, 0 < τ
  hq : ∀ i, ∀ τ ∈ D.T, 0 < (C i).D - (C i).D₀ - m * b + τ
def GR (D : Dat F ι m) (e z : F) (s : Bd ι m → F → F) : Prop :=
  Good (D.sys e z) s ∧ (∀ k, ∀ p ∈ D.set e z k, 0 < inner ℝ e (s k p) ∨ (inner ℝ e (s k p) = 0 ∧ inner ℝ z (s k p) < 0)) ∧
    s (.inr (.inr ())) = id
lemma hub_reg {D : Dat F ι m} {e z : F} {C : ι → Ch} (hS : Setup D e z C b) (hv : ∀ i, 0 ≤ (C i).v) :
    ∀ p ∈ D.set e z (.inr (.inr ())), 0 < inner ℝ e p := by
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, hS.he]; norm_num
  rintro p (hp | ⟨τ, hτ, rfl⟩)
  · obtain ⟨i, τ, hτ, rfl⟩ := mem_iUnion.1 hp
    dsimp only
    rw [inner_smul_right, hee, mul_one, hS.hc i]
    linarith [hS.hq i τ hτ, hv i]
  · dsimp only
    rw [inner_smul_right, hee, mul_one]
    exact hS.hT₀ τ hτ
theorem st_reg (hm : 0 < m) {D : Dat F ι m} {e z : F} {C : ι → Ch} (hS : Setup D e z C b) {θ x y : ι → ℝ}
    (hok : ∀ i, (C i).Ok m b (θ i) (x i) (y i)) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hc : ∀ i, 0 < (C i).c (θ i)) (hw : ∀ i, 0 < (Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c (θ i)) ((C i).h (θ i))).1)
    (hg : Good (D.sys e z) (St D e z C b θ x y)) : GR D e z (St D e z C b θ x y) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, hS.he]; norm_num
  have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hS.hz]; norm_num
  have hze : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hS.hez
  have hv : ∀ i, 0 ≤ (C i).v := fun i => by
    have := (hok i).hκ
    have := (hok i).hκ'
    unfold Ch.v; linarith
  refine ⟨hg, ?_, rfl⟩
  rintro (i | a | ⟨⟩) p hp
  · change 0 < inner ℝ e (p + (x i • e - y i • z)) ∨
      (inner ℝ e (p + (x i • e - y i • z)) = 0 ∧ inner ℝ z (p + (x i • e - y i • z)) < 0)
    have h1 : inner ℝ e (p + (x i • e - y i • z)) = inner ℝ e p + x i := by
      rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hee, hS.hez]; ring
    have h2 : inner ℝ z (p + (x i • e - y i • z)) = inner ℝ z p - y i := by
      rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hze, hzz]; ring
    rw [h1, h2]
    have h3 := hx i
    have h4 := hy i
    rcases hS.hreg i p hp with h | ⟨h, h'⟩
    · left; linarith
    · rcases h3.eq_or_lt with h5 | h5
      · right; exact ⟨by linarith, by linarith⟩
      · left; linarith
  · left
    obtain ⟨τ, hτ, rfl⟩ := hp
    change 0 < inner ℝ e (emb e z (D.J a.1 a.2) + τ • e + (emb e z ((C a.1).J m b (θ a.1) (x a.1) (y a.1) a.2) -
      emb e z (D.J a.1 a.2)))
    have h1 : emb e z (D.J a.1 a.2) + τ • e + (emb e z ((C a.1).J m b (θ a.1) (x a.1) (y a.1) a.2) -
      emb e z (D.J a.1 a.2)) = emb e z ((C a.1).J m b (θ a.1) (x a.1) (y a.1) a.2) + τ • e := by abel
    rw [h1, inner_add_right, inner_smul_right, hee, emb_inner_e hS.he hS.hez, mul_one]
    obtain ⟨i, u⟩ := a
    dsimp only
    have h2 := hS.hq i τ hτ
    have h3 := hok i
    have h4 : 0 ≤ (C i).v * (1 - Real.cos (θ i)) := mul_nonneg (hv i) (by linarith [Real.cos_le_one (θ i)])
    have h5 : 0 ≤ (C i).Λ m b (θ i) (x i) (y i) / m := h3.hb.le.trans h3.h1
    have h6 : 0 ≤ (C i).Λ m b (θ i) (x i) (y i) := by
      rw [le_div_iff₀ hm'] at h5; linarith
    have h7 : ∀ j : ℕ, 0 ≤ (j : ℝ) * (C i).Λ m b (θ i) (x i) (y i) / m := fun j => by positivity
    rcases u with (_ | _) | (j | j)
    · have := hc i
      simp only [Ch.J, Chain.jpos, Ch.a]
      linarith
    · have := hw i
      simp only [Ch.J, Chain.jpos, Ch.a, Prod.fst_add]
      linarith
    · have := h7 j
      simp only [Ch.J, Chain.jpos, Ch.a]
      linarith
    · have := h7 j
      have := Chain.gX_nonneg h3.hb h3.hρ h3.h1
      simp only [Ch.J, Chain.jpos, Ch.a, Prod.fst_add]
      linarith
  · left
    exact hub_reg hS hv p hp
lemma ok_zero {C : ι → Ch} (hC : Nums C) (hm : 0 < m) (hb : 0 < b) (hbρ : ∀ i, b < (C i).ρ) (i : ι) :
    (C i).Ok m b 0 0 0 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (C i).Λ m b 0 0 0 / m = b := by simp only [Ch.Λ]; field_simp; simp
  have h2 := hC.hκ i
  have h3 := hC.hκ' i
  have h4 := hbρ i
  refine ⟨hb, h4, h2, h3, h1.ge, by rw [h1]; linarith, ?_, ?_, ?_⟩
  · rw [c_zero, h_zero]; rcases hC.hD i with h | h <;> rw [h] <;> nlinarith
  · rw [c_zero, h_zero]; rcases hC.hD i with h | h <;> rw [h] <;> nlinarith
  · have := hC.hN i; norm_num; linarith
lemma st_zero {D : Dat F ι m} {e z : F} {C : ι → Ch} (hS : Setup D e z C b) :
    St D e z C b (fun _ => 0) (fun _ => 0) (fun _ => 0) = fun _ => id := by
  funext k
  rcases k with i | a | _
  · funext p; simp [St, Dat.st]
  · funext p; simp [St, Dat.st, hS.hJ]
  · rfl
theorem exit_phase [Finite ι] (hm : 0 < m) (hb : 0 < b) {C : ι → Ch} (hC : Nums C) (hbρ : ∀ i, b < (C i).ρ)
    (hflat : Function.Injective fun x : ι × Chain.Jt m => (C x.1).J m b 0 0 0 x.2) :
    ∃ θ₀ > 0, ∀ θ : ι → ℝ, (∀ i, 0 < θ i ∧ θ i ≤ θ₀) → ∃ δ > 0, ∀ (D : Dat F ι m) (e z : F), Setup D e z C b →
      (∀ τ ∈ D.T, |τ| < δ) → RP (GR D e z) (fun _ => id) (St D e z C b θ (fun _ => 0) fun _ => 0) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨θ₁, hθ₁, h1, h2⟩ := Chain.exit_no_collision (r := fun i => (C i).r) (N := fun i => (C i).N)
    (zz := fun i => (C i).zz) (σ := fun i => (C i).σ) (ϱ := fun i => (C i).v) (ρ := fun i => (C i).ρ)
    (α := fun i => (C i).D - (C i).D₀ - m * b) hm hb hC.hκ hC.hκ'
    (fun i => by have := hC.hκ i; unfold Ch.v; linarith) (fun i => by have := hC.hκ i; unfold Ch.v; linarith)
    hC.hD hC.hN (by
      have h : ∀ x : ι × Chain.Jt m, (C x.1).J m b 0 0 0 x.2 = Chain.jpos m b (C x.1).ρ (C x.1).κ₁ (C x.1).κ₂
          ((C x.1).D - (C x.1).D₀ - m * b, 0) (m * b) (C x.1).D₀ 0 x.2 := fun x => by
        rw [J_exit]; exact Chain.exPos_zero _
      simpa only [h] using hflat)
  have hη : ∀ i, ∃ η > 0, ∀ u, 0 ≤ u → u ≤ η → 0 ≤ (C i).r ^ 2 - (C i).N + 2 * (C i).zz * u - u ^ 2 := fun i => by
    obtain ⟨η, h3, L, -, h4, -⟩ := depth (C i) (hC.hN i)
    exact ⟨η, h3, fun u hu hu' => (h4 u hu hu').1⟩
  choose η hη0 hη using hη
  obtain ⟨η₀, h3, h4⟩ : ∃ η₀ > 0, ∀ i, η₀ ≤ η i := by
    rcases isEmpty_or_nonempty ι with h | h
    · exact ⟨1, one_pos, fun p => h.elim p⟩
    · obtain ⟨p, hp⟩ := Finite.exists_min η
      exact ⟨η p, hη0 p, hp⟩
  obtain ⟨θ₂, hθ₂, -, hang⟩ := angles_small hC one_pos (η := fun _ => 1) (fun _ => one_pos) one_pos
  refine ⟨min (min θ₁ θ₂) (min 1 η₀), by positivity, fun θ hθ => ?_⟩
  have hθ1 : ∀ i, 0 < θ i ∧ θ i ≤ θ₁ := fun i => ⟨(hθ i).1, (hθ i).2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hθ0 : ∀ i, θ i ≤ θ₂ := fun i => (hθ i).2.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hθ2 : ∀ i, θ i ≤ 1 := fun i => (hθ i).2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hθ3 : ∀ i, θ i ≤ η₀ := fun i => (hθ i).2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcp : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (C i).c (t * θ i) := by
    intro i t ht
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, zero_mul, c_zero]; exact hC.pos i
    · exact (h1 i _ (mul_pos h (hθ i).1) ((mul_le_of_le_one_left (hθ i).1.le ht.2).trans (hθ1 i).2)).1
  have hΛ : ∀ i t, (C i).Λ m b (t * θ i) 0 0 = m * b := fun i t => by simp [Ch.Λ]
  have hcont : ∀ x : ι × Chain.Jt m, ContinuousOn (fun t => (C x.1).J m b (t * θ x.1) 0 0 x.2) (Icc 0 1) := by
    intro x t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (f := fun t => ((0 : ℝ), t * θ x.1, (0 : ℝ)))
      (g := fun q : ℝ × ℝ × ℝ => (C x.1).J m b q.2.1 q.1 q.2.2 x.2)
      (J_continuousAt hm (C x.1) x.2 (by simp only [hΛ]; positivity) (by
        have := hcp x.1 t ht
        change (C x.1).c (t * θ x.1) ^ 2 + (C x.1).h (t * θ x.1) ^ 2 ≠ 0
        positivity)) (by fun_prop)
  obtain ⟨δ, hδ, h5⟩ := Chain.exists_gap (fun x : ι × Chain.Jt m => fun t => (C x.1).J m b (t * θ x.1) 0 0 x.2) hcont
    (fun t ht x y hxy he => hxy ((h2 θ hθ1 t ht).1 (by simpa only [J_exit] using he)))
  refine ⟨δ, hδ, fun D e z hS hT => ?_⟩
  have h6 := path_reach (D := D) (e := e) (z := z) (C := C) (b := b) hm (G := GR D e z)
    (fun i t => t * θ i) (fun _ _ => 0) (fun _ _ => 0)
    (fun i => by fun_prop) (fun i => by fun_prop) (fun i => by fun_prop)
    (fun i t _ => by rw [hΛ]; positivity) (fun i t ht => by have := hcp i t ht; positivity) ?_
  · simpa only [zero_mul, one_mul, st_zero hS] using h6
  · intro t ht
    rcases ht.1.eq_or_lt with h | h
    · simp only [← h, zero_mul]
      refine st_reg hm hS (ok_zero hC hm hb hbρ) (fun _ => le_rfl) (fun _ => le_rfl)
        (fun i => by rw [c_zero]; exact hC.pos i) (fun i => ?_) (by rw [st_zero hS]; exact hS.hid)
      rw [c_zero, h_zero, Chain.elb_flat (hC.hκ i) (hC.hκ' i) (hC.hD i)]
      exact (hC.hκ i).trans (hC.hκ' i)
    · have hpt : ∀ i, 0 < t * θ i := fun i => mul_pos h (hθ i).1
      have hpt1 : ∀ i, t * θ i ≤ θ i := fun i => mul_le_of_le_one_left (hθ i).1.le ht.2
      have hok : ∀ i, (C i).Ok m b (t * θ i) 0 0 := fun i => by
        obtain ⟨-, k2, k3⟩ := h1 i _ (hpt i) ((hpt1 i).trans (hθ1 i).2)
        have k4 : (C i).Λ m b (t * θ i) 0 0 / m = b := by rw [hΛ]; field_simp
        have k5 := hbρ i
        refine ⟨hb, hbρ i, hC.hκ i, hC.hκ' i, k4.ge, by rw [k4]; linarith, k2.le, k3.le, hη i _ ?_ ?_⟩
        · have := (hpt i).le
          positivity
        · have k6 : (t * θ i) ^ 3 ≤ t * θ i := by
            have k7 : t * θ i ≤ 1 := (hpt1 i).trans (hθ2 i)
            calc (t * θ i) ^ 3 ≤ (t * θ i) ^ 1 := pow_le_pow_of_le_one (hpt i).le k7 (by norm_num)
              _ = _ := pow_one _
          linarith [hpt1 i, hθ3 i, h4 i]
      have hAt : ∀ i, Ang (C i) 1 1 (t * θ i) := fun i => hang i _ (hpt i) ((hpt1 i).trans (hθ0 i))
      refine st_reg hm hS hok (fun _ => le_rfl) (fun _ => le_rfl) (fun i => (hAt i).hc) (fun i => (hAt i).hw) ?_
      refine good_state hm D hS.he hS.hz hS.hez C hS.hJ hS.hc hS.ho hS.hM hS.hlow hS.hP0 (ok_zero hC hm hb hbρ)
        (fun i => t * θ i) (fun _ => 0) (fun _ => 0) hok (fun _ => le_rfl) (Or.inl fun _ => ⟨rfl, rfl⟩) ?_ ?_ ?_
      · intro i k
        rw [J_exit]
        exact (h2 θ hθ1 t ht).2 h (i, k)
      · intro i j hij
        simpa using hS.hdis hij
      · intro p q hpq
        exact Chain.sep_of_sq hT (h5 δ le_rfl hδ t ht p q hpq)
end HalfRun
namespace HalfRun
open Set Filter Topology Motion World Run Lock
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ} {b : ℝ}
theorem exists_lb [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ μ > 0, ∀ i, μ ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun p => h.elim p⟩
  · obtain ⟨p, hp⟩ := Finite.exists_min f
    exact ⟨f p, hf p, hp⟩
noncomputable def lowH (C : Ch) (s : Fin 3) (θ : ℝ) : ℝ :=
  ![C.v * Real.sin θ, C.v * Real.sin θ + C.h θ, C.v * Real.sin θ + (Chain.elb C.κ₁ C.κ₂ (C.c θ) (C.h θ)).2] s
def Cross (C : ι → Ch) (θ : ι → ℝ) : Prop := ∀ i k, i ≠ k → ∀ s s', lowH (C i) s (θ i) ≠ lowH (C k) s' (θ k)
lemma Cross.sets {C : ι → Ch} {θ : ι → ℝ} (h : Cross C θ) : ∀ i k, i ≠ k →
    ∀ u ∈ ({((C i).a m b (θ i)).2, ((C i).a m b (θ i)).2 + (C i).h (θ i),
      ((C i).a m b (θ i)).2 + (Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c (θ i)) ((C i).h (θ i))).2} : Set ℝ),
    ∀ v ∈ ({((C k).a m b (θ k)).2, ((C k).a m b (θ k)).2 + (C k).h (θ k),
      ((C k).a m b (θ k)).2 + (Chain.elb (C k).κ₁ (C k).κ₂ ((C k).c (θ k)) ((C k).h (θ k))).2} : Set ℝ), u ≠ v := by
  have key : ∀ i, ∀ u ∈ ({((C i).a m b (θ i)).2, ((C i).a m b (θ i)).2 + (C i).h (θ i),
      ((C i).a m b (θ i)).2 + (Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c (θ i)) ((C i).h (θ i))).2} : Set ℝ),
      ∃ s, u = lowH (C i) s (θ i) := by
    rintro i u (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  intro i k hik u hu v hv
  obtain ⟨s, rfl⟩ := key i u hu
  obtain ⟨s', rfl⟩ := key k v hv
  exact h i k hik s s'
lemma J_pos {C : Ch} {g η θ : ℝ} (h : Ang C g η θ) (x y : ℝ) (k : Chain.Jt m) : 0 < (C.J m b θ x y k).2 := by
  rcases k with (_ | _) | (j | j)
  · rw [C.J_p]; exact pow_pos h.pos 3
  · exact h.w0
  · exact h.s0
  · exact add_pos_of_pos_of_nonneg h.s0 (Chain.gZ_nonneg _ _ _)
def Dep (C : Ch) (η L : ℝ) : Prop := 0 < η ∧ 0 < L ∧
    (∀ u, 0 ≤ u → u ≤ η → 0 ≤ C.r ^ 2 - C.N + 2 * C.zz * u - u ^ 2 ∧ |C.f u| ≤ 1 / 8) ∧
    ∀ u u', 0 ≤ u → u ≤ η → 0 ≤ u' → u' ≤ η → |C.f u - C.f u'| ≤ L * |u - u'|
theorem lock_phase [Finite ι] (hm : 0 < m) (hb : 0 < b) {C : ι → Ch} (hC : Nums C) (hbρ : ∀ i, b < (C i).ρ)
    (hY : ∀ i, b + 2 / m < 2 * (C i).ρ - b) (hρ : Function.Injective fun i => (C i).ρ)
    (hflat : Function.Injective fun x : ι × Chain.Jt m => (C x.1).J m b 0 0 0 x.2) :
    ∃ θ₀ > 0, ∃ ζ₀ > 0, ∀ θ : ι → ℝ, (∀ i, 0 < θ i ∧ θ i ≤ θ₀) → Cross C θ → ∀ ζ, 0 < ζ → ζ ≤ ζ₀ →
      ∃ δ > 0, ∀ (D : Dat F ι m) (e z : F), Setup D e z C b → (∀ τ ∈ D.T, |τ| < δ) →
        RP (GR D e z) (St D e z C b θ (fun _ => 0) fun _ => 0) (St D e z C b θ (fun _ => 1) fun _ => ζ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hdep : ∀ i, ∃ η L, Dep (C i) η L := fun i => by
    obtain ⟨η, h1, L, h2, h3, h4⟩ := depth (C i) (hC.hN i)
    exact ⟨η, L, h1, h2, h3, h4⟩
  choose η L hdep using hdep
  obtain ⟨ε, hε, hel⟩ := lock_distinct hm hb hC (fun i => by
    have h1 : (1 : ℝ) / m ≤ 2 / m := div_le_div_of_nonneg_right (by norm_num) hm'.le
    linarith [hY i]) hρ hflat
  obtain ⟨θ₀, hθ₀, hθε, hang⟩ := angles_small hC one_pos (η := fun i => η i / 2)
    (fun i => by have := (hdep i).1; linarith) hε
  obtain ⟨ζ₁, hζ₁, h1⟩ := exists_lb (fun i => min (η i / 2) (1 / (2 * L i))) fun i => by
    have := (hdep i).1
    have := (hdep i).2.1
    positivity
  obtain ⟨μ, hμ, hμ1⟩ := exists_lb (fun i => min (min (C i).κ₂ ((C i).κ₁ - (C i).κ₂)) b) fun i => by
    have := hC.hκ i
    have := hC.hκ' i
    exact lt_min (lt_min (by linarith) (by linarith)) hb
  refine ⟨θ₀, hθ₀, min (min ζ₁ (ε / 2)) 1, by positivity, fun θ hθ hX ζ hζ hζ' => ?_⟩
  have hA : ∀ i, Ang (C i) 1 (η i / 2) (θ i) := fun i => hang i _ (hθ i).1 (hθ i).2
  have hζ1 : ζ ≤ ζ₁ := hζ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hζ2 : ζ ≤ ε / 2 := hζ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hdepth : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ θ i ^ 3 + ζ * t ∧ θ i ^ 3 + ζ * t ≤ η i := by
    intro i t ht
    have h2 := pow_pos (hθ i).1 3
    have h3 := (hA i).p2
    have h4 := (hζ1.trans (h1 i)).trans (min_le_left _ _)
    have h5 := mul_nonneg hζ.le ht.1
    have h6 : ζ * t ≤ ζ := mul_le_of_le_one_right hζ.le ht.2
    exact ⟨by linarith, by linarith⟩
  have hΛ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, b ≤ (C i).Λ m b (θ i) t (ζ * t) / m ∧ (C i).Λ m b (θ i) t (ζ * t) / m ≤ b + 2 / m := by
    intro i t ht
    have h2 := (hdep i).2.2.2 _ _ (hdepth i t ht).1 (hdepth i t ht).2 (hdepth i 0 ⟨le_rfl, zero_le_one⟩).1
      (hdepth i 0 ⟨le_rfl, zero_le_one⟩).2
    have hL := (hdep i).2.1
    have h3 : L i * |θ i ^ 3 + ζ * t - (θ i ^ 3 + ζ * 0)| ≤ t / 2 := by
      have h4 : θ i ^ 3 + ζ * t - (θ i ^ 3 + ζ * 0) = ζ * t := by ring
      rw [h4, abs_of_nonneg (mul_nonneg hζ.le ht.1)]
      have h5 := (hζ1.trans (h1 i)).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h5
      have h6 := mul_le_mul_of_nonneg_right h5 ht.1
      linarith
    have h4 := abs_le.1 (h2.trans h3)
    rw [mul_zero, add_zero] at h4
    simp only [Ch.Λ]
    constructor
    · rw [le_div_iff₀ hm']; linarith [ht.1, h4.1]
    · rw [div_le_iff₀ hm', add_mul, div_mul_cancel₀ _ hm'.ne']; linarith [ht.2, h4.2]
  have hd0 : ∀ i, (C i).c (θ i) ^ 2 + (C i).h (θ i) ^ 2 ≠ 0 := fun i => by
    have := (hA i).hc
    positivity
  have hΛ0 : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (C i).Λ m b (θ i) t (ζ * t) ≠ 0 := fun i t ht h => by
    have := (hΛ i t ht).1
    rw [h, zero_div] at this
    linarith
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p q : ι × Chain.Jt m, p ≠ q →
      (C p.1).J m b (θ p.1) t (ζ * t) p.2 ≠ (C q.1).J m b (θ q.1) t (ζ * t) q.2 := by
    intro t ht p q hpq
    have hθ' : ∀ i, 0 ≤ θ i ∧ θ i < ε := fun i => ⟨(hθ i).1.le, (hθ i).2.trans_lt hθε⟩
    have hy' : ∀ _ : ι, 0 ≤ ζ * t ∧ ζ * t < ε := fun _ =>
      ⟨mul_nonneg hζ.le ht.1, (mul_le_of_le_one_right hζ.le ht.2).trans_lt (by linarith)⟩
    have h3 := hel θ (fun _ => ζ * t) hθ' hy' t ht
    by_cases hq : ∃ j, q.2 = .inr (.inr j)
    · obtain ⟨j, hj⟩ := hq
      rw [hj]
      exact h3 p.1 q.1 p.2 j fun h => hpq (by rw [Prod.mk.injEq] at h; exact Prod.ext h.1 (h.2.trans hj.symm))
    by_cases hp : ∃ j, p.2 = .inr (.inr j)
    · obtain ⟨j, hj⟩ := hp
      rw [hj]
      exact (h3 q.1 p.1 q.2 j fun h => hpq (by
        rw [Prod.mk.injEq] at h; exact (Prod.ext h.1 (h.2.trans hj.symm)).symm)).symm
    push_neg at hp hq
    have h4 := Chain.low_sep (T := {0}) (δ := μ / 2) (b := b) hm (by simpa using hμ) (by linarith)
      (ρ := fun i => (C i).ρ) (κ₁ := fun i => (C i).κ₁) (κ₂ := fun i => (C i).κ₂)
      (c := fun i => (C i).c (θ i)) (h := fun i => (C i).h (θ i)) (a := fun i => (C i).a m b (θ i))
      (fun i => (C i).Λ m b (θ i) t (ζ * t)) hC.hκ hC.hκ'
      (fun i => ⟨by linarith [(hμ1 i).trans ((min_le_left _ _).trans (min_le_left _ _))],
        by linarith [(hμ1 i).trans ((min_le_left _ _).trans (min_le_right _ _))]⟩)
      (fun i => (hA i).d1) (fun i => (hA i).d2) (fun i => (hA i).hh.ne) (fun i => (hA i).hw) hX.sets
      (fun i => by linarith [(hμ1 i).trans (min_le_right _ _), (hΛ i t ht).1]) hpq hp hq
    intro he
    exact h4 0 rfl 0 rfl (by
      rw [add_zero, add_zero]
      exact congrArg Prod.fst he) (congrArg Prod.snd he)
  have hcont : ∀ x : ι × Chain.Jt m, ContinuousOn (fun t => (C x.1).J m b (θ x.1) t (ζ * t) x.2) (Icc 0 1) := by
    intro x t ht
    refine ContinuousAt.continuousWithinAt ?_
    exact ContinuousAt.comp (f := fun t => (t, θ x.1, ζ * t))
      (g := fun q : ℝ × ℝ × ℝ => (C x.1).J m b q.2.1 q.1 q.2.2 x.2)
      (J_continuousAt hm (C x.1) x.2 (hΛ0 x.1 t ht) (hd0 x.1)) (by fun_prop)
  obtain ⟨δ, hδ, h5⟩ := Chain.exists_gap (fun x : ι × Chain.Jt m => fun t => (C x.1).J m b (θ x.1) t (ζ * t) x.2) hcont hne
  refine ⟨δ, hδ, fun D e z hS hT => ?_⟩
  have h6 := path_reach (D := D) (e := e) (z := z) (C := C) (b := b) hm (G := GR D e z)
    (fun i _ => θ i) (fun _ t => t) (fun _ t => ζ * t)
    (fun i => by fun_prop) (fun i => by fun_prop) (fun i => by fun_prop) hΛ0 (fun i _ _ => hd0 i) ?_
  · simpa only [mul_zero, mul_one] using h6
  · intro t ht
    have hok : ∀ i, (C i).Ok m b (θ i) t (ζ * t) := fun i =>
      ⟨hb, hbρ i, hC.hκ i, hC.hκ' i, (hΛ i t ht).1, (hΛ i t ht).2.trans (hY i).le, (hA i).d1, (hA i).d2,
        ((hdep i).2.2.1 _ (hdepth i t ht).1 (hdepth i t ht).2).1⟩
    refine st_reg hm hS hok (fun _ => ht.1) (fun _ => mul_nonneg hζ.le ht.1) (fun i => (hA i).hc) (fun i => (hA i).hw) ?_
    refine good_state hm D hS.he hS.hz hS.hez C hS.hJ hS.hc hS.ho hS.hM hS.hlow hS.hP0 (ok_zero hC hm hb hbρ)
      θ (fun _ => t) (fun _ => ζ * t) hok (fun _ => mul_nonneg hζ.le ht.1) ?_ (fun i k => J_pos (hA i) _ _ k) ?_ ?_
    · rcases ht.1.eq_or_lt with h | h
      · exact Or.inl fun _ => ⟨h.symm, by rw [← h, mul_zero]⟩
      · exact Or.inr fun _ => mul_pos hζ h
    · intro i j hij
      exact (Set.disjoint_image_iff (add_left_injective _)).2 (hS.hdis hij)
    · intro p q hpq
      exact Chain.sep_of_sq hT (h5 δ le_rfl hδ t ht p q hpq)
theorem free_phase [Finite ι] (hm : 0 < m) (hb : 0 < b) {C : ι → Ch} (hC : Nums C) (hbρ : ∀ i, b < (C i).ρ)
    {η L : ι → ℝ} (hdep : ∀ i, Dep (C i) (η i) (L i)) {g R ε : ℝ} (hg0 : 0 < g) (hgρ : ∀ i, 4 * g < (C i).ρ)
    (hρ : ∀ i k, i ≠ k → 3 * g < |(C i).ρ - (C k).ρ|)
    (hg : ∀ i, (m * b + R + 2) / m / 2 + (C i).ρ * b / (1 / (4 * m)) ≤ g) (hbm : b ≤ 1 / (4 * m))
    (hε : ε ≤ 1 / 2) (hεη : ∀ i, ε ≤ η i / 4) :
    ∃ θ₀ > 0, ∃ ζ₀ > 0, ∃ δ > 0, ∀ θ : ι → ℝ, (∀ i, 0 < θ i ∧ θ i ≤ θ₀) → Cross C θ → ∀ ζ, 0 < ζ → ζ ≤ ζ₀ →
      ∀ X Y : ι → ℝ → ℝ, (∀ i, Continuous (X i)) → (∀ i, Continuous (Y i)) →
      (∀ i t, -ε ≤ X i t ∧ X i t ≤ R ∧ 0 ≤ Y i t ∧ Y i t ≤ ε) → (∀ i, X i 0 = 0 ∧ Y i 0 = 0) →
      ∀ (D : Dat F ι m) (e z : F), Setup D e z C b → (∀ τ ∈ D.T, |τ| < δ) →
        (∀ t, Pairwise fun i j => Disjoint ((fun p => p + (X i t • e - Y i t • z)) '' D.P i)
          ((fun p => p + (X j t • e - Y j t • z)) '' D.P j)) →
        RP (GR D e z) (St D e z C b θ (fun _ => 1) fun _ => ζ)
          (St D e z C b θ (fun i => 1 + X i 1) fun i => ζ + Y i 1) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨θ₀, hθ₀, -, hang⟩ := angles_small hC hg0 (η := fun i => η i / 4)
    (fun i => by have := (hdep i).1; linarith) one_pos
  obtain ⟨ζ₀, hζ₀, h1⟩ := exists_lb (fun i => η i / 4) fun i => by have := (hdep i).1; linarith
  obtain ⟨μ, hμ, hμ1⟩ := exists_lb (fun i => min (C i).κ₂ ((C i).κ₁ - (C i).κ₂)) fun i => by
    have := hC.hκ i
    have := hC.hκ' i
    exact lt_min (by linarith) (by linarith)
  refine ⟨θ₀, hθ₀, ζ₀, hζ₀, min μ b / 2, by positivity, ?_⟩
  intro θ hθ hX ζ hζ hζ' X Y hXc hYc hXY h0 D e z hS hT hdis
  have hA : ∀ i, Ang (C i) g (η i / 4) (θ i) := fun i => hang i _ (hθ i).1 (hθ i).2
  have hu0 : ∀ i, 0 ≤ θ i ^ 3 ∧ θ i ^ 3 ≤ η i := fun i =>
    ⟨(pow_pos (hθ i).1 3).le, by have := (hA i).p2; have := (hdep i).1; linarith⟩
  have hu : ∀ i t, 0 ≤ θ i ^ 3 + (ζ + Y i t) ∧ θ i ^ 3 + (ζ + Y i t) ≤ η i := fun i t => by
    have h2 := hu0 i
    have h3 := (hA i).p2
    have h4 := hXY i t
    have h5 := hζ'.trans (h1 i)
    have h6 := hεη i
    have h7 := (hdep i).1
    exact ⟨by linarith, by linarith⟩
  have hΛ : ∀ i t, 1 / (4 * m) ≤ (C i).Λ m b (θ i) (1 + X i t) (ζ + Y i t) / m ∧
      (C i).Λ m b (θ i) (1 + X i t) (ζ + Y i t) / m ≤ (m * b + R + 2) / m := by
    intro i t
    have h2 := abs_le.1 ((hdep i).2.2.1 _ (hu0 i).1 (hu0 i).2).2
    have h3 := abs_le.1 ((hdep i).2.2.1 _ (hu i t).1 (hu i t).2).2
    have h4 := hXY i t
    have h5 := mul_pos hm' hb
    simp only [Ch.Λ]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hm']
      nlinarith
    · exact div_le_div_of_nonneg_right (by linarith) hm'.le
  have hY2 : ∀ i, (m * b + R + 2) / m ≤ 2 * (C i).ρ - b := fun i => by
    have h2 := hg i
    have h3 : 0 ≤ (C i).ρ * b / (1 / (4 * m)) := by
      have := hb.trans (hbρ i)
      positivity
    linarith [hgρ i, hbρ i]
  have hd0 : ∀ i, (C i).c (θ i) ^ 2 + (C i).h (θ i) ^ 2 ≠ 0 := fun i => by
    have := (hA i).hc
    positivity
  have hb4 : (0 : ℝ) < 1 / (4 * m) := by positivity
  have h6 := path_reach (D := D) (e := e) (z := z) (C := C) (b := b) hm (G := GR D e z)
    (fun i _ => θ i) (fun i t => 1 + X i t) (fun i t => ζ + Y i t)
    (fun i => continuousOn_const) (fun i => (continuous_const.add (hXc i)).continuousOn)
    (fun i => (continuous_const.add (hYc i)).continuousOn)
    (fun i t _ h => by
      have := (hΛ i t).1
      rw [h, zero_div] at this
      linarith) (fun i _ _ => hd0 i) ?_
  · simpa only [h0, add_zero] using h6
  · intro t ht
    have hok : ∀ i, (C i).Ok m b (θ i) (1 + X i t) (ζ + Y i t) := fun i =>
      ⟨hb, hbρ i, hC.hκ i, hC.hκ' i, hbm.trans (hΛ i t).1, (hΛ i t).2.trans (hY2 i), (hA i).d1, (hA i).d2,
        ((hdep i).2.2.1 _ (hu i t).1 (hu i t).2).1⟩
    refine st_reg hm hS hok (fun i => by linarith [hXY i t]) (fun i => by linarith [hXY i t]) (fun i => (hA i).hc)
      (fun i => (hA i).hw) ?_
    refine good_state hm D hS.he hS.hz hS.hez C hS.hJ hS.hc hS.ho hS.hM hS.hlow hS.hP0 (ok_zero hC hm hb hbρ)
      θ (fun i => 1 + X i t) (fun i => ζ + Y i t) hok (fun i => by linarith [hXY i t])
      (Or.inr fun i => by linarith [hXY i t]) (fun i k => J_pos (hA i) _ _ k) ?_ ?_
    · intro i j hij
      have h2 : ∀ i, (fun p => p + ((1 + X i t) • e - (ζ + Y i t) • z)) '' D.P i =
          (fun p => p + ((1 : ℝ) • e - ζ • z)) '' ((fun p => p + (X i t • e - Y i t • z)) '' D.P i) := fun i => by
        rw [image_image]
        congr 1
        funext p
        module
      change Disjoint ((fun p => p + ((1 + X i t) • e - (ζ + Y i t) • z)) '' D.P i)
        ((fun p => p + ((1 + X j t) • e - (ζ + Y j t) • z)) '' D.P j)
      rw [h2 i, h2 j]
      exact (Set.disjoint_image_iff (add_left_injective _)).2 (hdis t hij)
    · refine Chain.free_sep (δ := min μ b / 2) (g := g) (y₀ := 1 / (4 * m)) (y₁ := (m * b + R + 2) / m) hm hT
        (by positivity) hb (by linarith [min_le_right μ b]) hbm
        (ρ := fun i => (C i).ρ) (κ₁ := fun i => (C i).κ₁) (κ₂ := fun i => (C i).κ₂)
        (c := fun i => (C i).c (θ i)) (h := fun i => (C i).h (θ i)) (a := fun i => (C i).a m b (θ i))
        (fun i => (C i).Λ m b (θ i) (1 + X i t) (ζ + Y i t)) hg hg0 hgρ hbρ hρ hC.hκ hC.hκ'
        (fun i => ⟨by linarith [min_le_left μ b, (hμ1 i).trans (min_le_left _ _)],
          by linarith [min_le_left μ b, (hμ1 i).trans (min_le_right _ _)]⟩)
        (fun i => (hA i).d1) (fun i => (hA i).d2) (fun i => (hA i).hh.ne) (fun i => (hA i).hw) (fun i => ?_) hX.sets
        (fun i => (hΛ i t).1) fun i => (hΛ i t).2
      refine ⟨(hA i).s0, (hA i).s1, ?_, (hA i).w1⟩
      have h3 := (hA i).p1
      simp only [Ch.a, Ch.h]
      linarith
end HalfRun
namespace HalfRun
open Set Filter Topology Motion World Run Lock
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}
theorem half_run [Finite ι] {T : AddSubgroup ℝ} {φ : T →+ ZMod 2} (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1})
    {C : ι → Ch} (hC : Nums C) {g M R : ℝ} (hg0 : 0 < g) (hgρ : ∀ i, 4 * g < (C i).ρ)
    (hρ : ∀ i k, i ≠ k → 3 * g < |(C i).ρ - (C k).ρ|) (hM : 0 < M) (hR : 15 * M ≤ R) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ b₀ > 0, ∀ b, 0 < b → b ≤ b₀ →
      (Function.Injective fun x : ι × Chain.Jt m => (C x.1).J m b 0 0 0 x.2) →
      ∃ θ₀ > 0, ∃ ζ₀ > 0, ∀ θ : ι → ℝ, (∀ i, 0 < θ i ∧ θ i ≤ θ₀) → Cross C θ → ∀ ζ, 0 < ζ → ζ ≤ ζ₀ →
      ∃ δ > 0, ∀ (D : Dat F ι m) (e z : F), Setup D e z C b → (∀ τ ∈ D.T, |τ| < δ) →
      ∀ s : ℝ → ZMod 2, (∀ x (τ : T), s (x + τ) = s x + φ τ) → ∀ c₁ c₂ : ι → ZMod 2,
      (∀ i, ∀ x ∈ D.P i, ‖x‖ ≤ M ∧ s (inner ℝ x e + 40 * M / ε * inner ℝ x z) = c₁ i ∧
        s (inner ℝ x e + 2 * (40 * M / ε) * inner ℝ x z) = c₂ i) →
      ∀ X : ι → ℝ, (∀ i, 20 * M ≤ X i ∧ X i ≤ R) → (∀ i j, i ≠ j → 10 * M ≤ |X i - X j|) →
        RP (GR D e z) (fun _ => id) (St D e z C b θ (fun i => 1 + X i) fun _ => ζ) := by
  have hdep : ∀ i, ∃ η L, Dep (C i) η L := fun i => by
    obtain ⟨η, h1, L, h2, h3, h4⟩ := depth (C i) (hC.hN i)
    exact ⟨η, L, h1, h2, h3, h4⟩
  choose η L hdep using hdep
  obtain ⟨η₀, hη₀, h1⟩ := exists_lb (fun i => η i / 4) fun i => by have := (hdep i).1; linarith
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, (C i).ρ ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => (C i).ρ).bddAbove
    exact ⟨B, fun i => hB ⟨i, rfl⟩⟩
  refine ⟨min η₀ (1 / 2), by positivity, fun ε hε hε' => ?_⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge ((R + 3) / g)
  refine ⟨m₀, fun m hm hm0 => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hB0 : 0 < max B 1 := lt_max_of_lt_right one_pos
  have hmg : (R + 3) / m ≤ g := by
    have h2 : (R + 3) / g ≤ m := hm₀.trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hg0] at h2
    rw [div_le_iff₀ hm']
    linarith
  refine ⟨min (min (1 / (4 * m)) g) (g / (8 * m * max B 1)), by positivity, fun b hb hb' hflat => ?_⟩
  have hb1 : b ≤ 1 / (4 * m) := hb'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb2 : b ≤ g := hb'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb3 : b ≤ g / (8 * m * max B 1) := hb'.trans (min_le_right _ _)
  have hbρ : ∀ i, b < (C i).ρ := fun i => by linarith [hgρ i]
  have hmb : m * b ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hb1
    linarith
  have hgg : ∀ i, (m * b + R + 2) / m / 2 + (C i).ρ * b / (1 / (4 * m)) ≤ g := fun i => by
    have h2 : (m * b + R + 2) / m ≤ (R + 3) / m := div_le_div_of_nonneg_right (by linarith) hm'.le
    have h3 : (C i).ρ * b / (1 / (4 * m)) = 4 * m * ((C i).ρ * b) := by field_simp
    rw [le_div_iff₀ (by positivity)] at hb3
    have h4 : (C i).ρ * b ≤ max B 1 * b := mul_le_mul_of_nonneg_right ((hB i).trans (le_max_left _ _)) hb.le
    have h5 := mul_le_mul_of_nonneg_left h4 hm'.le
    rw [h3]
    nlinarith
  have hY : ∀ i, b + 2 / m < 2 * (C i).ρ - b := fun i => by
    have h2 : (2 : ℝ) / m ≤ (R + 3) / m := div_le_div_of_nonneg_right (by linarith) hm'.le
    linarith [hgρ i]
  have hρi : Function.Injective fun i => (C i).ρ := fun i k h => by
    by_contra hik
    have h2 := hρ i k hik
    have h3 : (C i).ρ = (C k).ρ := h
    rw [h3, sub_self, abs_zero] at h2
    linarith
  obtain ⟨θ₁, hθ₁, k1⟩ := exit_phase (F := F) hm0 hb hC hbρ hflat
  obtain ⟨θ₂, hθ₂, ζ₂, hζ₂, k2⟩ := lock_phase (F := F) hm0 hb hC hbρ hY hρi hflat
  obtain ⟨θ₃, hθ₃, ζ₃, hζ₃, δ₃, hδ₃, k3⟩ := free_phase (F := F) hm0 hb hC hbρ hdep hg0 hgρ hρ hgg hb1
    (hε'.trans (min_le_right _ _)) fun i => (hε'.trans (min_le_left _ _)).trans (h1 i)
  refine ⟨min θ₁ (min θ₂ θ₃), by positivity, min ζ₂ ζ₃, by positivity, fun θ hθ hX ζ hζ hζ' => ?_⟩
  obtain ⟨δ₁, hδ₁, k1⟩ := k1 θ fun i => ⟨(hθ i).1, (hθ i).2.trans (min_le_left _ _)⟩
  obtain ⟨δ₂, hδ₂, k2⟩ := k2 θ (fun i => ⟨(hθ i).1, (hθ i).2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩) hX ζ hζ
    (hζ'.trans (min_le_left _ _))
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, fun D e z hS hT s hs c₁ c₂ hP X hX1 hX2 => ?_⟩
  have r1 := k1 D e z hS fun τ hτ => (hT τ hτ).trans_le (min_le_left _ _)
  have r2 := k2 D e z hS fun τ hτ => (hT τ hτ).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨v, v1, v2, v3, v4, v5⟩ := Extract.extraction_of_labels hd hS.he hS.hz hS.hez hM hε hR hs hS.hdis hP hX1 hX2
  have hze : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hS.hez
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, hS.he]; norm_num
  have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hS.hz]; norm_num
  have hv : ∀ i t, v i t = inner ℝ e (v i t) • e - (- inner ℝ z (v i t)) • z ∧ -ε ≤ inner ℝ e (v i t) ∧
      inner ℝ e (v i t) ≤ R ∧ 0 ≤ - inner ℝ z (v i t) ∧ - inner ℝ z (v i t) ≤ ε := by
    intro i t
    obtain ⟨x, y, h2, h3, h4, h5, h6⟩ := v4 i t
    have h7 : inner ℝ e (v i t) = x := by
      rw [h2, inner_sub_right, inner_smul_right, inner_smul_right, hee, hS.hez]; ring
    have h8 : - inner ℝ z (v i t) = y := by
      rw [h2, inner_sub_right, inner_smul_right, inner_smul_right, hze, hzz]; ring
    rw [h7, h8]
    exact ⟨h2, h3, h4, h5, h6⟩
  have r3 := k3 θ (fun i => ⟨(hθ i).1, (hθ i).2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩) hX ζ hζ
    (hζ'.trans (min_le_right _ _)) (fun i t => inner ℝ e (v i t)) (fun i t => - inner ℝ z (v i t))
    (fun i => continuous_const.inner (v1 i)) (fun i => (continuous_const.inner (v1 i)).neg) (fun i t => (hv i t).2)
    (fun i => by simp [v2 i]) D e z hS (fun τ hτ => (hT τ hτ).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    (fun t i j hij => by
      have h2 := v5 t hij
      simpa only [← (hv i t).1, ← (hv j t).1] using h2)
  have h9 : (fun i => 1 + inner ℝ e (v i 1)) = fun i => 1 + X i := by
    funext i
    rw [v3 i, inner_smul_right, hee, mul_one]
  have h10 : (fun i => ζ + - inner ℝ z (v i 1)) = fun _ => ζ := by
    funext i
    rw [v3 i, inner_smul_right, hze, mul_zero, neg_zero, add_zero]
  rw [h9, h10] at r3
  exact (r1.trans r2).trans r3
end HalfRun
namespace HalfRun
open Set Filter Topology Motion World Run Lock
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ} {b : ℝ}
lemma lowH_pos {C : Ch} {g η t : ℝ} (h : Ang C g η t) (s : Fin 3) : 0 < lowH C s t := by
  fin_cases s
  · exact h.s0
  · change 0 < C.v * Real.sin t + C.h t
    have h1 : C.v * Real.sin t + C.h t = t ^ 3 := by simp only [Ch.h]; ring
    rw [h1]
    exact pow_pos h.pos 3
  · exact h.w0
lemma lowH_tendsto {C : ι → Ch} (hC : Nums C) (i : ι) (s : Fin 3) : Tendsto (lowH (C i) s) (𝓝[>] 0) (𝓝 0) := by
  have hD := hC.pos i
  have hcc : Continuous (C i).c := by have := f_continuous (C i); unfold Ch.c; fun_prop
  have hch : Continuous (C i).h := by unfold Ch.h; fun_prop
  have h2 : ContinuousAt (fun θ => Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c θ) ((C i).h θ)) 0 := by
    refine ContinuousAt.comp (f := fun θ => ((C i).c θ, (C i).h θ))
      (g := fun q : ℝ × ℝ => Chain.elb (C i).κ₁ (C i).κ₂ q.1 q.2) (Chain.elb_continuousAt ?_)
      (hcc.prodMk hch).continuousAt
    simp only [c_zero, h_zero]
    positivity
  have h3 : Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c 0) ((C i).h 0) = ((C i).κ₁, 0) := by
    rw [c_zero, h_zero]; exact Chain.elb_flat (hC.hκ i) (hC.hκ' i) (hC.hD i)
  have h4 : ContinuousAt (fun θ => (C i).v * Real.sin θ) 0 := by fun_prop
  suffices h : ContinuousAt (lowH (C i) s) 0 ∧ lowH (C i) s 0 = 0 by
    have h5 := h.1.tendsto
    rw [h.2] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  fin_cases s
  · exact ⟨h4, by change (C i).v * Real.sin 0 = 0; simp⟩
  · exact ⟨h4.add hch.continuousAt, by change (C i).v * Real.sin 0 + (C i).h 0 = 0; simp [h_zero]⟩
  · refine ⟨h4.add h2.snd, ?_⟩
    change (C i).v * Real.sin 0 + (Chain.elb (C i).κ₁ (C i).κ₂ ((C i).c 0) ((C i).h 0)).2 = 0
    rw [h3]; simp
theorem band_num [Finite ι] {C : ι → Ch} {g R : ℝ} (hg0 : 0 < g) (hgρ : ∀ i, 4 * g < (C i).ρ) (hR : 0 ≤ R) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → 0 < m → ∃ b₀ > (0 : ℝ), ∀ b : ℝ, 0 < b → b ≤ b₀ → b ≤ 1 / (4 * m) ∧ ∀ i, b < (C i).ρ ∧
      (m * b + R + 2) / m / 2 + (C i).ρ * b / (1 / (4 * m)) ≤ g := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ i, (C i).ρ ≤ B := by
    obtain ⟨B, hB⟩ := (Set.finite_range fun i => (C i).ρ).bddAbove
    exact ⟨B, fun i => hB ⟨i, rfl⟩⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge ((R + 3) / g)
  refine ⟨m₀, fun m hm hm0 => ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hB0 : 0 < max B 1 := lt_max_of_lt_right one_pos
  have hmg : (R + 3) / m ≤ g := by
    have h2 : (R + 3) / g ≤ m := hm₀.trans (by exact_mod_cast hm)
    rw [div_le_iff₀ hg0] at h2
    rw [div_le_iff₀ hm']
    linarith
  refine ⟨min (min (1 / (4 * m)) g) (g / (8 * m * max B 1)), by positivity, fun b hb hb' => ?_⟩
  have hb1 : b ≤ 1 / (4 * m) := hb'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb2 : b ≤ g := hb'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb3 : b ≤ g / (8 * m * max B 1) := hb'.trans (min_le_right _ _)
  refine ⟨hb1, fun i => ⟨by linarith [hgρ i], ?_⟩⟩
  have hmb : m * b ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hb1
    linarith
  have h2 : (m * b + R + 2) / m ≤ (R + 3) / m := div_le_div_of_nonneg_right (by linarith) hm'.le
  have h3 : (C i).ρ * b / (1 / (4 * m)) = 4 * m * ((C i).ρ * b) := by field_simp
  rw [le_div_iff₀ (by positivity)] at hb3
  have h4 : (C i).ρ * b ≤ max B 1 * b := mul_le_mul_of_nonneg_right ((hB i).trans (le_max_left _ _)) hb.le
  have h5 := mul_le_mul_of_nonneg_left h4 hm'.le
  rw [h3]
  nlinarith
end HalfRun
namespace Swing
open Set Filter Topology Motion World Run Lock HalfRun
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ} {b : ℝ}
noncomputable def jt (C : ι → Ch) (m : ℕ) (b : ℝ) (θ Λ c : ι → ℝ) (i : ι) : Chain.Jt m → ℝ × ℝ :=
  Chain.jpos m b (C i).ρ (C i).κ₁ (C i).κ₂ ((C i).a m b (θ i)) (Λ i) (c i) ((C i).h (θ i))
lemma jt_p (C : ι → Ch) (θ Λ c : ι → ℝ) (i : ι) : jt C m b θ Λ c i (.inl false) =
    (((C i).a m b (θ i)).1 + Λ i + c i, θ i ^ 3) := by
  simp only [jt, Chain.jpos, Ch.a, Ch.h]
  ext <;> simp
structure Num (C : Ch) (m : ℕ) (b θ Λ c : ℝ) : Prop where
  hθ : 0 < θ
  s0 : 0 < C.v * Real.sin θ
  hΛ1 : b ≤ Λ / m
  hΛ2 : Λ / m ≤ 2 * C.ρ - b
  hc : 0 < c
  d1 : (C.κ₁ - C.κ₂) ^ 2 ≤ c ^ 2 + C.h θ ^ 2
  d2 : c ^ 2 + C.h θ ^ 2 ≤ (C.κ₁ + C.κ₂) ^ 2
  w0 : 0 < C.v * Real.sin θ + (Chain.elb C.κ₁ C.κ₂ c (C.h θ)).2
  w1 : 0 < (Chain.elb C.κ₁ C.κ₂ c (C.h θ)).1
lemma jt_pos {C : ι → Ch} {θ Λ c : ι → ℝ} {i : ι} (h : Num (C i) m b (θ i) (Λ i) (c i)) (k : Chain.Jt m) :
    0 < (jt C m b θ Λ c i k).2 := by
  rcases k with (_ | _) | (j | j)
  · rw [jt_p]; exact pow_pos h.hθ 3
  · exact h.w0
  · exact h.s0
  · exact add_pos_of_pos_of_nonneg h.s0 (Chain.gZ_nonneg _ _ _)
theorem state_good (hm : 0 < m) (hb : 0 < b) {D : Dat F ι m} {e z : F} {C : ι → Ch} (hS : Setup D e z C b)
    (hC : Nums C) (hbρ : ∀ i, b < (C i).ρ) {θ Λ c : ι → ℝ} (hn : ∀ i, Num (C i) m b (θ i) (Λ i) (c i)) {σ : ι → F → F}
    (hσ : ∀ i, Isometry (σ i)) (hdis : Pairwise fun i j => Disjoint (σ i '' D.P i) (σ j '' D.P j))
    (hJJ : Pairwise fun p q : ι × Jt m => World.Sep D.T (jt C m b θ Λ c p.1 p.2) (jt C m b θ Λ c q.1 q.2))
    (hlow : ∀ i, ∀ p ∈ D.P i, inner ℝ z (σ i p) < 0) (he : ∀ i, ∀ p ∈ D.P i, 0 < inner ℝ e (σ i p))
    (hr : ∀ i, dist (σ i (D.x i)) (emb e z (jt C m b θ Λ c i (.inl false))) = (C i).r) :
    GR D e z (D.st e z σ (jt C m b θ Λ c)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, hS.he]; norm_num
  have hze : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hS.hez
  have hok0 := ok_zero hC hm hb hbρ
  have hv : ∀ i, 0 ≤ (C i).v := fun i => by
    have := hC.hκ i
    have := hC.hκ' i
    unfold Ch.v; linarith
  have hbar : ∀ (a : ι → ℝ × ℝ) (Λ c h : ι → ℝ), (∀ i, b ≤ Λ i / m ∧ Λ i / m ≤ 2 * (C i).ρ - b ∧
      ((C i).κ₁ - (C i).κ₂) ^ 2 ≤ c i ^ 2 + h i ^ 2 ∧ c i ^ 2 + h i ^ 2 ≤ ((C i).κ₁ + (C i).κ₂) ^ 2) →
      ∀ i (l : Lk m) (j : Jt m), World.fst l = some j →
      ((Chain.jpos m b (C i).ρ (C i).κ₁ (C i).κ₂ (a i) (Λ i) (c i) (h i) j).1 -
        (Chain.jpos m b (C i).ρ (C i).κ₁ (C i).κ₂ (a i) (Λ i) (c i) (h i) (World.snd l)).1) ^ 2 +
      ((Chain.jpos m b (C i).ρ (C i).κ₁ (C i).κ₂ (a i) (Λ i) (c i) (h i) j).2 -
        (Chain.jpos m b (C i).ρ (C i).κ₁ (C i).κ₂ (a i) (Λ i) (c i) (h i) (World.snd l)).2) ^ 2 =
      match kind l with
        | 1 => (C i).κ₂ ^ 2
        | 2 => (C i).κ₁ ^ 2
        | 4 => (C i).ρ ^ 2
        | _ => ((C i).ρ - b) ^ 2 := by
    intro a Λ c h H i l j hl
    obtain ⟨h1, h2, h3, h4⟩ := H i
    rcases l with l | l | l
    · fin_cases l
      · exact absurd hl (by simp [World.fst])
      · obtain rfl : Sum.inl false = j := Option.some.inj hl
        exact Chain.jpos_p_w (hC.hκ' i) h3 h4
      · obtain rfl : Sum.inl true = j := Option.some.inj hl
        exact Chain.jpos_w_q hm (hC.hκ' i) h3 h4
      · exact absurd hl (by simp [World.fst])
    · obtain rfl : Sum.inr (Sum.inl l.castSucc) = j := Option.some.inj hl
      exact Chain.jpos_e_g hb (hbρ i) h1 h2 l
    · obtain rfl : Sum.inr (Sum.inl l.succ) = j := Option.some.inj hl
      have := Chain.jpos_g_e (a := a i) (c := c i) (h := h i) (κ₁ := (C i).κ₁) (κ₂ := (C i).κ₂) hb (hbρ i) h1 h2 l
      simp only [Chain.sq] at this
      change _ = ((C i).ρ - b) ^ 2
      rw [← this]
      simp only [World.snd]
      ring
  refine ⟨?_, ?_, rfl⟩
  · refine D.good hS.he hS.hz hS.hez _ _ hσ hdis hJJ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a i τ _ τ' _ _
      exact (jt_pos (hn a.1) a.2).ne'
    · intro a τ _ τ' _ _
      exact (jt_pos (hn a.1) a.2).ne'
    · intro i p hp a τ _ h
      have h1 := hlow i p hp
      rw [h, emb_inner_z hS.hz hS.hez] at h1
      exact absurd h1 (not_lt.2 (jt_pos (hn a.1) a.2).le)
    · intro i p hp r hr h
      have h1 := hlow i p hp
      rw [h, inner_smul_right, hze, mul_zero] at h1
      exact lt_irrefl _ h1
    · intro i
      have h2 := (hS.hM i).dist hS.he hS.hz hS.hez (m := m) (b := b) (x := 0) (hok0 i).h5
      simp only [hS.ho, add_zero, hS.hJ]
      simp only [zero_smul, sub_zero, add_zero] at h2
      exact (hr i).trans h2.symm
    · intro i l j hl
      rw [hS.hJ i]
      exact (hbar (fun i => (C i).a m b (θ i)) Λ c (fun i => (C i).h (θ i))
        (fun i => ⟨(hn i).hΛ1, (hn i).hΛ2, (hn i).d1, (hn i).d2⟩) i l j hl).trans
        (hbar (fun i => (C i).a m b 0) (fun i => (C i).Λ m b 0 0 0) (fun i => (C i).c 0) (fun i => (C i).h 0)
          (fun i => ⟨(hok0 i).h1, (hok0 i).h2, (hok0 i).h3, (hok0 i).h4⟩) i l j hl).symm
    · intro i
      rw [hS.hc i, hS.hJ i]
      simp only [jt, Ch.J, Chain.jpos, Ch.a]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, add_zero, Real.cos_zero, Real.sin_zero, sub_self,
        mul_zero]
      linear_combination (C i).v ^ 2 * Real.sin_sq_add_cos_sq (θ i)
  · rintro (i | a | ⟨⟩) p hp
    · exact Or.inl (he i p hp)
    · left
      obtain ⟨τ, hτ, rfl⟩ := hp
      change 0 < inner ℝ e (emb e z (D.J a.1 a.2) + τ • e + (emb e z (jt C m b θ Λ c a.1 a.2) - emb e z (D.J a.1 a.2)))
      rw [show emb e z (D.J a.1 a.2) + τ • e + (emb e z (jt C m b θ Λ c a.1 a.2) - emb e z (D.J a.1 a.2)) =
        emb e z (jt C m b θ Λ c a.1 a.2) + τ • e by abel, inner_add_right, inner_smul_right, hee,
        emb_inner_e hS.he hS.hez, mul_one]
      obtain ⟨i, u⟩ := a
      dsimp only
      have h2 := hS.hq i τ hτ
      have h3 := hn i
      have h4 : 0 ≤ (C i).v * (1 - Real.cos (θ i)) := mul_nonneg (hv i) (by linarith [Real.cos_le_one (θ i)])
      have h5 : 0 ≤ Λ i / m := hb.le.trans h3.hΛ1
      have h6 : 0 ≤ Λ i := by
        rw [le_div_iff₀ hm'] at h5; linarith
      have h7 : ∀ j : ℕ, 0 ≤ (j : ℝ) * Λ i / m := fun j => by positivity
      rcases u with (_ | _) | (j | j)
      · have := h3.hc
        simp only [jt, Chain.jpos, Ch.a]
        linarith
      · have := h3.w1
        simp only [jt, Chain.jpos, Ch.a, Prod.fst_add]
        linarith
      · have := h7 j
        simp only [jt, Chain.jpos, Ch.a]
        linarith
      · have := h7 j
        have := Chain.gX_nonneg hb (hbρ i) h3.hΛ1
        simp only [jt, Chain.jpos, Ch.a, Prod.fst_add]
        linarith
    · left
      exact hub_reg hS hv p hp
theorem move_one [DecidableEq ι] (hm : 0 < m) {D : Dat F ι m} {e z : F} {C : ι → Ch} {θ Λ c : ι → ℝ} (i : ι)
    {σ : ι → F → F} {G : (Bd ι m → F → F) → Prop} (hσ : ∀ i, Isometry (σ i)) (hΛ : ∀ i, Λ i ≠ 0)
    (c' : ℝ → ℝ) (w : ℝ → F) (B : ℝ → F → F) (hc : Continuous c') (hw : Continuous w)
    (hB : Continuous fun p : ℝ × F => B p.1 p.2) (hc0 : ∀ t ∈ Icc (0 : ℝ) 1, 0 < c' t) (hc00 : ∀ k, 0 < c k)
    (hG : ∀ t ∈ Icc (0 : ℝ) 1, G (D.st e z (Function.update σ i fun y =>
      emb e z (((C i).a m b (θ i)).1 + Λ i + c' t, θ i ^ 3) + w t + B t (y - D.x i))
      (jt C m b θ Λ (Function.update c i (c' t))))) :
    RP G (D.st e z (Function.update σ i fun y =>
        emb e z (((C i).a m b (θ i)).1 + Λ i + c' 0, θ i ^ 3) + w 0 + B 0 (y - D.x i))
        (jt C m b θ Λ (Function.update c i (c' 0))))
      (D.st e z (Function.update σ i fun y =>
        emb e z (((C i).a m b (θ i)).1 + Λ i + c' 1, θ i ^ 3) + w 1 + B 1 (y - D.x i))
        (jt C m b θ Λ (Function.update c i (c' 1)))) := by
  refine RP.of_path (fun t => D.st e z (Function.update σ i fun y =>
      emb e z (((C i).a m b (θ i)).1 + Λ i + c' t, θ i ^ 3) + w t + B t (y - D.x i))
      (jt C m b θ Λ (Function.update c i (c' t)))) ?_ hG
  rintro (k | a | _)
  · change ContinuousOn (fun p : ℝ × F => Function.update σ i (fun y =>
      emb e z (((C i).a m b (θ i)).1 + Λ i + c' p.1, θ i ^ 3) + w p.1 + B p.1 (y - D.x i)) k p.2) _
    by_cases hk : k = i
    · subst hk
      simp only [Function.update_self]
      unfold emb
      have h1 : Continuous fun p : ℝ × F => B p.1 (p.2 - D.x k) :=
        hB.comp (f := fun p : ℝ × F => (p.1, p.2 - D.x k)) (by fun_prop)
      have h2 : Continuous fun p : ℝ × F => c' p.1 := hc.comp continuous_fst
      have h3 : Continuous fun p : ℝ × F => w p.1 := hw.comp continuous_fst
      have h4 : Continuous fun p : ℝ × F => (((C k).a m b (θ k)).1 + Λ k + c' p.1) • e + (θ k ^ 3) • z + w p.1 +
          B p.1 (p.2 - D.x k) := by
        have h5 : Continuous fun p : ℝ × F => (((C k).a m b (θ k)).1 + Λ k + c' p.1) • e :=
          (continuous_const.add h2).smul continuous_const
        exact ((h5.add continuous_const).add h3).add h1
      exact h4.continuousOn
    · simp only [Function.update_of_ne hk]
      exact ((hσ k).continuous.comp continuous_snd).continuousOn
  · change ContinuousOn (fun p : ℝ × F => p.2 + (emb e z (jt C m b θ Λ (Function.update c i (c' p.1)) a.1 a.2) -
      emb e z (D.J a.1 a.2))) _
    have h0 : Continuous fun t => Function.update c i (c' t) a.1 := by
      by_cases hk : a.1 = i
      · rw [hk]; simpa only [Function.update_self] using hc
      · simpa only [Function.update_of_ne hk] using continuous_const
    have h1 : ContinuousOn (fun t => jt C m b θ Λ (Function.update c i (c' t)) a.1 a.2) (Icc 0 1) := by
      intro t ht
      have h2 : 0 < Function.update c i (c' t) a.1 := by
        by_cases hk : a.1 = i
        · rw [hk, Function.update_self]; exact hc0 t ht
        · rw [Function.update_of_ne hk]; exact hc00 _
      exact ContinuousAt.continuousWithinAt (ContinuousAt.comp
        (f := fun t => (((C a.1).a m b (θ a.1), Λ a.1, Function.update c i (c' t) a.1, (C a.1).h (θ a.1)) :
          (ℝ × ℝ) × ℝ × ℝ × ℝ))
        (g := fun q : (ℝ × ℝ) × ℝ × ℝ × ℝ => Chain.jpos m b (C a.1).ρ (C a.1).κ₁ (C a.1).κ₂ q.1 q.2.1 q.2.2.1 q.2.2.2 a.2)
        (Chain.jpos_continuousAt hm (hΛ a.1) (by dsimp only; positivity) a.2)
        (continuous_const.prodMk (continuous_const.prodMk (h0.prodMk continuous_const))).continuousAt)
    have h2 : ContinuousOn (fun p : ℝ × F => jt C m b θ Λ (Function.update c i (c' p.1)) a.1 a.2)
        (Icc 0 1 ×ˢ univ) := h1.comp continuousOn_fst fun p hp => hp.1
    exact continuousOn_snd.add (((h2.fst.smul continuousOn_const).add (h2.snd.smul continuousOn_const)).sub
      continuousOn_const)
  · exact continuousOn_snd
theorem swing_path {z w : F} {r : ℝ} (hz : ‖z‖ = 1) (hr : 0 < r) (hw : ‖w‖ = r) (hwz : inner ℝ z w < 0) :
    ∃ u : ℝ → F, Continuous u ∧ u 0 = w ∧ u 1 = (-r) • z ∧ ∀ t ∈ Icc (0 : ℝ) 1, ‖u t‖ = r ∧
      inner ℝ z (u t) ≤ inner ℝ z w := by
  have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  set l : ℝ → F := fun t => (1 - max 0 (min 1 t)) • w - (max 0 (min 1 t) * r) • z with hl
  have hT : ∀ t : ℝ, 0 ≤ max 0 (min 1 t) ∧ max 0 (min 1 t) ≤ 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hlz : ∀ t, inner ℝ z (l t) = (1 - max 0 (min 1 t)) * inner ℝ z w - max 0 (min 1 t) * r := fun t => by
    simp only [hl, inner_sub_right, inner_smul_right, hzz, mul_one]
  have hwr : -r ≤ inner ℝ z w := by
    have := abs_le.1 (abs_real_inner_le_norm z w)
    rw [hz, hw, one_mul] at this
    exact this.1
  have hlz' : ∀ t, inner ℝ z (l t) ≤ inner ℝ z w := fun t => by
    rw [hlz]
    nlinarith [hT t]
  have hl0 : ∀ t, 0 < ‖l t‖ := fun t => norm_pos_iff.2 fun h => by
    have := hlz' t
    rw [h, inner_zero_right] at this
    linarith
  have hlr : ∀ t, ‖l t‖ ≤ r := fun t => by
    calc ‖l t‖ ≤ ‖(1 - max 0 (min 1 t)) • w‖ + ‖(max 0 (min 1 t) * r) • z‖ := norm_sub_le _ _
      _ = r := by
        rw [norm_smul, norm_smul, hw, hz, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hT t]),
          abs_of_nonneg (mul_nonneg (hT t).1 hr.le)]
        ring
  have hcl : Continuous l := by simp only [hl]; fun_prop
  refine ⟨fun t => (r / ‖l t‖) • l t, (continuous_const.div hcl.norm fun t => (hl0 t).ne').smul hcl, ?_, ?_, ?_⟩
  · have h : l 0 = w := by simp [hl]
    simp only [h, hw, div_self hr.ne', one_smul]
  · have h : l 1 = (-r) • z := by simp [hl]
    have h2 : ‖(-r) • z‖ = r := by rw [norm_smul, hz, mul_one, norm_neg, Real.norm_eq_abs, abs_of_pos hr]
    simp only [h, h2, div_self hr.ne', one_smul]
  · intro t _
    constructor
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by have := hl0 t; positivity), div_mul_cancel₀ _ (hl0 t).ne']
    · rw [inner_smul_right]
      have h1 : 1 ≤ r / ‖l t‖ := (one_le_div (hl0 t)).2 (hlr t)
      have h2 := hlz' t
      nlinarith
end Swing
namespace Swing
open Set Filter Topology Motion World Run Lock HalfRun
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ} {b : ℝ}
theorem slot_step [DecidableEq ι] (hm : 0 < m) (hb : 0 < b) {D : Dat F ι m} {e z : F} {C : ι → Ch}
    (hS : Setup D e z C b) (hC : Nums C) (hbρ : ∀ i, b < (C i).ρ) {θ Λ c : ι → ℝ} {σ : ι → F → F} (i : ι)
    {c₁ η Q W : ℝ} {ξ : ι → ℝ} {w₀ w₁ : F} {A : ℝ → F → F}
    (hn : ∀ k, Num (C k) m b (θ k) (Λ k) (c k)) (hni : ∀ s ∈ uIcc (c i) c₁, Num (C i) m b (θ i) (Λ i) s)
    (hJJ : ∀ s ∈ uIcc (c i) c₁, Pairwise fun p q : ι × Jt m =>
      World.Sep D.T (jt C m b θ Λ (Function.update c i s) p.1 p.2) (jt C m b θ Λ (Function.update c i s) q.1 q.2))
    (hσ : ∀ k, Isometry (σ k)) (hlow : ∀ k, k ≠ i → ∀ p ∈ D.P k, inner ℝ z (σ k p) < 0)
    (hr : ∀ k, k ≠ i → dist (σ k (D.x k)) (emb e z (jt C m b θ Λ c k (.inl false))) = (C k).r)
    (hξ : ∀ k l, k ≠ l → 2 * W ≤ |ξ k - ξ l|) (hξ0 : ∀ k, W ≤ ξ k)
    (hw : ∀ k, k ≠ i → ∀ p ∈ D.P k, |inner ℝ e (σ k p) - ξ k| < W)
    (hQ : ∀ p ∈ D.P i, ‖p - D.x i‖ ≤ Q)
    (hp : ∀ s ∈ uIcc (c i) c₁, |((C i).a m b (θ i)).1 + Λ i + s - ξ i| + (C i).r + Q < W)
    (hσi : σ i = fun y => emb e z (((C i).a m b (θ i)).1 + Λ i + c i, θ i ^ 3) + w₀ + (y - D.x i))
    (hw₀ : ‖w₀‖ = (C i).r) (hw₁ : ‖w₁‖ = (C i).r) (hz₀ : inner ℝ z w₀ < 0) (hz₁ : inner ℝ z w₁ < 0)
    (hA1 : ∀ t, Isometry (A t)) (hA0 : ∀ t, A t 0 = 0) (hAc : Continuous fun p : ℝ × F => A p.1 p.2) (hAid : A 0 = id)
    (hηθ : θ i ^ 3 < η) (hturn : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D.P i, inner ℝ z (A t (p - D.x i)) ≤ (C i).r - η)
    (hl₀ : ∀ p ∈ D.P i, θ i ^ 3 + inner ℝ z w₀ + inner ℝ z (p - D.x i) < 0)
    (hl₁ : ∀ p ∈ D.P i, θ i ^ 3 + inner ℝ z w₁ + inner ℝ z (A 1 (p - D.x i)) < 0) :
    RP (GR D e z) (D.st e z σ (jt C m b θ Λ c)) (D.st e z (Function.update σ i fun y =>
        emb e z (((C i).a m b (θ i)).1 + Λ i + c₁, θ i ^ 3) + w₁ + A 1 (y - D.x i))
        (jt C m b θ Λ (Function.update c i c₁))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hrr : 0 < (C i).r := (hS.hM i).hr
  have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hS.hz]; norm_num
  have hΛ : ∀ k, Λ k ≠ 0 := fun k h => by
    have := (hn k).hΛ1
    rw [h, zero_div] at this
    linarith
  have K : ∀ s ∈ uIcc (c i) c₁, ∀ (w : F) (B : F → F), ‖w‖ = (C i).r → Isometry B → B 0 = 0 →
      (∀ y ∈ D.P i, θ i ^ 3 + inner ℝ z w + inner ℝ z (B (y - D.x i)) < 0) →
      GR D e z (D.st e z (Function.update σ i fun y =>
        emb e z (((C i).a m b (θ i)).1 + Λ i + s, θ i ^ 3) + w + B (y - D.x i))
        (jt C m b θ Λ (Function.update c i s))) := by
    intro s hs w B hw' hB hB0 hh
    have hBn : ∀ v, ‖B v‖ = ‖v‖ := fun v => by
      have := hB.dist_eq v 0
      rwa [hB0, dist_zero_right, dist_zero_right] at this
    have hin : ∀ k, ∀ p ∈ D.P k, |inner ℝ e (Function.update σ i (fun y =>
        emb e z (((C i).a m b (θ i)).1 + Λ i + s, θ i ^ 3) + w + B (y - D.x i)) k p) - ξ k| < W := by
      intro k p hp'
      by_cases hk : k = i
      · subst hk
        rw [Function.update_self, inner_add_right, inner_add_right, emb_inner_e hS.he hS.hez]
        dsimp only
        have h1 := abs_real_inner_le_norm e w
        have h2 := abs_real_inner_le_norm e (B (p - D.x k))
        rw [hS.he, one_mul, hw'] at h1
        rw [hS.he, one_mul, hBn] at h2
        have h3 := hQ p hp'
        have h4 := hp s hs
        have h5 := abs_le.1 h1
        have h6 := abs_le.1 (h2.trans h3)
        have h7 := abs_lt.1 (show |((C k).a m b (θ k)).1 + Λ k + s - ξ k| < W - (C k).r - Q by linarith)
        rw [abs_lt]
        constructor <;> linarith
      · rw [Function.update_of_ne hk]
        exact hw k hk p hp'
    refine state_good hm hb hS hC hbρ (fun k => ?_) (fun k => ?_) (fun k l hkl => ?_) (hJJ s hs) (fun k p hp' => ?_)
      (fun k p hp' => ?_) (fun k => ?_)
    · by_cases hk : k = i
      · subst hk; rw [Function.update_self]; exact hni s hs
      · rw [Function.update_of_ne hk]; exact hn k
    · by_cases hk : k = i
      · subst hk
        rw [Function.update_self]
        exact (IsometryEquiv.addLeft _).isometry.comp (hB.comp (IsometryEquiv.subRight (D.x k)).isometry)
      · rw [Function.update_of_ne hk]; exact hσ k
    · refine Set.disjoint_left.2 ?_
      rintro _ ⟨p, hp1, rfl⟩ ⟨q, hq1, h⟩
      have h1 := hin k p hp1
      have h2 := hin l q hq1
      rw [h] at h2
      have h3 := hξ k l hkl
      have h4 := abs_lt.1 h1
      have h5 := abs_lt.1 h2
      have h6 : |ξ k - ξ l| < 2 * W := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    · by_cases hk : k = i
      · subst hk
        rw [Function.update_self, inner_add_right, inner_add_right, emb_inner_z hS.hz hS.hez]
        exact hh p hp'
      · rw [Function.update_of_ne hk]; exact hlow k hk p hp'
    · have h1 := abs_lt.1 (hin k p hp')
      have h2 := hξ0 k
      linarith
    · by_cases hk : k = i
      · subst hk
        rw [Function.update_self, jt_p, Function.update_self, sub_self, hB0, add_zero, dist_eq_norm, add_sub_cancel_left]
        exact hw'
      · rw [Function.update_of_ne hk]
        have h1 := hr k hk
        rw [jt_p] at h1 ⊢
        rw [Function.update_of_ne hk]
        exact h1
  have hc0 : c i ∈ uIcc (c i) c₁ := left_mem_uIcc
  have hc1 : c₁ ∈ uIcc (c i) c₁ := right_mem_uIcc
  have hm1 : inner ℝ z ((-(C i).r) • z) = -(C i).r := by rw [inner_smul_right, hzz, mul_one]
  have hm2 : ‖(-(C i).r) • z‖ = (C i).r := by
    rw [norm_smul, hS.hz, mul_one, norm_neg, Real.norm_eq_abs, abs_of_pos hrr]
  have hge : ∀ w : F, ‖w‖ = (C i).r → -(C i).r ≤ inner ℝ z w := fun w hw' => by
    have := abs_le.1 (abs_real_inner_le_norm z w)
    rw [hS.hz, hw', one_mul] at this
    exact this.1
  obtain ⟨u, u1, u2, u3, u4⟩ := swing_path hS.hz hrr hw₀ hz₀
  obtain ⟨v, v1, v2, v3, v4⟩ := swing_path hS.hz hrr hw₁ hz₁
  have hcpos : ∀ s ∈ uIcc (c i) c₁, 0 < s := fun s hs => (hni s hs).hc
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, c i + t * (c₁ - c i) ∈ uIcc (c i) c₁ := fun t ht => by
    rw [← segment_eq_uIcc]
    exact ⟨1 - t, t, by linarith [ht.2], ht.1, by ring, by simp only [smul_eq_mul]; ring⟩
  have r1 := move_one (G := GR D e z) (θ := θ) (c := c) (C := C) (b := b) hm i hσ hΛ (fun _ => c i) u (fun _ x => x)
    continuous_const u1 continuous_snd (fun _ _ => hcpos _ hc0) (fun k => (hn k).hc) fun t ht =>
      K _ hc0 (u t) (fun x => x) (u4 t ht).1 isometry_id rfl fun y hy => by
        have := hl₀ y hy
        have := (u4 t ht).2
        linarith
  have r2 := move_one (G := GR D e z) (θ := θ) (c := c) (C := C) (b := b) hm i hσ hΛ (fun t => c i + t * (c₁ - c i))
    (fun _ => (-(C i).r) • z) (fun _ x => x)
    (by fun_prop) continuous_const continuous_snd (fun t ht => hcpos _ (hmem t ht)) (fun k => (hn k).hc) fun t ht =>
      K _ (hmem t ht) _ (fun x => x) hm2 isometry_id rfl fun y hy => by
        have := hl₀ y hy
        have := hge w₀ hw₀
        rw [hm1]
        linarith
  have r3 := move_one (G := GR D e z) (θ := θ) (c := c) (C := C) (b := b) hm i hσ hΛ (fun _ => c₁)
    (fun _ => (-(C i).r) • z) A continuous_const continuous_const hAc (fun _ _ => hcpos _ hc1) (fun k => (hn k).hc)
    fun t ht => K _ hc1 _ (A t) hm2 (hA1 t) (hA0 t) fun y hy => by
        have := hturn t ht y hy
        rw [hm1]
        linarith
  have r4 := move_one (G := GR D e z) (θ := θ) (c := c) (C := C) (b := b) hm i hσ hΛ (fun _ => c₁)
    (fun t => v (1 - t)) (fun _ => A 1) continuous_const (v1.comp (continuous_const.sub continuous_id))
    ((hA1 1).continuous.comp continuous_snd) (fun _ _ => hcpos _ hc1) (fun k => (hn k).hc)
    fun t ht => K _ hc1 _ (A 1) (v4 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).1 (hA1 1) (hA0 1) fun y hy => by
        have := hl₁ y hy
        have := (v4 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2
        linarith
  simp only [u2, u3, zero_mul, add_zero, one_mul, add_sub_cancel, hAid, id, sub_zero, sub_self, v2, v3] at r1 r2 r3 r4
  have h0 : (Function.update σ i fun y => emb e z (((C i).a m b (θ i)).1 + Λ i + c i, θ i ^ 3) + w₀ + (y - D.x i)) = σ := by
    rw [← hσi, Function.update_eq_self]
  have h1 : Function.update c i (c i) = c := Function.update_eq_self i c
  rw [h0, h1] at r1
  rw [h1] at r2
  exact ((r1.trans r2).trans r3).trans r4
end Swing
namespace Motion
theorem RP.refl {E β : Type*} [MetricSpace E] {G : (β → E → E) → Prop} {s : β → E → E} (h : G s)
    (hc : ∀ b, Continuous (s b)) : RP G s s :=
  ⟨fun _ => s, fun b => (hc b).comp continuous_snd, fun _ _ => h, rfl, rfl⟩
end Motion
namespace WorldRun
open Set Filter Topology Motion World Run Lock HalfRun Swing
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}
structure Plan (e z : F) (C C' : ι → Ch) (x : ι → F) (g : ι → F → F) (A : ι → ℝ → F → F) (g₀ η M : ℝ) : Prop where
  he : ‖e‖ = 1
  hz : ‖z‖ = 1
  hez : inner ℝ e z = 0
  hC : Nums C
  hC' : Nums C'
  hκ₁ : ∀ i, (C' i).κ₁ = (C i).κ₁
  hκ₂ : ∀ i, (C' i).κ₂ = (C i).κ₂
  hρ : ∀ i, (C' i).ρ = (C i).ρ
  hr : ∀ i, (C' i).r = (C i).r
  hq : ∀ i, (C' i).D - (C' i).D₀ = (C i).D - (C i).D₀
  hg : ∀ i, Isometry (g i)
  hM : ∀ i, (C i).Mark e z (x i)
  hM' : ∀ i, (C' i).Mark e z (g i (x i))
  hg₀ : 0 < g₀
  hgρ : ∀ i, 4 * g₀ < (C i).ρ
  hgap : ∀ i k, i ≠ k → 3 * g₀ < |(C i).ρ - (C k).ρ|
  hκρ : ∀ i k, (C i).κ₁ + 2 * g₀ ≤ (C k).ρ
  hM1 : 1 ≤ M
  hbd : ∀ i, 0 ≤ (C i).D - (C i).D₀ ∧ (C i).D - (C i).D₀ ≤ M ∧ (C i).κ₁ ≤ M ∧ (C i).r ≤ M ∧ ‖x i‖ ≤ M
  hη : 0 < η
  hA1 : ∀ i t, Isometry (A i t)
  hA0 : ∀ i t, A i t 0 = 0
  hAc : ∀ i, Continuous fun p : ℝ × F => A i p.1 p.2
  hAid : ∀ i, A i 0 = id
  hAg : ∀ i v, A i 1 v = g i (x i + v) - g i (x i)
set_option maxHeartbeats 4000000 in
theorem world_run [Finite ι] {T : AddSubgroup ℝ} {φ : T →+ ZMod 2} (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1})
    {e z : F} {C C' : ι → Ch} {x : ι → F} {g : ι → F → F} {A : ι → ℝ → F → F} {g₀ η M : ℝ}
    (hP : Plan e z C C' x g A g₀ η M) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∃ m : ℕ, 0 < m ∧ ∃ b₀ > 0, ∀ b, 0 < b → b ≤ b₀ →
      (Function.Injective fun x : ι × Chain.Jt m => (C x.1).J m b 0 0 0 x.2) →
      (Function.Injective fun x : ι × Chain.Jt m => (C' x.1).J m b 0 0 0 x.2) →
      ∃ δ > 0, ∀ D : Dat F ι m, Setup D e z C b → Setup (D.mv g fun i => (C' i).J m b 0 0 0) e z C' b → D.x = x →
      (∀ i, x i ∈ D.P i) → (∀ τ ∈ D.T, |τ| < δ) →
      ∀ s : ℝ → ZMod 2, (∀ x (τ : T), s (x + τ) = s x + φ τ) → ∀ c₁ c₂ c₁' c₂' : ι → ZMod 2,
      (∀ i, ∀ p ∈ D.P i, ‖p‖ ≤ M ∧ s (inner ℝ p e + 40 * M / ε * inner ℝ p z) = c₁ i ∧
        s (inner ℝ p e + 2 * (40 * M / ε) * inner ℝ p z) = c₂ i) →
      (∀ i, ∀ p ∈ D.P i, ‖g i p‖ ≤ M ∧ s (inner ℝ (g i p) e + 40 * M / ε * inner ℝ (g i p) z) = c₁' i ∧
        s (inner ℝ (g i p) e + 2 * (40 * M / ε) * inner ℝ (g i p) z) = c₂' i) →
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D.P i, inner ℝ z (A i t (p - x i)) ≤ (C i).r - η) →
      RP (GR D e z) (fun _ => id) (D.st e z g fun i => (C' i).J m b 0 0 0) := by
  classical
  obtain ⟨he, hz, hez, hC, hC', hκ₁, hκ₂, hρ, hr, hq, hg, hM, hM', hg₀, hgρ, hgap, hκρ, hM1, hbd, hη, hA1, hA0, hAc,
    hAid, hAg⟩ := hP
  have := Fintype.ofFinite ι
  have hM0 : 0 < M := by linarith
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hzz : inner ℝ z z = 1 := by rw [real_inner_self_eq_norm_sq, hz]; norm_num
  have hze : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hez
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℝ, 0 ≤ N ∧ ∀ i : ι, ((Fintype.equivFin ι i : ℕ) : ℝ) ≤ N :=
    ⟨Fintype.card ι, by positivity, fun i => by exact_mod_cast (Fintype.equivFin ι i).2.le⟩
  have hMN : 0 ≤ 40 * M * N := by positivity
  obtain ⟨ε₁, hε₁, k1⟩ := half_run (F := F) (R := 30 * M + 40 * M * N) hd hC hg₀ hgρ hgap hM0 (by linarith)
  obtain ⟨ε₂, hε₂, k2⟩ := half_run (F := F) (R := 30 * M + 40 * M * N) hd hC' hg₀ (fun i => by rw [hρ]; exact hgρ i)
    (fun i k h => by rw [hρ, hρ]; exact hgap i k h) hM0 (by linarith)
  refine ⟨min ε₁ ε₂, by positivity, fun ε hε hεl => ?_⟩
  obtain ⟨m₁, k1⟩ := k1 ε hε (hεl.trans (min_le_left _ _))
  obtain ⟨m₂, k2⟩ := k2 ε hε (hεl.trans (min_le_right _ _))
  obtain ⟨m₃, k3⟩ := band_num (C := C) hg₀ hgρ (R := 30 * M + 40 * M * N) (by linarith)
  obtain ⟨m, hm, hm1, hm2, hm3⟩ : ∃ m : ℕ, 0 < m ∧ m₁ ≤ m ∧ m₂ ≤ m ∧ m₃ ≤ m :=
    ⟨m₁ + m₂ + m₃ + 1, by omega, by omega, by omega, by omega⟩
  obtain ⟨b₁, hb₁, k1⟩ := k1 m hm1 hm
  obtain ⟨b₂, hb₂, k2⟩ := k2 m hm2 hm
  obtain ⟨b₃, hb₃, k3⟩ := k3 m hm3 hm
  refine ⟨m, hm, min b₁ (min b₂ b₃), by positivity, fun b hb hb' hfl hfl' => ?_⟩
  obtain ⟨θ₁, hθ₁, ζ₁, hζ₁, k1⟩ := k1 b hb (hb'.trans (min_le_left _ _)) hfl
  obtain ⟨θ₂, hθ₂, ζ₂, hζ₂, k2⟩ := k2 b hb (hb'.trans ((min_le_right _ _).trans (min_le_left _ _))) hfl'
  obtain ⟨hb4, k3⟩ := k3 b hb (hb'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hbρ : ∀ i, b < (C i).ρ := fun i => (k3 i).1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hv' : ∀ i, (C' i).v = (C i).v := fun i => by simp only [Ch.v, hκ₁, hκ₂]
  have ha' : ∀ i t, (C' i).a m b t = (C i).a m b t := fun i t => by simp only [Ch.a, hv', hq]
  have hh' : ∀ i t, (C' i).h t = (C i).h t := fun i t => by simp only [Ch.h, hv']
  have hdep : ∀ i, ∃ η L, Dep (C i) η L := fun i => by
    obtain ⟨η, h1, L, h2, h3, h4⟩ := depth (C i) (hC.hN i)
    exact ⟨η, L, h1, h2, h3, h4⟩
  have hdep' : ∀ i, ∃ η L, Dep (C' i) η L := fun i => by
    obtain ⟨η, h1, L, h2, h3, h4⟩ := depth (C' i) (hC'.hN i)
    exact ⟨η, L, h1, h2, h3, h4⟩
  choose η₁ L₁ hdep using hdep
  choose η₂ L₂ hdep' using hdep'
  obtain ⟨η₀, hη₀, hη1⟩ := exists_lb (fun i => min (η₁ i) (η₂ i)) fun i => lt_min (hdep i).1 (hdep' i).1
  have hη2 : 0 < min (η₀ / 2) (η / 2) := by positivity
  obtain ⟨θ₃, hθ₃, -, hang⟩ := angles_small hC hg₀ (η := fun _ => min (η₀ / 2) (η / 2)) (fun _ => hη2) one_pos
  obtain ⟨θ₄, hθ₄, -, hang'⟩ := angles_small hC' hg₀ (η := fun _ => min (η₀ / 2) (η / 2)) (fun _ => hη2) one_pos
  obtain ⟨θ, hθ, hX⟩ := exists_angles (fun i (l : Bool × Fin 3) => lowH (if l.1 then C' i else C i) l.2)
    (ε := min (min θ₁ θ₂) (min θ₃ θ₄)) (by positivity)
    (by
      rintro i ⟨β, s⟩ t h1 h2
      have h3 := hang i t h1 (h2.trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h4 := hang' i t h1 (h2.trans ((min_le_right _ _).trans (min_le_right _ _)))
      cases β
      · exact lowH_pos h3 s
      · exact lowH_pos h4 s)
    (by
      rintro i ⟨β, s⟩
      cases β
      · exact lowH_tendsto hC i s
      · exact lowH_tendsto hC' i s)
  have hθ0 : ∀ i, 0 < θ i := fun i => (hθ i).1
  have hAn : ∀ i, Ang (C i) g₀ (min (η₀ / 2) (η / 2)) (θ i) := fun i =>
    hang i _ (hθ i).1 ((hθ i).2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hAn' : ∀ i, Ang (C' i) g₀ (min (η₀ / 2) (η / 2)) (θ i) := fun i =>
    hang' i _ (hθ i).1 ((hθ i).2.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hX1 : Cross C θ := fun i k hik s s' => hX i k hik (false, s) (false, s')
  have hX2 : Cross C' θ := fun i k hik s s' => hX i k hik (true, s) (true, s')
  obtain ⟨ζ, hζ, hζ1, hζ2, hζ3⟩ : ∃ ζ, 0 < ζ ∧ ζ ≤ ζ₁ ∧ ζ ≤ ζ₂ ∧ ζ ≤ η₀ / 2 :=
    ⟨min ζ₁ (min ζ₂ (η₀ / 2)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨δ₁, hδ₁, k1⟩ := k1 θ (fun i => ⟨(hθ i).1, (hθ i).2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩) hX1 ζ hζ hζ1
  obtain ⟨δ₂, hδ₂, k2⟩ := k2 θ (fun i => ⟨(hθ i).1, (hθ i).2.trans ((min_le_left _ _).trans (min_le_right _ _))⟩) hX2 ζ hζ hζ2
  have hu0 : ∀ i, 0 ≤ θ i ^ 3 ∧ θ i ^ 3 ≤ η₀ / 2 ∧ θ i ^ 3 ≤ η / 2 := fun i =>
    ⟨(pow_pos (hθ0 i) 3).le, (hAn i).p2.trans (min_le_left _ _), (hAn i).p2.trans (min_le_right _ _)⟩
  have hf1 : ∀ i, |(C i).f (θ i ^ 3 + ζ) - (C i).f (θ i ^ 3)| ≤ 1 / 4 := fun i => by
    have h1 := (hη1 i).trans (min_le_left _ _)
    have h2 := abs_le.1 ((hdep i).2.2.1 (θ i ^ 3) (hu0 i).1 (by linarith [(hu0 i).2.1])).2
    have h3 := abs_le.1 ((hdep i).2.2.1 (θ i ^ 3 + ζ) (by linarith [(hu0 i).1]) (by linarith [(hu0 i).2.1])).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hf2 : ∀ i, |(C' i).f (θ i ^ 3 + ζ) - (C' i).f (θ i ^ 3)| ≤ 1 / 4 := fun i => by
    have h1 := (hη1 i).trans (min_le_right _ _)
    have h2 := abs_le.1 ((hdep' i).2.2.1 (θ i ^ 3) (hu0 i).1 (by linarith [(hu0 i).2.1])).2
    have h3 := abs_le.1 ((hdep' i).2.2.1 (θ i ^ 3 + ζ) (by linarith [(hu0 i).1]) (by linarith [(hu0 i).2.1])).2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨X, hXI, γ, hγ, hgen⟩ := Slot.slot_generic_cfg (V := Bool) (m := m) (b := b)
    (I := fun i : ι => Ioo (21 * M + 40 * M * (Fintype.equivFin ι i : ℕ)) (22 * M + 40 * M * (Fintype.equivFin ι i : ℕ)))
    (fun i => Ioo_infinite (by linarith)) (fun i => (C i).ρ) (fun i => (C i).κ₁) (fun i => (C i).κ₂)
    (fun i => (C i).h (θ i)) (fun i => (C i).Λ m b (θ i) 1 ζ) (fun i => (C i).a m b (θ i))
    (fun v i => if v then (C' i).c (θ i) else (C i).c (θ i))
  set Λ : ι → ℝ := fun i => (C i).Λ m b (θ i) 1 ζ + X i with hΛ
  set X' : ι → ℝ := fun i => X i + ((C i).f (θ i ^ 3 + ζ) - (C i).f (θ i ^ 3)) -
    ((C' i).f (θ i ^ 3 + ζ) - (C' i).f (θ i ^ 3)) with hX'
  have hΛ1 : ∀ i, (C i).Λ m b (θ i) (1 + X i) ζ = Λ i := fun i => by simp only [hΛ, Ch.Λ]; ring
  have hΛ2 : ∀ i, (C' i).Λ m b (θ i) (1 + X' i) ζ = Λ i := fun i => by simp only [hΛ, hX', Ch.Λ]; ring
  have hXb : ∀ i, 21 * M ≤ X i ∧ X i ≤ 22 * M + 40 * M * N := fun i => by
    have h1 := hXI i
    have h2 : (0 : ℝ) ≤ ((Fintype.equivFin ι i : ℕ) : ℝ) := by positivity
    have h3 := mul_le_mul_of_nonneg_left (hN i) (by positivity : 0 ≤ 40 * M)
    have h4 : 0 ≤ 40 * M * ((Fintype.equivFin ι i : ℕ) : ℝ) := by positivity
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hXX : ∀ i k, i ≠ k → 39 * M ≤ |X i - X k| := fun i k hik => by
    have h1 := hXI i
    have h2 := hXI k
    have h3 : ((Fintype.equivFin ι i : ℕ)) ≠ (Fintype.equivFin ι k : ℕ) := fun h =>
      hik ((Fintype.equivFin ι).injective (Fin.ext h))
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · have h5 : ((Fintype.equivFin ι i : ℕ) : ℝ) + 1 ≤ ((Fintype.equivFin ι k : ℕ) : ℝ) := by exact_mod_cast h4
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 40 * M)
      rw [abs_sub_comm]
      exact le_trans (by linarith [h1.2, h2.1]) (le_abs_self _)
    · have h5 : ((Fintype.equivFin ι k : ℕ) : ℝ) + 1 ≤ ((Fintype.equivFin ι i : ℕ) : ℝ) := by exact_mod_cast h4
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 40 * M)
      exact le_trans (by linarith [h1.1, h2.2]) (le_abs_self _)
  have hXd : ∀ i, |X' i - X i| ≤ 1 / 2 := fun i => by
    have h1 := abs_le.1 (hf1 i)
    have h2 := abs_le.1 (hf2 i)
    simp only [hX']
    exact abs_le.2 ⟨by linarith, by linarith⟩
  obtain ⟨μ, hμ, hμ1⟩ := exists_lb (fun i => min (C i).κ₂ ((C i).κ₁ - (C i).κ₂)) fun i => by
    have := hC.hκ i
    have := hC.hκ' i
    exact lt_min (by linarith) (by linarith)
  obtain ⟨δ₃, hδ₃, d1, d2, d3, d4⟩ : ∃ δ₃ > 0, 2 * δ₃ ≤ b ∧ 2 * δ₃ ≤ μ ∧ δ₃ ≤ 1 ∧ (4 * M + 4) * δ₃ ≤ γ := by
    refine ⟨min (min (b / 2) (μ / 2)) (min 1 (γ / (4 * M + 4))), by positivity, ?_, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min (b / 2) (μ / 2)) (min 1 (γ / (4 * M + 4)))).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (b / 2) (μ / 2)) (min 1 (γ / (4 * M + 4)))).trans (min_le_right _ _)]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · have := (min_le_right (min (b / 2) (μ / 2)) (min 1 (γ / (4 * M + 4)))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  refine ⟨min δ₁ (min δ₂ δ₃), by positivity, ?_⟩
  intro D hS hS' hDx hxP hT s hs c₁ c₂ c₁' c₂' hcl hcl' hturn
  have hT3 : ∀ τ ∈ D.T, |τ| < δ₃ := fun τ hτ => (hT τ hτ).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have r1 := k1 D e z hS (fun τ hτ => (hT τ hτ).trans_le (min_le_left _ _)) s hs c₁ c₂ hcl X
    (fun i => ⟨by linarith [hXb i], by linarith [hXb i]⟩) (fun i k hik => by linarith [hXX i k hik])
  have r2 := k2 _ e z hS' (fun τ hτ => (hT τ hτ).trans_le ((min_le_right _ _).trans (min_le_left _ _))) s hs c₁' c₂'
    (by rintro i _ ⟨p, hp, rfl⟩; exact hcl' i p hp) X'
    (fun i => by have := abs_le.1 (hXd i); exact ⟨by linarith [hXb i], by linarith [hXb i]⟩)
    (fun i k hik => by
      have h1 := abs_le.1 (hXd i)
      have h2 := abs_le.1 (hXd k)
      have h3 := hXX i k hik
      rcases abs_cases (X i - X k) with h4 | h4
      · exact le_trans (by linarith) (le_abs_self _)
      · rw [abs_sub_comm]
        exact le_trans (by linarith) (le_abs_self _))
  set c0 : ι → ℝ := fun i => (C i).c (θ i) with hc0
  set c1 : ι → ℝ := fun i => (C' i).c (θ i) with hc1
  set σ0 : ι → F → F := fun i p => p + ((1 + X i) • e - ζ • z) with hσ0
  set σ1 : ι → F → F := fun i p => g i p + ((1 + X' i) • e - ζ • z) with hσ1
  have e0 : St D e z C b θ (fun i => 1 + X i) (fun _ => ζ) = D.st e z σ0 (jt C m b θ Λ c0) := by
    have h : (fun i => (C i).J m b (θ i) (1 + X i) ζ) = jt C m b θ Λ c0 := by
      funext i
      simp only [Ch.J, jt, hΛ1, hc0]
    simp only [St, h, hσ0]
  have e1 : (fun i => (C' i).J m b (θ i) (1 + X' i) ζ) = jt C m b θ Λ c1 := by
    funext i
    simp only [Ch.J, jt, hΛ2, hκ₁, hκ₂, hρ, ha', hh', hc1]
  have hΛb : ∀ i, 1 / (4 * m) ≤ Λ i / m ∧ Λ i / m ≤ (m * b + (30 * M + 40 * M * N) + 2) / m := fun i => by
    have h1 := abs_le.1 (hf1 i)
    have h2 := hXb i
    have h3 := mul_pos hm' hb
    simp only [hΛ, Ch.Λ]
    constructor
    · rw [div_le_div_iff₀ (by positivity) hm']
      nlinarith
    · exact div_le_div_of_nonneg_right (by linarith) hm'.le
  have hΛρ : ∀ i, Λ i / m ≤ 2 * (C i).ρ - b := fun i => by
    have h2 := (k3 i).2
    have h3 : 0 ≤ (C i).ρ * b / (1 / (4 * m)) := by
      have := hb.trans (hbρ i)
      positivity
    linarith [hgρ i, hbρ i, (hΛb i).2]
  have num0 : ∀ i, Num (C i) m b (θ i) (Λ i) (c0 i) := fun i =>
    ⟨hθ0 i, (hAn i).s0, hb4.trans (hΛb i).1, hΛρ i, (hAn i).hc, (hAn i).d1, (hAn i).d2, (hAn i).w0, (hAn i).hw⟩
  have num1 : ∀ i, Num (C i) m b (θ i) (Λ i) (c1 i) := fun i => by
    have h := hAn' i
    refine ⟨hθ0 i, (hAn i).s0, hb4.trans (hΛb i).1, hΛρ i, h.hc, ?_, ?_, ?_, ?_⟩
    · simpa only [hκ₁, hκ₂, hh'] using h.d1
    · simpa only [hκ₁, hκ₂, hh'] using h.d2
    · simpa only [hκ₁, hκ₂, hh', hv'] using h.w0
    · simpa only [hκ₁, hκ₂, hh'] using h.hw
  have strict0 : ∀ i, ((C i).κ₁ - (C i).κ₂) ^ 2 < c0 i ^ 2 + (C i).h (θ i) ^ 2 ∧
      c0 i ^ 2 + (C i).h (θ i) ^ 2 < ((C i).κ₁ + (C i).κ₂) ^ 2 := fun i => ⟨(hAn i).e1, (hAn i).e2⟩
  have strict1 : ∀ i, ((C i).κ₁ - (C i).κ₂) ^ 2 < c1 i ^ 2 + (C i).h (θ i) ^ 2 ∧
      c1 i ^ 2 + (C i).h (θ i) ^ 2 < ((C i).κ₁ + (C i).κ₂) ^ 2 := fun i => by
    have h := hAn' i
    constructor
    · simpa only [hκ₁, hκ₂, hh'] using h.e1
    · simpa only [hκ₁, hκ₂, hh'] using h.e2
  have up0 : ∀ i, (C i).v * Real.sin (θ i) + (Chain.elb (C i).κ₁ (C i).κ₂ (c0 i) ((C i).h (θ i))).2 ≤ g₀ := fun i => (hAn i).w1
  have up1 : ∀ i, (C i).v * Real.sin (θ i) + (Chain.elb (C i).κ₁ (C i).κ₂ (c1 i) ((C i).h (θ i))).2 ≤ g₀ := fun i => by
    simpa only [hκ₁, hκ₂, hh', hv'] using (hAn' i).w1
  have hah : ∀ i, ((C i).a m b (θ i)).2 + (C i).h (θ i) = θ i ^ 3 := fun i => by simp only [Ch.a, Ch.h]; ring
  have key : ∀ S : Finset ι, RP (GR D e z) (D.st e z σ0 (jt C m b θ Λ c0))
      (D.st e z (fun i => if i ∈ S then σ1 i else σ0 i) (jt C m b θ Λ fun i => if i ∈ S then c1 i else c0 i)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, if_false]
      have h := r1.right
      rw [e0] at h
      exact RP.refl h fun k => (h.1.1 k).continuous
    | insert i S hi ih =>
      refine ih.trans ?_
      obtain ⟨cS, hcS⟩ : ∃ c : ι → ℝ, c = fun k => if k ∈ S then c1 k else c0 k := ⟨_, rfl⟩
      obtain ⟨σS, hσS⟩ : ∃ σ : ι → F → F, σ = fun k => if k ∈ S then σ1 k else σ0 k := ⟨_, rfl⟩
      have hcSi : cS i = c0 i := by rw [hcS]; exact if_neg hi
      have hσSi : σS i = σ0 i := by rw [hσS]; exact if_neg hi
      have cc : ∀ k, cS k = c0 k ∨ cS k = c1 k := fun k => by
        rw [hcS]; by_cases hk : k ∈ S
        · right; exact if_pos hk
        · left; exact if_neg hk
      have numS : ∀ k, Num (C k) m b (θ k) (Λ k) (cS k) := fun k => by
        rcases cc k with h | h <;> rw [h]
        · exact num0 k
        · exact num1 k
      have upS : ∀ k, (C k).v * Real.sin (θ k) + (Chain.elb (C k).κ₁ (C k).κ₂ (cS k) ((C k).h (θ k))).2 ≤ g₀ := fun k => by
        rcases cc k with h | h <;> rw [h]
        · exact up0 k
        · exact up1 k
      have crossS : ∀ k, ∀ u ∈ ({((C k).a m b (θ k)).2, ((C k).a m b (θ k)).2 + (C k).h (θ k),
          ((C k).a m b (θ k)).2 + (Chain.elb (C k).κ₁ (C k).κ₂ (cS k) ((C k).h (θ k))).2} : Set ℝ),
          ∃ l : Bool × Fin 3, u = lowH (if l.1 then C' k else C k) l.2 (θ k) := by
        rintro k u (rfl | rfl | rfl)
        · exact ⟨(false, 0), rfl⟩
        · exact ⟨(false, 1), rfl⟩
        · rcases cc k with h | h
          · exact ⟨(false, 2), by rw [h]; rfl⟩
          · refine ⟨(true, 2), ?_⟩
            rw [h]
            change _ = (C' k).v * Real.sin (θ k) + (Chain.elb (C' k).κ₁ (C' k).κ₂ ((C' k).c (θ k)) ((C' k).h (θ k))).2
            rw [hκ₁, hκ₂, hh', hv']
            rfl
      have crossS' : ∀ i k, i ≠ k → ∀ u ∈ ({((C i).a m b (θ i)).2, ((C i).a m b (θ i)).2 + (C i).h (θ i),
          ((C i).a m b (θ i)).2 + (Chain.elb (C i).κ₁ (C i).κ₂ (cS i) ((C i).h (θ i))).2} : Set ℝ),
          ∀ v ∈ ({((C k).a m b (θ k)).2, ((C k).a m b (θ k)).2 + (C k).h (θ k),
          ((C k).a m b (θ k)).2 + (Chain.elb (C k).κ₁ (C k).κ₂ (cS k) ((C k).h (θ k))).2} : Set ℝ), u ≠ v := by
        intro i k hik u hu v hv
        obtain ⟨l, rfl⟩ := crossS i u hu
        obtain ⟨l', rfl⟩ := crossS k v hv
        exact hX i k hik l l'
      have elbS := Slot.slot_elbow (A := (C i).v * Real.sin (θ i)) (hC.hκ i) (hC.hκ' i) (hAn i).hh (num0 i).hc (num1 i).hc
        (strict0 i) (strict1 i) (by have := hah i; simp only [Ch.a] at this; rw [this]; exact pow_pos (hθ0 i) 3)
        (num0 i).w0 (num1 i).w0
      have hrest := Chain.free_sep (δ := δ₃) (g := g₀) (y₀ := 1 / (4 * m)) (y₁ := (m * b + (30 * M + 40 * M * N) + 2) / m)
        hm hT3 hδ₃ hb d1 hb4 (ρ := fun i => (C i).ρ) (κ₁ := fun i => (C i).κ₁) (κ₂ := fun i => (C i).κ₂)
        (c := cS) (h := fun i => (C i).h (θ i)) (a := fun i => (C i).a m b (θ i)) Λ (fun i => (k3 i).2) hg₀ hgρ hbρ hgap
        hC.hκ hC.hκ' (fun i => ⟨d2.trans ((hμ1 i).trans (min_le_left _ _)), d2.trans ((hμ1 i).trans (min_le_right _ _))⟩)
        (fun i => (numS i).d1) (fun i => (numS i).d2) (fun i => (hAn i).hh.ne) (fun i => (numS i).w1)
        (fun i => ⟨(hAn i).s0, (hAn i).s1, by rw [hah i]; exact (hAn i).p1, upS i⟩) crossS'
        (fun i => (hΛb i).1) (fun i => (hΛb i).2)
      have hsep := Slot.slot_path (δ := δ₃) (γ := γ) (b := b) hm hT3 (ρ := fun i => (C i).ρ) (κ₁ := fun i => (C i).κ₁)
        (κ₂ := fun i => (C i).κ₂) (c := cS) (h := fun i => (C i).h (θ i)) (a := fun i => (C i).a m b (θ i)) (Λ := Λ) i
        (c₀ := cS i) (c₁ := c1 i) (hC.hκ i) (hC.hκ' i) hδ₃ (d2.trans ((hμ1 i).trans (min_le_left _ _)))
        (d2.trans ((hμ1 i).trans (min_le_right _ _)))
        (by
          have h1 : (C i).κ₁ * δ₃ ≤ M * δ₃ := mul_le_mul_of_nonneg_right (hbd i).2.2.1 hδ₃.le
          have h2 : δ₃ ^ 2 ≤ δ₃ := by rw [sq]; exact mul_le_of_le_one_left hδ₃.le d3
          have h3 : 4 * M * δ₃ + 4 * δ₃ ≤ γ := by rw [← add_mul]; exact d4
          linarith)
        (by
          have h1 := hb.le.trans (num0 i).hΛ1
          rw [le_div_iff₀ hm'] at h1
          linarith)
        (hAn i).hh (by rw [hah i]; exact pow_pos (hθ0 i) 3) (by rw [hcSi]; exact (num0 i).hc) (num1 i).hc
        (by rw [hcSi]; exact strict0 i) (strict1 i) (by rw [hcSi]; exact (num0 i).w0) (num1 i).w0
        (fun k => by
          have h1 := Chain.gZ_band (g := g₀) hb (hbρ k) (by positivity : (0 : ℝ) < 1 / (4 * m)) hb4 (hΛb k).1 (hΛb k).2
            (k3 k).2 (by linarith [hgρ k])
          have h2 := (hAn i).s1
          have h3 := (hAn k).s0
          have h4 := hκρ i k
          simp only [Ch.a]
          linarith [h1.1])
        (fun k hki l => by
          rcases cc k with h | h
          · have h1 := hgen i k hki false l
            rcases l with (_ | _) | l <;> simpa [Slot.cfg, Slot.low, Chain.jpos, h, hc0] using h1
          · have h1 := hgen i k hki true l
            rcases l with (_ | _) | l <;> simpa [Slot.cfg, Slot.low, Chain.jpos, h, hc1] using h1)
        (fun k hki l => by
          rcases l with (_ | _) | l
          · exact crossS' k i hki _ (Or.inr (Or.inl rfl)) _ (Or.inr (Or.inl rfl))
          · exact crossS' k i hki _ (Or.inr (Or.inr rfl)) _ (Or.inr (Or.inl rfl))
          · exact crossS' k i hki _ (Or.inl rfl) _ (Or.inr (Or.inl rfl)))
        (fun x y hxy _ _ => hrest hxy)
      have ie : ∀ (v : F) (u w : ℝ), inner ℝ e (v + (u • e - w • z)) = inner ℝ e v + u := fun v u w => by
        rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hee, hez]; ring
      have iz : ∀ (v : F) (u w : ℝ), inner ℝ z (v + (u • e - w • z)) = inner ℝ z v - w := fun v u w => by
        rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, hze, hzz]; ring
      have ibd : ∀ v : F, ‖v‖ ≤ M → |inner ℝ e v| ≤ M := fun v hv => by
        have := abs_real_inner_le_norm e v
        rw [he, one_mul] at this
        exact this.trans hv
      have low0 : ∀ k, ∀ p ∈ D.P k, inner ℝ z p ≤ 0 := hS.hlow
      have low1 : ∀ k, ∀ p ∈ D.P k, inner ℝ z (g k p) ≤ 0 := fun k p hp => hS'.hlow k _ (mem_image_of_mem _ hp)
      have dist0 : ∀ k, dist (σ0 k (x k)) (emb e z (((C k).a m b (θ k)).1 + Λ k + c0 k, θ k ^ 3)) = (C k).r := fun k => by
        have h1 := (hM k).dist he hz hez (m := m) (b := b) (θ := θ k) (x := 1 + X k) (y := ζ)
          ((hdep k).2.2.1 (θ k ^ 3 + ζ) (by linarith [(hu0 k).1])
            (by linarith [(hu0 k).2.1, (hη1 k).trans (min_le_left _ _)])).1
        have h2 : (C k).J m b (θ k) (1 + X k) ζ (.inl false) = (((C k).a m b (θ k)).1 + Λ k + c0 k, θ k ^ 3) := by
          rw [← jt_p C θ Λ c0 k (b := b) (m := m)]
          simp only [Ch.J, jt, hΛ1, hc0]
        rw [h2] at h1
        exact h1
      have dist1 : ∀ k, dist (σ1 k (x k)) (emb e z (((C k).a m b (θ k)).1 + Λ k + c1 k, θ k ^ 3)) = (C k).r := fun k => by
        have h1 := (hM' k).dist he hz hez (m := m) (b := b) (θ := θ k) (x := 1 + X' k) (y := ζ)
          ((hdep' k).2.2.1 (θ k ^ 3 + ζ) (by linarith [(hu0 k).1])
            (by linarith [(hu0 k).2.1, (hη1 k).trans (min_le_right _ _)])).1
        have h2 : (C' k).J m b (θ k) (1 + X' k) ζ (.inl false) = (((C k).a m b (θ k)).1 + Λ k + c1 k, θ k ^ 3) := by
          rw [← jt_p C θ Λ c1 k (b := b) (m := m)]
          exact congrFun (congrFun e1 k) _
        rw [h2, hr] at h1
        exact h1
      have r4 := slot_step hm hb hS hC hbρ (θ := θ) (Λ := Λ) (c := cS) (σ := σS) i (c₁ := c1 i) (η := η) (Q := 2 * M)
        (W := 19 * M) (ξ := X) (w₀ := σ0 i (x i) - emb e z (((C i).a m b (θ i)).1 + Λ i + cS i, θ i ^ 3))
        (w₁ := σ1 i (x i) - emb e z (((C i).a m b (θ i)).1 + Λ i + c1 i, θ i ^ 3)) (A := A i) numS
        (fun s hs => by
          rw [hcSi] at hs
          have h := elbS s hs
          exact ⟨hθ0 i, (hAn i).s0, (num0 i).hΛ1, (num0 i).hΛ2, h.1, h.2.1.le, h.2.2.1.le, h.2.2.2.1, h.2.2.2.2.1⟩)
        (fun s hs => (hsep s hs).2.2.2.2.2)
        (fun k => by
          rw [hσS]
          by_cases hk : k ∈ S
          · simp only [if_pos hk, hσ1]
            exact (IsometryEquiv.addRight _).isometry.comp (hg k)
          · simp only [if_neg hk, hσ0]
            exact (IsometryEquiv.addRight _).isometry)
        (fun k _ p hp => by
          rw [hσS]
          by_cases hk : k ∈ S
          · simp only [if_pos hk, hσ1]
            rw [iz]; linarith [low1 k p hp]
          · simp only [if_neg hk, hσ0]
            rw [iz]; linarith [low0 k p hp])
        (fun k _ => by
          rw [hσS, hcS, jt_p, hDx]
          by_cases hk : k ∈ S
          · simp only [if_pos hk]; exact dist1 k
          · simp only [if_neg hk]; exact dist0 k)
        (fun k l hkl => by linarith [hXX k l hkl]) (fun k => by linarith [hXb k])
        (fun k _ p hp => by
          rw [hσS]
          have h3 := abs_le.1 (hXd k)
          by_cases hk : k ∈ S
          · simp only [if_pos hk, hσ1]
            have h1 := abs_le.1 (ibd _ (hcl' k p hp).1)
            rw [ie, abs_lt]
            constructor <;> linarith
          · simp only [if_neg hk, hσ0]
            have h1 := abs_le.1 (ibd _ (hcl k p hp).1)
            rw [ie, abs_lt]
            constructor <;> linarith)
        (fun p hp => by
          rw [hDx]
          have h1 := norm_sub_le p (x i)
          linarith [(hcl i p hp).1, (hbd i).2.2.2.2])
        (fun s hs => by
          rw [hcSi] at hs
          have h := elbS s hs
          obtain ⟨b1, b2, b3, b4, b5⟩ := hbd i
          have h1 := hC.hκ i
          have h2 := hC.hκ' i
          have h3 : s < (C i).κ₁ + (C i).κ₂ := by
            refine lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_
            nlinarith [h.2.2.1, sq_nonneg ((C i).h (θ i))]
          have h4 : 0 ≤ (C i).v ∧ (C i).v ≤ 3 / 2 * M := by unfold Ch.v; constructor <;> linarith
          have h5 : 0 ≤ (C i).v * (1 - Real.cos (θ i)) := mul_nonneg h4.1 (by linarith [Real.cos_le_one (θ i)])
          have h6 : (C i).v * (1 - Real.cos (θ i)) ≤ (3 / 2 * M) * 2 :=
            mul_le_mul h4.2 (by linarith [Real.neg_one_le_cos (θ i)]) (by linarith [Real.cos_le_one (θ i)]) (by linarith)
          have h7 := abs_le.1 (hf1 i)
          have h8 := h.1
          have h9 : |((C i).a m b (θ i)).1 + Λ i + s - X i| ≤ 8 * M := by
            simp only [Ch.a, hΛ, Ch.Λ]
            rw [abs_le]
            constructor <;> linarith
          linarith)
        (by
          rw [hσSi, hDx]
          funext y
          simp only [hσ0]
          abel)
        (by
          rw [hcSi, ← dist_eq_norm]; exact dist0 i)
        (by rw [← dist_eq_norm]; exact dist1 i)
        (by
          rw [inner_sub_right, emb_inner_z hz hez]
          simp only [hσ0]
          rw [iz]
          linarith [low0 i _ (hxP i), pow_pos (hθ0 i) 3])
        (by
          rw [inner_sub_right, emb_inner_z hz hez]
          simp only [hσ1]
          rw [iz]
          linarith [low1 i _ (hxP i), pow_pos (hθ0 i) 3])
        (hA1 i) (hA0 i) (hAc i) (hAid i) (by linarith [(hu0 i).2.2])
        (fun t ht p hp => by rw [hDx]; exact hturn i t ht p hp)
        (fun p hp => by
          rw [inner_sub_right, inner_sub_right, emb_inner_z hz hez, hDx]
          simp only [hσ0]
          rw [iz]
          linarith [low0 i p hp])
        (fun p hp => by
          rw [hAg, hDx, add_sub_cancel, inner_sub_right, inner_sub_right, emb_inner_z hz hez]
          simp only [hσ1]
          rw [iz]
          linarith [low1 i p hp])
      have hc2 : Function.update cS i (c1 i) = fun k => if k ∈ insert i S then c1 k else c0 k := by
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · rw [Function.update_of_ne hk, hcS]; simp [Finset.mem_insert, hk]
      have hσ2 : (Function.update σS i fun y => emb e z (((C i).a m b (θ i)).1 + Λ i + c1 i, θ i ^ 3) +
          (σ1 i (x i) - emb e z (((C i).a m b (θ i)).1 + Λ i + c1 i, θ i ^ 3)) + A i 1 (y - D.x i)) =
          fun k => if k ∈ insert i S then σ1 k else σ0 k := by
        funext k
        by_cases hk : k = i
        · subst hk
          simp only [Function.update_self, Finset.mem_insert_self, if_true]
          funext y
          rw [hAg, hDx, add_sub_cancel (x k) y]
          simp only [hσ1]
          abel
        · rw [Function.update_of_ne hk, hσS]; simp [Finset.mem_insert, hk]
      rw [hσ2, hc2] at r4
      rw [hσS, hcS] at r4
      exact r4
  have r3 := key Finset.univ
  simp only [Finset.mem_univ, if_true] at r3
  have hmid : Good (D.sys e z) (D.st e z σ1 (jt C m b θ Λ c1)) := r3.right.1
  have hs2 : (fun (k : Bd ι m) (p : F) => St (D.mv g fun i => (C' i).J m b 0 0 0) e z C' b θ (fun i => 1 + X' i) (fun _ => ζ) k
      (D.st e z g (fun i => (C' i).J m b 0 0 0) k p)) = D.st e z σ1 (jt C m b θ Λ c1) := by
    rw [← e1]
    exact st_comp D e z g _ _ _
  have hend : Good (D.sys e z) (D.st e z g fun i => (C' i).J m b 0 0 0) := by
    refine ⟨?_, ?_, ?_, fun x => x.elim⟩
    · rintro (k | a | _)
      · exact hg k
      · exact (IsometryEquiv.addRight _).isometry
      · exact isometry_id
    · intro k l hkl
      have h1 := hS'.hid.2.1 hkl
      simp only [image_id] at h1
      change Disjoint ((D.mv g fun i => (C' i).J m b 0 0 0).set e z k) ((D.mv g fun i => (C' i).J m b 0 0 0).set e z l) at h1
      rw [Dat.mv_set, Dat.mv_set] at h1
      exact h1
    · intro k
      have h1 := r2.right.1.2.2.1 k
      have h2 := hmid.2.2.1 k
      rw [← hs2] at h2
      have h6 : ((D.mv g fun i => (C' i).J m b 0 0 0).sys e z).y k =
          D.st e z g (fun i => (C' i).J m b 0 0 0) ((D.sys e z).b k) ((D.sys e z).y k) := joint_mv e z _ _ _
      have h7 : ((D.mv g fun i => (C' i).J m b 0 0 0).sys e z).x k =
          D.st e z g (fun i => (C' i).J m b 0 0 0) ((D.sys e z).a k) ((D.sys e z).x k) := Dat.mv_x D e z g _ k
      rw [h6, h7] at h1
      exact h1.symm.trans h2
  have r5 := RP.conj (G := GR D e z) (D.st e z g fun i => (C' i).J m b 0 0 0) (fun k => (hend.1 k).continuous)
    (fun s hs => ⟨dat_conj D e z g _ hend s hs.1, fun k p hp => hs.2.1 k _ (by
      rw [Dat.mv_set]; exact mem_image_of_mem _ hp), by
      change (fun p => s (.inr (.inr ())) p) = id
      rw [hs.2.2]⟩) r2
  rw [hs2] at r5
  rw [e0] at r1
  exact (r1.trans r3).trans r5.symm
end WorldRun
namespace Links
open Set Filter Topology Motion World
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ}
structure Tied (D : Dat F ι m) (e z : F) : Prop where
  he : ‖e‖ = 1
  hz : ‖z‖ = 1
  hez : inner ℝ e z = 0
  hx : ∀ i, D.x i ∈ D.P i
  hxc : ∀ i, D.x i ∈ closure (D.P i \ {D.x i})
  ho : ∀ k, D.o k ∈ D.T
  hoi : Function.Injective D.o
  hT : ∀ τ ∈ D.T, τ ∈ closure (D.T \ {τ})
  hT0 : (0 : ℝ) ∈ closure D.T₀
  hT0' : ∀ τ ∈ D.T₀, 0 < τ
  hJ : Pairwise fun p q : ι × Jt m => Sep D.T (D.J p.1 p.2) (D.J q.1 q.2)
  hdis : Pairwise fun k l => Disjoint (D.set e z k) (D.set e z l)
lemma acc_diff {X : Type*} [MetricSpace X] {S L : Set X} {x : X} (hL : L.Finite) (h : x ∈ closure (S \ {x})) :
    x ∈ closure (S \ L) := by
  rw [mem_closure_iff_nhds] at h ⊢
  intro U hU
  have h1 : (L \ {x})ᶜ ∈ 𝓝 x := (hL.subset diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  obtain ⟨y, hy, hy'⟩ := h _ (inter_mem hU h1)
  exact ⟨y, hy.1, hy'.1, fun h2 => hy.2 ⟨h2, hy'.2⟩⟩
variable {D : Dat F ι m} {e z : F}
lemma dust_acc (hD : Tied D e z) (v : F) {τ : ℝ} (hτ : τ ∈ D.T) {S : Set F} (hS : ∀ τ ∈ D.T, v + τ • e ∈ S) :
    v + τ • e ∈ closure (S \ {v + τ • e}) := by
  have h1 : Continuous fun t : ℝ => v + t • e := by fun_prop
  have h2 := map_mem_closure h1 (hD.hT τ hτ) (t := S \ {v + τ • e}) fun t ht => ⟨hS t ht.1, fun h => ht.2 ?_⟩
  · exact h2
  · have h3 : (t - τ) • e = 0 := by
      have : v + t • e = v + τ • e := h
      rw [sub_smul, sub_eq_zero]; exact add_left_cancel this
    rcases smul_eq_zero.1 h3 with h4 | h4
    · exact sub_eq_zero.1 h4
    · have := hD.he
      rw [h4, norm_zero] at this
      norm_num at this
lemma x_mem (hD : Tied D e z) (k : ι × Lk m) : (D.sys e z).x k ∈ (D.sys e z).P ((D.sys e z).a k) ∧
    (D.sys e z).x k ∈ closure ((D.sys e z).P ((D.sys e z).a k) \ {(D.sys e z).x k}) := by
  obtain ⟨i, l⟩ := k
  have hj : ∀ (j : Jt m) (o : ℝ), o ∈ D.T → emb e z (D.J i j) + o • e ∈ D.set e z (.inr (.inl (i, j))) ∧
      emb e z (D.J i j) + o • e ∈ closure (D.set e z (.inr (.inl (i, j))) \ {emb e z (D.J i j) + o • e}) := fun j o h =>
    ⟨⟨o, h, rfl⟩, dust_acc hD _ h fun τ hτ => ⟨τ, hτ, rfl⟩⟩
  have hh : (D.c i + D.o 3) • e ∈ D.set e z (.inr (.inr ())) ∧
      (D.c i + D.o 3) • e ∈ closure (D.set e z (.inr (.inr ())) \ {(D.c i + D.o 3) • e}) := by
    have h1 : ∀ τ ∈ D.T, D.c i • e + τ • e ∈ D.set e z (.inr (.inr ())) := fun τ hτ => by
      rw [← add_smul]
      exact Or.inl (mem_iUnion.2 ⟨i, τ, hτ, rfl⟩)
    have h2 := dust_acc hD (D.c i • e) (hD.ho 3) h1
    have h3 := h1 _ (hD.ho 3)
    rw [← add_smul] at h2 h3
    exact ⟨h3, h2⟩
  rcases l with l | l | l
  · fin_cases l
    · exact ⟨hD.hx i, hD.hxc i⟩
    · exact hj _ _ (hD.ho 1)
    · exact hj _ _ (hD.ho 2)
    · exact hh
  · exact hj _ _ (hD.ho 4)
  · exact hj _ _ (hD.ho 5)
lemma y_mem (hD : Tied D e z) (k : ι × Lk m) : (D.sys e z).y k ∈ (D.sys e z).P ((D.sys e z).b k) ∧
    (D.sys e z).y k ∈ closure ((D.sys e z).P ((D.sys e z).b k) \ {(D.sys e z).y k}) :=
  ⟨⟨D.o (kind k.2), hD.ho _, rfl⟩, dust_acc hD _ (hD.ho _) fun τ hτ => ⟨τ, hτ, rfl⟩⟩
lemma dust_inj (hD : Tied D e z) {p q : ι × Jt m} {k l : Fin 6}
    (h : emb e z (D.J p.1 p.2) + D.o k • e = emb e z (D.J q.1 q.2) + D.o l • e) : p = q ∧ k = l := by
  rw [emb_add, emb_add] at h
  have h1 := emb_inj hD.he hD.hz hD.hez h
  rw [Prod.mk.injEq] at h1
  have h2 : p = q := by
    by_contra hpq
    exact hD.hJ hpq _ (hD.ho k) _ (hD.ho l) h1.1 h1.2
  subst h2
  exact ⟨rfl, hD.hoi (add_left_cancel h1.1)⟩
lemma lk_snd {l l' : Lk m} (h : snd l = snd l') (hk : kind l = kind l') : l = l' := by
  rcases l with l | l | l <;> rcases l' with l' | l' | l'
  · exact congrArg Sum.inl (Fin.castLE_injective (by omega) hk)
  · have h1 := congrArg Fin.val hk
    have h2 := l.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1 (by change (l : ℕ) ≠ 4; omega)
  · have h1 := congrArg Fin.val hk
    have h2 := l.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1 (by change (l : ℕ) ≠ 5; omega)
  · have h1 := congrArg Fin.val hk
    have h2 := l'.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1.symm (by change (l' : ℕ) ≠ 4; omega)
  · rw [Sum.inr.inj (Sum.inr.inj h)]
  · exact absurd (show (4 : Fin 6) = 5 from hk) (by decide)
  · have h1 := congrArg Fin.val hk
    have h2 := l'.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1.symm (by change (l' : ℕ) ≠ 5; omega)
  · exact absurd (show (5 : Fin 6) = 4 from hk) (by decide)
  · rw [Sum.inr.inj (Sum.inr.inj h)]
lemma lk_fst {l l' : Lk m} (h : fst l = fst l') (hk : kind l = kind l') : l = l' := by
  rcases l with l | l | l <;> rcases l' with l' | l' | l'
  · exact congrArg Sum.inl (Fin.castLE_injective (by omega) hk)
  · have h1 := congrArg Fin.val hk
    have h2 := l.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1 (by change (l : ℕ) ≠ 4; omega)
  · have h1 := congrArg Fin.val hk
    have h2 := l.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1 (by change (l : ℕ) ≠ 5; omega)
  · have h1 := congrArg Fin.val hk
    have h2 := l'.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1.symm (by change (l' : ℕ) ≠ 4; omega)
  · have h1 := Sum.inl.inj (Sum.inr.inj (Option.some.inj h))
    rw [Fin.castSucc_injective _ h1]
  · exact absurd (show (4 : Fin 6) = 5 from hk) (by decide)
  · have h1 := congrArg Fin.val hk
    have h2 := l'.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1.symm (by change (l' : ℕ) ≠ 5; omega)
  · exact absurd (show (5 : Fin 6) = 4 from hk) (by decide)
  · have h1 := Sum.inl.inj (Sum.inr.inj (Option.some.inj h))
    rw [Fin.succ_injective _ h1]
theorem tied_hub (D : Dat F ι m) (e z : F) (k : Bd ι m) :
    Relation.EqvGen (fun i j => ∃ l, (D.sys e z).a l = i ∧ (D.sys e z).b l = j) k (.inr (.inr ())) := by
  have L : ∀ (i : ι) (l : Lk m), Relation.EqvGen (fun i j => ∃ l, (D.sys e z).a l = i ∧ (D.sys e z).b l = j)
      (Dat.b1 (i, l)) (.inr (.inl (i, snd l))) := fun i l => Relation.EqvGen.rel _ _ ⟨(i, l), rfl, rfl⟩
  have he : ∀ (i : ι) (j : ℕ) (hj : j < m + 1), Relation.EqvGen
      (fun i j => ∃ l, (D.sys e z).a l = i ∧ (D.sys e z).b l = j) (.inr (.inl (i, .inr (.inl ⟨j, hj⟩)))) (.inr (.inr ())) := by
    intro i j
    induction j with
    | zero => exact fun _ => (L i (.inl 3)).symm _ _
    | succ j ih =>
      intro hj
      have h1 := L i (.inr (.inr ⟨j, by omega⟩))
      have h2 := L i (.inr (.inl ⟨j, by omega⟩))
      exact (h1.trans _ _ _ (h2.symm _ _)).trans _ _ _ (ih (by omega))
  have hw : ∀ i, Relation.EqvGen (fun i j => ∃ l, (D.sys e z).a l = i ∧ (D.sys e z).b l = j)
      (.inr (.inl (i, .inl true))) (.inr (.inr ())) := fun i => (L i (.inl 2)).trans _ _ _ (he i m (by omega))
  have hp : ∀ i, Relation.EqvGen (fun i j => ∃ l, (D.sys e z).a l = i ∧ (D.sys e z).b l = j)
      (.inr (.inl (i, .inl false))) (.inr (.inr ())) := fun i => (L i (.inl 1)).trans _ _ _ (hw i)
  rcases k with i | ⟨i, (_ | _) | (j | j)⟩ | ⟨⟩
  · exact (L i (.inl 0)).trans _ _ _ (hp i)
  · exact hp i
  · exact hw i
  · exact he i j j.2
  · exact ((L i (.inr (.inl j))).symm _ _).trans _ _ _ (he i j (by omega))
  · exact Relation.EqvGen.refl _
end Links
namespace Motion
open Set
theorem hinged_of_reach {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A B : Set F}
    {β κ μ : Type*} [Fintype β] [Fintype κ] [Fintype μ] [Nonempty β] (S : Sys F β κ μ)
    (hA : (⋃ i, S.P i) = A) {s : β → F → F} (hr : Reach S (fun _ => id) s)
    (hB : (⋃ i, s i '' S.P i) = B)
    (hx : ∀ k, S.x k ∈ S.P (S.a k)) (hy : ∀ k, S.y k ∈ S.P (S.b k))
    (hinj : Function.Injective (Sum.elim S.x S.y)) (L : Set F) (hL : L = range S.x ∪ range S.y)
    (hne : ∀ i, (S.P i \ L).Nonempty)
    (hxL : ∀ k, S.x k ∈ closure (S.P (S.a k) \ L)) (hyL : ∀ k, S.y k ∈ closure (S.P (S.b k) \ L))
    (hcl : ∀ m, S.h m ∈ closure (S.P (S.a' m) \ L) ∩ closure (S.P (S.b' m) \ L))
    (hconn : ∀ i j, Relation.EqvGen
      (fun i j => (∃ k, S.a k = i ∧ S.b k = j) ∨ ∃ m, S.a' m = i ∧ S.b' m = j) i j) :
    OMA.S_mo_431130.HingedDissection A B := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := hr
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hg := h2 0 h01
  rw [h3] at hg
  have hi : ∀ t : ℝ, max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have he : ∀ t ∈ Icc (0 : ℝ) 1, max 0 (min 1 t) = t := fun t ht => by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  refine Helper3.hinged_of_rigid_links S.P (fun i t => Φ (max 0 (min 1 t)) i)
    (fun i j hij => by simpa using hg.2.1 hij) hA (fun i t => (h2 _ (hi t)).1 i)
    (fun i => ((h1 i).comp (f := fun p : ℝ × F => (max 0 (min 1 p.1), p.2)) (by fun_prop)).continuousOn)
    (fun i => by simp [h3]) (fun t ht => ?_) ?_ S.x S.y S.a S.b hx hy hinj L hL hne hxL hyL
    (fun k t ht => ?_) S.h S.a' S.b' hcl (fun m t ht => ?_) hconn
  · simpa only [he t ht] using (h2 t ht).2.1
  · simpa [h4] using hB
  · simpa only [he t ht] using (h2 t ht).2.2.1 k
  · simpa only [he t ht] using (h2 t ht).2.2.2 m
end Motion
namespace Links
open Set Filter Topology Motion World
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι ι' : Type*} {m m' : ℕ}
lemma kind_ne {l l' : Lk m} (hk : kind l = kind l') : fst l ≠ some (snd l') := by
  intro h
  rcases l with l | l | l <;> rcases l' with l' | l' | l'
  · obtain rfl : l = l' := Fin.castLE_injective (by omega) hk
    fin_cases l <;> simp [fst, snd] at h
  · have h1 := congrArg Fin.val hk
    have h2 := l.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1 (by change (l : ℕ) ≠ 4; omega)
  · have h1 := congrArg Fin.val hk
    have h2 := l.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1 (by change (l : ℕ) ≠ 5; omega)
  · have h1 := congrArg Fin.val hk
    have h2 := l'.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1.symm (by change (l' : ℕ) ≠ 4; omega)
  · simp [fst, snd] at h
  · simp [fst, snd] at h
  · have h1 := congrArg Fin.val hk
    have h2 := l'.2
    simp only [kind, Fin.val_castLE] at h1
    exact absurd h1.symm (by change (l' : ℕ) ≠ 5; omega)
  · simp [fst, snd] at h
  · simp [fst, snd] at h
lemma kind_zero {l : Lk m} (h : fst l = none) : l = .inl 0 ∨ l = .inl 3 := by
  rcases l with l | l | l
  · fin_cases l
    · exact Or.inl rfl
    · exact absurd h (by simp [fst])
    · exact absurd h (by simp [fst])
    · exact Or.inr rfl
  · exact absurd h (by simp [fst])
  · exact absurd h (by simp [fst])
theorem pts_inj {D : Dat F ι m} {e z : F} (hD : Tied D e z) (hc : Function.Injective D.c) :
    Function.Injective (Sum.elim (D.sys e z).x (D.sys e z).y) := by
  have hx := fun k => (x_mem hD k).1
  have hy := fun k => (y_mem hD k).1
  have hb : ∀ {b b' : Bd ι m} {p : F}, p ∈ D.set e z b → p ∈ D.set e z b' → b = b' := fun {b b' p} h h' => by
    by_contra hne
    exact Set.disjoint_left.1 (hD.hdis hne) h h'
  have hx1 : ∀ {i : ι} {l : Lk m} {j : Jt m}, fst l = some j → (D.sys e z).x (i, l) = emb e z (D.J i j) + D.o (kind l) • e ∧
      (D.sys e z).a (i, l) = .inr (.inl (i, j)) := fun {i l j} h => by
    rcases l with l | l | l
    · fin_cases l
      · exact absurd h (by simp [fst])
      · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
      · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
      · exact absurd h (by simp [fst])
    · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
    · obtain rfl := Option.some.inj h; exact ⟨rfl, rfl⟩
  have hxy : ∀ k k', (D.sys e z).x k ≠ (D.sys e z).y k' := by
    rintro ⟨i, l⟩ ⟨i', l'⟩ h
    have h1 := hb (b := (D.sys e z).a (i, l)) (b' := (D.sys e z).b (i', l')) (hx (i, l)) (by rw [h]; exact hy (i', l'))
    cases hl : fst l with
    | none =>
      rcases kind_zero hl with rfl | rfl
      · exact absurd h1 (by simp [Dat.sys, Dat.b1, fst, kind])
      · exact absurd h1 (by simp [Dat.sys, Dat.b1, fst, kind])
    | some j =>
      obtain ⟨h2, h3⟩ := hx1 (i := i) hl
      rw [h2] at h
      obtain ⟨h4, h5⟩ := dust_inj hD (p := (i, j)) (q := (i', snd l')) h
      rw [Prod.mk.injEq] at h4
      exact kind_ne h5 (by rw [hl, h4.2])
  rintro (⟨i, l⟩ | ⟨i, l⟩) (⟨i', l'⟩ | ⟨i', l'⟩) h
  · change (D.sys e z).x (i, l) = (D.sys e z).x (i', l') at h
    have h1 := hb (b := (D.sys e z).a (i, l)) (b' := (D.sys e z).a (i', l')) (hx (i, l)) (by rw [h]; exact hx (i', l'))
    cases hl : fst l with
    | none =>
      cases hl' : fst l' with
      | none =>
        rcases kind_zero hl with rfl | rfl <;> rcases kind_zero hl' with rfl | rfl
        · have h2 : i = i' := Sum.inl.inj h1
          rw [h2]
        · exact absurd h1 (by simp [Dat.sys, Dat.b1, fst, kind])
        · exact absurd h1 (by simp [Dat.sys, Dat.b1, fst, kind])
        · have h2 : (D.c i + D.o 3) • e = (D.c i' + D.o 3) • e := h
          have h3 : e ≠ 0 := fun h => by
            have := hD.he
            rw [h, norm_zero] at this
            norm_num at this
          rw [hc (add_right_cancel (smul_left_injective ℝ h3 h2))]
      | some j =>
        obtain ⟨-, h3⟩ := hx1 (i := i') hl'
        rw [h3] at h1
        rcases kind_zero hl with rfl | rfl <;> exact absurd h1 (by simp [Dat.sys, Dat.b1, fst, kind])
    | some j =>
      obtain ⟨h2, h3⟩ := hx1 (i := i) hl
      cases hl' : fst l' with
      | none =>
        rw [h3] at h1
        rcases kind_zero hl' with rfl | rfl <;> exact absurd h1 (by simp [Dat.sys, Dat.b1, fst, kind])
      | some j' =>
        obtain ⟨h4, h5⟩ := hx1 (i := i') hl'
        rw [h2, h4] at h
        obtain ⟨h6, h7⟩ := dust_inj hD (p := (i, j)) (q := (i', j')) h
        rw [Prod.mk.injEq] at h6
        rw [h6.1, lk_fst (by rw [hl, hl', h6.2]) h7]
  · exact absurd h (hxy _ _)
  · exact absurd h.symm (hxy _ _)
  · obtain ⟨h6, h7⟩ := dust_inj hD (p := (i, snd l)) (q := (i', snd l')) h
    rw [Prod.mk.injEq] at h6
    rw [h6.1, lk_snd h6.2 h7]
end Links
namespace Links
open Set Filter Topology Motion World Turn Two HalfRun
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι ι' : Type*} {m m' : ℕ}
lemma eqv_map {α β : Type*} {r : α → α → Prop} {r' : β → β → Prop} (f : α → β) (h : ∀ a b, r a b → r' (f a) (f b))
    {a b : α} (hab : Relation.EqvGen r a b) : Relation.EqvGen r' (f a) (f b) := by
  induction hab with
  | rel _ _ h1 => exact Relation.EqvGen.rel _ _ (h _ _ h1)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans _ _ _ ih2
lemma acc_image {g : F → F} (hg : Isometry g) {S : Set F} {x : F} (h : x ∈ closure (S \ {x})) :
    g x ∈ closure (g '' S \ {g x}) :=
  map_mem_closure hg.continuous h fun _ hy => ⟨mem_image_of_mem _ hy.1, fun h1 => hy.2 (hg.injective h1)⟩
lemma hub_acc {D : Dat F ι m} {e z : F} (hD : Tied D e z) :
    (0 : F) ∈ closure (D.set e z (.inr (.inr ())) \ {0}) := by
  have h1 : Continuous fun t : ℝ => t • e := by fun_prop
  have h2 := map_mem_closure h1 hD.hT0 (t := D.set e z (.inr (.inr ())) \ {0}) fun t ht =>
    ⟨Or.inr ⟨t, ht, rfl⟩, fun h => by
      rcases smul_eq_zero.1 (h : t • e = 0) with h4 | h4
      · exact (hD.hT0' t ht).ne' h4
      · have := hD.he
        rw [h4, norm_zero] at this
        norm_num at this⟩
  simpa using h2
lemma body_acc {D : Dat F ι m} {e z : F} (hD : Tied D e z) (b : Bd ι m) : ∃ p, p ∈ closure (D.set e z b \ {p}) := by
  rcases b with i | a | ⟨⟩
  · exact ⟨_, hD.hxc i⟩
  · exact ⟨_, dust_acc hD (emb e z (D.J a.1 a.2)) (hD.ho 0) fun τ hτ => ⟨τ, hτ, rfl⟩⟩
  · exact ⟨0, hub_acc hD⟩
lemma add_point {β κ μ : Type*} {S : Sys F β κ μ} {k : β} {s : β → F → F} (r : RP (Av S k) (fun _ => id) s) :
    Reach { S with P := fun b => S.P b ∪ {p | p = 0 ∧ b = k} } (fun _ => id) s :=
  r.mono fun s hs => by
    refine ⟨hs.1.1, fun i j hij => ?_, hs.1.2.2.1, hs.1.2.2.2⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp | ⟨rfl, hi⟩, rfl⟩ ⟨q, hq | ⟨rfl, hj⟩, h⟩
    · exact Set.disjoint_left.1 (hs.1.2.1 hij) (mem_image_of_mem _ hp) ⟨q, hq, h⟩
    · subst hj
      exact hs.2.1 i p hp (h.symm.trans hs.2.2)
    · subst hi
      exact hs.2.1 j q hq (h.trans hs.2.2)
    · exact hij (hi.trans hj.symm)
theorem hinged_of_avoid {A B : Set F} {β κ μ : Type*} [Fintype β] [Fintype κ] [Fintype μ] (S : Sys F β κ μ)
    (hA : (⋃ i, S.P i) = A) {s : β → F → F} {k₀ : β} (hr : RP (Av S k₀) (fun _ => id) s) (hB : (⋃ i, s i '' S.P i) = B)
    (hx : ∀ k, S.x k ∈ S.P (S.a k)) (hy : ∀ k, S.y k ∈ S.P (S.b k))
    (hinj : Function.Injective (Sum.elim S.x S.y)) (L : Set F) (hL : L = range S.x ∪ range S.y)
    (hne : ∀ i, (S.P i \ L).Nonempty)
    (hxL : ∀ k, S.x k ∈ closure (S.P (S.a k) \ L)) (hyL : ∀ k, S.y k ∈ closure (S.P (S.b k) \ L))
    (hcl : ∀ m, S.h m ∈ closure (S.P (S.a' m) \ L) ∩ closure (S.P (S.b' m) \ L))
    (hconn : ∀ i j, Relation.EqvGen
      (fun i j => (∃ k, S.a k = i ∧ S.b k = j) ∨ ∃ m, S.a' m = i ∧ S.b' m = j) i j) :
    OMA.S_mo_431130.HingedDissection (A ∪ {0}) (B ∪ {0}) := by
  have : Nonempty β := ⟨k₀⟩
  have hm : ∀ b, S.P b ⊆ S.P b ∪ {p | p = 0 ∧ b = k₀} := fun b => subset_union_left
  have hc : ∀ b, closure (S.P b \ L) ⊆ closure ((S.P b ∪ {p | p = 0 ∧ b = k₀}) \ L) := fun b =>
    closure_mono (diff_subset_diff_left (hm b))
  refine hinged_of_reach { S with P := fun b => S.P b ∪ {p | p = 0 ∧ b = k₀} } ?_ (add_point hr) ?_ (fun i => hm _ (hx i))
    (fun i => hm _ (hy i)) hinj L hL (fun i => (hne i).mono (diff_subset_diff_left (hm i))) (fun i => hc _ (hxL i))
    (fun i => hc _ (hyL i)) (fun i => ⟨hc _ (hcl i).1, hc _ (hcl i).2⟩) hconn
  · change (⋃ b, (S.P b ∪ {p | p = 0 ∧ b = k₀})) = _
    rw [iUnion_union_distrib, hA]
    congr 1
    ext p
    simp
  · change (⋃ b, s b '' (S.P b ∪ {p | p = 0 ∧ b = k₀})) = _
    simp only [image_union]
    rw [iUnion_union_distrib, hB]
    congr 1
    ext p
    simp only [mem_iUnion, mem_image, mem_setOf_eq, mem_singleton_iff]
    constructor
    · rintro ⟨b, _, ⟨rfl, rfl⟩, rfl⟩
      exact hr.right.2.2
    · rintro rfl
      exact ⟨k₀, 0, ⟨rfl, rfl⟩, hr.right.2.2⟩
theorem hinged_of_worlds [Fintype ι] [Fintype ι'] {e z : F} {DR : Dat F ι m} {DL : Dat F ι' m'} (hR : Tied DR e z)
    (hL : Tied DL (-e) z) (hcR : Function.Injective DR.c) (hcL : Function.Injective DL.c) {sR : Bd ι m → F → F}
    {sL : Bd ι' m' → F → F} (hrR : RP (GR DR e z) (fun _ => id) sR) (hrL : RP (GR DL (-e) z) (fun _ => id) sL)
    (h0R : ∀ b, ∀ p ∈ DR.set e z b, 0 < inner ℝ e p ∧ inner ℝ z p ≤ 0)
    (h0L : ∀ b, ∀ p ∈ DL.set (-e) z b, 0 < inner ℝ (-e) p ∧ inner ℝ z p ≤ 0)
    (hRL : ∀ b b', Disjoint (DR.set e z b) (trn e z (-Real.pi) '' DL.set (-e) z b'))
    (h1R : ∀ b, ∀ p ∈ DR.set e z b, inner ℝ z (sR b p) ≤ 0) (h1L : ∀ b, ∀ p ∈ DL.set (-e) z b, inner ℝ z (sL b p) ≤ 0)
    (hfin : ∀ b b', Disjoint (sR b '' DR.set e z b) (trn e z (-Real.pi) '' (sL b' '' DL.set (-e) z b'))) {A B : Set F}
    (hA : (⋃ b, DR.set e z b) ∪ (⋃ b, trn e z (-Real.pi) '' DL.set (-e) z b) = A)
    (hB : (⋃ b, sR b '' DR.set e z b) ∪ (⋃ b, trn e z (-Real.pi) '' (sL b '' DL.set (-e) z b)) = B) :
    OMA.S_mo_431130.HingedDissection (A ∪ {0}) (B ∪ {0}) := by
  have he := hR.he
  have hz := hR.hz
  have hez := hR.hez
  have iso := trn_isometry he hz hez (-Real.pi)
  have hback : ∀ x, trn e z Real.pi (trn e z (-Real.pi) x) = x := fun x => by
    rw [trn_trn he hz hez, add_neg_cancel, trn_zero]
  obtain ⟨SL, hSL⟩ : ∃ S, S = img (DL.sys (-e) z) (trn e z (-Real.pi)) := ⟨_, rfl⟩
  have him : img SL (trn e z Real.pi) = DL.sys (-e) z := by
    rw [hSL]
    simp only [img, image_image, hback, image_id']
  have hP : ∀ b, SL.P b = trn e z (-Real.pi) '' DL.set (-e) z b := fun b => by rw [hSL]; rfl
  have r := two_worlds (SR := DR.sys e z) (SL := SL) (kr := .inr (.inr ())) (kl := .inr (.inr ())) (sR := sR) (sL := sL)
    he hz hez h0R (fun b p hp => by
      rw [hP] at hp
      obtain ⟨q, hq, rfl⟩ := hp
      have h := h0L b q hq
      rw [inner_neg_left] at h
      rw [inner_u he hez, inner_v hz hez, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
      constructor <;> linarith) (fun b b' => by rw [hP]; exact hRL b b')
    (hrR.mono fun s hs => ⟨hs.1, hs.2.1, by rw [hs.2.2]; rfl⟩)
    (fun b p hp => ⟨by rcases hrR.right.2.1 b p hp with h | ⟨h, -⟩ <;> linarith, h1R b p hp⟩)
    (by
      rw [him]
      exact hrL.mono fun s hs => ⟨hs.1, fun b p hp => ⟨by
        rcases hs.2.1 b p hp with h | ⟨h, -⟩ <;> rw [inner_neg_left] at h <;> linarith, fun h0 => by
        have h := hs.2.1 b p hp
        rw [h0, inner_zero_right, inner_zero_right] at h
        rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h⟩, by rw [hs.2.2]; rfl⟩)
    (by
      rw [him]
      exact fun b p hp => ⟨by
        rcases hrL.right.2.1 b p hp with h | ⟨h, -⟩ <;> rw [inner_neg_left] at h <;> linarith, h1L b p hp⟩)
    (by rw [him]; exact hfin)
  have hxL : ∀ k, SL.x k = trn e z (-Real.pi) ((DL.sys (-e) z).x k) := fun k => by rw [hSL]; rfl
  have hyL : ∀ k, SL.y k = trn e z (-Real.pi) ((DL.sys (-e) z).y k) := fun k => by rw [hSL]; rfl
  have haL : SL.a = (DL.sys (-e) z).a := by rw [hSL]; rfl
  have hbL : SL.b = (DL.sys (-e) z).b := by rw [hSL]; rfl
  have mxR := x_mem hR
  have myR := y_mem hR
  have mxL : ∀ k, SL.x k ∈ SL.P (SL.a k) ∧ SL.x k ∈ closure (SL.P (SL.a k) \ {SL.x k}) := fun k => by
    rw [hP, hxL, haL]
    exact ⟨mem_image_of_mem _ (x_mem hL k).1, acc_image iso (x_mem hL k).2⟩
  have myL : ∀ k, SL.y k ∈ SL.P (SL.b k) ∧ SL.y k ∈ closure (SL.P (SL.b k) \ {SL.y k}) := fun k => by
    rw [hP, hyL, hbL]
    exact ⟨mem_image_of_mem _ (y_mem hL k).1, acc_image iso (y_mem hL k).2⟩
  have iR := pts_inj hR hcR
  have iL := pts_inj hL hcL
  have cross : ∀ b b' p, p ∈ DR.set e z b → p ∉ SL.P b' := fun b b' p h h' => by
    rw [hP] at h'
    exact Set.disjoint_left.1 (hRL b b') h h'
  obtain ⟨S, hS⟩ : ∃ S, S = Two.join (DR.sys e z) SL (.inr (.inr ())) (.inr (.inr ())) (0 : F) := ⟨_, rfl⟩
  have hfinL : (range S.x ∪ range S.y).Finite := (finite_range _).union (finite_range _)
  rw [← hS] at r
  refine hinged_of_avoid S ?_ r ?_ ?_ ?_ ?_ (range S.x ∪ range S.y) rfl ?_ ?_ ?_ ?_ ?_
  · rw [hS, ← hA, iUnion_sum]
    simp only [Two.join, Sum.elim_inl, Sum.elim_inr, hP]
    try rfl
  · rw [hS, ← hB, iUnion_sum]
    simp only [Two.join, Sum.elim_inl, Sum.elim_inr, hP, image_image, hback]
    try rfl
  · rw [hS]
    rintro (k | k)
    · exact (mxR k).1
    · exact (mxL k).1
  · rw [hS]
    rintro (k | k)
    · exact (myR k).1
    · exact (myL k).1
  · rw [hS]
    rintro ((k | k) | (k | k)) ((k' | k') | (k' | k')) h
    · cases iR (a₁ := .inl k) (a₂ := .inl k') h; rfl
    · exact absurd (mxL k').1 (cross ((DR.sys e z).a k) _ _ (by
        have h' : (DR.sys e z).x k = SL.x k' := h
        rw [← h']; exact (mxR k).1))
    · cases iR (a₁ := .inl k) (a₂ := .inr k') h
    · exact absurd (myL k').1 (cross ((DR.sys e z).a k) _ _ (by
        have h' : (DR.sys e z).x k = SL.y k' := h
        rw [← h']; exact (mxR k).1))
    · exact absurd (mxL k).1 (cross ((DR.sys e z).a k') _ _ (by
        have h' : SL.x k = (DR.sys e z).x k' := h
        rw [h']; exact (mxR k').1))
    · have h' : SL.x k = SL.x k' := h
      rw [hxL, hxL] at h'
      cases iL (a₁ := .inl k) (a₂ := .inl k') (iso.injective h'); rfl
    · exact absurd (mxL k).1 (cross ((DR.sys e z).b k') _ _ (by
        have h' : SL.x k = (DR.sys e z).y k' := h
        rw [h']; exact (myR k').1))
    · have h' : SL.x k = SL.y k' := h
      rw [hxL, hyL] at h'
      cases iL (a₁ := .inl k) (a₂ := .inr k') (iso.injective h')
    · cases iR (a₁ := .inr k) (a₂ := .inl k') h
    · exact absurd (mxL k').1 (cross ((DR.sys e z).b k) _ _ (by
        have h' : (DR.sys e z).y k = SL.x k' := h
        rw [← h']; exact (myR k).1))
    · cases iR (a₁ := .inr k) (a₂ := .inr k') h; rfl
    · exact absurd (myL k').1 (cross ((DR.sys e z).b k) _ _ (by
        have h' : (DR.sys e z).y k = SL.y k' := h
        rw [← h']; exact (myR k).1))
    · exact absurd (myL k).1 (cross ((DR.sys e z).a k') _ _ (by
        have h' : SL.y k = (DR.sys e z).x k' := h
        rw [h']; exact (mxR k').1))
    · have h' : SL.y k = SL.x k' := h
      rw [hyL, hxL] at h'
      cases iL (a₁ := .inr k) (a₂ := .inl k') (iso.injective h')
    · exact absurd (myL k).1 (cross ((DR.sys e z).b k') _ _ (by
        have h' : SL.y k = (DR.sys e z).y k' := h
        rw [h']; exact (myR k').1))
    · have h' : SL.y k = SL.y k' := h
      rw [hyL, hyL] at h'
      cases iL (a₁ := .inr k) (a₂ := .inr k') (iso.injective h'); rfl
  · intro b
    have h : ∃ p, p ∈ closure (S.P b \ {p}) := by
      rw [hS]
      rcases b with b | b
      · exact body_acc hR b
      · obtain ⟨p, hp⟩ := body_acc hL b
        exact ⟨_, by change _ ∈ closure (SL.P b \ _); rw [hP]; exact acc_image iso hp⟩
    obtain ⟨p, hp⟩ := h
    exact closure_nonempty_iff.1 ⟨p, acc_diff hfinL hp⟩
  · intro k
    refine acc_diff hfinL ?_
    rw [hS]
    rcases k with k | k
    · exact (mxR k).2
    · exact (mxL k).2
  · intro k
    refine acc_diff hfinL ?_
    rw [hS]
    rcases k with k | k
    · exact (myR k).2
    · exact (myL k).2
  · intro k
    have h0 : S.h k = 0 := by rw [hS]; rfl
    rw [h0]
    constructor
    · refine acc_diff hfinL ?_
      rw [hS]
      exact hub_acc hR
    · refine acc_diff hfinL ?_
      rw [hS]
      change (0 : F) ∈ closure (SL.P (.inr (.inr ())) \ {0})
      rw [hP]
      have h := acc_image iso (hub_acc hL)
      rwa [trn_origin] at h
  · have h1 : ∀ b : Bd ι m, Relation.EqvGen (fun i j => (∃ k, S.a k = i ∧ S.b k = j) ∨ ∃ m, S.a' m = i ∧ S.b' m = j)
        (Sum.inl b) (Sum.inl (.inr (.inr ()))) := fun b => by
      refine eqv_map Sum.inl ?_ (tied_hub DR e z b)
      rintro _ _ ⟨l, rfl, rfl⟩
      exact Or.inl ⟨.inl l, by rw [hS]; rfl, by rw [hS]; rfl⟩
    have h2 : ∀ b : Bd ι' m', Relation.EqvGen (fun i j => (∃ k, S.a k = i ∧ S.b k = j) ∨ ∃ m, S.a' m = i ∧ S.b' m = j)
        (Sum.inr b) (Sum.inr (.inr (.inr ()))) := fun b => by
      refine eqv_map Sum.inr ?_ (tied_hub DL (-e) z b)
      rintro _ _ ⟨l, rfl, rfl⟩
      exact Or.inl ⟨.inr l, by rw [hS]; change Sum.inr (SL.a l) = _; rw [haL], by
        rw [hS]; change Sum.inr (SL.b l) = _; rw [hbL]⟩
    have h3 : Relation.EqvGen (fun i j => (∃ k, S.a k = i ∧ S.b k = j) ∨ ∃ m, S.a' m = i ∧ S.b' m = j)
        (Sum.inl (.inr (.inr ()))) (Sum.inr (.inr (.inr ()))) :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨(), by rw [hS]; rfl, by rw [hS]; rfl⟩)
    have h4 : ∀ b, Relation.EqvGen (fun i j => (∃ k, S.a k = i ∧ S.b k = j) ∨ ∃ m, S.a' m = i ∧ S.b' m = j)
        b (Sum.inr (.inr (.inr ()))) := by
      rintro (b | b)
      · exact (h1 b).trans _ _ _ h3
      · exact h2 b
    exact fun i j => (h4 i).trans _ _ _ ((h4 j).symm _ _)
end Links
namespace Build
open Set Motion World Run Lock HalfRun
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ} {b : ℝ}
theorem setup_of_disj {D : Dat F ι m} {e z : F} {C : ι → Ch} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0)
    (hJ : ∀ i, D.J i = (C i).J m b 0 0 0) (hc : ∀ i, D.c i = (C i).D - (C i).D₀ - m * b + (C i).v) (ho : D.o 0 = 0)
    (hM : ∀ i, (C i).Mark e z (D.x i)) (hdis : Pairwise fun k l => Disjoint (D.set e z k) (D.set e z l))
    (hreg : ∀ i, ∀ p ∈ D.P i, inner ℝ z p ≤ 0 ∧ (0 < inner ℝ e p ∨ (inner ℝ e p = 0 ∧ inner ℝ z p < 0)))
    (hT₀ : ∀ τ ∈ D.T₀, 0 < τ) (hq : ∀ i, ∀ τ ∈ D.T, 0 < (C i).D - (C i).D₀ - m * b + τ) : Setup D e z C b where
  he := he
  hz := hz
  hez := hez
  hJ := hJ
  hc := hc
  ho := ho
  hM := hM
  hlow := fun i p hp => (hreg i p hp).1
  hP0 := by
    intro i p hp r hr h
    have h1 : r • e ∈ D.set e z (.inr (.inr ())) := by
      rcases hr with ⟨j, τ, hτ, rfl⟩ | hr
      · exact Or.inl (mem_iUnion.2 ⟨j, τ, hτ, rfl⟩)
      · exact Or.inr ⟨r, hr, rfl⟩
    have h2 : (Sum.inl i : Bd ι m) ≠ .inr (.inr ()) := by simp
    exact Set.disjoint_left.1 (hdis h2) (show p ∈ D.set e z (.inl i) from hp) (h ▸ h1)
  hdis := fun i j hij => hdis fun h => hij (Sum.inl.inj h)
  hid := by
    refine ⟨fun _ => isometry_id, fun k l hkl => ?_, fun _ => rfl, fun x => x.elim⟩
    simp only [image_id]
    exact hdis hkl
  hreg := fun i p hp => (hreg i p hp).2
  hT₀ := hT₀
  hq := hq
end Build
namespace Build
open Set Motion World Run Lock HalfRun WorldRun Links Turn
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι ι' : Type*} {m m' : ℕ}
structure Side (D : Dat F ι m) (e z : F) (C C' : ι → Ch) (x : ι → F) (g : ι → F → F) (A : ι → ℝ → F → F)
    (η M ε b δ : ℝ) (s : ℝ → ZMod 2) : Prop where
  hx : D.x = x
  hJ : ∀ i, D.J i = (C i).J m b 0 0 0
  hc : ∀ i, D.c i = (C i).D - (C i).D₀ - m * b + (C i).v
  hci : Function.Injective D.c
  ho0 : D.o 0 = 0
  ho : ∀ k, D.o k ∈ D.T
  hoi : Function.Injective D.o
  hT : ∀ τ ∈ D.T, τ ∈ closure (D.T \ {τ})
  hδ : ∀ τ ∈ D.T, |τ| < δ
  hT0 : (0 : ℝ) ∈ closure D.T₀
  hT0' : ∀ τ ∈ D.T₀, 0 < τ
  hq : ∀ i, ∀ τ ∈ D.T, 0 < (C i).D - (C i).D₀ - m * b + τ
  hS : Pairwise fun p q : ι × Jt m => Sep D.T (D.J p.1 p.2) (D.J q.1 q.2)
  hxP : ∀ i, x i ∈ D.P i
  hxc : ∀ i, x i ∈ closure (D.P i \ {x i})
  dis : Pairwise fun k l => Disjoint (D.set e z k) (D.set e z l)
  dis' : Pairwise fun k l => Disjoint ((D.mv g fun i => (C' i).J m b 0 0 0).set e z k)
    ((D.mv g fun i => (C' i).J m b 0 0 0).set e z l)
  reg : ∀ k, ∀ p ∈ D.set e z k, 0 < inner ℝ e p ∧ inner ℝ z p ≤ 0
  reg' : ∀ k, ∀ p ∈ (D.mv g fun i => (C' i).J m b 0 0 0).set e z k,
    inner ℝ z p ≤ 0 ∧ (0 < inner ℝ e p ∨ (inner ℝ e p = 0 ∧ inner ℝ z p < 0))
  hs : ∃ c₁ c₂ : ι → ZMod 2, ∀ i, ∀ p ∈ D.P i, ‖p‖ ≤ M ∧ s (inner ℝ p e + 40 * M / ε * inner ℝ p z) = c₁ i ∧
    s (inner ℝ p e + 2 * (40 * M / ε) * inner ℝ p z) = c₂ i
  hs' : ∃ c₁ c₂ : ι → ZMod 2, ∀ i, ∀ p ∈ D.P i, ‖g i p‖ ≤ M ∧
    s (inner ℝ (g i p) e + 40 * M / ε * inner ℝ (g i p) z) = c₁ i ∧
    s (inner ℝ (g i p) e + 2 * (40 * M / ε) * inner ℝ (g i p) z) = c₂ i
  hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ p ∈ D.P i, inner ℝ z (A i t (p - x i)) ≤ (C i).r - η
variable {D : Dat F ι m} {e z : F} {C C' : ι → Ch} {x : ι → F} {g : ι → F → F} {A : ι → ℝ → F → F} {g₀ η M ε b δ : ℝ}
  {s : ℝ → ZMod 2}
theorem Side.setup (h : Side D e z C C' x g A η M ε b δ s) (hP : Plan e z C C' x g A g₀ η M) : Setup D e z C b :=
  setup_of_disj hP.he hP.hz hP.hez h.hJ h.hc h.ho0 (fun i => by rw [h.hx]; exact hP.hM i) h.dis
    (fun i p hp => ⟨(h.reg (.inl i) p hp).2, Or.inl (h.reg (.inl i) p hp).1⟩) h.hT0' h.hq
theorem Side.setup' (h : Side D e z C C' x g A η M ε b δ s) (hP : Plan e z C C' x g A g₀ η M) :
    Setup (D.mv g fun i => (C' i).J m b 0 0 0) e z C' b :=
  setup_of_disj hP.he hP.hz hP.hez (fun _ => rfl)
    (fun i => by
      change D.c i = _
      rw [h.hc, hP.hq, Ch.v, Ch.v, hP.hκ₁, hP.hκ₂])
    h.ho0 (fun i => by change (C' i).Mark e z (g i (D.x i)); rw [h.hx]; exact hP.hM' i) h.dis'
    (fun i p hp => h.reg' (.inl i) p hp) h.hT0' (fun i τ hτ => by rw [hP.hq]; exact h.hq i τ hτ)
theorem Side.tied (h : Side D e z C C' x g A η M ε b δ s) (hP : Plan e z C C' x g A g₀ η M) : Tied D e z where
  he := hP.he
  hz := hP.hz
  hez := hP.hez
  hx := fun i => by rw [h.hx]; exact h.hxP i
  hxc := fun i => by rw [h.hx]; exact h.hxc i
  ho := h.ho
  hoi := h.hoi
  hT := h.hT
  hT0 := h.hT0
  hT0' := h.hT0'
  hJ := h.hS
  hdis := h.dis
theorem hinged_of_plans [Fintype ι] [Fintype ι'] {T : AddSubgroup ℝ} {φ : T →+ ZMod 2}
    (hd : Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1}) (hP : Plan e z C C' x g A g₀ η M)
    {K K' : ι' → Ch} {y : ι' → F} {h : ι' → F → F} {B : ι' → ℝ → F → F} {h₀ ζ N : ℝ} (hQ : Plan (-e) z K K' y h B h₀ ζ N) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ ε', 0 < ε' → ε' ≤ ε₀ →
      ∃ m : ℕ, 0 < m ∧ ∃ b₀ > 0, ∃ m' : ℕ, 0 < m' ∧ ∃ b₀' > 0, ∀ b, 0 < b → b ≤ b₀ → ∀ b', 0 < b' → b' ≤ b₀' →
      (Function.Injective fun x : ι × Chain.Jt m => (C x.1).J m b 0 0 0 x.2) →
      (Function.Injective fun x : ι × Chain.Jt m => (C' x.1).J m b 0 0 0 x.2) →
      (Function.Injective fun x : ι' × Chain.Jt m' => (K x.1).J m' b' 0 0 0 x.2) →
      (Function.Injective fun x : ι' × Chain.Jt m' => (K' x.1).J m' b' 0 0 0 x.2) →
      ∃ δ > 0, ∀ s : ℝ → ZMod 2, (∀ x (τ : T), s (x + τ) = s x + φ τ) → ∀ (D : Dat F ι m) (E : Dat F ι' m'),
        Side D e z C C' x g A η M ε b δ s → Side E (-e) z K K' y h B ζ N ε' b' δ s →
        (∀ k l, Disjoint (D.set e z k) (trn e z (-Real.pi) '' E.set (-e) z l)) →
        (∀ k l, Disjoint ((D.mv g fun i => (C' i).J m b 0 0 0).set e z k)
          (trn e z (-Real.pi) '' (E.mv h fun i => (K' i).J m' b' 0 0 0).set (-e) z l)) → ∀ {U V : Set F},
        (⋃ k, D.set e z k) ∪ (⋃ k, trn e z (-Real.pi) '' E.set (-e) z k) = U →
        (⋃ k, (D.mv g fun i => (C' i).J m b 0 0 0).set e z k) ∪
          (⋃ k, trn e z (-Real.pi) '' (E.mv h fun i => (K' i).J m' b' 0 0 0).set (-e) z k) = V →
        OMA.S_mo_431130.HingedDissection (U ∪ {0}) (V ∪ {0}) := by
  obtain ⟨ε₁, hε₁, H⟩ := world_run hd hP
  obtain ⟨ε₂, hε₂, H'⟩ := world_run hd hQ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε hεl ε' hε' hεl' => ?_⟩
  obtain ⟨m, hm, b₀, hb₀, H⟩ := H ε hε (hεl.trans (min_le_left _ _))
  obtain ⟨m', hm', b₀', hb₀', H'⟩ := H' ε' hε' (hεl'.trans (min_le_right _ _))
  refine ⟨m, hm, b₀, hb₀, m', hm', b₀', hb₀', fun b hb hbb b' hb' hbb' f1 f2 f3 f4 => ?_⟩
  obtain ⟨δ, hδ, H⟩ := H b hb hbb f1 f2
  obtain ⟨δ', hδ', H'⟩ := H' b' hb' hbb' f3 f4
  refine ⟨min δ δ', lt_min hδ hδ', fun s hs D E hD hE h1 h2 U V hU hV => ?_⟩
  obtain ⟨c₁, c₂, hc⟩ := hD.hs
  obtain ⟨c₁', c₂', hc'⟩ := hD.hs'
  obtain ⟨d₁, d₂, hd1⟩ := hE.hs
  obtain ⟨d₁', d₂', hd'⟩ := hE.hs'
  have r1 := H D (hD.setup hP) (hD.setup' hP) hD.hx hD.hxP (fun τ hτ => (hD.hδ τ hτ).trans_le (min_le_left _ _)) s hs
    c₁ c₂ c₁' c₂' hc hc' hD.hA
  have r2 := H' E (hE.setup hQ) (hE.setup' hQ) hE.hx hE.hxP (fun τ hτ => (hE.hδ τ hτ).trans_le (min_le_right _ _)) s hs
    d₁ d₂ d₁' d₂' hd1 hd' hE.hA
  simp only [Dat.mv_set] at h2 hV
  refine hinged_of_worlds (hD.tied hP) (hE.tied hQ) hD.hci hE.hci r1 r2 hD.reg hE.reg h1 (fun k p hp => ?_) (fun k p hp => ?_)
    h2 hU hV
  · exact (hD.reg' k _ (by rw [Dat.mv_set]; exact mem_image_of_mem _ hp)).1
  · exact (hE.reg' k _ (by rw [Dat.mv_set]; exact mem_image_of_mem _ hp)).1
end Build
namespace Build
open Set Motion World
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ}
theorem dust_disj {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {D : Dat F ι m}
    (hP : Pairwise fun i j => Disjoint (D.P i) (D.P j))
    (hS : Pairwise fun p q : ι × Jt m => Sep D.T (D.J p.1 p.2) (D.J q.1 q.2))
    (hh : ∀ (p : ι × Jt m) (i : ι), Sep D.T (D.J p.1 p.2) (D.c i, 0))
    (hh0 : ∀ (p : ι × Jt m), (D.J p.1 p.2).2 = 0 → ∀ τ ∈ D.T, (D.J p.1 p.2).1 + τ ∉ D.T₀)
    (hj : ∀ i, ∀ p ∈ D.P i, ∀ (q : ι × Jt m), ∀ τ ∈ D.T, p ≠ emb e z (D.J q.1 q.2) + τ • e)
    (hc : ∀ i, ∀ p ∈ D.P i, ∀ k, ∀ τ ∈ D.T, p ≠ (D.c k + τ) • e)
    (h0 : ∀ i, ∀ p ∈ D.P i, ∀ τ ∈ D.T₀, p ≠ τ • e) :
    Pairwise fun k l => Disjoint (D.set e z k) (D.set e z l) := by
  have inj : ∀ {a a' : ℝ × ℝ}, emb e z a = emb e z a' → a = a' := fun h => emb_inj he hz hez h
  have h1 : ∀ r : ℝ, r • e = emb e z (r, 0) := fun r => by simp [emb]
  have PJ : ∀ i a, Disjoint (D.set e z (.inl i)) (D.set e z (.inr (.inl a))) := fun i a => by
    refine Set.disjoint_left.2 ?_
    rintro p hp ⟨τ, hτ, h⟩
    exact hj i p hp a τ hτ h.symm
  have PH : ∀ i, Disjoint (D.set e z (.inl i)) (D.set e z (.inr (.inr ()))) := fun i => by
    refine Set.disjoint_left.2 ?_
    rintro p hp (h | ⟨τ, hτ, h⟩)
    · obtain ⟨k, τ, hτ, h⟩ := mem_iUnion.1 h
      exact hc i p hp k τ hτ h.symm
    · exact h0 i p hp τ hτ h.symm
  have JH : ∀ a, Disjoint (D.set e z (.inr (.inl a))) (D.set e z (.inr (.inr ()))) := fun a => by
    refine Set.disjoint_left.2 ?_
    rintro p ⟨τ, hτ, rfl⟩ (h | ⟨τ', hτ', h⟩)
    · obtain ⟨k, τ', hτ', h⟩ := mem_iUnion.1 h
      have h2 : (D.c k + τ') • e = emb e z (D.J a.1 a.2) + τ • e := h
      rw [h1, emb_add] at h2
      have h3 := inj h2
      rw [Prod.mk.injEq] at h3
      exact hh a k τ hτ τ' hτ' h3.1.symm h3.2.symm
    · have h2 : τ' • e = emb e z (D.J a.1 a.2) + τ • e := h
      rw [h1, emb_add] at h2
      have h3 := inj h2
      rw [Prod.mk.injEq] at h3
      exact hh0 a h3.2.symm τ hτ (h3.1 ▸ hτ')
  rintro (i | a | ⟨⟩) (j | a' | ⟨⟩) hne
  · exact hP fun h => hne (by rw [h])
  · exact PJ i a'
  · exact PH i
  · exact (PJ j a).symm
  · refine Set.disjoint_left.2 ?_
    rintro p ⟨τ, hτ, rfl⟩ ⟨τ', hτ', h⟩
    have h2 : emb e z (D.J a'.1 a'.2) + τ' • e = emb e z (D.J a.1 a.2) + τ • e := h
    rw [emb_add, emb_add] at h2
    have h3 := inj h2
    rw [Prod.mk.injEq] at h3
    exact hS (fun h => hne (by rw [h])) τ hτ τ' hτ' h3.1.symm h3.2.symm
  · exact JH a
  · exact (PH j).symm
  · exact (JH a').symm
  · exact absurd rfl hne
end Build
namespace Numb
open Set Filter Topology
theorem small {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ s, 0 < s ∧ ∀ i, s < f i := by
  have h : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, s < f i :=
    Filter.eventually_all.2 fun i => nhdsWithin_le_nhds (Iio_mem_nhds (hf i))
  obtain ⟨s, hs, h0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨s, h0, hs⟩
theorem pick_one {a b : ℝ} (hab : a < b) {B : Set ℝ} (hB : B.Countable) : ∃ x, a < x ∧ x < b ∧ x ∉ B := by
  obtain ⟨x, hx, h1, h2⟩ := (hB.dense_compl ℝ).exists_between hab
  exact ⟨x, h1, h2, hx⟩
theorem pick {ι : Type*} [Finite ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i) {A : ι → Set ℝ}
    (hA : ∀ i, (A i).Countable) {C : ι → ι → Set ℝ} (hC : ∀ i k, (C i k).Countable) :
    ∃ x : ι → ℝ, (∀ i, a i < x i ∧ x i < b i ∧ x i ∉ A i) ∧ ∀ i k, i ≠ k → x i - x k ∉ C i k := by
  classical
  have := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ x : ι → ℝ, (∀ i, a i < x i ∧ x i < b i ∧ x i ∉ A i) ∧
      ∀ i ∈ s, ∀ k ∈ s, i ≠ k → x i - x k ∉ C i k := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      choose x hx using fun i => pick_one (hab i) (hA i)
      exact ⟨x, hx, fun i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert m s hm ih =>
      obtain ⟨x, hx, hs⟩ := ih
      obtain ⟨y, y1, y2, y3⟩ := pick_one (hab m) ((hA m).union (Set.countable_iUnion fun k =>
        ((hC m k).image fun c => x k + c).union ((hC k m).image fun c => x k - c)))
      rw [mem_union, not_or, mem_iUnion, not_exists] at y3
      refine ⟨Function.update x m y, fun i => ?_, fun i hi k hk hik => ?_⟩
      · by_cases h : i = m
        · subst h
          rw [Function.update_self]
          exact ⟨y1, y2, y3.1⟩
        · rw [Function.update_of_ne h]
          exact hx i
      · by_cases h : i = m
        · subst h
          rw [Function.update_self, Function.update_of_ne hik.symm]
          exact fun hc => y3.2 k (Or.inl ⟨_, hc, by ring⟩)
        · by_cases h' : k = m
          · subst h'
            rw [Function.update_self, Function.update_of_ne h]
            exact fun hc => y3.2 i (Or.inr ⟨_, hc, by ring⟩)
          · rw [Function.update_of_ne h, Function.update_of_ne h']
            exact hs i ((Finset.mem_insert.1 hi).resolve_left h) k
              ((Finset.mem_insert.1 hk).resolve_left h') hik
  obtain ⟨x, h1, h2⟩ := key Finset.univ
  exact ⟨x, h1, fun i k => h2 i (Finset.mem_univ i) k (Finset.mem_univ k)⟩
structure Numbers {ι : Type*} (D D' κ₁ κ₂ q ρ : ι → ℝ) (L g₀ : ℝ) (G : Set ℝ) : Prop where
  g_pos : 0 < g₀
  κ₂_pos : ∀ i, 0 < κ₂ i
  κ_lt : ∀ i, κ₂ i < κ₁ i
  start : ∀ i, D i = q i + κ₁ i + κ₂ i ∨ D i = q i + κ₁ i - κ₂ i
  stop : ∀ i, D' i = q i + κ₁ i + κ₂ i ∨ D' i = q i + κ₁ i - κ₂ i
  q_pos : ∀ i, 0 < q i
  e_lt : ∀ i, q i + ρ i < L
  ρ_big : ∀ i, 4 * g₀ < ρ i
  κ_le : ∀ i k, κ₁ i + 2 * g₀ ≤ ρ k
  ρ_gap : ∀ i k, i ≠ k → 3 * g₀ < |ρ i - ρ k|
  q_q : ∀ i k, i ≠ k → q i - q k ∉ G
  q_w : ∀ i k, q i - (q k + κ₁ k) ∉ G
  q_D : ∀ i k, q i - D k ∉ G
  q_D' : ∀ i k, q i - D' k ∉ G
  e_e : ∀ i k, i ≠ k → q i + ρ i - (q k + ρ k) ∉ G
  e_q : ∀ i k, q i + ρ i - q k ∉ G
  e_w : ∀ i k, q i + ρ i - (q k + κ₁ k) ∉ G
  e_D : ∀ i k, q i + ρ i - D k ∉ G
  e_D' : ∀ i k, q i + ρ i - D' k ∉ G
  w_w : ∀ i k, i ≠ k → q i + κ₁ i ≠ q k + κ₁ k
  w_D : ∀ i k, q i + κ₁ i ≠ D k
  w_D' : ∀ i k, q i + κ₁ i ≠ D' k
  w_free : ∀ i k, D i = D' i → q i + κ₁ i - D k ∉ G ∧ q i + κ₁ i - D' k ∉ G
  v_v : ∀ i k, i ≠ k → q i + κ₁ i + κ₂ i / 2 ≠ q k + κ₁ k + κ₂ k / 2
  v_lt : ∀ i, q i + κ₁ i + κ₂ i / 2 < L
  v_q : ∀ i k, q i + κ₁ i + κ₂ i / 2 ≠ q k
  v_e : ∀ i k, q i + κ₁ i + κ₂ i / 2 ≠ q k + ρ k
theorem numbers {ι : Type*} [Finite ι] {D D' : ι → ℝ} {L : ℝ} (hD : ∀ i, 0 < D i)
    (hD' : ∀ i, 0 < D' i) (hL : ∀ i, (D i + D' i) / 2 + |D i - D' i| / 2 / 2 < L)
    (hmD : ∀ i k, D i ≠ D' i → (D i + D' i) / 2 ≠ D k)
    (hmD' : ∀ i k, D i ≠ D' i → (D i + D' i) / 2 ≠ D' k)
    (hmm : ∀ i k, i ≠ k → D i ≠ D' i → D k ≠ D' k → (D i + D' i) / 2 ≠ (D k + D' k) / 2)
    (hvv : ∀ i k, i ≠ k → D i ≠ D' i → D k ≠ D' k →
      (D i + D' i) / 2 + |D i - D' i| / 2 / 2 ≠ (D k + D' k) / 2 + |D k - D' k| / 2 / 2)
    {G : Set ℝ} (hG : G.Countable) (h0 : (0 : ℝ) ∈ G) :
    ∃ (κ₁ κ₂ q ρ : ι → ℝ) (g₀ : ℝ), Numbers D D' κ₁ κ₂ q ρ L g₀ G := by
  classical
  obtain ⟨s, s0, hs⟩ := small (fun i => min (min (D i) (D' i)) (L - ((D i + D' i) / 2 + |D i - D' i| / 2 / 2)) / 8) fun i =>
    div_pos (lt_min (lt_min (hD i) (hD' i)) (by linarith [hL i])) (by norm_num)
  have s1 : ∀ i, 8 * s < D i ∧ 8 * s < D' i ∧ 8 * s < L - ((D i + D' i) / 2 + |D i - D' i| / 2 / 2) := fun i => by
    have h := hs i
    rw [lt_div_iff₀ (by norm_num), lt_min_iff, lt_min_iff] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  have sh : ∀ c : ℝ, ((fun g => c + g) '' G).Countable := fun c => hG.image _
  have mem : ∀ {x c : ℝ}, x - c ∈ G → x ∈ (fun g => c + g) '' G := fun {x c} h =>
    ⟨_, h, add_sub_cancel c x⟩
  obtain ⟨w, hw, hww⟩ := pick (a := fun i => D i - s) (b := D)
    (A := fun i => ⋃ k, (((fun g => D k + g) '' G ∪ (fun g => D' k + g) '' G) ∪
      (fun g => (D k + D' k) / 2 + g) '' G) ∪
      {2 * ((D k + D' k) / 2 + |D k - D' k| / 2 / 2) - D i})
    (C := fun i k => G ∪ {D k - D i}) (fun i => by linarith)
    (fun i => Set.countable_iUnion fun k =>
      (((sh _).union (sh _)).union (sh _)).union (countable_singleton _))
    (fun i k => hG.union (countable_singleton _))
  simp only [mem_iUnion, not_exists, mem_union, not_or, mem_singleton_iff] at hw hww
  obtain ⟨W, hW⟩ : ∃ W : ι → ℝ, ∀ i, W i = if D i = D' i then w i else (D i + D' i) / 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨κ₂, hκ⟩ : ∃ κ₂ : ι → ℝ, ∀ i, κ₂ i = if D i = D' i then D i - w i else |D i - D' i| / 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨q, hq, hqq⟩ := pick (a := fun _ : ι => (0 : ℝ)) (b := fun _ => s)
    (A := fun _ => ⋃ k, ((fun g => D k + g) '' G ∪ (fun g => D' k + g) '' G) ∪ (fun g => W k + g) '' G)
    (C := fun _ _ => G) (fun _ => s0)
    (fun i => Set.countable_iUnion fun k => ((sh _).union (sh _)).union (sh _)) (fun _ _ => hG)
  obtain ⟨u, hu, huu⟩ := pick (a := fun _ : ι => L - s) (b := fun _ => L)
    (A := fun _ => ⋃ k, (((fun g => D k + g) '' G ∪ (fun g => D' k + g) '' G) ∪
      (fun g => W k + g) '' G) ∪ (fun g => q k + g) '' G)
    (C := fun i k => G ∪ {q i - q k}) (fun _ => by linarith)
    (fun i => Set.countable_iUnion fun k => (((sh _).union (sh _)).union (sh _)).union (sh _))
    (fun i k => hG.union (countable_singleton _))
  simp only [mem_iUnion, not_exists, mem_union, not_or, mem_singleton_iff] at hq hu huu
  have hρ : ∀ i k, i ≠ k → 0 < |u i - q i - (u k - q k)| := fun i k hik =>
    abs_pos.2 fun h => (huu i k hik).2 (by linarith)
  obtain ⟨g, g0, hg⟩ := small (fun p : ι × ι => if p.1 = p.2 then s else
    |u p.1 - q p.1 - (u p.2 - q p.2)| / 3) fun p => by
      split_ifs with h
      · exact s0
      · exact div_pos (hρ _ _ h) (by norm_num)
  have gs : ∀ i, g < s := fun i => by simpa using hg (i, i)
  have wb : ∀ i, W i + κ₂ i / 2 < L - 7 * s ∧ 0 < κ₂ i ∧ κ₂ i + s < W i ∧
      (D i = W i + κ₂ i ∨ D i = W i - κ₂ i) ∧ (D' i = W i + κ₂ i ∨ D' i = W i - κ₂ i) := fun i => by
    obtain ⟨t1, t2, t3⟩ := s1 i
    obtain ⟨w1, w2, -⟩ := hw i
    rw [hW, hκ]
    by_cases h : D i = D' i
    · rw [if_pos h, if_pos h, ← h]
      rw [← h, sub_self, abs_zero] at t3
      refine ⟨by linarith, by linarith, by linarith, Or.inl (by ring), Or.inl (by ring)⟩
    · rw [if_neg h, if_neg h]
      rcases lt_or_gt_of_ne h with h | h
      · rw [abs_of_neg (by linarith)] at t3 ⊢
        refine ⟨by linarith, by linarith, by linarith, Or.inr (by ring), Or.inl (by ring)⟩
      · rw [abs_of_pos (by linarith)] at t3 ⊢
        refine ⟨by linarith, by linarith, by linarith, Or.inl (by ring), Or.inr (by ring)⟩
  have ew : ∀ i, q i + (W i - q i) = W i := fun i => add_sub_cancel _ _
  have eu : ∀ i, q i + (u i - q i) = u i := fun i => add_sub_cancel _ _
  have ne0 : ∀ {x y : ℝ}, x - y ∉ G → x ≠ y := fun {x y} h e => h (by rw [e, sub_self]; exact h0)
  refine ⟨fun i => W i - q i, κ₂, q, fun i => u i - q i, g, ?_⟩
  constructor
  · exact g0
  · exact fun i => (wb i).2.1
  · intro i
    have := (wb i).2.2.1
    have := (hq i).2.1
    linarith
  · intro i
    rw [ew]
    exact (wb i).2.2.2.1
  · intro i
    rw [ew]
    exact (wb i).2.2.2.2
  · exact fun i => (hq i).1
  · intro i
    rw [eu]
    exact (hu i).2.1
  · intro i
    have := (hu i).1
    have := (hq i).2.1
    have := gs i
    have := s1 i
    have := hD i
    have := hD' i
    have := abs_nonneg (D i - D' i)
    linarith
  · intro i k
    have := (hu k).1
    have := (hq k).2.1
    have := (hq i).1
    have := gs i
    have := (wb i).1
    have := (wb i).2.1
    linarith
  · intro i k hik
    have := hg (i, k)
    simp only [hik, if_false] at this
    linarith
  · exact hqq
  · intro i k h
    rw [ew] at h
    exact ((hq i).2.2 k).2 (mem h)
  · exact fun i k h => ((hq i).2.2 k).1.1 (mem h)
  · exact fun i k h => ((hq i).2.2 k).1.2 (mem h)
  · intro i k hik
    rw [eu, eu]
    exact (huu i k hik).1
  · intro i k h
    rw [eu] at h
    exact ((hu i).2.2 k).2 (mem h)
  · intro i k h
    rw [eu, ew] at h
    exact ((hu i).2.2 k).1.2 (mem h)
  · intro i k h
    rw [eu] at h
    exact ((hu i).2.2 k).1.1.1 (mem h)
  · intro i k h
    rw [eu] at h
    exact ((hu i).2.2 k).1.1.2 (mem h)
  · intro i k hik
    rw [ew, ew, hW, hW]
    by_cases h : D i = D' i <;> by_cases h' : D k = D' k
    · rw [if_pos h, if_pos h']
      exact ne0 (hww i k hik).1
    · rw [if_pos h, if_neg h']
      exact ne0 fun e => ((hw i).2.2 k).1.2 (mem e)
    · rw [if_neg h, if_pos h']
      exact (ne0 fun e => ((hw k).2.2 i).1.2 (mem e)).symm
    · rw [if_neg h, if_neg h']
      exact hmm i k hik h h'
  · intro i k
    rw [ew, hW]
    by_cases h : D i = D' i
    · rw [if_pos h]
      exact ne0 fun e => ((hw i).2.2 k).1.1.1 (mem e)
    · rw [if_neg h]
      exact hmD i k h
  · intro i k
    rw [ew, hW]
    by_cases h : D i = D' i
    · rw [if_pos h]
      exact ne0 fun e => ((hw i).2.2 k).1.1.2 (mem e)
    · rw [if_neg h]
      exact hmD' i k h
  · intro i k h
    rw [ew, hW, if_pos h]
    exact ⟨fun e => ((hw i).2.2 k).1.1.1 (mem e), fun e => ((hw i).2.2 k).1.1.2 (mem e)⟩
  · intro i k hik
    rw [ew, ew, hW, hW, hκ, hκ]
    by_cases h : D i = D' i <;> by_cases h' : D k = D' k
    · rw [if_pos h, if_pos h', if_pos h, if_pos h']
      exact fun e => (hww i k hik).2 (by linarith)
    · rw [if_pos h, if_neg h', if_pos h, if_neg h']
      exact fun e => ((hw i).2.2 k).2 (by linarith)
    · rw [if_neg h, if_pos h', if_neg h, if_pos h']
      exact fun e => ((hw k).2.2 i).2 (by linarith)
    · rw [if_neg h, if_neg h', if_neg h, if_neg h']
      exact hvv i k hik h h'
  · intro i
    rw [ew]
    linarith [(wb i).1]
  · intro i k
    rw [ew]
    have := (hq k).2.1
    have := (wb i).2.1
    have := (wb i).2.2.1
    exact ne_of_gt (by linarith)
  · intro i k
    rw [ew, eu]
    have := (hu k).1
    have := (wb i).1
    exact ne_of_lt (by linarith)
end Numb
namespace Numb
open Set Filter Topology
theorem dust (H : AddSubgroup ℝ) (hH : (H : Set ℝ).Countable) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Set ℝ, T.Countable ∧ T ⊆ Ioo (-δ) δ ∧ (0 : ℝ) ∈ T ∧ (∀ τ ∈ T, τ ∈ closure (T \ {τ})) ∧
      (∀ τ ∈ T, ∀ τ' ∈ T, τ - τ' ∈ H → τ = τ') ∧ (0 : ℝ) ∈ closure (T ∩ Ioi 0) := by
  have hB : (⋃ r : ℚ, (fun h : ℝ => h / (r : ℝ)) '' (H : Set ℝ)).Countable :=
    Set.countable_iUnion fun r => hH.image _
  obtain ⟨s, hs, s0, -⟩ := (hB.dense_compl ℝ).exists_between (zero_lt_one (α := ℝ))
  have near : ∀ τ ∈ Ioo (-δ) δ, ∀ ε > 0, ∃ b ∈ range (fun r : ℚ => s * (r : ℝ)) ∩ Ioo (-δ) δ,
      τ < b ∧ b < τ + ε := by
    intro τ hτ ε hε
    obtain ⟨r, h1, h2⟩ := exists_rat_btwn (div_lt_div_of_pos_right (lt_min (lt_add_of_pos_right τ hε) hτ.2) s0)
    rw [div_lt_iff₀ s0, mul_comm] at h1
    rw [lt_div_iff₀ s0, mul_comm, lt_min_iff] at h2
    exact ⟨s * r, ⟨⟨r, rfl⟩, ⟨hτ.1.trans h1, h2.2⟩⟩, h1, h2.1⟩
  refine ⟨range (fun r : ℚ => s * (r : ℝ)) ∩ Ioo (-δ) δ, (countable_range _).mono inter_subset_left,
    inter_subset_right, ⟨⟨0, by simp⟩, by linarith, hδ⟩, fun τ hτ => ?_, ?_, ?_⟩
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨b, hb, h1, h2⟩ := near τ hτ.2 ε hε
    refine ⟨b, ⟨hb, h1.ne'⟩, ?_⟩
    rw [dist_comm, Real.dist_eq, abs_of_pos (by linarith)]
    linarith
  · rintro _ ⟨⟨r, rfl⟩, -⟩ _ ⟨⟨r', rfl⟩, -⟩ h
    by_contra hne
    have hr : (r : ℝ) - r' ≠ 0 := fun h' => hne (by dsimp only; rw [sub_eq_zero.1 h'])
    refine hs (mem_iUnion.2 ⟨r - r', _, h, ?_⟩)
    push_cast
    field_simp
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨b, hb, h1, h2⟩ := near 0 ⟨by linarith, hδ⟩ ε hε
    refine ⟨b, ⟨hb, h1⟩, ?_⟩
    rw [dist_comm, Real.dist_eq, sub_zero, abs_of_pos h1]
    linarith
end Numb
namespace Build
open Set Motion World Run Lock
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*}
noncomputable def mkCh (e z x : F) (D r κ₁ κ₂ ρ q : ℝ) : Ch where
  X := inner ℝ x e
  zz := inner ℝ x z
  N := ‖x‖ ^ 2 - inner ℝ x e ^ 2
  r := r
  σ := if inner ℝ x e ≤ D then 1 else -1
  D := D
  κ₁ := κ₁
  κ₂ := κ₂
  ρ := ρ
  D₀ := D - q
theorem mkCh_mark {e z x : F} {D r κ₁ κ₂ ρ q : ℝ} (hr : 0 < r)
    (h : (inner ℝ x e - D) ^ 2 + (‖x‖ ^ 2 - inner ℝ x e ^ 2) = r ^ 2) : (mkCh e z x D r κ₁ κ₂ ρ q).Mark e z x where
  hX := rfl
  hz := rfl
  hN := by simp only [mkCh]; ring
  hD := by
    have h1 : r ^ 2 - (‖x‖ ^ 2 - inner ℝ x e ^ 2) = (inner ℝ x e - D) ^ 2 := by linarith
    simp only [mkCh]
    rw [h1, Real.sqrt_sq_eq_abs]
    split_ifs with h2
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_pos (by linarith)]; ring
  hσ := by simp only [mkCh]; split_ifs <;> norm_num
  hr := hr
theorem plan_of_numbers [Finite ι] {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {x : ι → F}
    {g : ι → F → F} (hg : ∀ i, Isometry (g i)) {D D' r κ₁ κ₂ q ρ : ι → ℝ} {L g₀ : ℝ} {G : Set ℝ}
    (hn : Numb.Numbers D D' κ₁ κ₂ q ρ L g₀ G) (hr : ∀ i, 0 < r i) (hN : ∀ i, ‖x i‖ ^ 2 - inner ℝ (x i) e ^ 2 < r i ^ 2)
    (hN' : ∀ i, ‖g i (x i)‖ ^ 2 - inner ℝ (g i (x i)) e ^ 2 < r i ^ 2)
    (hD : ∀ i, (inner ℝ (x i) e - D i) ^ 2 + (‖x i‖ ^ 2 - inner ℝ (x i) e ^ 2) = r i ^ 2)
    (hD' : ∀ i, (inner ℝ (g i (x i)) e - D' i) ^ 2 + (‖g i (x i)‖ ^ 2 - inner ℝ (g i (x i)) e ^ 2) = r i ^ 2)
    {A : ι → ℝ → F → F} {η : ℝ} (hη : 0 < η) (hA1 : ∀ i t, Isometry (A i t)) (hA0 : ∀ i t, A i t 0 = 0)
    (hAc : ∀ i, Continuous fun p : ℝ × F => A i p.1 p.2) (hAid : ∀ i, A i 0 = id)
    (hAg : ∀ i v, A i 1 v = g i (x i + v) - g i (x i)) :
    ∃ M₀ : ℝ, ∀ M, M₀ ≤ M → WorldRun.Plan e z (fun i => mkCh e z (x i) (D i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i))
      (fun i => mkCh e z (g i (x i)) (D' i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)) x g A g₀ η M := by
  have bd : ∀ f : ι → ℝ, ∃ B, ∀ i, f i ≤ B := fun f => by
    obtain ⟨B, hB⟩ := (Set.finite_range f).bddAbove
    exact ⟨B, fun i => hB ⟨i, rfl⟩⟩
  obtain ⟨B₁, h₁⟩ := bd q
  obtain ⟨B₂, h₂⟩ := bd κ₁
  obtain ⟨B₃, h₃⟩ := bd r
  obtain ⟨B₄, h₄⟩ := bd fun i => ‖x i‖
  refine ⟨max 1 (max (max B₁ B₂) (max B₃ B₄)), fun M hM => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨m0, ⟨m1, m2⟩, m3, m4⟩ := hM
  exact {
    he := he
    hz := hz
    hez := hez
    hC := ⟨hn.κ₂_pos, hn.κ_lt, fun i => by
      change D i - q i = κ₁ i + κ₂ i ∨ D i - q i = κ₁ i - κ₂ i
      rcases hn.start i with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith), hN⟩
    hC' := ⟨hn.κ₂_pos, hn.κ_lt, fun i => by
      change D' i - q i = κ₁ i + κ₂ i ∨ D' i - q i = κ₁ i - κ₂ i
      rcases hn.stop i with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith), hN'⟩
    hκ₁ := fun _ => rfl
    hκ₂ := fun _ => rfl
    hρ := fun _ => rfl
    hr := fun _ => rfl
    hq := fun i => by change D' i - (D' i - q i) = D i - (D i - q i); ring
    hg := hg
    hM := fun i => mkCh_mark (hr i) (hD i)
    hM' := fun i => mkCh_mark (hr i) (hD' i)
    hg₀ := hn.g_pos
    hgρ := hn.ρ_big
    hgap := hn.ρ_gap
    hκρ := hn.κ_le
    hM1 := m0
    hbd := fun i => by
      have h : D i - (D i - q i) = q i := by ring
      change 0 ≤ D i - (D i - q i) ∧ D i - (D i - q i) ≤ M ∧ κ₁ i ≤ M ∧ r i ≤ M ∧ ‖x i‖ ≤ M
      rw [h]
      exact ⟨(hn.q_pos i).le, (h₁ i).trans m1, (h₂ i).trans m2, (h₃ i).trans m3, (h₄ i).trans m4⟩
    hη := hη
    hA1 := hA1
    hA0 := hA0
    hAc := hAc
    hAid := hAid
    hAg := hAg }
end Build
namespace Build
open Set Motion World Run Lock
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ} {b : ℝ}
noncomputable def fl (D q κ₁ ρ : ℝ) (m : ℕ) (b : ℝ) : Chain.Jt m → ℝ
  | .inl false => D
  | .inl true => q + κ₁
  | .inr (.inl j) => q + (((j : ℕ) : ℤ) - (m : ℤ) : ℤ) * b
  | .inr (.inr j) => q + ρ + (((j : ℕ) : ℤ) - (m : ℤ) : ℤ) * b
theorem flat_J {C : Ch} (hm : 0 < m) (hb : 0 < b) (hκ : 0 < C.κ₂) (hκ' : C.κ₂ < C.κ₁)
    (hD : C.D₀ = C.κ₁ + C.κ₂ ∨ C.D₀ = C.κ₁ - C.κ₂) (u : Chain.Jt m) :
    C.J m b 0 0 0 u = (fl C.D (C.D - C.D₀) C.κ₁ C.ρ m b u, 0) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h1 : C.Λ m b 0 0 0 = m * b := by simp [Ch.Λ]
  have h2 : (m : ℝ) * b / m = b := by field_simp
  have h3 : C.a m b 0 = (C.D - C.D₀ - m * b, 0) := by simp [Ch.a]
  have h4 : Chain.gX C.ρ b b = C.ρ := by simp only [Chain.gX]; field_simp; ring
  have h5 : Chain.gZ C.ρ b b = 0 := by simp [Chain.gZ, h4]
  have h6 : C.c 0 = C.D₀ := by simp [Ch.c, Ch.f_zero]
  have h7 : C.h 0 = 0 := by simp [Ch.h]
  rcases u with (_ | _) | j | j
  · rw [C.J_p]
    simp [fl, Ch.f_zero]
  · simp only [Ch.J, Chain.jpos, h1, h3, h6, h7, Chain.elb_flat hκ hκ' hD, fl]
    ext <;> simp
  · simp only [Ch.J, Chain.jpos, h1, h3, fl]
    ext
    · push_cast; field_simp; ring
    · rfl
  · simp only [Ch.J, Chain.jpos, h1, h2, h3, h4, h5, fl]
    ext
    · push_cast; simp only [Prod.mk_add_mk]; field_simp; ring
    · simp
theorem exists_bar {S : Set ℝ} (hS : S.Countable) {b₀ : ℝ} (hb₀ : 0 < b₀) :
    ∃ b, 0 < b ∧ b ≤ b₀ ∧ ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ n : ℤ, s - t ≠ n * b := by
  have h1 : ((fun p : (ℝ × ℝ) × ℤ => (p.1.1 - p.1.2) / (p.2 : ℝ)) '' ((S ×ˢ S) ×ˢ (univ : Set ℤ))).Countable :=
    ((hS.prod hS).prod countable_univ).image _
  obtain ⟨b, hb, hb1, hb2⟩ := (h1.dense_compl ℝ).exists_between hb₀
  refine ⟨b, hb1, hb2.le, fun s hs t ht hst n h => hb ⟨((s, t), n), ⟨⟨hs, ht⟩, mem_univ _⟩, ?_⟩⟩
  have hn : (n : ℝ) ≠ 0 := fun h0 => hst (by rw [h0, zero_mul] at h; exact sub_eq_zero.1 h)
  change (s - t) / (n : ℝ) = b
  rw [h]
  field_simp
theorem sep_of_group {H : AddSubgroup ℝ} {T : Set ℝ} (hT : ∀ τ ∈ T, ∀ τ' ∈ T, τ - τ' ∈ H → τ = τ') {a c : ℝ × ℝ}
    (ha : a.1 ∈ H) (hc : c.1 ∈ H) (hac : a.1 ≠ c.1) : Sep T a c := fun τ hτ τ' hτ' h => by
  have h1 : τ - τ' = c.1 - a.1 := by linarith
  have h2 := hT τ hτ τ' hτ' (h1 ▸ H.sub_mem hc ha)
  rw [h2] at h
  exact absurd (add_right_cancel h) hac
end Build
namespace Build
open Set
theorem hinged_congr {E : Type*} [MetricSpace E] (φ : E ≃ᵢ E) {A B : Set E} (h : OMA.S_mo_431130.HingedDissection A B) :
    OMA.S_mo_431130.HingedDissection (φ '' A) (φ '' B) := by
  obtain ⟨n, m, P, σ, h, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have im : ∀ i t, (fun x => φ (σ i t (φ.symm x))) '' (φ '' P i) = φ '' (σ i t '' P i) := fun i t => by
    simp only [image_image, IsometryEquiv.symm_apply_apply]
  refine ⟨n, m, fun i => φ '' P i, fun i t x => φ (σ i t (φ.symm x)), fun k => φ (h k), a, b, fun i => (h1 i).image _,
    fun i j hij => (disjoint_image_iff φ.injective).2 (h2 hij), ?_,
    fun i t => φ.isometry.comp ((h4 i t).comp φ.symm.isometry), fun i => ?_, fun k => ?_, fun i => ?_, fun t ht i j hij => ?_, ?_,
    fun k t ht => ?_, h11⟩
  · rw [← image_iUnion, h3]
  · refine φ.continuous.comp_continuousOn ((h5 i).comp (f := fun p : ℝ × E => (p.1, φ.symm p.2)) ?_ fun p hp => ⟨hp.1, trivial⟩)
    exact (continuous_fst.prodMk (φ.symm.continuous.comp continuous_snd)).continuousOn
  · exact ⟨image_closure_subset_closure_image φ.continuous (mem_image_of_mem _ (h6 k).1),
      image_closure_subset_closure_image φ.continuous (mem_image_of_mem _ (h6 k).2)⟩
  · funext x
    simp [h7 i]
  · change Disjoint ((fun x => φ (σ i t (φ.symm x))) '' (φ '' P i)) ((fun x => φ (σ j t (φ.symm x))) '' (φ '' P j))
    rw [im, im]
    exact (disjoint_image_iff φ.injective).2 (h8 t ht hij)
  · simp only [im]
    rw [← image_iUnion, h9]
  · simp only [IsometryEquiv.symm_apply_apply, h10 k t ht]
theorem hinged_translate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) {A B : Set E}
    (h : OMA.S_mo_431130.HingedDissection A B) : OMA.S_mo_431130.HingedDissection A ((fun x => x + v) '' B) := by
  obtain ⟨n, m, P, σ, h, a, b, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have im : ∀ i (t : ℝ), (fun x => σ i t x + t • v) '' P i = (fun x => x + t • v) '' (σ i t '' P i) := fun i t => by
    simp only [image_image]
  refine ⟨n, m, P, fun i t x => σ i t x + t • v, h, a, b, h1, h2, h3,
    fun i t => (isometry_add_right (t • v)).comp (h4 i t), fun i => ?_, h6, fun i => ?_, fun t ht i j hij => ?_, ?_,
    fun k t ht => ?_, h11⟩
  · exact (h5 i).add (continuous_fst.smul continuous_const).continuousOn
  · funext x
    simp [h7 i]
  · change Disjoint ((fun x => σ i t x + t • v) '' P i) ((fun x => σ j t x + t • v) '' P j)
    rw [im, im]
    exact (disjoint_image_iff (add_left_injective _)).2 (h8 t ht hij)
  · have h12 : ∀ i, (fun x => σ i 1 x + (1 : ℝ) • v) '' P i = (fun x => x + v) '' (σ i 1 '' P i) := fun i => by
      rw [im, one_smul]
    rw [← h9, image_iUnion]
    exact iUnion_congr h12
  · simp only [h10 k t ht]
end Build
namespace Build
open Set
theorem offsets {T : Set ℝ} (h0 : (0 : ℝ) ∈ T) (hT : T.Infinite) :
    ∃ o : Fin 6 → ℝ, o 0 = 0 ∧ (∀ k, o k ∈ T) ∧ Function.Injective o := by
  have h1 : (T \ {0}).Infinite := hT.diff (finite_singleton 0)
  obtain ⟨f⟩ : Nonempty (ℕ ↪ ↥(T \ {0})) := ⟨h1.natEmbedding _⟩
  refine ⟨Fin.cons 0 fun k : Fin 5 => (f k : ℝ), rfl, fun k => ?_, Fin.cons_injective_iff.2 ⟨?_, ?_⟩⟩
  · refine Fin.cases h0 (fun k => ?_) k
    exact (f k).2.1
  · rintro ⟨k, hk⟩
    exact (f k).2.2 hk
  · intro j k h
    exact Fin.ext (f.injective (Subtype.ext h))
end Build

namespace Half
def RelG {E : Type*} [MetricSpace E] (G : Set (E ≃ᵢ E)) (X Y : Set E) : Prop :=
  ∃ e : X ≃ Y, ∀ x : X, ∃ g ∈ G, ((e x : Y) : E) = g x
section Basic
variable {E : Type*} [MetricSpace E] {G H : Set (E ≃ᵢ E)} {X Y Z : Set E}
theorem RelG.refl (h : IsometryEquiv.refl E ∈ G) : RelG G X X :=
  ⟨Equiv.refl _, fun _ => ⟨_, h, rfl⟩⟩
theorem RelG.mono (hGH : G ⊆ H) (h : RelG G X Y) : RelG H X Y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun x => ?_⟩
  obtain ⟨g, hg, h⟩ := he x
  exact ⟨g, hGH hg, h⟩
theorem RelG.symm (h : RelG G X Y) : RelG (IsometryEquiv.symm '' G) Y X := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun y => ?_⟩
  obtain ⟨g, hg, h⟩ := he (e.symm y)
  refine ⟨g.symm, ⟨g, hg, rfl⟩, ?_⟩
  rw [Equiv.apply_symm_apply] at h
  rw [h, IsometryEquiv.symm_apply_apply]
theorem RelG.trans (h : RelG G X Y) (h' : RelG H Y Z) :
    RelG (Set.image2 (fun g k => g.trans k) G H) X Z := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e.trans f, fun x => ?_⟩
  obtain ⟨g, hg, h1⟩ := he x
  obtain ⟨k, hk, h2⟩ := hf (e x)
  refine ⟨g.trans k, ⟨g, hg, k, hk, rfl⟩, ?_⟩
  rw [IsometryEquiv.trans_apply, ← h1]
  exact h2
theorem RelG.of_bijOn {f : E → E} (hf : Set.BijOn f X Y) (h : ∀ x ∈ X, ∃ g ∈ G, f x = g x) :
    RelG G X Y :=
  ⟨hf.equiv f, fun x => h x x.2⟩
end Basic
section Cancel
theorem two_inj {X Y : Type*} (f : X × Bool → Y × Bool) (hf : Function.Injective f) :
    ∃ h : X → Y, Function.Injective h ∧ ∀ x, ∃ i j, f (x, i) = (h x, j) := by
  classical
  let t : X → Finset Y := fun x => Finset.univ.image fun i : Bool => (f (x, i)).1
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    have h1 : ((s ×ˢ (Finset.univ : Finset Bool)).image f).card ≤
        ((s.biUnion t) ×ˢ (Finset.univ : Finset Bool)).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨⟨x, i⟩, hx, rfl⟩ := Finset.mem_image.1 hp
      exact Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨x, (Finset.mem_product.1 hx).1,
        Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩, Finset.mem_univ _⟩
    rw [Finset.card_image_of_injective _ hf, Finset.card_product, Finset.card_product,
      Finset.card_univ, Fintype.card_bool] at h1
    omega
  obtain ⟨h, hinj, hh⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  refine ⟨h, hinj, fun x => ?_⟩
  obtain ⟨i, -, hi⟩ := Finset.mem_image.1 (hh x)
  exact ⟨i, (f (x, i)).2, Prod.ext hi rfl⟩
theorem two_bij {X Y : Type*} (f : X × Bool ≃ Y × Bool) :
    ∃ h : X ≃ Y, ∀ x, ∃ i j, f (x, i) = (h x, j) := by
  obtain ⟨h, hi, hh⟩ := two_inj f f.injective
  obtain ⟨k, ki, hk⟩ := two_inj f.symm f.symm.injective
  obtain ⟨b, hb, hR⟩ := Function.Embedding.schroeder_bernstein_of_rel hi ki
    (fun x y => ∃ i j, f (x, i) = (y, j)) hh (fun y => by
      obtain ⟨j, i, h⟩ := hk y
      exact ⟨i, j, by rw [← h, Equiv.apply_symm_apply]⟩)
  exact ⟨Equiv.ofBijective b hb, hR⟩
variable {E : Type*} [MetricSpace E]
theorem exists_dbl (ρ : E ≃ᵢ E) (X : Set E) (h : Disjoint X (ρ '' X)) :
    ∃ e : X × Bool ≃ (X ∪ ρ '' X : Set E),
      (∀ x : X, (e (x, false) : E) = x) ∧ ∀ x : X, (e (x, true) : E) = ρ x := by
  let f : X × Bool → (X ∪ ρ '' X : Set E) := fun p =>
    match p with
    | (x, false) => ⟨x, Or.inl x.2⟩
    | (x, true) => ⟨ρ x, Or.inr ⟨x, x.2, rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ hxy
      have hv := congrArg Subtype.val hxy
      cases i <;> cases j
      · exact Prod.ext (Subtype.ext hv) rfl
      · have hv' : (x : E) = ρ y := hv
        exact (Set.disjoint_left.1 h x.2 ⟨y, y.2, hv'.symm⟩).elim
      · have hv' : ρ x = (y : E) := hv
        exact (Set.disjoint_left.1 h y.2 ⟨x, x.2, hv'⟩).elim
      · exact Prod.ext (Subtype.ext (ρ.injective hv)) rfl
    · rintro ⟨z, hz | ⟨x, hx, rfl⟩⟩
      · exact ⟨(⟨z, hz⟩, false), rfl⟩
      · exact ⟨(⟨x, hx⟩, true), rfl⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl, fun _ => rfl⟩
def cancelSet (G : Set (E ≃ᵢ E)) (ρ ρ' : E ≃ᵢ E) : Set (E ≃ᵢ E) :=
  G ∪ (fun g => ρ.trans g) '' G ∪ (fun g => g.trans ρ'.symm) '' G ∪
    (fun g => (ρ.trans g).trans ρ'.symm) '' G
theorem cancelSet_finite {G : Set (E ≃ᵢ E)} (hG : G.Finite) (ρ ρ' : E ≃ᵢ E) :
    (cancelSet G ρ ρ').Finite :=
  ((hG.union (hG.image _)).union (hG.image _)).union (hG.image _)
theorem mem_cancelSet {G : Set (E ≃ᵢ E)} {ρ ρ' k : E ≃ᵢ E} :
    k ∈ cancelSet G ρ ρ' ↔ ∃ g ∈ G, k = g ∨ k = ρ.trans g ∨ k = g.trans ρ'.symm ∨
      k = (ρ.trans g).trans ρ'.symm := by
  constructor
  · rintro (((h | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩) | ⟨g, hg, rfl⟩)
    · exact ⟨k, h, Or.inl rfl⟩
    · exact ⟨g, hg, Or.inr (Or.inl rfl)⟩
    · exact ⟨g, hg, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨g, hg, Or.inr (Or.inr (Or.inr rfl))⟩
  · rintro ⟨g, hg, rfl | rfl | rfl | rfl⟩
    · exact Or.inl (Or.inl (Or.inl hg))
    · exact Or.inl (Or.inl (Or.inr ⟨g, hg, rfl⟩))
    · exact Or.inl (Or.inr ⟨g, hg, rfl⟩)
    · exact Or.inr ⟨g, hg, rfl⟩
theorem cancel_two {G : Set (E ≃ᵢ E)} {ρ ρ' : E ≃ᵢ E} {X Y : Set E}
    (hX : Disjoint X (ρ '' X)) (hY : Disjoint Y (ρ' '' Y))
    (h : RelG G (X ∪ ρ '' X) (Y ∪ ρ' '' Y)) : RelG (cancelSet G ρ ρ') X Y := by
  obtain ⟨e, he⟩ := h
  obtain ⟨a, ha0, ha1⟩ := exists_dbl ρ X hX
  obtain ⟨b, hb0, hb1⟩ := exists_dbl ρ' Y hY
  obtain ⟨k, hk⟩ := two_bij ((a.trans e).trans b.symm)
  refine ⟨k, fun x => ?_⟩
  obtain ⟨i, j, hij⟩ := hk x
  have h1 : e (a (x, i)) = b (k x, j) := by
    rw [← hij]
    simp
  obtain ⟨g, hg, h2⟩ := he (a (x, i))
  rw [h1] at h2
  cases i <;> cases j
  · rw [hb0, ha0] at h2
    exact ⟨g, mem_cancelSet.2 ⟨g, hg, Or.inl rfl⟩, h2⟩
  · rw [hb1, ha0] at h2
    refine ⟨g.trans ρ'.symm, mem_cancelSet.2 ⟨g, hg, Or.inr (Or.inr (Or.inl rfl))⟩, ?_⟩
    rw [IsometryEquiv.trans_apply, ← h2, IsometryEquiv.symm_apply_apply]
  · rw [hb0, ha1] at h2
    exact ⟨ρ.trans g, mem_cancelSet.2 ⟨g, hg, Or.inr (Or.inl rfl)⟩, h2⟩
  · rw [hb1, ha1] at h2
    refine ⟨(ρ.trans g).trans ρ'.symm,
      mem_cancelSet.2 ⟨g, hg, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
    rw [IsometryEquiv.trans_apply, IsometryEquiv.trans_apply, ← h2,
      IsometryEquiv.symm_apply_apply]
end Cancel
section Absorb
theorem hotel {E : Type*} [MetricSpace E] {K : Set (E ≃ᵢ E)} (hid : ∃ g ∈ K, ∀ y, g y = y)
    {U C : Set E} (x : E → ℕ → E) (hx0 : ∀ c ∈ C, x c 0 = c)
    (hxU : ∀ c ∈ C, ∀ n, x c n ∈ U)
    (hinj : ∀ c ∈ C, ∀ c' ∈ C, ∀ n m, x c n = x c' m → c = c' ∧ n = m)
    (hstep : ∀ c ∈ C, ∀ n, ∃ g ∈ K, x c (n + 1) = g (x c n)) : RelG K U (U \ C) := by
  classical
  let φ : E → E := fun u =>
    if h : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u then x h.choose.1 (h.choose.2 + 1) else u
  have h1 : ∀ c ∈ C, ∀ n, φ (x c n) = x c (n + 1) := by
    intro c hc n
    have h : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = x c n := ⟨(c, n), hc, rfl⟩
    have hs := h.choose_spec
    have hq := hinj _ hs.1 _ hc _ _ hs.2
    have hφ : φ (x c n) = x h.choose.1 (h.choose.2 + 1) := dif_pos h
    rw [hφ, hq.1, hq.2]
  have h2 : ∀ u, (¬ ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u) → φ u = u := fun u h => dif_neg h
  apply RelG.of_bijOn (f := φ)
  · refine ⟨?_, ?_, ?_⟩
    · intro u hu
      by_cases h : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u
      · obtain ⟨⟨c, n⟩, hc, rfl⟩ := h
        rw [h1 c hc n]
        refine ⟨hxU c hc _, fun hmem => ?_⟩
        have := (hinj c hc _ hmem (n + 1) 0 (hx0 _ hmem).symm).2
        omega
      · rw [h2 u h]
        exact ⟨hu, fun hc => h ⟨(u, 0), hc, hx0 u hc⟩⟩
    · intro u hu u' hu' huu
      by_cases h : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u
      · obtain ⟨⟨c, n⟩, hc, rfl⟩ := h
        by_cases h' : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u'
        · obtain ⟨⟨c', n'⟩, hc', rfl⟩ := h'
          rw [h1 c hc n, h1 c' hc' n'] at huu
          obtain ⟨rfl, hn⟩ := hinj c hc c' hc' _ _ huu
          obtain rfl : n = n' := by omega
          rfl
        · rw [h1 c hc n, h2 u' h'] at huu
          exact (h' ⟨(c, n + 1), hc, huu⟩).elim
      · by_cases h' : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u'
        · obtain ⟨⟨c', n'⟩, hc', rfl⟩ := h'
          rw [h2 u h, h1 c' hc' n'] at huu
          exact (h ⟨(c', n' + 1), hc', huu.symm⟩).elim
        · rwa [h2 u h, h2 u' h'] at huu
    · rintro u ⟨hu, huC⟩
      by_cases h : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u
      · obtain ⟨⟨c, n⟩, hc, rfl⟩ := h
        cases n with
        | zero =>
          refine (huC ?_).elim
          change x c 0 ∈ C
          rw [hx0 c hc]
          exact hc
        | succ m => exact ⟨x c m, hxU c hc m, h1 c hc m⟩
      · exact ⟨u, hu, h2 u h⟩
  · intro u hu
    by_cases h : ∃ p : E × ℕ, p.1 ∈ C ∧ x p.1 p.2 = u
    · obtain ⟨⟨c, n⟩, hc, rfl⟩ := h
      obtain ⟨g, hg, hgx⟩ := hstep c hc n
      exact ⟨g, hg, (h1 c hc n).trans hgx⟩
    · obtain ⟨g, hg, hgx⟩ := hid
      exact ⟨g, hg, (h2 u h).trans (hgx u).symm⟩
theorem fract_step (n : ℕ) : ∃ z ∈ Set.Icc (-3 : ℤ) 3,
    Int.fract (((n + 1 : ℕ) : ℝ) * Real.sqrt 2) =
      Int.fract ((n : ℝ) * Real.sqrt 2) + (Real.sqrt 2 + (z : ℝ)) := by
  have key : Int.fract (((n + 1 : ℕ) : ℝ) * Real.sqrt 2) =
      Int.fract ((n : ℝ) * Real.sqrt 2) + (Real.sqrt 2 +
        ((⌊(n : ℝ) * Real.sqrt 2⌋ - ⌊((n + 1 : ℕ) : ℝ) * Real.sqrt 2⌋ : ℤ) : ℝ)) := by
    simp only [Int.fract]
    push_cast
    ring
  refine ⟨_, ?_, key⟩
  have a1 := Int.fract_lt_one (((n + 1 : ℕ) : ℝ) * Real.sqrt 2)
  have a2 := Int.fract_nonneg (((n + 1 : ℕ) : ℝ) * Real.sqrt 2)
  have a3 := Int.fract_lt_one ((n : ℝ) * Real.sqrt 2)
  have a4 := Int.fract_nonneg ((n : ℝ) * Real.sqrt 2)
  have a5 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have a6 := Real.sqrt_nonneg 2
  generalize (⌊(n : ℝ) * Real.sqrt 2⌋ - ⌊((n + 1 : ℕ) : ℝ) * Real.sqrt 2⌋ : ℤ) = z at key ⊢
  constructor
  · have : (-3 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast this
  · have : (z : ℝ) ≤ (3 : ℝ) := by linarith
    exact_mod_cast this
theorem fract_inj {n m : ℕ}
    (h : Int.fract ((n : ℝ) * Real.sqrt 2) = Int.fract ((m : ℝ) * Real.sqrt 2)) : n = m := by
  by_contra hne
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h
  have hne' : (n : ℝ) - m ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hne)
  apply irrational_sqrt_two
  refine ⟨(z : ℚ) / ((n : ℚ) - (m : ℚ)), ?_⟩
  push_cast
  rw [div_eq_iff hne', ← hz]
  ring
end Absorb
section Avoid
open MeasureTheory Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem exists_avoid {N O : Set E} (hN : μ N = 0) (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ x ∈ O, x ∉ N := by
  by_contra h
  push Not at h
  exact (hO.measure_pos μ hne).ne' (measure_mono_null h hN)
theorem null_smul {N : Set E} (hN : μ N = 0) {r : ℝ} (hr : r ≠ 0) :
    μ ((fun x => r • x) ⁻¹' N) = 0 := by
  rw [Measure.addHaar_preimage_smul μ hr, hN, mul_zero]
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem null_add [SecondCountableTopology E] {N : Set E} (hN : μ N = 0) (g : E) :
    μ ((fun x => x + g) ⁻¹' N) = 0 := by
  rw [measure_preimage_add_right, hN]
theorem choose_sep {N : Set E} (hN : μ N = 0) (T : Finset E)
    {O : E → Set E} (hO : ∀ u, IsOpen (O u)) (hne : ∀ u, (O u).Nonempty)
    (hsymm : ∀ x ∈ N, -x ∈ N) :
    ∃ w : E → E, (∀ u ∈ T, w u ∈ O u ∧ w u ∉ N) ∧
      ∀ u ∈ T, ∀ u' ∈ T, u ≠ u' → w u - w u' ∉ N := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp⟩
  | insert a T ha ih =>
    obtain ⟨w, h1, h2⟩ := ih
    have hnull : μ (N ∪ ⋃ u ∈ (T : Set E), (fun x => x + -w u) ⁻¹' N) = 0 :=
      measure_union_null hN ((measure_biUnion_null_iff T.countable_toSet).2
        fun u _ => null_add μ hN _)
    obtain ⟨x, hx, hxN⟩ := exists_avoid μ hnull (hO a) (hne a)
    have hx1 : x ∉ N := fun h => hxN (Or.inl h)
    have hx2 : ∀ u ∈ T, x - w u ∉ N := fun u hu h => hxN (Or.inr
      (Set.mem_biUnion (Finset.mem_coe.2 hu) (by
        change x + -w u ∈ N
        rwa [← sub_eq_add_neg])))
    have hup : ∀ u ∈ T, Function.update w a x u = w u := fun u hu =>
      Function.update_of_ne (fun h => ha (by rw [← h]; exact hu)) _ _
    refine ⟨Function.update w a x, ?_, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.1 hu with rfl | hu
      · rw [Function.update_self]
        exact ⟨hx, hx1⟩
      · rw [hup u hu]
        exact h1 u hu
    · intro u hu u' hu' hne'
      rcases Finset.mem_insert.1 hu with h3 | h3
      · rcases Finset.mem_insert.1 hu' with h4 | h4
        · exact (hne' (h3.trans h4.symm)).elim
        · rw [h3, Function.update_self, hup u' h4]
          exact hx2 u' h4
      · rcases Finset.mem_insert.1 hu' with h4 | h4
        · rw [h4, Function.update_self, hup u h3]
          intro h
          apply hx2 u h3
          have := hsymm _ h
          rwa [neg_sub] at this
        · rw [hup u h3, hup u' h4]
          exact h2 u h3 u' h4 hne'
theorem absorb_avoid2 [Nontrivial E] {U : Set E} (hb : Bornology.IsBounded U)
    (hi : (interior U).Nonempty) {B : Set E} (hB : μ B = 0) {Z : Set E} (hZ : Z.Finite) :
    ∃ F Λ : Set E, F.Finite ∧ Λ.Countable ∧ 0 ∈ F ∧
      (∀ u ∈ F, ∀ v ∈ F, u - v = 0 ∨ u - v ∉ B) ∧ (∀ v ∈ Λ, v = 0 ∨ v ∉ B) ∧
      (∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ Λ → z = z') ∧
      ∀ C ⊆ U, (∀ c ∈ C, ∀ c' ∈ C, c - c' ∈ Λ → c = c') →
        RelG ((fun a : E => IsometryEquiv.addRight a) '' F) U (U \ C) := by
  classical
  obtain ⟨p, hp⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior p hp
  have hr2 : 0 < r / 2 := by linarith
  have hr4 : 0 < r / 4 := by linarith
  let B' : Set E := B ∪ ({0} ∪ Set.image2 (fun x y => x - y) Z Z)
  have hB' : μ B' = 0 := measure_union_null hB
    (((Set.finite_singleton 0).union (hZ.image2 _ hZ)).measure_zero μ)
  let B₁ : Set E := B' ∪ (fun x => (-1 : ℝ) • x) ⁻¹' B'
  have hB₁ : μ B₁ = 0 := measure_union_null hB' (null_smul μ hB' (by norm_num))
  have hB₁s : ∀ x ∈ B₁, -x ∈ B₁ := by
    rintro x (h | h)
    · right
      change (-1 : ℝ) • (-x) ∈ B'
      simpa using h
    · left
      have h' : (-1 : ℝ) • x ∈ B' := h
      simpa using h'
  have h0B : (0 : E) ∈ B₁ := Or.inl (Or.inr (Or.inl rfl))
  let γ : ℤ × ℤ → ℝ := fun q => (q.1 : ℝ) + (q.2 : ℝ) * Real.sqrt 2
  have hγ : ∀ q q', γ q - γ q' = γ (q - q') := by
    intro q q'
    simp only [γ, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have hNe : μ (⋃ q : ℤ × ℤ, {x : E | γ q ≠ 0 ∧ γ q • x ∈ B₁}) = 0 := by
    refine measure_iUnion_null fun q => ?_
    by_cases hq : γ q = 0
    · simp [hq]
    · exact measure_mono_null (fun x hx => hx.2) (null_smul μ hB₁ hq)
  obtain ⟨e, he, heN⟩ := exists_avoid μ hNe (Metric.isOpen_ball (x := (0 : E)) (ε := r / 2))
    ⟨0, Metric.mem_ball_self hr2⟩
  have heγ : ∀ q, γ q ≠ 0 → γ q • e ∉ B₁ := fun q hq h => heN (Set.mem_iUnion.2 ⟨q, hq, h⟩)
  have he0 : e ≠ 0 := by
    rintro rfl
    refine heγ (1, 0) (by simp [γ]) ?_
    rw [smul_zero]
    exact h0B
  have hen : ‖e‖ < r / 2 := by simpa using he
  let N : Set E := ⋃ q : ℤ × ℤ, (fun x => x + γ q • e) ⁻¹' B₁
  have hN : μ N = 0 := measure_iUnion_null fun q => null_add μ hB₁ _
  have hNs : ∀ x ∈ N, -x ∈ N := by
    intro x hx
    obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hx
    refine Set.mem_iUnion.2 ⟨0 - q, ?_⟩
    change -x + γ (0 - q) • e ∈ B₁
    have h1 : -x + γ (0 - q) • e = -(x + γ q • e) := by
      have h00 : γ 0 = 0 := by simp [γ]
      rw [← hγ, h00, zero_sub, neg_smul]
      abel
    rw [h1]
    exact hB₁s _ hq
  let s : ℕ → E := fun n => Int.fract ((n : ℝ) * Real.sqrt 2) • e
  have hsγ : ∀ n : ℕ, s n = γ (-⌊(n : ℝ) * Real.sqrt 2⌋, (n : ℤ)) • e := by
    intro n
    change Int.fract ((n : ℝ) * Real.sqrt 2) • e = _
    congr 1
    simp only [γ, Int.fract]
    push_cast
    ring
  have hs_inj : ∀ n m, s n = s m → n = m := fun n m h =>
    fract_inj (smul_left_injective ℝ he0 h)
  have hs_norm : ∀ n, ‖s n‖ ≤ r / 2 := by
    intro n
    change ‖Int.fract ((n : ℝ) * Real.sqrt 2) • e‖ ≤ r / 2
    rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
    have h1 := (Int.fract_lt_one ((n : ℝ) * Real.sqrt 2)).le
    have h2 := Int.fract_nonneg ((n : ℝ) * Real.sqrt 2)
    have h3 := norm_nonneg e
    nlinarith
  have hs_step : ∀ n, ∃ z ∈ Set.Icc (-3 : ℤ) 3,
      s (n + 1) = s n + (Real.sqrt 2 + (z : ℝ)) • e := by
    intro n
    obtain ⟨z, hz, h⟩ := fract_step n
    refine ⟨z, hz, ?_⟩
    change Int.fract (((n + 1 : ℕ) : ℝ) * Real.sqrt 2) • e =
      Int.fract ((n : ℝ) * Real.sqrt 2) • e + _
    rw [h, add_smul (Int.fract ((n : ℝ) * Real.sqrt 2))]
  obtain ⟨T, hT⟩ := hb.isCompact_closure.elim_finite_subcover
    (fun u : E => Metric.ball u (r / 4)) (fun u => Metric.isOpen_ball)
    (fun u _ => Set.mem_iUnion.2 ⟨u, Metric.mem_ball_self hr4⟩)
  obtain ⟨w, hwO, hwsep⟩ := choose_sep μ hN T (O := fun u => Metric.ball (p - u) (r / 4))
    (fun u => Metric.isOpen_ball) (fun u => ⟨p - u, Metric.mem_ball_self hr4⟩) hNs
  have hk : ∀ c : E, ∃ u, c ∈ U → u ∈ T ∧ c + w u ∈ Metric.ball p (r / 2) := by
    intro c
    by_cases hc : c ∈ U
    · have h := hT (subset_closure hc)
      simp only [Set.mem_iUnion] at h
      obtain ⟨u, hu, h⟩ := h
      refine ⟨u, fun _ => ⟨hu, ?_⟩⟩
      have h2 := (hwO u hu).1
      rw [mem_ball_iff_norm] at h h2 ⊢
      have h3 : c + w u - p = (c - u) + (w u - (p - u)) := by abel
      rw [h3]
      have h4 := norm_add_le (c - u) (w u - (p - u))
      linarith
    · exact ⟨c, fun h => absurd h hc⟩
  choose k hk using hk
  let v : E → ℕ → E := fun u n => if n = 0 then 0 else w u + s n
  have hv0 : ∀ u, v u 0 = 0 := fun u => if_pos rfl
  have hvs : ∀ u n, v u (n + 1) = w u + s (n + 1) := fun u n => if_neg (Nat.succ_ne_zero n)
  have hvz : ∀ u ∈ T, ∀ n, v u (n + 1) ≠ 0 := by
    intro u hu n h
    rw [hvs, hsγ] at h
    refine (hwO u hu).2 (Set.mem_iUnion.2
      ⟨(-⌊((n + 1 : ℕ) : ℝ) * Real.sqrt 2⌋, ((n + 1 : ℕ) : ℤ)), ?_⟩)
    change w u + _ ∈ B₁
    rw [h]
    exact h0B
  have hv_inj : ∀ u ∈ T, ∀ n m, v u n = v u m → n = m := by
    intro u hu n m h
    cases n with
    | zero =>
      cases m with
      | zero => rfl
      | succ m => exact (hvz u hu m (h.symm.trans (hv0 u))).elim
    | succ n =>
      cases m with
      | zero => exact (hvz u hu n (h.trans (hv0 u))).elim
      | succ m =>
        rw [hvs, hvs] at h
        exact hs_inj _ _ (add_left_cancel h)
  let D : Set E := Set.image2 (fun t (q : ℤ × ℤ) => t + γ q • e)
    (insert 0 (w '' (T : Set E))) Set.univ
  have hDc : D.Countable :=
    ((T.countable_toSet.image w).insert 0).image2 Set.countable_univ _
  have hDsep : ∀ a ∈ D, ∀ b ∈ D, a - b = 0 ∨ a - b ∉ B₁ := by
    rintro _ ⟨t, ht, q, -, rfl⟩ _ ⟨t', ht', q', -, rfl⟩
    have h1 : t - t' = 0 ∨ t - t' ∉ N := by
      rcases ht with rfl | ⟨u, hu, rfl⟩
      · rcases ht' with rfl | ⟨u', hu', rfl⟩
        · exact Or.inl (sub_self _)
        · right
          intro h
          have h' := hNs _ h
          rw [zero_sub, neg_neg] at h'
          exact (hwO u' hu').2 h'
      · rcases ht' with rfl | ⟨u', hu', rfl⟩
        · right
          rw [sub_zero]
          exact (hwO u hu).2
        · by_cases huu : u = u'
          · left
            rw [huu, sub_self]
          · exact Or.inr (hwsep u hu u' hu' huu)
    have h2 : (t + γ q • e) - (t' + γ q' • e) = (t - t') + γ (q - q') • e := by
      rw [← hγ, sub_smul]
      abel
    change (t + γ q • e) - (t' + γ q' • e) = 0 ∨ (t + γ q • e) - (t' + γ q' • e) ∉ B₁
    rw [h2]
    rcases h1 with h1 | h1
    · rw [h1, zero_add]
      by_cases hq : γ (q - q') = 0
      · left
        rw [hq, zero_smul]
      · exact Or.inr (heγ _ hq)
    · exact Or.inr fun h => h1 (Set.mem_iUnion.2 ⟨q - q', h⟩)
  have h0D : (0 : E) ∈ D := ⟨0, Or.inl rfl, 0, trivial, by simp [γ]⟩
  have hwD : ∀ u ∈ T, ∀ n, w u + s n ∈ D := fun u hu n =>
    ⟨w u, Or.inr ⟨u, hu, rfl⟩, _, trivial, by rw [hsγ]⟩
  have hvD : ∀ u ∈ T, ∀ n, v u n ∈ D := by
    intro u hu n
    cases n with
    | zero =>
      rw [hv0]
      exact h0D
    | succ n =>
      rw [hvs]
      exact hwD u hu _
  let F : Set E := {0} ∪ ((fun u => w u + s 1) '' (T : Set E)) ∪
    ((fun z : ℤ => (Real.sqrt 2 + (z : ℝ)) • e) '' Set.Icc (-3 : ℤ) 3)
  have hF : F.Finite := ((Set.finite_singleton 0).union (T.finite_toSet.image _)).union
    ((Set.finite_Icc _ _).image _)
  have hFD : F ⊆ D := by
    rintro _ ((rfl | ⟨u, hu, rfl⟩) | ⟨z, -, rfl⟩)
    · exact h0D
    · exact hwD u hu 1
    · refine ⟨0, Or.inl rfl, (z, 1), trivial, ?_⟩
      simp only [γ]
      rw [zero_add]
      congr 1
      push_cast
      ring
  refine ⟨F, Set.image2 (fun a b => a - b) D D, hF, hDc.image2 hDc _, Or.inl (Or.inl rfl),
    ?_, ?_, ?_, ?_⟩
  · intro a ha b hb'
    exact (hDsep a (hFD ha) b (hFD hb')).imp id fun h h' => h (Or.inl (Or.inl h'))
  · rintro _ ⟨a, ha, b, hb', rfl⟩
    exact (hDsep a ha b hb').imp id fun h h' => h (Or.inl (Or.inl h'))
  · rintro z hz z' hz' ⟨a, ha, b, hb', hab⟩
    have hab' : a - b = z - z' := hab
    rcases hDsep a ha b hb' with h | h
    · exact sub_eq_zero.1 (hab'.symm.trans h)
    · refine (h ?_).elim
      rw [hab']
      exact Or.inl (Or.inr (Or.inr ⟨z, hz, z', hz', rfl⟩))
  · intro C hC hCΛ
    refine hotel (K := (fun a : E => IsometryEquiv.addRight a) '' F)
      ⟨IsometryEquiv.addRight 0, ⟨0, Or.inl (Or.inl rfl), rfl⟩, fun y => add_zero y⟩
      (fun c n => c + v (k c) n) ?_ ?_ ?_ ?_
    · intro c _
      rw [hv0, add_zero]
    · intro c hc n
      cases n with
      | zero =>
        rw [hv0, add_zero]
        exact hC hc
      | succ n =>
        apply interior_subset
        apply hball
        have h1 := (hk c (hC hc)).2
        rw [mem_ball_iff_norm] at h1 ⊢
        have h2 := hs_norm (n + 1)
        have h3 : c + v (k c) (n + 1) - p = (c + w (k c) - p) + s (n + 1) := by
          rw [hvs]
          abel
        rw [h3]
        have h4 := norm_add_le (c + w (k c) - p) (s (n + 1))
        linarith
    · intro c hc c' hc' n m h
      change c + v (k c) n = c' + v (k c') m at h
      have h1 : c - c' = v (k c') m - v (k c) n := by
        rw [sub_eq_sub_iff_add_eq_add, h, add_comm]
      have h2 : c = c' := hCΛ c hc c' hc' (by
        rw [h1]
        exact ⟨_, hvD _ (hk c' (hC hc')).1 m, _, hvD _ (hk c (hC hc)).1 n, rfl⟩)
      subst h2
      exact ⟨rfl, hv_inj _ (hk c (hC hc)).1 _ _ (add_left_cancel h)⟩
    · intro c hc n
      cases n with
      | zero =>
        refine ⟨_, ⟨w (k c) + s 1, Or.inl (Or.inr ⟨k c, (hk c (hC hc)).1, rfl⟩), rfl⟩, ?_⟩
        change c + v (k c) (0 + 1) = c + v (k c) 0 + (w (k c) + s 1)
        rw [hvs, hv0, add_zero]
      | succ n =>
        obtain ⟨z, hz, h⟩ := hs_step (n + 1)
        refine ⟨_, ⟨(Real.sqrt 2 + (z : ℝ)) • e, Or.inr ⟨z, hz, rfl⟩, rfl⟩, ?_⟩
        change c + v (k c) (n + 1 + 1) = c + v (k c) (n + 1) + (Real.sqrt 2 + (z : ℝ)) • e
        rw [hvs, hvs, h]
        abel
end Avoid
section Pieces
open MeasureTheory Pointwise
theorem RelG.restrict {E : Type*} [MetricSpace E] {G : Set (E ≃ᵢ E)} {X Y Z : Set E}
    (h : RelG G X Y) (_hZ : Z ⊆ X) (hZf : Z.Finite) :
    ∃ Z' ⊆ Y, Z'.Finite ∧ RelG G (X \ Z) (Y \ Z') := by
  obtain ⟨e, he⟩ := h
  let Z' : Set E := (fun x : X => (e x : E)) '' ((fun x : X => (x : E)) ⁻¹' Z)
  have hZ' : ∀ x : X, (e x : E) ∈ Z' → (x : E) ∈ Z := by
    rintro x ⟨y, hy, hyx⟩
    have : y = x := e.injective (Subtype.ext hyx)
    rwa [← this]
  refine ⟨Z', ?_, (hZf.preimage Subtype.val_injective.injOn).image _, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    exact (e x).2
  · let f : (X \ Z : Set E) → (Y \ Z' : Set E) := fun x =>
      ⟨e ⟨x, x.2.1⟩, (e ⟨x, x.2.1⟩).2, fun hm => x.2.2 (hZ' _ hm)⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        have h1 : (f x : E) = f y := congrArg Subtype.val hxy
        have h2 : (⟨x, x.2.1⟩ : X) = ⟨y, y.2.1⟩ := e.injective (Subtype.ext h1)
        exact Subtype.ext (congrArg (fun q : X => (q : E)) h2)
      · rintro ⟨y, hy, hyZ⟩
        refine ⟨⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).2, fun hm => hyZ ?_⟩, ?_⟩
        · exact ⟨e.symm ⟨y, hy⟩, hm, by simp⟩
        · apply Subtype.ext
          change ((e (e.symm ⟨y, hy⟩) : Y) : E) = y
          rw [Equiv.apply_symm_apply]
    exact ⟨Equiv.ofBijective f hf, fun x => he ⟨x, x.2.1⟩⟩
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem convex_pre (g : E ≃ᵢ E) {W : Set E} (hW : Convex ℝ W) : Convex ℝ (g ⁻¹' W) :=
  hW.affine_preimage g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
def shiftIso (g : E ≃ᵢ E) (a b : E) : E ≃ᵢ E :=
  (IsometryEquiv.addRight a).trans (g.trans (IsometryEquiv.addRight b))
end Pieces
section Three
open MeasureTheory
def IsPath {E : Type*} [NormedAddCommGroup E] (g : E → E) (A : ℝ → E → E) : Prop :=
  (∀ t, Isometry (A t)) ∧ (∀ t, A t 0 = 0) ∧ Continuous (fun p : ℝ × E => A p.1 p.2) ∧
    A 0 = id ∧ ∀ x, A 1 x = g x - g 0
theorem iso_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E ≃ᵢ E) (x a : E) :
    g (x + a) - g a = g x - g 0 := by
  have h1 : g (x + a) = g.toRealAffineIsometryEquiv.linearIsometryEquiv x + g a :=
    g.toRealAffineIsometryEquiv.map_vadd a x
  have h2 : g (x + 0) = g.toRealAffineIsometryEquiv.linearIsometryEquiv x + g 0 :=
    g.toRealAffineIsometryEquiv.map_vadd 0 x
  rw [add_zero] at h2
  rw [h1, h2, add_sub_cancel_right, add_sub_cancel_right]
theorem IsPath.shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : E ≃ᵢ E}
    {A : ℝ → E → E} (h : IsPath g A) {a b : E} (hg : ∀ x, g' x = g (x + a) + b) :
    IsPath g' A := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x => ?_⟩
  rw [h.2.2.2.2 x, hg, hg, zero_add, add_sub_add_right_eq_sub, iso_sub]
theorem IsPath.comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g g' : E ≃ᵢ E}
    {A A' : ℝ → E → E} (h : IsPath g A) (h' : IsPath g' A') :
    IsPath (g.trans g') (fun t x => A' t (A t x)) := by
  refine ⟨fun t => (h'.1 t).comp (h.1 t), fun t => ?_, ?_, ?_, fun x => ?_⟩
  · change A' t (A t 0) = 0
    rw [h.2.1, h'.2.1]
  · exact h'.2.2.1.comp (continuous_fst.prodMk h.2.2.1)
  · funext x
    change A' 0 (A 0 x) = x
    rw [h.2.2.2.1, h'.2.2.2.1]
    rfl
  · change A' 1 (A 1 x) = g' (g x) - g' (g 0)
    rw [h.2.2.2.2, h'.2.2.2.2, ← iso_sub g' (g x - g 0) (g 0), sub_add_cancel]
abbrev R3 := EuclideanSpace ℝ (Fin 3)
noncomputable def axp (c : ℝ) : R3 := EuclideanSpace.single 0 c
theorem sq_axp (c : ℝ) (y : R3) :
    ‖y - axp c‖ ^ 2 = (y 0 - c) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp [axp]
theorem isPath_of_movable {E : Type*} [NormedAddCommGroup E] {g : E → E}
    (h : ∃ γ : ℝ → E → E, (∀ t, Isometry (γ t)) ∧ Continuous (fun p : ℝ × E => γ p.1 p.2) ∧
      γ 0 = id ∧ γ 1 = g) : ∃ A, IsPath g A := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := h
  refine ⟨fun t x => γ t x - γ t 0, fun t => ?_, fun t => sub_self _, ?_, ?_, fun x => ?_⟩
  · exact Isometry.of_dist_eq fun x y => by rw [dist_sub_right, (h1 t).dist_eq]
  · exact h2.sub (h2.comp (continuous_fst.prodMk continuous_const))
  · funext x
    simp [h3]
  · simp only [h4]
end Three
section Paths
open MeasureTheory
theorem IsPath.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E ≃ᵢ E}
    {A : ℝ → E → E} (h : IsPath g A) :
    IsPath g.symm (fun t x => A (1 - t) (g.symm (x + g 0))) := by
  refine ⟨fun t => ?_, fun t => ?_, ?_, ?_, fun x => ?_⟩
  · exact Isometry.of_dist_eq fun x y => by
      rw [(h.1 _).dist_eq, g.symm.dist_eq, dist_add_right]
  · change A (1 - t) (g.symm (0 + g 0)) = 0
    rw [zero_add, g.symm_apply_apply, h.2.1]
  · exact h.2.2.1.comp ((continuous_const.sub continuous_fst).prodMk
      (g.symm.continuous.comp (continuous_snd.add continuous_const)))
  · funext x
    change A (1 - 0) (g.symm (x + g 0)) = x
    rw [sub_zero, h.2.2.2.2, g.apply_symm_apply, add_sub_cancel_right]
  · change A (1 - 1) (g.symm (x + g 0)) = g.symm x - g.symm 0
    have h1 := iso_sub g.symm x (g 0)
    rw [g.symm_apply_apply, sub_zero] at h1
    rw [sub_self, h.2.2.2.1, ← h1]
    rfl
theorem isPath_add {E : Type*} [NormedAddCommGroup E] (v : E) :
    IsPath (IsometryEquiv.addRight v) (fun _ x => x) := by
  refine ⟨fun _ => isometry_id, fun _ => rfl, continuous_snd, rfl, fun x => ?_⟩
  change x = (x + v) - (0 + v)
  abel
def RelP {E : Type*} [NormedAddCommGroup E] (X Y : Set E) : Prop :=
  ∃ G : Set (E ≃ᵢ E), G.Finite ∧ (∀ g ∈ G, ∃ A, IsPath g A) ∧ RelG G X Y
theorem RelP.symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y : Set E}
    (h : RelP X Y) : RelP Y X := by
  obtain ⟨G, hG, hp, h⟩ := h
  refine ⟨_, hG.image _, ?_, h.symm⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨A, hA⟩ := hp g hg
  exact ⟨_, hA.symm⟩
theorem RelP.trans {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X Y Z : Set E}
    (h : RelP X Y) (h' : RelP Y Z) : RelP X Z := by
  obtain ⟨G, hG, hp, h⟩ := h
  obtain ⟨H, hH, hq, h'⟩ := h'
  refine ⟨_, hG.image2 _ hH, ?_, h.trans h'⟩
  rintro _ ⟨g, hg, k, hk, rfl⟩
  obtain ⟨A, hA⟩ := hp g hg
  obtain ⟨A', hA'⟩ := hq k hk
  exact ⟨_, hA.comp hA'⟩
theorem RelP.add {E : Type*} [NormedAddCommGroup E] {X Y : Set E} (v : E)
    (h : ∀ x, x ∈ X ↔ x + v ∈ Y) : RelP X Y := by
  refine ⟨{IsometryEquiv.addRight v}, Set.finite_singleton _, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨_, isPath_add v⟩
  · refine RelG.of_bijOn (f := fun x => x + v) ⟨fun x hx => (h x).1 hx, ?_, ?_⟩
      fun x _ => ⟨_, rfl, rfl⟩
    · exact (add_left_injective v).injOn
    · intro y hy
      refine ⟨y - v, (h _).2 ?_, sub_add_cancel y v⟩
      rwa [sub_add_cancel]
theorem exists_iso {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → E} (hf : Isometry f) : ∃ e : E ≃ᵢ E, ∀ x, e x = f x := by
  let L := hf.affineIsometryOfStrictConvexSpace
  let e := L.linearIsometry.toLinearIsometryEquiv rfl
  refine ⟨e.toIsometryEquiv.trans (IsometryEquiv.addRight (f 0)), fun x => ?_⟩
  have h : f (x + 0) = L.linearIsometry x + f 0 := L.map_vadd 0 x
  rw [add_zero] at h
  exact h.symm
theorem RelP.of_pieces {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {P : Fin n → Set E} {g : Fin n → E → E}
    (hP : Pairwise fun i j => Disjoint (P i) (P j))
    (hg : ∀ i, ∃ γ : ℝ → E → E, (∀ t, Isometry (γ t)) ∧
      Continuous (fun p : ℝ × E => γ p.1 p.2) ∧ γ 0 = id ∧ γ 1 = g i)
    (hd : Pairwise fun i j => Disjoint (g i '' P i) (g j '' P j)) :
    RelP (⋃ i, P i) (⋃ i, g i '' P i) := by
  classical
  have hiso : ∀ i, ∃ e : E ≃ᵢ E, ∀ x, e x = g i x := by
    intro i
    obtain ⟨γ, h1, -, -, h4⟩ := hg i
    exact exists_iso (h4 ▸ h1 1)
  choose e he using hiso
  have hpath : ∀ i, ∃ A, IsPath (e i) A := by
    intro i
    obtain ⟨A, hA⟩ := isPath_of_movable (hg i)
    refine ⟨A, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, fun x => ?_⟩
    rw [he, he]
    exact hA.2.2.2.2 x
  refine ⟨Set.range e, Set.finite_range e, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hpath i
  let φ : E → E := fun x => if h : ∃ i, x ∈ P i then g h.choose x else x
  have hφ : ∀ i, ∀ x ∈ P i, φ x = g i x := by
    intro i x hx
    have h : ∃ i, x ∈ P i := ⟨i, hx⟩
    have h1 : h.choose = i := by
      by_contra hne
      exact Set.disjoint_left.1 (hP hne) h.choose_spec hx
    have h2 : φ x = g h.choose x := dif_pos h
    rw [h2, h1]
  apply RelG.of_bijOn (f := φ)
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      rw [hφ i x hi]
      exact Set.mem_iUnion.2 ⟨i, x, hi, rfl⟩
    · intro x hx y hy hxy
      obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hy
      rw [hφ i x hi, hφ j y hj] at hxy
      by_cases hij : i = j
      · subst hij
        rw [← he, ← he] at hxy
        exact (e i).injective hxy
      · exact (Set.disjoint_left.1 (hd hij) ⟨x, hi, rfl⟩ ⟨y, hj, hxy.symm⟩).elim
    · intro y hy
      obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 hy
      exact ⟨x, Set.mem_iUnion.2 ⟨i, hx⟩, hφ i x hx⟩
  · intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact ⟨e i, ⟨i, rfl⟩, by rw [hφ i x hi, he]⟩
def low (σ c : ℝ) (M : Set R3) : Set R3 := {x | x ∈ M ∧ (x 2 < 0 ∨ (x 2 = 0 ∧ σ * x 0 < σ * c))}
end Paths
section Flat
open MeasureTheory
end Flat
section Input
end Input
end Half
namespace Wd
open Set
noncomputable def Nx {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e y : F) : ℝ :=
  ‖y‖ ^ 2 - inner ℝ y e ^ 2
def Good {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e z : F) (L Lu Lv : ℝ) (g : F → F) (S : Set F) : Prop :=
  ∃ (O : Set F) (lo hi σ σ' η : ℝ) (A : ℝ → F → F), IsOpen O ∧ O.Nonempty ∧ O ⊆ S ∧ 0 ≤ lo ∧ lo < hi ∧ 0 < η ∧
    (σ = 1 ∨ σ = -1) ∧ (σ' = 1 ∨ σ' = -1) ∧ Half.IsPath g A ∧
    (∀ a b : ℝ, (g (a • e + b • z) - g 0 = a • e + b • z ∨ g (a • e + b • z) - g 0 = -(a • e + b • z)) → a = 0 ∧ b = 0) ∧
    ∀ y ∈ O, ∀ r ∈ Ioo lo hi, Nx e y < r ^ 2 ∧ Nx e (g y) < r ^ 2 ∧
      ∀ D D' : ℝ, D = inner ℝ y e + σ * Real.sqrt (r ^ 2 - Nx e y) → D' = inner ℝ (g y) e + σ' * Real.sqrt (r ^ 2 - Nx e (g y)) →
        0 < D ∧ D < Lu ∧ 0 < D' ∧ D' < Lv ∧ 3 * D + D' < 4 * L ∧ D + 3 * D' < 4 * L ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ S, inner ℝ z (A t (s - y)) ≤ r - η
def WData {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e z : F) (L Lu Lv : ℝ) (U V : Set F) : Prop :=
  ∃ (n : ℕ) (g : Fin n → (F ≃ᵢ F)) (S : Fin n → Set F) (Λ : Set F), Λ.Countable ∧ (∀ v ∈ Λ, v = 0 ∨ inner ℝ z v ≠ 0) ∧
    (∀ i, S i ⊆ U ∧ ∀ x ∈ S i, g i x ∈ V) ∧ (∀ i, Good e z L Lu Lv (g i) (S i)) ∧
    ∀ C ⊆ U, ∀ C' ⊆ V, (∀ c ∈ C, ∀ c' ∈ C, c - c' ∈ Λ → c = c') → (∀ c ∈ C', ∀ c' ∈ C', c - c' ∈ Λ → c = c') →
      ∃ (f : (U \ C : Set F) ≃ (V \ C' : Set F)) (κ : (U \ C : Set F) → Fin n),
        ∀ x : (U \ C : Set F), (x : F) ∈ S (κ x) ∧ (f x : F) = g (κ x) x
noncomputable def fn {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e z : F) (lam : ℝ) (g : F → F) (k : Fin 4) (p : F) : ℝ :=
  match k with
  | 0 => inner ℝ p e + lam * inner ℝ p z
  | 1 => inner ℝ p e + 2 * lam * inner ℝ p z
  | 2 => inner ℝ (g p) e + lam * inner ℝ (g p) z
  | 3 => inner ℝ (g p) e + 2 * lam * inner ℝ (g p) z
noncomputable def hh {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (z : F) (g : F → F) (k : Fin 4) (p : F) : ℝ :=
  match k with
  | 0 => inner ℝ p z
  | 1 => 2 * inner ℝ p z
  | 2 => inner ℝ (g p) z
  | 3 => 2 * inner ℝ (g p) z
end Wd
namespace Half
open MeasureTheory Pointwise
theorem deg_null2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {U W : Set E}
    (hU : Convex ℝ U) (hUi : (interior U).Nonempty) (hW : Convex ℝ W) (hWi : (interior W).Nonempty) :
    μ {a | {x ∈ U | x + a ∈ W}.Nonempty ∧ ¬ (interior {x ∈ U | x + a ∈ W}).Nonempty} = 0 := by
  have hconv : Convex ℝ (W - interior U) := hW.sub hU.interior
  refine measure_mono_null ?_ (hconv.addHaar_frontier μ)
  rintro a ⟨⟨x, hx, hxa⟩, hno⟩
  have hopen : IsOpen (W - interior U) := isOpen_interior.sub_left
  rw [frontier, hopen.interior_eq]
  constructor
  · have hx' : x ∈ closure (interior U) := by
      rw [hU.closure_interior_eq_closure_of_nonempty_interior hUi]
      exact subset_closure hx
    have h := map_mem_closure (f := fun u => (x + a) - u) (t := W - interior U)
      (continuous_const.sub continuous_id) hx' (fun u hu => Set.sub_mem_sub hxa hu)
    simpa using h
  · rintro ⟨y, hy, u, hu, hya⟩
    have hya' : y - u = a := hya
    have hy' : y ∈ closure (interior W) := by
      rw [hW.closure_interior_eq_closure_of_nonempty_interior hWi]
      exact subset_closure hy
    have hc : Continuous fun v : E => v - a := by fun_prop
    have hc' : Continuous fun v : E => v + a := by fun_prop
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hy' _ (isOpen_interior.preimage hc)
      (show y - a ∈ interior U by rwa [← hya', sub_sub_cancel])
    refine hno ⟨w - a, interior_maximal ?_ (isOpen_interior.inter (isOpen_interior.preimage hc'))
      ⟨hw1, show w - a + a ∈ interior W by rwa [sub_add_cancel]⟩⟩
    rintro v ⟨h1, h2⟩
    exact ⟨interior_subset h1, interior_subset h2⟩
theorem absorb3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {U : Set E} (hb : Bornology.IsBounded U)
    (hi : (interior U).Nonempty) {B : Set E} (hB : μ B = 0) {z : E} (hz : z ≠ 0) {D : Set E} (hD : D.Finite) :
    ∃ F Λ : Set E, F.Finite ∧ Λ.Countable ∧ (∀ u ∈ F, ∀ v ∈ F, u - v = 0 ∨ u - v ∉ B) ∧
      (∀ v ∈ Λ, v = 0 ∨ inner ℝ z v ≠ 0) ∧
      (∀ C ⊆ U, (∀ c ∈ C, ∀ c' ∈ C, c - c' ∈ Λ → c = c') →
        RelG ((fun a : E => IsometryEquiv.addRight a) '' F) U (U \ C)) ∧
      RelG ((fun a : E => IsometryEquiv.addRight a) '' F) U ((U \ {x | inner ℝ z x = 0}) \ D) := by
  have hK : μ {x : E | inner ℝ z x = 0} = 0 := by
    have h : {x : E | inner ℝ z x = 0} = ((Submodule.span ℝ {z})ᗮ : Submodule ℝ E) := by
      ext x
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.symm
    rw [h]
    refine Measure.addHaar_submodule μ _ fun ht => hz ?_
    have h1 : z ∈ (Submodule.span ℝ {z})ᗮ := ht ▸ Submodule.mem_top
    exact inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1)
  have hB' : μ (B ∪ ({x : E | inner ℝ z x = 0} ∪ ((⋃ d ∈ D, (fun x => x + d) ⁻¹' {x : E | inner ℝ z x = 0}) ∪
      ⋃ d ∈ D, (fun x => x + -d) ⁻¹' {x : E | inner ℝ z x = 0}))) = 0 :=
    measure_union_null hB (measure_union_null hK (measure_union_null
      ((measure_biUnion_null_iff hD.countable).2 fun d _ => null_add μ hK d)
      ((measure_biUnion_null_iff hD.countable).2 fun d _ => null_add μ hK (-d))))
  obtain ⟨F, Λ, hF, hΛ, -, hFB, hΛB, hDΛ, habs⟩ := absorb_avoid2 μ hb hi hB' hD
  refine ⟨F, Λ, hF, hΛ, fun u hu v hv => (hFB u hu v hv).imp_right fun h h' => h (Or.inl h'),
    fun v hv => (hΛB v hv).imp_right fun h h' => h (Or.inr (Or.inl h')), habs, ?_⟩
  have hs : (U \ {x | inner ℝ z x = 0}) \ D = U \ (U ∩ ({x | inner ℝ z x = 0} ∪ D)) := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
    tauto
  rw [hs]
  refine habs _ Set.inter_subset_left ?_
  rintro c ⟨-, hc⟩ c' ⟨-, hc'⟩ hm
  rcases hΛB _ hm with h0 | h0
  · exact sub_eq_zero.1 h0
  · rcases hc with hc | hc <;> rcases hc' with hc' | hc'
    · refine (h0 (Or.inr (Or.inl ?_))).elim
      change inner ℝ z (c - c') = 0
      rw [inner_sub_right, show inner ℝ z c = 0 from hc, show inner ℝ z c' = 0 from hc', sub_zero]
    · refine (h0 (Or.inr (Or.inr (Or.inl (Set.mem_iUnion₂.2 ⟨c', hc', ?_⟩))))).elim
      change inner ℝ z (c - c' + c') = 0
      rwa [sub_add_cancel]
    · refine (h0 (Or.inr (Or.inr (Or.inr (Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩))))).elim
      change inner ℝ z (c - c' + -c) = 0
      rw [show c - c' + -c = -c' by abel, inner_neg_right, show inner ℝ z c' = 0 from hc', neg_zero]
    · exact hDΛ c hc c' hc' hm
theorem generic_pieces2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {ι κ : Type*} [Finite ι] [Finite κ] [Nonempty ι] [Nonempty κ] {U : ι → Set E} {V : κ → Set E}
    (hU : ∀ i, Convex ℝ (U i)) (hUi : ∀ i, (interior (U i)).Nonempty) (hUb : ∀ i, Bornology.IsBounded (U i))
    (hV : ∀ j, Convex ℝ (V j)) (hVi : ∀ j, (interior (V j)).Nonempty) (hVb : ∀ j, Bornology.IsBounded (V j))
    {G : Set (E ≃ᵢ E)} (hG : G.Finite) {z : E} (hz : z ≠ 0)
    (h : RelG G ((⋃ i, U i) \ {x | inner ℝ z x = 0}) ((⋃ j, V j) \ {x | inner ℝ z x = 0}))
    (hdeg : ∀ g ∈ G, ∀ i j, ∀ x ∈ U i, inner ℝ z x ≠ 0 → g x ∈ V j → inner ℝ z (g x) ≠ 0 →
      (∃ x' ∈ U i, x' ≠ x ∧ inner ℝ z x' ≠ 0 ∧ g x' ∈ V j ∧ inner ℝ z (g x') ≠ 0) →
      (interior {y ∈ U i | g y ∈ V j}).Nonempty) :
    ∃ (G' : Set (E ≃ᵢ E)) (Λ : Set E), G'.Finite ∧ Λ.Countable ∧ (∀ v ∈ Λ, v = 0 ∨ inner ℝ z v ≠ 0) ∧
      (∀ g' ∈ G', ∃ g ∈ G, ∃ a b : E, ∀ x, g' x = g (x + a) + b) ∧
      ∀ C ⊆ ⋃ i, U i, ∀ C' ⊆ ⋃ j, V j, (∀ c ∈ C, ∀ c' ∈ C, c - c' ∈ Λ → c = c') →
        (∀ c ∈ C', ∀ c' ∈ C', c - c' ∈ Λ → c = c') →
        ∃ f : ((⋃ i, U i) \ C : Set E) ≃ ((⋃ j, V j) \ C' : Set E),
          ∀ x : ((⋃ i, U i) \ C : Set E), ∃ g' ∈ G', ∃ i j, (x : E) ∈ U i ∧ (f x : E) = g' x ∧ g' x ∈ V j ∧
            (interior {y ∈ U i | g' y ∈ V j}).Nonempty := by
  classical
  let S : (E ≃ᵢ E) → ι → κ → Set E := fun g i j =>
    {y | y ∈ U i ∧ inner ℝ z y ≠ 0 ∧ g y ∈ V j ∧ inner ℝ z (g y) ≠ 0}
  let Z : Set E := ⋃ g ∈ G, ⋃ i, ⋃ j, {x | x ∈ S g i j ∧ (S g i j).Subsingleton}
  have hZf : Z.Finite := by
    refine hG.biUnion fun g _ => Set.finite_iUnion fun i => Set.finite_iUnion fun j => ?_
    by_cases hs : (S g i j).Subsingleton
    · exact hs.finite.subset fun x hx => hx.1
    · exact Set.finite_empty.subset fun x hx => hs hx.2
  have hZU : Z ⊆ (⋃ i, U i) \ {x | inner ℝ z x = 0} := by
    intro x hx
    simp only [Z, Set.mem_iUnion] at hx
    obtain ⟨g, -, i, j, hx, -⟩ := hx
    exact ⟨Set.mem_iUnion.2 ⟨i, hx.1⟩, hx.2.1⟩
  have hnotZ : ∀ g ∈ G, ∀ i j x, x ∉ Z → x ∈ S g i j → (interior {y ∈ U i | g y ∈ V j}).Nonempty := by
    intro g hg i j x hxZ h1
    have hs : ¬ (S g i j).Subsingleton := fun hs => hxZ (by
      simp only [Z, Set.mem_iUnion]
      exact ⟨g, hg, i, j, h1, hs⟩)
    obtain ⟨x', hx', hne⟩ := (Set.not_subsingleton_iff.1 hs).exists_ne x
    exact hdeg g hg i j x h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 ⟨x', hx'.1, hne, hx'.2⟩
  obtain ⟨Z', -, hZ'f, e', he'⟩ := h.restrict hZU hZf
  have hUb' : Bornology.IsBounded (⋃ i, U i) := Bornology.isBounded_iUnion.2 hUb
  have hVb' : Bornology.IsBounded (⋃ j, V j) := Bornology.isBounded_iUnion.2 hVb
  have hUi' : (interior (⋃ i, U i)).Nonempty :=
    (hUi (Classical.arbitrary ι)).mono (interior_mono (Set.subset_iUnion U _))
  have hVi' : (interior (⋃ j, V j)).Nonempty :=
    (hVi (Classical.arbitrary κ)).mono (interior_mono (Set.subset_iUnion V _))
  have hpre : ∀ (g : E ≃ᵢ E) (W : Set E), (interior W).Nonempty → (interior (g ⁻¹' W)).Nonempty := fun g W hW => by
    have h1 := g.toHomeomorph.preimage_interior W
    have h2 : (g ⁻¹' interior W).Nonempty := hW.preimage g.surjective
    exact h1 ▸ h2
  let B : Set E := ⋃ g ∈ G, ⋃ i, ⋃ j, {a | {x ∈ U i | x + a ∈ g ⁻¹' V j}.Nonempty ∧
    ¬ (interior {x ∈ U i | x + a ∈ g ⁻¹' V j}).Nonempty}
  have hB : μ B = 0 :=
    (measure_biUnion_null_iff hG.countable).2 fun g _ => measure_iUnion_null fun i =>
      measure_iUnion_null fun j => deg_null2 μ (hU i) (hUi i) (convex_pre g (hV j)) (hpre g _ (hVi j))
  obtain ⟨F, Λ, hF, hΛ, hFB, hΛz, habs, e2, he2⟩ := absorb3 μ hUb' hUi' hB hz hZf
  let h' : (E ≃ᵢ E) → E → (E ≃ᵢ E) := fun g a => ((IsometryEquiv.addRight a).trans g).symm
  let B2 : Set E := ⋃ q ∈ G ×ˢ (F ×ˢ F), ⋃ i, ⋃ j,
    {b | {y ∈ h' q.1 (q.2.2 - q.2.1) ⁻¹' U i | y + b ∈ V j}.Nonempty ∧
      ¬ (interior {y ∈ h' q.1 (q.2.2 - q.2.1) ⁻¹' U i | y + b ∈ V j}).Nonempty}
  have hB2 : μ B2 = 0 :=
    (measure_biUnion_null_iff (hG.prod (hF.prod hF)).countable).2 fun q _ =>
      measure_iUnion_null fun i => measure_iUnion_null fun j =>
        deg_null2 μ (convex_pre _ (hU i)) (hpre _ _ (hUi i)) (hV j) (hVi j)
  obtain ⟨F', Λ', hF', hΛ', hFB', hΛz', habs', l2, hl2⟩ := absorb3 μ hVb' hVi' hB2 hz hZ'f
  refine ⟨(fun q : (E ≃ᵢ E) × (E × E) × (E × E) =>
      shiftIso q.1 (q.2.1.2 - q.2.1.1) (q.2.2.1 - q.2.2.2)) '' (G ×ˢ ((F ×ˢ F) ×ˢ (F' ×ˢ F'))),
    Λ ∪ Λ', (hG.prod ((hF.prod hF).prod (hF'.prod hF'))).image _, hΛ.union hΛ',
    fun v hv => hv.elim (hΛz v) (hΛz' v), ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨q.1, hq.1, _, _, fun x => rfl⟩
  intro C hC C' hC' hc1 hc2
  obtain ⟨e1, he1⟩ := habs C hC fun c hc c' hc' hm => hc1 c hc c' hc' (Or.inl hm)
  obtain ⟨l1, hl1⟩ := habs' C' hC' fun c hc c' hc' hm => hc2 c hc c' hc' (Or.inr hm)
  refine ⟨(e1.symm.trans e2).trans (e'.trans (l2.symm.trans l1)), fun x => ?_⟩
  obtain ⟨_, ⟨u1, hu1, rfl⟩, p1⟩ := he1 (e1.symm x)
  obtain ⟨_, ⟨u2, hu2, rfl⟩, p2⟩ := he2 (e1.symm x)
  obtain ⟨g, hg, p3⟩ := he' (e2 (e1.symm x))
  obtain ⟨_, ⟨v2, hv2, rfl⟩, p4⟩ := hl2 (l2.symm (e' (e2 (e1.symm x))))
  obtain ⟨_, ⟨v1, hv1, rfl⟩, p5⟩ := hl1 (l2.symm (e' (e2 (e1.symm x))))
  rw [Equiv.apply_symm_apply] at p1 p4
  have hfx : (((e1.symm.trans e2).trans (e'.trans (l2.symm.trans l1))) x : E) =
      l1 (l2.symm (e' (e2 (e1.symm x)))) := rfl
  have hx2 := (e2 (e1.symm x)).2
  have hy2 : inner ℝ z (e' (e2 (e1.symm x)) : E) ≠ 0 := (e' (e2 (e1.symm x))).2.1.2
  have hfm := (((e1.symm.trans e2).trans (e'.trans (l2.symm.trans l1))) x).2.1
  have q1 : (x : E) = (e1.symm x : E) + u1 := p1
  have q2 : (e2 (e1.symm x) : E) = (e1.symm x : E) + u2 := p2
  have q4 : (e' (e2 (e1.symm x)) : E) = (l2.symm (e' (e2 (e1.symm x))) : E) + v2 := p4
  have q5 : (l1 (l2.symm (e' (e2 (e1.symm x)))) : E) =
    (l2.symm (e' (e2 (e1.symm x))) : E) + v1 := p5
  have r2 : (e2 (e1.symm x) : E) = (x : E) + (u2 - u1) := by
    rw [q2, q1]
    abel
  have r5 : (((e1.symm.trans e2).trans (e'.trans (l2.symm.trans l1))) x : E) =
      g ((x : E) + (u2 - u1)) + (v1 - v2) := by
    rw [hfx, q5, ← r2, ← p3, q4]
    abel
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 x.2.1
  obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hfm
  have hj' : g ((x : E) + (u2 - u1)) + (v1 - v2) ∈ V j := r5 ▸ hj
  refine ⟨_, ⟨(g, (u1, u2), (v1, v2)), ⟨hg, ⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, rfl⟩, i, j, hi, r5, hj', ?_⟩
  change (interior {y ∈ U i | g (y + (u2 - u1)) + (v1 - v2) ∈ V j}).Nonempty
  rw [p3, r2] at hy2
  rw [r2] at hx2
  clear hfx hfm hj r5 q5 q4 p5 p4 p3 q2 p2 q1 p1 r2
  generalize hb : v1 - v2 = b at *
  rcases hFB' v1 hv1 v2 hv2 with hb0 | hbB
  · rw [hb] at hb0
    subst hb0
    simp only [add_zero] at hj' ⊢
    rcases hFB u2 hu2 u1 hu1 with ha0 | haB
    · rw [ha0] at hx2 hj' hy2 ⊢
      simp only [add_zero] at hx2 hj' hy2 ⊢
      exact hnotZ g hg i j x hx2.2 ⟨hi, hx2.1.2, hj', hy2⟩
    · by_contra hno
      apply haB
      simp only [B, Set.mem_iUnion]
      exact ⟨g, hg, i, j, ⟨x, hi, hj'⟩, hno⟩
  · rw [hb] at hbB
    by_contra hno
    apply hbB
    simp only [B2, Set.mem_iUnion]
    have hap : ∀ y, h' g (u2 - u1) (g (y + (u2 - u1))) = y := fun y =>
      ((IsometryEquiv.addRight (u2 - u1)).trans g).symm_apply_apply y
    refine ⟨(g, (u1, u2)), ⟨hg, hu1, hu2⟩, i, j, ⟨g ((x : E) + (u2 - u1)), ?_, hj'⟩, fun hin => hno ?_⟩
    · change h' g (u2 - u1) (g ((x : E) + (u2 - u1))) ∈ U i
      rwa [hap]
    · refine (hpre ((IsometryEquiv.addRight (u2 - u1)).trans g) _ hin).mono (interior_mono ?_)
      rintro y ⟨hy, hy1⟩
      refine ⟨?_, hy1⟩
      have hy' : h' g (u2 - u1) (g (y + (u2 - u1))) ∈ U i := hy
      rwa [hap] at hy'
end Half
namespace BT
open Set Pointwise
theorem movable_sc {δ : ℝ} (hδ : δ ≠ 0) {f : E3 → E3} (hf : Movable f) :
    Movable (fun x => δ • f (δ⁻¹ • x)) := by
  obtain ⟨γ, h1, h2, h3, h4⟩ := hf
  refine ⟨fun t x => δ • γ t (δ⁻¹ • x), fun t => Isometry.of_dist_eq fun x y => ?_, ?_, ?_, ?_⟩
  · rw [dist_smul₀, (h1 t).dist_eq, dist_smul₀, norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hδ)]
  · exact (h2.comp (continuous_fst.prodMk (continuous_snd.const_smul δ⁻¹))).const_smul δ
  · funext x
    simp [h3, smul_inv_smul₀ hδ]
  · funext x
    simp only [h4]
noncomputable def sc (δ : ℝ) (hδ : δ ≠ 0) (g : E3 ≃ᵢ E3) : E3 ≃ᵢ E3 where
  toFun x := δ • g (δ⁻¹ • x)
  invFun x := δ • g.symm (δ⁻¹ • x)
  left_inv x := by simp [inv_smul_smul₀ hδ, smul_inv_smul₀ hδ]
  right_inv x := by simp [inv_smul_smul₀ hδ, smul_inv_smul₀ hδ]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_smul₀, g.dist_eq, dist_smul₀, norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hδ)]
theorem sc_mem {δ : ℝ} (hδ : δ ≠ 0) {g : E3 ≃ᵢ E3} (hg : g ∈ Mov) : sc δ hδ g ∈ Mov :=
  ⟨movable_sc hδ hg.1, movable_sc hδ hg.2⟩
theorem ball_two' {δ : ℝ} (hδ : 0 < δ) (v w : E3) :
    Equidecomposable Mov (Metric.closedBall (0 : E3) δ) (Metric.closedBall v δ ∪ Metric.closedBall w δ) := by
  have hb : ∀ u : E3, (fun x => δ • x) '' Metric.closedBall (δ⁻¹ • u) 1 = Metric.closedBall u δ := fun u => by
    rw [image_smul, smul_closedBall' hδ.ne', smul_inv_smul₀ hδ.ne', Real.norm_of_nonneg hδ.le, mul_one]
  have h := (ball_two (δ⁻¹ • v) (δ⁻¹ • w)).image (H := Mov)
    (fun g : Mov => (⟨sc δ hδ.ne' g.1, sc_mem hδ.ne' g.2⟩ : Mov)) (fun x : E3 => δ • x)
    (smul_right_injective _ hδ.ne') (fun g x => by
      change δ • g.1 x = δ • g.1 (δ⁻¹ • δ • x)
      rw [inv_smul_smul₀ hδ.ne'])
  have h0 := hb 0
  rw [smul_zero] at h0
  rwa [image_union, hb, hb, ball3, h0] at h
theorem ball_one' {δ : ℝ} (hδ : 0 < δ) (v : E3) :
    Equidecomposable Mov (Metric.closedBall (0 : E3) δ) (Metric.closedBall v δ) := by
  simpa only [union_self] using ball_two' hδ v v
theorem fin_balls {δ : ℝ} (hδ : 0 < δ) (T : Finset E3) :
    ∃ B ⊆ Metric.closedBall (0 : E3) δ, Equidecomposable Mov (⋃ v ∈ T, Metric.closedBall v δ) B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, empty_subset _, by simpa using Equidecomposable.refl (G := Mov) (∅ : Set E3)⟩
  | insert a T ha ih =>
    obtain ⟨B, hB, h⟩ := ih
    obtain ⟨w, hd⟩ : ∃ w : E3, Disjoint (Metric.closedBall a δ) (Metric.closedBall w δ) := by
      refine ⟨a + EuclideanSpace.single 0 (3 * δ), Metric.closedBall_disjoint_closedBall ?_⟩
      rw [dist_self_add_right, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      linarith
    obtain ⟨B1, hB1, h1⟩ := h.lower (A₀ := (⋃ v ∈ T, Metric.closedBall v δ) \ Metric.closedBall a δ)
      (fun x hx => hx.1)
    obtain ⟨B2, hB2, h2⟩ := (ball_one' hδ w).lower (hB1.trans hB)
    have e := (Equidecomposable.refl (G := Mov) (Metric.closedBall a δ)).union (h1.trans h2)
      disjoint_sdiff_right (hd.mono_right hB2)
    obtain ⟨B3, hB3, h3⟩ := (ball_two' hδ a w).symm.lower (union_subset_union_right _ hB2)
    refine ⟨B3, hB3, ?_⟩
    rw [Finset.set_biUnion_insert, ← union_sdiff_self]
    exact e.trans h3
theorem embed {X Y : Set E3} (hX : Bornology.IsBounded X) (hY : (interior Y).Nonempty) :
    ∃ B ⊆ Y, Equidecomposable Mov X B := by
  obtain ⟨y, hy⟩ := hY
  obtain ⟨δ, hδ, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hy)
  obtain ⟨T, -, hT⟩ := hX.isCompact_closure.elim_nhds_subcover (fun x => Metric.closedBall x δ)
    (fun x _ => Metric.closedBall_mem_nhds x hδ)
  obtain ⟨B, hB, e⟩ := fin_balls hδ T
  obtain ⟨B1, hB1, e1⟩ := e.lower (subset_closure.trans hT)
  obtain ⟨B2, hB2, e2⟩ := (ball_one' hδ y).lower (hB1.trans hB)
  exact ⟨B2, hB2.trans h, e1.trans e2⟩
theorem strong {X Y : Set E3} (hX : Bornology.IsBounded X) (hXi : (interior X).Nonempty)
    (hY : Bornology.IsBounded Y) (hYi : (interior Y).Nonempty) : Equidecomposable Mov X Y := by
  obtain ⟨B, hB, e⟩ := embed hX hYi
  obtain ⟨A, hA, e'⟩ := embed hY hXi
  obtain ⟨A', hA', e''⟩ := e.lower hA
  exact e.trans ((e'.trans e'').squeeze hA' hB).symm
end BT
namespace Half
theorem relP_strong {X Y : Set R3} (hX : Bornology.IsBounded X) (hXi : (interior X).Nonempty)
    (hY : Bornology.IsBounded Y) (hYi : (interior Y).Nonempty) : RelP X Y := by
  obtain ⟨k, P, g, h1, h2, h3, h4⟩ := BT.strong hX hXi hY hYi
  have h := RelP.of_pieces (P := P) (g := fun i x => (g i).1 x) (fun i j hij => h1 hij)
    (fun i => (g i).2.1) (fun i j hij => h3 hij)
  rw [h2] at h
  have h5 : (⋃ i, (fun x => (g i).1 x) '' P i) = Y := h4
  rwa [h5] at h
end Half
namespace Half
open Real in
theorem trig_nv {u u' v v' : Fin 3 → ℝ} (h1 : u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1)
    (h2 : u 0 * u' 0 + u 1 * u' 1 + u 2 * u' 2 = 0)
    (h : ∀ a b c : ℝ, cos b * (v 0 * u 0 - v' 0 * u' 0) - sin b * cos c * (v 0 * u 1 - v' 0 * u' 1)
      + sin b * sin c * (v 0 * u 2 - v' 0 * u' 2) + cos a * sin b * (v 1 * u 0 - v' 1 * u' 0)
      + (cos a * cos b * cos c - sin a * sin c) * (v 1 * u 1 - v' 1 * u' 1)
      - (cos a * cos b * sin c + sin a * cos c) * (v 1 * u 2 - v' 1 * u' 2)
      + sin a * sin b * (v 2 * u 0 - v' 2 * u' 0)
      + (sin a * cos b * cos c + cos a * sin c) * (v 2 * u 1 - v' 2 * u' 1)
      + (cos a * cos c - sin a * cos b * sin c) * (v 2 * u 2 - v' 2 * u' 2) = 0) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  have e1 := h 0 0 0
  have e2 := h π 0 0
  have e3 := h 0 π 0
  have e4 := h 0 (π / 2) 0
  have e5 := h π (π / 2) 0
  have e6 := h 0 (π / 2) (π / 2)
  have e7 := h π (π / 2) (π / 2)
  have e8 := h (π / 2) (π / 2) 0
  have e9 := h (π / 2) (π / 2) π
  clear h
  simp only [cos_zero, sin_zero, cos_pi, sin_pi, cos_pi_div_two, sin_pi_div_two] at *
  have c00 : v 0 * u 0 - v' 0 * u' 0 = 0 := by linarith
  have c11 : v 1 * u 1 - v' 1 * u' 1 = 0 := by linarith
  have c22 : v 2 * u 2 - v' 2 * u' 2 = 0 := by linarith
  have c01 : v 0 * u 1 - v' 0 * u' 1 = 0 := by linarith
  have c10 : v 1 * u 0 - v' 1 * u' 0 = 0 := by linarith
  have c02 : v 0 * u 2 - v' 0 * u' 2 = 0 := by linarith
  have c21 : v 2 * u 1 - v' 2 * u' 1 = 0 := by linarith
  have c12 : v 1 * u 2 - v' 1 * u' 2 = 0 := by linarith
  have c20 : v 2 * u 0 - v' 2 * u' 0 = 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · linear_combination u 0 * c00 + u 1 * c01 + u 2 * c02 - v 0 * h1 + v' 0 * h2
  · linear_combination u 0 * c10 + u 1 * c11 + u 2 * c12 - v 1 * h1 + v' 1 * h2
  · linear_combination u 0 * c20 + u 1 * c21 + u 2 * c22 - v 2 * h1 + v' 2 * h2
theorem Rx_co (a : ℝ) (x : R3) : (BT.Rx a • x) 0 = x 0 ∧
    (BT.Rx a • x) 1 = Real.cos a * x 1 - Real.sin a * x 2 ∧
    (BT.Rx a • x) 2 = Real.sin a * x 1 + Real.cos a * x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [BT.rotation_smul_apply] <;>
    simp [BT.Rx, BT.RxMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
theorem Rz_co (a : ℝ) (x : R3) : (BT.Rz a • x) 0 = Real.cos a * x 0 - Real.sin a * x 1 ∧
    (BT.Rz a • x) 1 = Real.sin a * x 0 + Real.cos a * x 1 ∧ (BT.Rz a • x) 2 = x 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [BT.rotation_smul_apply] <;>
    simp [BT.Rz, BT.RzMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
theorem in3 (x y : R3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring
theorem rot_avoid {Q : Set (R3 × R3 × R3 × R3)} (hQ : Q.Finite)
    (h : ∀ q ∈ Q, ‖q.1‖ = 1 ∧ inner ℝ q.1 q.2.1 = 0 ∧ q.2.2.1 ≠ 0) :
    ∃ a b c : ℝ, ∀ q ∈ Q, inner ℝ (BT.Rx a • BT.Rz b • BT.Rx c • q.1) q.2.2.1 ≠
      inner ℝ (BT.Rx a • BT.Rz b • BT.Rx c • q.2.1) q.2.2.2 := by
  let F : R3 × R3 × R3 × R3 → ℝ × ℝ × ℝ → ℝ := fun q p =>
    inner ℝ (BT.Rx p.1 • BT.Rz p.2.1 • BT.Rx p.2.2 • q.1) q.2.2.1 -
      inner ℝ (BT.Rx p.1 • BT.Rz p.2.1 • BT.Rx p.2.2 • q.2.1) q.2.2.2
  have hF : ∀ q, ContDiff ℝ ⊤ (F q) := by
    intro q
    simp only [F, in3, Rx_co, Rz_co]
    fun_prop
  have hd : Dense (⋂ q ∈ Q, {p | F q p ≠ 0}) := by
    refine dense_biInter_of_isOpen (fun q _ => isOpen_ne_fun (hF q).continuous continuous_const)
      hQ.countable fun q hq => dense_iff_inter_open.2 ?_
    rintro O hO ⟨p, hp⟩
    by_contra hne
    have h0 : F q =ᶠ[nhds p] 0 := by
      filter_upwards [hO.mem_nhds hp] with x hx
      by_contra h'
      exact hne ⟨x, hx, h'⟩
    have h1 := (contDiff_omega_iff_analyticOnNhd.1 (hF q)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p) h0
    obtain ⟨k1, k2, k3⟩ := h q hq
    have k4 : inner ℝ q.1 q.1 = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, k1, one_pow]
    rw [in3] at k2 k4
    obtain ⟨l0, l1, l2⟩ := trig_nv (v := q.2.2.1) (v' := q.2.2.2) k4 k2 fun a b c => by
      have h2 := h1 (Set.mem_univ (a, b, c))
      simp only [F, in3, Rx_co, Rz_co, Pi.zero_apply] at h2
      linear_combination h2
    refine k3 ?_
    ext i
    fin_cases i
    · exact l0
    · exact l1
    · exact l2
  obtain ⟨⟨a, b, c⟩, hp⟩ := hd.nonempty
  refine ⟨a, b, c, fun q hq => sub_ne_zero.1 ?_⟩
  exact Set.mem_iInter₂.1 hp q hq
theorem nofix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E ≃ₗᵢ[ℝ] E) {e z : E}
    (h : inner ℝ (M z) e ≠ inner ℝ (M e) z) {a b : ℝ}
    (hw : M (a • e + b • z) = a • e + b • z ∨ M (a • e + b • z) = -(a • e + b • z)) : a = 0 ∧ b = 0 := by
  have k : ∀ x, inner ℝ (M (a • e + b • z)) x = inner ℝ (a • e + b • z) (M x) := by
    intro x
    have i := M.inner_map_map (a • e + b • z) x
    rcases hw with hw | hw
    · rw [hw] at i ⊢
      exact i.symm
    · rw [hw] at i ⊢
      rw [inner_neg_left] at *
      linarith
  have k1 := k e
  have k2 := k z
  simp only [map_add, map_smul, inner_add_left, real_inner_smul_left] at k1 k2
  rw [real_inner_comm (M e) e, real_inner_comm (M e) z] at k1
  rw [real_inner_comm (M z) e, real_inner_comm (M z) z] at k2
  have h' := sub_ne_zero.2 h
  constructor
  · refine (mul_eq_zero.1 (?_ : a * (inner ℝ (M z) e - inner ℝ (M e) z) = 0)).resolve_right h'
    linarith
  · refine (mul_eq_zero.1 (?_ : b * (inner ℝ (M z) e - inner ℝ (M e) z) = 0)).resolve_right h'
    linarith
noncomputable def lin (g : R3 ≃ᵢ R3) : R3 ≃ₗᵢ[ℝ] R3 := g.toRealAffineIsometryEquiv.linearIsometryEquiv
theorem lin_sub (g : R3 ≃ᵢ R3) (x y : R3) : g x - g y = lin g (x - y) := by
  have h1 : g ((x - y) + y) = lin g (x - y) + g y := g.toRealAffineIsometryEquiv.map_vadd y (x - y)
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]
theorem rel_generic {e z : R3} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ z e = 0) {X Y : Set R3}
    (hX : RelP X (Metric.closedBall 0 1)) (hY : RelP (Metric.closedBall 0 1) Y) :
    ∃ G : Set (R3 ≃ᵢ R3), G.Finite ∧ (∀ g ∈ G, ∃ A, IsPath g A) ∧
      (∀ g ∈ G, ∀ a b : ℝ, (g (a • e + b • z) - g 0 = a • e + b • z ∨
        g (a • e + b • z) - g 0 = -(a • e + b • z)) → a = 0 ∧ b = 0) ∧ RelG G X Y := by
  obtain ⟨G1, hG1, hp1, h1⟩ := hX
  obtain ⟨G2, hG2, hp2, h2⟩ := hY
  obtain ⟨a, b, c, habc⟩ := rot_avoid
    (Q := (fun p : (R3 ≃ᵢ R3) × (R3 ≃ᵢ R3) =>
      (lin p.1 z, lin p.1 e, (lin p.2).symm e, (lin p.2).symm z)) '' (G1 ×ˢ G2))
    ((hG1.prod hG2).image _) (by
      rintro _ ⟨p, -, rfl⟩
      refine ⟨by simpa using hz, by simpa using hez, fun h0 => ?_⟩
      have h3 : (lin p.2).symm e = 0 := h0
      rw [← (lin p.2).symm.norm_map, h3, norm_zero] at he
      exact zero_ne_one he)
  let ρ : R3 ≃ᵢ R3 := BT.SO3.toIsom (BT.Rx a * BT.Rz b * BT.Rx c)
  have hρ : ∀ x, ρ x = BT.Rx a • BT.Rz b • BT.Rx c • x := fun x => by
    change (BT.Rx a * BT.Rz b * BT.Rx c) • x = _
    rw [mul_smul, mul_smul]
  have hρp : ∃ A, IsPath ρ A := by
    have h3 := isPath_of_movable (BT.Movable.comp' (BT.movable_Rx a)
      (BT.Movable.comp' (BT.movable_Rz b) (BT.movable_Rx c)))
    have h4 : (ρ : R3 → R3) = (fun x : E3 => BT.Rx a • x) ∘ (fun x : E3 => BT.Rz b • x) ∘
      (fun x : E3 => BT.Rx c • x) := funext hρ
    rwa [h4]
  have hρn : ∀ x, ‖ρ x‖ = ‖x‖ := fun x => BT.SO3_norm_smul _ x
  have hB : RelG {ρ} (Metric.closedBall (0 : R3) 1) (Metric.closedBall 0 1) := by
    refine RelG.of_bijOn (f := ρ) ⟨fun x hx => ?_, ρ.injective.injOn, fun y hy => ⟨ρ.symm y, ?_,
      ρ.apply_symm_apply y⟩⟩ fun x _ => ⟨ρ, rfl, rfl⟩
    · rw [mem_closedBall_zero_iff] at hx ⊢
      rwa [hρn]
    · rw [mem_closedBall_zero_iff] at hy ⊢
      rwa [← hρn, ρ.apply_symm_apply]
  refine ⟨_, (hG1.image2 _ (Set.finite_singleton ρ)).image2 _ hG2, ?_, ?_, (h1.trans hB).trans h2⟩
  · rintro _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, k, hk, rfl⟩
    obtain ⟨A, hA⟩ := hp1 g hg
    obtain ⟨A', hA'⟩ := hρp
    obtain ⟨A'', hA''⟩ := hp2 k hk
    exact ⟨_, (hA.comp hA').comp hA''⟩
  · rintro _ ⟨_, ⟨g, hg, _, rfl, rfl⟩, k, hk, rfl⟩ s t hst
    have hM : ∀ x, lin ((g.trans ρ).trans k) x = lin k (ρ (lin g x)) := by
      intro x
      have h3 := lin_sub ((g.trans ρ).trans k) x 0
      have h4 : k (ρ (g x)) - k (ρ (g 0)) = lin k (ρ (g x) - ρ (g 0)) := lin_sub k _ _
      have h5 : ρ (g x) - ρ (g 0) = ρ (lin g x) := by
        rw [show lin g x = g x - g 0 by rw [lin_sub, sub_zero]]
        exact (BT.SO3_smul_sub _ _ _).symm
      rw [sub_zero] at h3
      rw [← h3, ← h5]
      exact h4
    have h6 := habc _ ⟨(g, k), ⟨hg, hk⟩, rfl⟩
    refine nofix (lin ((g.trans ρ).trans k)) ?_ (by simpa only [lin_sub, sub_zero] using hst)
    rw [hM, hM, (lin k).inner_map_eq_flip, (lin k).inner_map_eq_flip, hρ, hρ]
    exact h6
end Half
namespace Wd
open Set Half MeasureTheory
def Bd (c : R3) (P : Prop) (H : Set R3) : Set R3 := {x | ‖x - c‖ ≤ 1 ∧ (x 2 < 0 ∨ (P ∧ x 2 = 0)) ∧ x ∈ H}
theorem Bd_convex (c : R3) (P : Prop) {H : Set R3} (hH : Convex ℝ H) : Convex ℝ (Bd c P H) := by
  have hl : IsLinearMap ℝ fun x : R3 => x 2 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  by_cases hP : P
  · have h : Bd c P H = Metric.closedBall c 1 ∩ ({x : R3 | x 2 ≤ 0} ∩ H) := by
      ext x
      simp only [Bd, hP, true_and, mem_ofPred_eq, mem_inter_iff, mem_closedBall_iff_norm, le_iff_lt_or_eq]
    rw [h]
    exact (convex_closedBall c 1).inter ((convex_halfSpace_le hl 0).inter hH)
  · have h : Bd c P H = Metric.closedBall c 1 ∩ ({x : R3 | x 2 < 0} ∩ H) := by
      ext x
      simp only [Bd, hP, false_and, or_false, mem_ofPred_eq, mem_inter_iff, mem_closedBall_iff_norm]
    rw [h]
    exact (convex_closedBall c 1).inter ((convex_halfSpace_lt hl 0).inter hH)
theorem low_open (c : R3) : IsOpen {x : R3 | ‖x - c‖ < 1 ∧ x 2 < 0} :=
  (isOpen_lt (by fun_prop) (by fun_prop)).and (isOpen_lt (by fun_prop) (by fun_prop))
theorem Bd_low {c p : R3} (P : Prop) {H : Set R3} (h1 : ‖p - c‖ < 1) (h2 : p 2 < 0) (h3 : p ∈ interior H) :
    p ∈ interior (Bd c P H \ {x | inner ℝ (EuclideanSpace.single 2 1 : R3) x = 0}) := by
  refine interior_maximal ?_ ((low_open c).inter isOpen_interior) ⟨⟨h1, h2⟩, h3⟩
  rintro x ⟨⟨a, b⟩, d⟩
  refine ⟨⟨a.le, Or.inl b, interior_subset d⟩, fun h => b.ne ?_⟩
  simpa [EuclideanSpace.inner_single_left] using h
theorem mid_in {c x x' : R3} (h : ‖x - c‖ ≤ 1) (h' : ‖x' - c‖ ≤ 1) (hne : x ≠ x') : ‖midpoint ℝ x x' - c‖ < 1 := by
  have h3 : midpoint ℝ x x' ∈ openSegment ℝ x x' := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨⅟2, by norm_num, rfl⟩
  have h4 := (strictConvex_closedBall ℝ c (1 : ℝ)).openSegment_subset
    (mem_closedBall_iff_norm.2 h) (mem_closedBall_iff_norm.2 h') hne h3
  rw [interior_closedBall _ one_ne_zero] at h4
  exact mem_ball_iff_norm.1 h4
theorem mid_low {x x' : R3} (h : x 2 < 0) (h' : x' 2 < 0) : (midpoint ℝ x x') 2 < 0 := by
  rw [midpoint_eq_smul_add]
  simp only [PiLp.smul_apply, PiLp.add_apply, invOf_eq_inv, smul_eq_mul]
  linarith
def GP (σ τ τ' r : ℝ) (y y' : R3) : Prop :=
  y 1 ^ 2 + y 2 ^ 2 < r ^ 2 ∧ y' 1 ^ 2 + y' 2 ^ 2 < r ^ 2 ∧
  0 < σ * y 0 + τ * √(r ^ 2 - (y 1 ^ 2 + y 2 ^ 2)) ∧ σ * y 0 + τ * √(r ^ 2 - (y 1 ^ 2 + y 2 ^ 2)) < 2 ∧
  0 < σ * y' 0 + τ' * √(r ^ 2 - (y' 1 ^ 2 + y' 2 ^ 2)) ∧ σ * y' 0 + τ' * √(r ^ 2 - (y' 1 ^ 2 + y' 2 ^ 2)) < 4 ∧
  3 * (σ * y 0 + τ * √(r ^ 2 - (y 1 ^ 2 + y 2 ^ 2))) + (σ * y' 0 + τ' * √(r ^ 2 - (y' 1 ^ 2 + y' 2 ^ 2))) < 8 ∧
  (σ * y 0 + τ * √(r ^ 2 - (y 1 ^ 2 + y 2 ^ 2))) + 3 * (σ * y' 0 + τ' * √(r ^ 2 - (y' 1 ^ 2 + y' 2 ^ 2))) < 8
theorem good_of {σ τ τ' r0 : ℝ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hτ' : τ' = 1 ∨ τ' = -1)
    (hr0 : 3 / 5 < r0) {g : R3 ≃ᵢ R3} {A : ℝ → R3 → R3} {S : Set R3} (hA : IsPath g A)
    (hnf : ∀ a b : ℝ, (g (a • (σ • (EuclideanSpace.single 0 1 : R3)) + b • EuclideanSpace.single 2 1) - g 0 =
        a • (σ • (EuclideanSpace.single 0 1 : R3)) + b • EuclideanSpace.single 2 1 ∨
      g (a • (σ • (EuclideanSpace.single 0 1 : R3)) + b • EuclideanSpace.single 2 1) - g 0 =
        -(a • (σ • (EuclideanSpace.single 0 1 : R3)) + b • EuclideanSpace.single 2 1)) → a = 0 ∧ b = 0)
    (hd : ∀ x ∈ S, ∀ y ∈ S, dist x y < 1 / 20) {y : R3} (hy : y ∈ interior S) (hG : GP σ τ τ' r0 y (g y)) :
    Good (σ • (EuclideanSpace.single 0 1 : R3)) (EuclideanSpace.single 2 1) 2 2 4 g S := by
  have hgc := g.continuous
  have hs2 : σ ^ 2 = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hin : ∀ x : R3, inner ℝ x (σ • (EuclideanSpace.single 0 1 : R3)) = σ * x 0 := fun x => by
    rw [in3]
    simp
    ring
  have hNx : ∀ x : R3, Nx (σ • (EuclideanSpace.single 0 1 : R3)) x = x 1 ^ 2 + x 2 ^ 2 := fun x => by
    rw [Nx, hin, ← real_inner_self_eq_norm_sq, in3]
    linear_combination (-(x 0) ^ 2) * hs2
  have hop : IsOpen {q : R3 × ℝ | GP σ τ τ' q.2 q.1 (g q.1)} := by
    unfold GP
    refine (isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and
      ((isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and ((isOpen_lt ?_ ?_).and (isOpen_lt ?_ ?_))))))) <;> fun_prop
  obtain ⟨u, v, hu, hyu, hv, hrv, huv⟩ := mem_nhds_prod_iff'.1 (hop.mem_nhds (show (y, r0) ∈ _ from hG))
  obtain ⟨l, k, hlk, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hv.mem_nhds hrv)
  refine ⟨u ∩ interior S, max l (3 / 5), k, τ, τ', 1 / 2, A, hu.inter isOpen_interior, ⟨y, hyu, hy⟩,
    fun x hx => interior_subset hx.2, le_trans (by norm_num) (le_max_right _ _),
    (max_lt hlk.1 hr0).trans hlk.2, by norm_num, hτ, hτ', hA, hnf, ?_⟩
  rintro x ⟨hxu, hxS⟩ r ⟨hr1, hr2⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ : GP σ τ τ' r x (g x) :=
    huv (mk_mem_prod hxu (hsub ⟨(le_max_left _ _).trans_lt hr1, hr2⟩))
  rw [hNx, hNx, hin, hin]
  refine ⟨b1, b2, ?_⟩
  rintro D D' rfl rfl
  refine ⟨b3, b4, b5, b6, by linarith, by linarith, fun t _ s hs => ?_⟩
  have hn : ‖A t (s - x)‖ < 1 / 20 := by
    have e1 : ‖A t (s - x)‖ = dist (A t (s - x)) (A t 0) := by rw [hA.2.1, dist_zero_right]
    rw [e1, (hA.1 t).dist_eq, dist_zero_right, ← dist_eq_norm]
    exact hd s hs x (interior_subset hxS)
  have h3 := real_inner_le_norm (EuclideanSpace.single 2 1 : R3) (A t (s - x))
  rw [show ‖(EuclideanSpace.single 2 1 : R3)‖ = 1 by simp, one_mul] at h3
  linarith [(le_max_right l (3 / 5)).trans_lt hr1]
theorem cover_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : Convex ℝ U) (hUi : (interior U).Nonempty) (hUb : Bornology.IsBounded U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : Finset E, Nonempty T ∧ (∀ i : T, (interior (U ∩ Metric.ball (i : E) δ)).Nonempty) ∧
      (⋃ i : T, U ∩ Metric.ball (i : E) δ) = U := by
  obtain ⟨T, hTU, hT⟩ := hUb.isCompact_closure.elim_nhds_subcover
    (fun x => Metric.ball x δ) (fun x _ => Metric.ball_mem_nhds x hδ)
  have key : ∀ x ∈ U, ∃ i : T, x ∈ Metric.ball (i : E) δ := fun x hx => by
    have h := hT (subset_closure hx)
    simp only [Set.mem_iUnion] at h
    obtain ⟨u, hu, h⟩ := h
    exact ⟨⟨u, hu⟩, h⟩
  refine ⟨T, ?_, fun i => ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hUi
    exact ⟨(key x (interior_subset hx)).choose⟩
  · have h1 : (i : E) ∈ closure (interior U) := by
      rw [hU.closure_interior_eq_closure_of_nonempty_interior hUi]
      exact hTU i i.2
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h1 _ Metric.isOpen_ball (Metric.mem_ball_self hδ)
    rw [interior_inter, Metric.isOpen_ball.interior_eq]
    exact ⟨y, hy2, hy1⟩
  · rw [← inter_iUnion]
    exact inter_eq_left.2 fun x hx => mem_iUnion.2 (key x hx)
theorem core {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) {c c' p p' : R3} {H H' : Set R3}
    (hH : Convex ℝ H) (hH' : Convex ℝ H') (hHo : IsOpen H') (hp : ‖p - c‖ < 1 ∧ p 2 < 0 ∧ p ∈ interior H)
    (hp' : ‖p' - c'‖ < 1 ∧ p' 2 < 0 ∧ p' ∈ H') {r0 : ℝ} (hr0 : 3 / 5 < r0)
    (hgood : ∀ g : R3 ≃ᵢ R3, ∀ O : Set R3, IsOpen O → O.Nonempty → (∀ y ∈ O, ‖y - c‖ < 1 ∧ y ∈ H ∧
      ‖g y - c'‖ < 1 ∧ g y ∈ H') → ∃ y ∈ O, ∃ τ τ' : ℝ, (τ = 1 ∨ τ = -1) ∧ (τ' = 1 ∨ τ' = -1) ∧
        GP σ τ τ' r0 y (g y)) :
    WData (σ • (EuclideanSpace.single 0 1 : R3)) (EuclideanSpace.single 2 1) 2 2 4 (Bd c P H) (Bd c' P H') := by
  classical
  have iz : ∀ x : R3, inner ℝ (EuclideanSpace.single 2 1 : R3) x = x 2 := fun x => by
    simp [EuclideanSpace.inner_single_left]
  have hUp := Bd_low P hp.1 hp.2.1 hp.2.2
  have hVp := Bd_low P hp'.1 hp'.2.1 (hHo.interior_eq.symm ▸ hp'.2.2)
  have hb : ∀ (c : R3) (H : Set R3), Bornology.IsBounded (Bd c P H) := fun c H =>
    Metric.isBounded_closedBall.subset (t := Metric.closedBall c 1) fun x hx => mem_closedBall_iff_norm.2 hx.1
  have hUc := Bd_convex c P hH
  have hVc := Bd_convex c' P hH'
  have hUi : (interior (Bd c P H)).Nonempty := ⟨p, interior_mono sdiff_subset hUp⟩
  have hVi : (interior (Bd c' P H')).Nonempty := ⟨p', interior_mono sdiff_subset hVp⟩
  have hcb : (interior (Metric.closedBall (0 : R3) 1)).Nonempty := by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, Metric.mem_ball_self one_pos⟩
  have hs1 : ‖σ • (EuclideanSpace.single 0 1 : R3)‖ = 1 := by
    rcases hσ with h | h <;> simp [h]
  obtain ⟨G, hG, hpath, hnf, hrel⟩ := rel_generic hs1 (show ‖(EuclideanSpace.single 2 1 : R3)‖ = 1 by simp)
    (by rw [iz]; simp) (relP_strong ((hb c H).subset sdiff_subset) ⟨p, hUp⟩ Metric.isBounded_closedBall hcb)
    (relP_strong Metric.isBounded_closedBall hcb ((hb c' H').subset sdiff_subset) ⟨p', hVp⟩)
  obtain ⟨T, hTne, hTi, hTU⟩ := cover_ball hUc hUi (hb c H) (show (0 : ℝ) < 1 / 40 by norm_num)
  have hVU : (⋃ _ : Unit, Bd c' P H') = Bd c' P H' := iUnion_const _
  obtain ⟨G', Λ, hG', hΛ, hΛz, hform, hmain⟩ := generic_pieces2 volume
    (U := fun i : T => Bd c P H ∩ Metric.ball (i : R3) (1 / 40)) (V := fun _ : Unit => Bd c' P H')
    (fun i => hUc.inter (convex_ball _ _)) hTi (fun i => (hb c H).subset inter_subset_left)
    (fun _ => hVc) (fun _ => hVi) (fun _ => hb c' H') hG
    (z := (EuclideanSpace.single 2 1 : R3)) (by simp) (by rw [hTU, hVU]; exact hrel) (by
      rintro g - i - x ⟨hx, hxi⟩ hx2 hgx hgx2 ⟨x', ⟨hx', hxi'⟩, hne, hx2', hgx', hgx2'⟩
      rw [iz] at hx2 hx2' hgx2 hgx2'
      have low : ∀ {c H} {x : R3}, x ∈ Bd c P H → x 2 ≠ 0 → x 2 < 0 := fun h h' =>
        h.2.1.elim id fun h => absurd h.2 h'
      have hN : IsOpen (({x : R3 | ‖x - c‖ < 1 ∧ x 2 < 0} ∩ Metric.ball (i : R3) (1 / 40)) ∩
          g ⁻¹' ({x : R3 | ‖x - c'‖ < 1 ∧ x 2 < 0} ∩ H')) :=
        ((low_open c).inter Metric.isOpen_ball).inter (((low_open c').inter hHo).preimage g.continuous)
      have hm : midpoint ℝ x x' ∈ (({x : R3 | ‖x - c‖ < 1 ∧ x 2 < 0} ∩ Metric.ball (i : R3) (1 / 40)) ∩
          g ⁻¹' ({x : R3 | ‖x - c'‖ < 1 ∧ x 2 < 0} ∩ H')) := by
        refine ⟨⟨⟨mid_in hx.1 hx'.1 hne.symm, mid_low (low hx hx2) (low hx' hx2')⟩,
          (convex_ball _ _).midpoint_mem hxi hxi'⟩, ?_⟩
        rw [mem_preimage, g.map_midpoint]
        exact ⟨⟨mid_in hgx.1 hgx'.1 (g.injective.ne hne.symm), mid_low (low hgx hgx2) (low hgx' hgx2')⟩,
          hH'.midpoint_mem hgx.2.2 hgx'.2.2⟩
      have hmH : midpoint ℝ x x' ∈ closure (interior H) := by
        rw [hH.closure_interior_eq_closure_of_nonempty_interior ⟨p, hp.2.2⟩]
        exact subset_closure (hH.midpoint_mem hx.2.2 hx'.2.2)
      obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 hmH _ hN hm
      refine ⟨y, interior_maximal ?_ (hN.inter isOpen_interior) ⟨hy1, hy2⟩⟩
      rintro w ⟨⟨⟨w1, w2⟩, w3, w4⟩, w5⟩
      exact ⟨⟨⟨w1.1.le, Or.inl w1.2, interior_subset w5⟩, w2⟩, w3.1.le, Or.inl w3.2, w4⟩)
  rw [hTU, hVU] at hmain
  let I := {q : G' × T // (interior {y ∈ Bd c P H ∩ Metric.ball (q.2 : R3) (1 / 40) | (q.1 : R3 ≃ᵢ R3) y ∈ Bd c' P H'}).Nonempty}
  have : Finite G' := hG'.to_subtype
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin I
  refine ⟨n, fun k => (ε.symm k).1.1, fun k => {y ∈ Bd c P H ∩ Metric.ball ((ε.symm k).1.2 : R3) (1 / 40) |
    ((ε.symm k).1.1 : R3 ≃ᵢ R3) y ∈ Bd c' P H'}, Λ, hΛ, hΛz, fun k => ⟨fun y hy => hy.1.1, fun y hy => hy.2⟩, ?_, ?_⟩
  · intro k
    beta_reduce
    generalize ε.symm k = q
    obtain ⟨⟨⟨g', hg'⟩, i⟩, hint⟩ := q
    obtain ⟨g, hg, u, v, hguv⟩ := hform g' hg'
    obtain ⟨A, hA⟩ := hpath g hg
    have hl : ∀ x, g' x - g' 0 = g x - g 0 := fun x => by
      rw [hguv, hguv, zero_add, add_sub_add_right_eq_sub, iso_sub]
    obtain ⟨y, hy, τ, τ', ht, ht', hgp⟩ := hgood g' _ isOpen_interior hint fun y hy => by
      have h1 := interior_subset hy
      have h2 : y ∈ interior (Metric.closedBall c 1) :=
        interior_mono (fun x hx => mem_closedBall_iff_norm.2 hx.1.1.1) hy
      have h3 : y ∈ interior (Metric.closedBall (g'.symm c') 1) :=
        interior_mono (fun x hx => by
          rw [Metric.mem_closedBall, ← g'.dist_eq, g'.apply_symm_apply, dist_eq_norm]
          exact hx.2.1) hy
      rw [interior_closedBall _ one_ne_zero] at h2 h3
      rw [Metric.mem_ball, ← g'.dist_eq, g'.apply_symm_apply, dist_eq_norm] at h3
      exact ⟨mem_ball_iff_norm.1 h2, h1.1.1.2.2, h3, h1.2.2.2⟩
    refine good_of hσ ht ht' hr0 (hA.shift hguv) (fun a b h => hnf g hg a b ?_) (fun x hx y hy => ?_) hy hgp
    · rwa [hl] at h
    · have h1 := Metric.mem_ball.1 hx.1.2
      have h2 := Metric.mem_ball'.1 hy.1.2
      have h3 := dist_triangle x (i : R3) y
      change dist x i < 1 / 40 at h1
      change dist (i : R3) y < 1 / 40 at h2
      linarith
  · intro C hC C' hC' h1 h2
    obtain ⟨f, hf⟩ := hmain C hC C' hC' h1 h2
    choose g' hg' i j hi hfx hj hinf using hf
    refine ⟨f, fun x => ε ⟨(⟨g' x, hg' x⟩, i x), hinf x⟩, fun x => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact ⟨⟨hi x, hj x⟩, hfx x⟩
end Wd
namespace Wd
open Set
theorem WData.union {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e z : F} {L Lu Lv : ℝ}
    {U1 V1 U2 V2 : Set F} (h1 : WData e z L Lu Lv U1 V1) (h2 : WData e z L Lu Lv U2 V2)
    (hU : Disjoint U1 U2) (hV : Disjoint V1 V2) : WData e z L Lu Lv (U1 ∪ U2) (V1 ∪ V2) := by
  classical
  obtain ⟨n1, g1, S1, L1, c1, z1, s1, G1, m1⟩ := h1
  obtain ⟨n2, g2, S2, L2, c2, z2, s2, G2, m2⟩ := h2
  refine ⟨n1 + n2, Fin.append g1 g2, Fin.append S1 S2, L1 ∪ L2, c1.union c2,
    fun v hv => hv.elim (z1 v) (z2 v), fun i => ?_, fun i => ?_, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact ⟨(s1 i).1.trans subset_union_left, fun x hx => Or.inl ((s1 i).2 x hx)⟩
    · rw [Fin.append_right, Fin.append_right]
      exact ⟨(s2 i).1.trans subset_union_right, fun x hx => Or.inr ((s2 i).2 x hx)⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left, Fin.append_left]
      exact G1 i
    · rw [Fin.append_right, Fin.append_right]
      exact G2 i
  · intro C _ C' _ hc hc'
    obtain ⟨f1, κ1, hf1⟩ := m1 (C ∩ U1) inter_subset_right (C' ∩ V1) inter_subset_right
      (fun c h c' h' hm => hc c h.1 c' h'.1 (Or.inl hm)) (fun c h c' h' hm => hc' c h.1 c' h'.1 (Or.inl hm))
    obtain ⟨f2, κ2, hf2⟩ := m2 (C ∩ U2) inter_subset_right (C' ∩ V2) inter_subset_right
      (fun c h c' h' hm => hc c h.1 c' h'.1 (Or.inr hm)) (fun c h c' h' hm => hc' c h.1 c' h'.1 (Or.inr hm))
    have hs : ∀ A B D : Set F, (A ∪ B) \ D = (A \ (D ∩ A)) ∪ (B \ (D ∩ B)) := fun A B D => by
      ext x
      simp only [mem_union, Set.mem_sdiff, mem_inter_iff]
      tauto
    let E1 := (Equiv.setCongr (hs U1 U2 C)).trans (Equiv.Set.union (hU.mono (fun x hx => hx.1) (fun x hx => hx.1)))
    let E2 := (Equiv.setCongr (hs V1 V2 C')).trans (Equiv.Set.union (hV.mono (fun x hx => hx.1) (fun x hx => hx.1)))
    refine ⟨E1.trans ((Equiv.sumCongr f1 f2).trans E2.symm), fun x =>
      Sum.elim (fun y => Fin.castAdd n2 (κ1 y)) (fun y => Fin.natAdd n1 (κ2 y)) (E1 x), fun x => ?_⟩
    obtain ⟨y, rfl⟩ := E1.symm.surjective x
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    rcases y with y | y
    · have a1 : (E1.symm (Sum.inl y) : F) = y := rfl
      have a2 : (E2.symm (Sum.inl (f1 y)) : F) = f1 y := rfl
      rw [Equiv.sumCongr_apply, Sum.map_inl, a1, a2, Sum.elim_inl, Fin.append_left, Fin.append_left]
      exact hf1 y
    · have a1 : (E1.symm (Sum.inr y) : F) = y := rfl
      have a2 : (E2.symm (Sum.inr (f2 y)) : F) = f2 y := rfl
      rw [Equiv.sumCongr_apply, Sum.map_inr, a1, a2, Sum.elim_inr, Fin.append_right, Fin.append_right]
      exact hf2 y
end Wd
namespace Wd
open Set Half
def HF (σ c : ℝ) (P : Prop) : Set R3 := {x | ‖x - axp (σ * c)‖ ≤ 1 ∧ (x 2 < 0 ∨ (P ∧ x 2 = 0))}
theorem sq_ball {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (x : R3) :
    ‖x - axp (σ * c)‖ ^ 2 = (σ * x 0 - c) ^ 2 + (x 1 ^ 2 + x 2 ^ 2) := by
  rw [sq_axp]
  rcases hσ with h | h <;> rw [h] <;> ring
theorem lt_ball {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (x : R3) :
    ‖x - axp (σ * c)‖ < 1 ↔ (σ * x 0 - c) ^ 2 + (x 1 ^ 2 + x 2 ^ 2) < 1 := by
  rw [← sq_ball hσ, sq_lt_one_iff₀ (norm_nonneg _)]
theorem le_ball {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) (x : R3) :
    ‖x - axp (σ * c)‖ ≤ 1 ↔ (σ * x 0 - c) ^ 2 + (x 1 ^ 2 + x 2 ^ 2) ≤ 1 := by
  rw [← sq_ball hσ, sq_le_one_iff₀ (norm_nonneg _)]
theorem sgn {x N : ℝ} (h : (x - 1) ^ 2 + N < 1) (hN : 0 ≤ N) (hne : x = 1 → N ≠ 0) :
    ∃ τ : ℝ, (τ = 1 ∨ τ = -1) ∧ 0 < x + τ * √(1 ^ 2 - N) ∧ x + τ * √(1 ^ 2 - N) < 2 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 ^ 2 - N by nlinarith [sq_nonneg (x - 1)])
  have h0 := Real.sqrt_nonneg (1 ^ 2 - N)
  generalize √(1 ^ 2 - N) = s at *
  have h1 := abs_lt_of_sq_lt_sq (show (x - 1) ^ 2 < s ^ 2 by linarith) h0
  rw [abs_lt] at h1
  have h2 : s ≤ 1 := by nlinarith
  rcases lt_trichotomy x 1 with h3 | h3 | h3
  · exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
  · have h4 : 0 < N := lt_of_le_of_ne hN (hne h3).symm
    have h5 : s < 1 := by nlinarith
    exact ⟨1, Or.inl rfl, by linarith, by linarith⟩
  · exact ⟨-1, Or.inr rfl, by linarith, by linarith⟩
theorem num2 {x N : ℝ} (hx : 8 / 5 < x) (h : (x - 1) ^ 2 + N < 1) (hN : 0 ≤ N) : N < (8 / 5) ^ 2 ∧
    0 < x + -1 * √((8 / 5) ^ 2 - N) ∧ x + -1 * √((8 / 5) ^ 2 - N) < 2 / 5 := by
  have h1 : √((8 / 5) ^ 2 - N) ≤ 8 / 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h2 : x < 2 := by nlinarith
  have h3 : x - 2 / 5 < √((8 / 5) ^ 2 - N) := (Real.lt_sqrt (by linarith)).2 (by nlinarith)
  exact ⟨by nlinarith [sq_nonneg (x - 1)], by linarith, by linarith⟩
theorem num4 {x N : ℝ} (hx : 2 < x) (h : (x - 3) ^ 2 + N < 1) (hN : 0 ≤ N) : N < (8 / 5) ^ 2 ∧
    2 / 5 < x + -1 * √((8 / 5) ^ 2 - N) ∧ x + -1 * √((8 / 5) ^ 2 - N) < 12 / 5 := by
  have h1 : √((8 / 5) ^ 2 - N) ≤ 8 / 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have h2 : x < 4 := by nlinarith
  have h0 : N < (8 / 5) ^ 2 := by nlinarith [sq_nonneg (x - 3)]
  have h3 : x - 12 / 5 < √((8 / 5) ^ 2 - N) := by
    rcases lt_or_ge x (12 / 5) with h4 | h4
    · linarith [Real.sqrt_nonneg ((8 / 5) ^ 2 - N)]
    · exact (Real.lt_sqrt (by linarith)).2 (by nlinarith)
  exact ⟨h0, by linarith, by linarith⟩
theorem half_convex (σ a : ℝ) : Convex ℝ {x : R3 | σ * x 0 ≤ a} ∧ Convex ℝ {x : R3 | a < σ * x 0} := by
  have hl : IsLinearMap ℝ fun x : R3 => σ * x 0 := ⟨fun x y => mul_add _ _ _, fun c x => mul_left_comm _ _ _⟩
  exact ⟨convex_halfSpace_le hl a, convex_halfSpace_gt hl a⟩
theorem part1 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) :
    WData (σ • (EuclideanSpace.single 0 1 : R3)) (EuclideanSpace.single 2 1) 2 2 4
      (Bd (axp (σ * 1)) P {x | σ * x 0 ≤ 8 / 5}) (Bd (axp (σ * 1)) P univ) := by
  have hs : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hp : ‖(!₂[σ, 0, -1 / 2] : R3) - axp (σ * 1)‖ < 1 := by
    rw [lt_ball hσ]
    simp [hs]
    norm_num
  refine core hσ P (p := !₂[σ, 0, -1 / 2]) (p' := !₂[σ, 0, -1 / 2]) (half_convex σ _).1 convex_univ isOpen_univ
    ⟨hp, by simp; norm_num, ?_⟩ ⟨hp, by simp; norm_num, trivial⟩ (r0 := 1) (by norm_num) ?_
  · refine interior_maximal (s := {x : R3 | σ * x 0 ≤ 8 / 5}) (t := {x : R3 | σ * x 0 < 8 / 5}) (fun x hx => show σ * x 0 ≤ 8 / 5 from le_of_lt hx)
      (isOpen_lt (by fun_prop) (by fun_prop)) ?_
    simp [hs]
    norm_num
  · intro g O hO hne h
    obtain ⟨y, hy, hyn⟩ := ((Set.toFinite {axp (σ * 1), g.symm (axp (σ * 1))}).countable.dense_compl ℝ).inter_open_nonempty O hO hne
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hyn
    obtain ⟨h1, -, h2, -⟩ := h y hy
    rw [lt_ball hσ] at h1 h2
    have key : ∀ x : R3, x ≠ axp (σ * 1) → σ * x 0 = 1 → x 1 ^ 2 + x 2 ^ 2 ≠ 0 := by
      intro x hx hx0 h0
      refine hx (sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)))
      rw [sq_ball hσ, hx0, h0]
      norm_num
    obtain ⟨τ, a1, a2, a3⟩ := sgn h1 (by positivity) (key y hyn.1)
    obtain ⟨τ', b1, b2, b3⟩ := sgn h2 (by positivity) (key (g y) fun h => hyn.2 (by rw [← h, g.symm_apply_apply]))
    refine ⟨y, hy, τ, τ', a1, b1, ?_, ?_, a2, a3, b2, by linarith, by linarith, by linarith⟩
    · nlinarith [sq_nonneg (σ * y 0 - 1)]
    · nlinarith [sq_nonneg (σ * g y 0 - 1)]
theorem part2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) :
    WData (σ • (EuclideanSpace.single 0 1 : R3)) (EuclideanSpace.single 2 1) 2 2 4
      (Bd (axp (σ * 1)) P {x | 8 / 5 < σ * x 0}) (Bd (axp (σ * 3)) P {x | 2 < σ * x 0}) := by
  have hs : ∀ a, σ * (σ * a) = a := fun a => by rcases hσ with h | h <;> rw [h] <;> ring
  have ho : ∀ a, IsOpen {x : R3 | a < σ * x 0} := fun a => isOpen_lt (by fun_prop) (by fun_prop)
  refine core hσ P (p := !₂[σ * (17 / 10), 0, -1 / 10]) (p' := !₂[σ * 3, 0, -1 / 2]) (half_convex σ _).2
    (half_convex σ _).2 (ho _) ⟨?_, by simp; norm_num, ?_⟩ ⟨?_, by simp; norm_num, ?_⟩ (r0 := 8 / 5) (by norm_num) ?_
  · rw [lt_ball hσ]
    simp [hs]
    norm_num
  · rw [(ho _).interior_eq]
    simp [hs]
    norm_num
  · rw [lt_ball hσ]
    simp [hs]
    norm_num
  · simp [hs]
    norm_num
  · rintro g O - ⟨y, hy⟩ h
    obtain ⟨h1, h2, h3, h4⟩ := h y hy
    rw [lt_ball hσ] at h1 h3
    obtain ⟨a1, a2, a3⟩ := num2 h2 h1 (by positivity)
    obtain ⟨b1, b2, b3⟩ := num4 h4 h3 (by positivity)
    exact ⟨y, hy, -1, -1, Or.inr rfl, Or.inr rfl, a1, b1, a2, by linarith, by linarith, by linarith, by linarith, by linarith⟩
theorem wdata3 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) :
    WData (σ • (EuclideanSpace.single 0 1 : R3)) (EuclideanSpace.single 2 1) 2 2 4 (HF σ 1 P) (HF σ 1 P ∪ HF σ 3 P) := by
  have h := (part1 hσ P).union (part2 hσ P) (Set.disjoint_left.2 fun x hx hx' =>
    not_lt.2 (show σ * x 0 ≤ 8 / 5 from hx.2.2) hx'.2.2)
    (Set.disjoint_left.2 fun x hx hx' => by
      have h1 := (le_ball hσ _ _).1 hx.1
      have h2 : 2 < σ * x 0 := hx'.2.2
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)])
  convert h using 1
  · ext x
    have := le_or_gt (σ * x 0) (8 / 5)
    simp only [HF, Bd, mem_union, mem_ofPred_eq]
    tauto
  · ext x
    simp only [HF, Bd, mem_union, mem_ofPred_eq, mem_univ, and_true]
    constructor
    · rintro (h1 | ⟨h1, h2⟩)
      · exact Or.inl h1
      · rcases lt_or_ge 2 (σ * x 0) with h3 | h3
        · exact Or.inr ⟨h1, h2, h3⟩
        · refine Or.inl ⟨?_, h2⟩
          rw [le_ball hσ] at h1 ⊢
          nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    · rintro (h1 | ⟨h1, h2, -⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h2⟩
end Wd
namespace Wd
open Set
abbrev R2 := EuclideanSpace ℝ (Fin 2)
def DF (σ : ℝ) (P : Prop) : Set R2 :=
  {x | ‖x - EuclideanSpace.single 0 σ‖ ≤ 1 ∧ (x 1 < 0 ∨ (P ∧ x 1 = 0))}
def QF (σ : ℝ) (P : Prop) : Set R2 :=
  {x | 0 ≤ σ * x 0 ∧ σ * x 0 ≤ Real.sqrt Real.pi ∧ -(Real.sqrt Real.pi / 2) ≤ x 1 ∧ (x 1 < 0 ∨ (P ∧ x 1 = 0))}
def Qt (g : R2 → R2) : Prop :=
  ∃ s a b : ℝ, (s = 1 ∨ s = -1) ∧ ∀ x, (g x) 0 = -s * x 1 + a ∧ (g x) 1 = s * x 0 + b
theorem ext2 {x y : R2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
theorem nle (x : R2) (c : ℝ) : ‖x - EuclideanSpace.single 0 c‖ ≤ 1 ↔ (x 0 - c) ^ 2 + (x 1) ^ 2 ≤ 1 := by
  have h : ‖x - EuclideanSpace.single 0 c‖ ^ 2 = (x 0 - c) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp
  rw [← h, sq_le_one_iff₀ (norm_nonneg _)]
theorem inz (x : R2) : inner ℝ (EuclideanSpace.single 1 1 : R2) x = x 1 := by
  simp [EuclideanSpace.inner_single_left]
theorem ine (σ : ℝ) (x : R2) : inner ℝ x (σ • (EuclideanSpace.single 0 1 : R2)) = σ * x 0 := by
  rw [inner_smul_right, EuclideanSpace.inner_single_right]
  simp
noncomputable def rq (t : ℝ) (x : R2) : R2 :=
  WithLp.toLp 2 ![Real.cos t * x 0 - Real.sin t * x 1, Real.sin t * x 0 + Real.cos t * x 1]
theorem rq0 (t : ℝ) (x : R2) : (rq t x) 0 = Real.cos t * x 0 - Real.sin t * x 1 := rfl
theorem rq1 (t : ℝ) (x : R2) : (rq t x) 1 = Real.sin t * x 0 + Real.cos t * x 1 := rfl
theorem rq_iso (t : ℝ) : Isometry (rq t) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, rq0, rq1]
  linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * Real.cos_sq_add_sin_sq t
theorem rq_cont (c : ℝ) : Continuous (fun p : ℝ × R2 => rq (p.1 * c) p.2) := by
  unfold rq
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i
  · change Continuous fun p : ℝ × R2 => Real.cos (p.1 * c) * p.2 0 - Real.sin (p.1 * c) * p.2 1
    fun_prop
  · change Continuous fun p : ℝ × R2 => Real.sin (p.1 * c) * p.2 0 + Real.cos (p.1 * c) * p.2 1
    fun_prop
theorem rq_path {g : R2 → R2} {s a b : ℝ} (hs : s = 1 ∨ s = -1)
    (hg : ∀ x, (g x) 0 = -s * x 1 + a ∧ (g x) 1 = s * x 0 + b) :
    Half.IsPath g (fun t => rq (t * (s * (Real.pi / 2)))) := by
  have hc : Real.cos (s * (Real.pi / 2)) = 0 := by rcases hs with rfl | rfl <;> simp
  have hn : Real.sin (s * (Real.pi / 2)) = s := by rcases hs with rfl | rfl <;> simp
  refine ⟨fun t => rq_iso _, fun t => ?_, rq_cont _, ?_, fun x => ?_⟩
  · apply ext2
    · rw [rq0]; simp
    · rw [rq1]; simp
  · funext x
    apply ext2
    · change (rq (0 * (s * (Real.pi / 2))) x) 0 = x 0
      rw [rq0]; simp
    · change (rq (0 * (s * (Real.pi / 2))) x) 1 = x 1
      rw [rq1]; simp
  · apply ext2
    · change (rq (1 * (s * (Real.pi / 2))) x) 0 = _
      rw [rq0, PiLp.sub_apply, (hg x).1, (hg 0).1, one_mul, hc, hn]
      simp
    · change (rq (1 * (s * (Real.pi / 2))) x) 1 = _
      rw [rq1, PiLp.sub_apply, (hg x).2, (hg 0).2, one_mul, hc, hn]
      simp
def RelT (X Y : Set R2) : Prop :=
  ∃ G : Set (R2 ≃ᵢ R2), G.Finite ∧ (∀ g ∈ G, ∃ v : R2, ∀ x, g x = x + v) ∧ Half.RelG G X Y
theorem relT_circle : RelT (Metric.closedBall 0 1) {x : R2 | ∀ i, x i ∈ Icc 0 (Real.sqrt Real.pi)} := by
  obtain ⟨e, h1, h2⟩ := circle_trans
  refine ⟨(fun a : Multiplicative R2 => IsometryEquiv.addRight (Multiplicative.toAdd a)) '' e.witness,
    e.witness.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨Multiplicative.toAdd v, fun x => rfl⟩
  · rw [← h1, ← h2]
    refine Half.RelG.of_bijOn e.toPartialEquiv.bijOn fun x hx => ?_
    obtain ⟨v, hv, h⟩ := e.isDecompOn x hx
    exact ⟨_, ⟨v, hv, rfl⟩, h.trans (add_comm _ _)⟩
theorem RelT.symm {X Y : Set R2} (h : RelT X Y) : RelT Y X := by
  obtain ⟨G, hG, hv, h⟩ := h
  refine ⟨_, hG.image _, ?_, h.symm⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨v, hv⟩ := hv g hg
  refine ⟨-v, fun x => g.injective ?_⟩
  rw [hv (x + -v), neg_add_cancel_right]
  exact g.apply_symm_apply x
theorem RelT.trans {X Y Z : Set R2} (h : RelT X Y) (h' : RelT Y Z) : RelT X Z := by
  obtain ⟨G, hG, hv, h⟩ := h
  obtain ⟨H, hH, hu, h'⟩ := h'
  refine ⟨_, hG.image2 _ hH, ?_, h.trans h'⟩
  rintro _ ⟨g, hg, k, hk, rfl⟩
  obtain ⟨v, hv⟩ := hv g hg
  obtain ⟨u, hu⟩ := hu k hk
  refine ⟨v + u, fun x => ?_⟩
  change k (g x) = _
  rw [hv, hu, add_assoc]
theorem RelT.add {X Y : Set R2} (v : R2) (h : ∀ x, x ∈ X ↔ x + v ∈ Y) : RelT X Y := by
  refine ⟨{IsometryEquiv.addRight v}, finite_singleton _, ?_, ?_⟩
  · rintro _ rfl
    exact ⟨v, fun x => rfl⟩
  · refine Half.RelG.of_bijOn (f := fun x => x + v) ⟨fun x hx => (h x).1 hx, fun x _ y _ hxy => add_right_cancel hxy, fun y hy => ⟨y - v, (h _).2 ?_, ?_⟩⟩ fun x _ => ⟨_, rfl, rfl⟩
    · rwa [sub_add_cancel]
    · exact sub_add_cancel y v
theorem null_line : (MeasureTheory.volume : MeasureTheory.Measure R2) {v : R2 | v 1 = 0} = 0 := by
  let s : Submodule ℝ R2 :=
    { carrier := {v | v 1 = 0}
      add_mem' := by
        intro a b ha hb
        have ha' : a 1 = 0 := ha
        have hb' : b 1 = 0 := hb
        change (a + b) 1 = 0
        rw [PiLp.add_apply, ha', hb', add_zero]
      zero_mem' := rfl
      smul_mem' := by
        intro c a ha
        have ha' : a 1 = 0 := ha
        change (c • a) 1 = 0
        rw [PiLp.smul_apply, ha', smul_zero] }
  have hs : s ≠ ⊤ := by
    intro h
    have h1 : (EuclideanSpace.single 1 1 : R2) ∈ s := h ▸ Submodule.mem_top
    have h2 : (EuclideanSpace.single 1 1 : R2) 1 = 0 := h1
    simp at h2
  exact MeasureTheory.Measure.addHaar_submodule _ s hs
theorem RelT.flat {M : Set R2} (hb : Bornology.IsBounded M) (hi : (interior M).Nonempty) :
    RelT M (M \ {x | x 1 = 0}) := by
  obtain ⟨F, Λ, hF, -, -, -, hΛ, -, h⟩ := Half.absorb_avoid2 MeasureTheory.volume hb hi null_line Set.finite_empty
  have h1 := h {x | x ∈ M ∧ x 1 = 0} (fun x hx => hx.1) (by
    rintro x ⟨-, hx⟩ y ⟨-, hy⟩ hxy
    rcases hΛ _ hxy with h1 | h1
    · exact sub_eq_zero.1 h1
    · refine (h1 ?_).elim
      change (x - y) 1 = 0
      rw [PiLp.sub_apply, hx, hy, sub_zero])
  have h2 : M \ {x | x ∈ M ∧ x 1 = 0} = M \ {x | x 1 = 0} := by
    ext x
    simp only [mem_diff, mem_setOf_eq]
    tauto
  rw [h2] at h1
  refine ⟨_, hF.image _, ?_, h1⟩
  rintro _ ⟨v, -, rfl⟩
  exact ⟨v, fun x => rfl⟩
noncomputable def ht (c : ℝ) : R2 ≃ᵢ R2 := IsometryEquiv.subLeft (EuclideanSpace.single 0 (2 * c))
theorem ht_apply (c : ℝ) (x : R2) : (ht c x) 0 = 2 * c - x 0 ∧ (ht c x) 1 = -x 1 := by
  change (EuclideanSpace.single 0 (2 * c) - x : R2) 0 = _ ∧ (EuclideanSpace.single 0 (2 * c) - x : R2) 1 = _
  constructor <;> simp
theorem ht_ht (c : ℝ) (x : R2) : ht c (ht c x) = x := by
  apply ext2
  · rw [(ht_apply _ _).1, (ht_apply _ _).1]; ring
  · rw [(ht_apply _ _).2, (ht_apply _ _).2]; ring
theorem ht_symm (c : ℝ) (x : R2) : (ht c).symm x = ht c x :=
  (ht c).injective ((ht c).apply_symm_apply x |>.trans (ht_ht c x).symm)
theorem half_split {c : ℝ} {M : Set R2} (hM : ∀ x ∈ M, ht c x ∈ M) :
    Disjoint {x | x ∈ M ∧ x 1 < 0} (ht c '' {x | x ∈ M ∧ x 1 < 0}) ∧
      M \ {x | x 1 = 0} = {x | x ∈ M ∧ x 1 < 0} ∪ ht c '' {x | x ∈ M ∧ x 1 < 0} := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨-, h1⟩ ⟨y, ⟨-, h2⟩, rfl⟩
    rw [(ht_apply _ _).2] at h1
    linarith
  · ext x
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_gt_of_ne h2 with h | h
      · exact Or.inl ⟨h1, h⟩
      · refine Or.inr ⟨ht c x, ⟨hM x h1, ?_⟩, ht_ht c x⟩
        rw [(ht_apply _ _).2]
        linarith
    · rintro (⟨h1, h2⟩ | ⟨y, ⟨h1, h2⟩, rfl⟩)
      · exact ⟨h1, h2.ne⟩
      · refine ⟨hM y h1, ?_⟩
        change (ht c y) 1 ≠ 0
        rw [(ht_apply _ _).2]
        linarith
theorem Qt.pre {g : R2 ≃ᵢ R2} (h : Qt g) (c : ℝ) : Qt ((ht c).trans g) := by
  obtain ⟨s, a, b, hs, h⟩ := h
  refine ⟨-s, a, s * (2 * c) + b, by rcases hs with rfl | rfl <;> simp, fun x => ?_⟩
  change (g (ht c x)) 0 = _ ∧ (g (ht c x)) 1 = _
  rw [(h _).1, (h _).2, (ht_apply _ _).1, (ht_apply _ _).2]
  constructor <;> ring
theorem Qt.post {g : R2 ≃ᵢ R2} (h : Qt g) (c : ℝ) : Qt (g.trans (ht c).symm) := by
  obtain ⟨s, a, b, hs, h⟩ := h
  refine ⟨-s, 2 * c - a, -b, by rcases hs with rfl | rfl <;> simp, fun x => ?_⟩
  change ((ht c).symm (g x)) 0 = _ ∧ ((ht c).symm (g x)) 1 = _
  rw [ht_symm, (ht_apply _ _).1, (ht_apply _ _).2, (h _).1, (h _).2]
  constructor <;> ring
def fullD (σ : ℝ) : Set R2 := {x | ‖x - EuclideanSpace.single 0 σ‖ ≤ 1}
def fullQ (σ : ℝ) : Set R2 := {x | 0 ≤ σ * x 0 ∧ σ * x 0 ≤ Real.sqrt Real.pi ∧ -(Real.sqrt Real.pi / 2) ≤ x 1 ∧ x 1 ≤ Real.sqrt Real.pi / 2}
theorem sqrt_bd : 3 / 2 < Real.sqrt Real.pi ∧ Real.sqrt Real.pi < 2 := by
  have h1 := Real.pi_gt_three
  have h2 := Real.pi_lt_four
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by linarith)
  · rw [Real.sqrt_lt' two_pos]
    linarith
theorem fullQ_convex (σ : ℝ) : Convex ℝ (fullQ σ) := by
  rintro x ⟨a1, a2, a3, a4⟩ y ⟨b1, b2, b3, b4⟩ p q hp hq hpq
  have h0 : (p • x + q • y : R2) 0 = p * x 0 + q * y 0 := by simp
  have h1 : (p • x + q • y : R2) 1 = p * x 1 + q * y 1 := by simp
  obtain rfl : q = 1 - p := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]; nlinarith
  · rw [h0]; nlinarith
  · rw [h1]; nlinarith
  · rw [h1]; nlinarith
theorem bdd2 {M : Set R2} (h : ∀ x ∈ M, |x 0| ≤ 2 ∧ |x 1| ≤ 2) : Bornology.IsBounded M := by
  refine (Metric.isBounded_closedBall (x := (0 : R2)) (r := 4)).subset fun x hx => ?_
  rw [mem_closedBall_iff_norm, sub_zero, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  obtain ⟨h0, h1⟩ := h x hx
  rw [Real.sqrt_le_left (by norm_num), Real.norm_eq_abs, Real.norm_eq_abs]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1)]
theorem fullD_bdd {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Bornology.IsBounded (fullD σ) := by
  refine bdd2 fun x hx => ?_
  have h := (nle x σ).1 hx
  rw [abs_le, abs_le]
  rcases hσ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
theorem fullQ_bdd {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : Bornology.IsBounded (fullQ σ) := by
  refine bdd2 fun x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h5 := sqrt_bd
  rw [abs_le, abs_le]
  rcases hσ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem int_DF {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) : (interior (DF σ P)).Nonempty := by
  refine ⟨WithLp.toLp 2 ![σ, -(1 / 2)], interior_maximal (s := DF σ P) (t := {x : R2 | (x 0 - σ) ^ 2 + (x 1) ^ 2 < 1 ∧ x 1 < 0})
    (fun x hx => ⟨(nle x σ).2 hx.1.le, Or.inl hx.2⟩) ?_ ?_⟩
  · refine IsOpen.and ?_ ?_ <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  · change (σ - σ) ^ 2 + (-(1 / 2) : ℝ) ^ 2 < 1 ∧ (-(1 / 2) : ℝ) < 0
    norm_num
theorem int_QF {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) : (interior (QF σ P)).Nonempty := by
  have h5 := sqrt_bd
  refine ⟨WithLp.toLp 2 ![σ, -(1 / 2)], interior_maximal (s := QF σ P)
    (t := {x : R2 | (0 < σ * x 0 ∧ σ * x 0 < Real.sqrt Real.pi) ∧ -(Real.sqrt Real.pi / 2) < x 1 ∧ x 1 < 0})
    (fun x hx => ⟨hx.1.1.le, hx.1.2.le, hx.2.1.le, Or.inl hx.2.2⟩) ?_ ?_⟩
  · refine IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and ?_ ?_) <;> exact isOpen_lt (by fun_prop) (by fun_prop)
  · change (0 < σ * σ ∧ σ * σ < Real.sqrt Real.pi) ∧ -(Real.sqrt Real.pi / 2) < (-(1 / 2) : ℝ) ∧ (-(1 / 2) : ℝ) < 0
    rcases hσ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem rel_half {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) : ∃ G : Set (R2 ≃ᵢ R2), G.Finite ∧ (∀ g ∈ G, Qt g) ∧
    Half.RelG G (DF σ False) (QF σ False) := by
  set w := Real.sqrt Real.pi with hw
  have hw5 := sqrt_bd
  have t1 : RelT (Metric.closedBall 0 1) (fullD σ) := by
    refine RelT.add (EuclideanSpace.single 0 σ) fun x => ?_
    rw [mem_closedBall_iff_norm, sub_zero]
    change _ ↔ ‖x + EuclideanSpace.single 0 σ - EuclideanSpace.single 0 σ‖ ≤ 1
    rw [add_sub_cancel_right]
  have t2 : RelT {x : R2 | ∀ i, x i ∈ Icc 0 (Real.sqrt Real.pi)} (fullQ σ) := by
    refine RelT.add (WithLp.toLp 2 ![(σ - 1) / 2 * w, -(w / 2)]) fun x => ?_
    change (∀ i, x i ∈ Icc 0 w) ↔ (0 ≤ σ * (x 0 + (σ - 1) / 2 * w) ∧ σ * (x 0 + (σ - 1) / 2 * w) ≤ w ∧
      -(w / 2) ≤ x 1 + -(w / 2) ∧ x 1 + -(w / 2) ≤ w / 2)
    rw [Fin.forall_fin_two, mem_Icc, mem_Icc]
    constructor
    · rintro ⟨⟨a1, a2⟩, a3, a4⟩
      rcases hσ with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
    · rintro ⟨a1, a2, a3, a4⟩
      rcases hσ with rfl | rfl <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have f1 := (RelT.flat (fullD_bdd hσ) ((int_DF hσ False).mono (interior_mono fun x hx => hx.1))).symm.trans t1.symm
  have f2 := (relT_circle.trans t2).trans (RelT.flat (fullQ_bdd hσ) ((int_QF hσ False).mono (interior_mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, by
    rcases hx.2.2.2 with h | h
    · linarith
    · exact h.1.elim⟩)))
  obtain ⟨d1, s1⟩ := half_split (c := σ) (M := fullD σ) fun x hx => by
    refine (nle _ _).2 ?_
    have := (nle x σ).1 hx
    rw [(ht_apply _ _).1, (ht_apply _ _).2]
    linarith
  obtain ⟨d2, s2⟩ := half_split (c := σ * w / 2) (M := fullQ σ) fun x hx => by
    obtain ⟨h1, h2, h3, h4⟩ := hx
    change 0 ≤ σ * _ ∧ σ * _ ≤ w ∧ -(w / 2) ≤ _ ∧ _ ≤ w / 2
    rw [(ht_apply _ _).1, (ht_apply _ _).2]
    rcases hσ with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  rw [s1] at f1
  rw [s2] at f2
  obtain ⟨G1, hG1, hv1, r1⟩ := f1
  obtain ⟨G2, hG2, hv2, r2⟩ := f2
  obtain ⟨q, hq⟩ := Half.exists_iso (rq_iso (Real.pi / 2))
  have r0 : Half.RelG {q} (Metric.closedBall 0 1) (Metric.closedBall 0 1) := by
    have h0 : q 0 = 0 := by
      rw [hq]
      apply ext2
      · rw [rq0]; simp
      · rw [rq1]; simp
    have h1 := q.injective.injOn.bijOn_image (s := Metric.closedBall (0 : R2) 1)
    rw [q.image_closedBall, h0] at h1
    exact Half.RelG.of_bijOn h1 fun x _ => ⟨q, rfl, rfl⟩
  have r := Half.cancel_two d1 d2 ((r1.trans r0).trans r2)
  have e1 : {x | x ∈ fullD σ ∧ x 1 < 0} = DF σ False := by
    ext x
    exact ⟨fun h => ⟨h.1, Or.inl h.2⟩, fun h => ⟨h.1, h.2.elim id fun h => h.1.elim⟩⟩
  have e2 : {x | x ∈ fullQ σ ∧ x 1 < 0} = QF σ False := by
    ext x
    constructor
    · exact fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, Or.inl h.2⟩
    · intro h
      have h1 : x 1 < 0 := h.2.2.2.elim id fun h => h.1.elim
      exact ⟨⟨h.1, h.2.1, h.2.2.1, by linarith⟩, h1⟩
  rw [e1, e2] at r
  refine ⟨_, Half.cancelSet_finite ((hG1.image2 _ (finite_singleton q)).image2 _ hG2) _ _, ?_, r⟩
  intro k hk
  obtain ⟨g, ⟨_, ⟨g1, hg1, q', hq', rfl⟩, g2, hg2, rfl⟩, hk⟩ := Half.mem_cancelSet.1 hk
  have hQ : Qt ((g1.trans q').trans g2) := by
    obtain ⟨v, hv⟩ := hv1 g1 hg1
    obtain ⟨u, hu⟩ := hv2 g2 hg2
    refine ⟨1, -v 1 + u 0, v 0 + u 1, Or.inl rfl, fun x => ?_⟩
    change (g2 (q' (g1 x))) 0 = _ ∧ (g2 (q' (g1 x))) 1 = _
    rw [hv, hu, show q' = q from hq', hq, PiLp.add_apply, PiLp.add_apply, rq0, rq1, PiLp.add_apply, PiLp.add_apply, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    constructor <;> ring
  rcases hk with rfl | rfl | rfl | rfl
  · exact hQ
  · exact hQ.pre σ
  · exact hQ.post (σ * w / 2)
  · exact (hQ.pre σ).post (σ * w / 2)
theorem base_r {w d d' K : ℝ} (hw : w < 2) (h1 : (2 - w) ^ 2 < (w / 2) ^ 2) (hK : 0 < K)
    (h2 : d ^ 2 + (2 - w) ^ 2 < d' ^ 2 + K ^ 2) (h3 : d' ^ 2 < d ^ 2 + (w / 2) ^ 2) (hw0 : 0 < w) :
    ∃ r, 0 < r ∧ d ^ 2 < r ^ 2 ∧ d' ^ 2 < r ^ 2 ∧ 2 - w < Real.sqrt (r ^ 2 - d ^ 2) ∧ Real.sqrt (r ^ 2 - d ^ 2) < w / 2 ∧
      0 < Real.sqrt (r ^ 2 - d' ^ 2) ∧ Real.sqrt (r ^ 2 - d' ^ 2) < K := by
  obtain ⟨ρ, a, b⟩ := exists_between (show max (d' ^ 2) (d ^ 2 + (2 - w) ^ 2) < min (d ^ 2 + (w / 2) ^ 2) (d' ^ 2 + K ^ 2) from
    max_lt (lt_min h3 (by nlinarith)) (lt_min (by linarith) h2))
  obtain ⟨a1, a2⟩ := max_lt_iff.1 a
  obtain ⟨b1, b2⟩ := lt_min_iff.1 b
  have h0 : 0 < ρ := lt_of_le_of_lt (sq_nonneg _) a1
  refine ⟨Real.sqrt ρ, Real.sqrt_pos.2 h0, ?_⟩
  rw [Real.sq_sqrt h0.le]
  refine ⟨by nlinarith [sq_nonneg (2 - w)], a1, ?_, ?_, Real.sqrt_pos.2 (by linarith), ?_⟩
  · exact Real.lt_sqrt_of_sq_lt (by linarith)
  · rw [Real.sqrt_lt' (by linarith)]
    linarith
  · rw [Real.sqrt_lt' hK]
    linarith
theorem base {w X X' d d' : ℝ} (h1 : 3 / 2 < w) (h2 : w < 2) (hX : 0 < X) (hX2 : X < 2) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hd' : 0 ≤ d') (hd2 : d' < w / 2) (h : (d = 0 ∧ 0 ≤ X' ∧ X' ≤ w) ∨ X' = 0 ∨ X' = w) :
    ∃ r τ τ' : ℝ, (τ = 1 ∨ τ = -1) ∧ (τ' = 1 ∨ τ' = -1) ∧ 0 < r ∧ d ^ 2 < r ^ 2 ∧ d' ^ 2 < r ^ 2 ∧
      0 < X + τ * Real.sqrt (r ^ 2 - d ^ 2) ∧ X + τ * Real.sqrt (r ^ 2 - d ^ 2) < w ∧
      0 < X' + τ' * Real.sqrt (r ^ 2 - d' ^ 2) ∧ X' + τ' * Real.sqrt (r ^ 2 - d' ^ 2) < w := by
  have hs : (2 - w) ^ 2 < (w / 2) ^ 2 := by nlinarith
  have hd3 : d' ^ 2 < d ^ 2 + (w / 2) ^ 2 := by nlinarith [sq_nonneg d]
  obtain ⟨r, τ', ht, hr, a1, a2, a3, a4, a5, a6⟩ : ∃ r τ' : ℝ, (τ' = 1 ∨ τ' = -1) ∧ 0 < r ∧ d ^ 2 < r ^ 2 ∧ d' ^ 2 < r ^ 2 ∧
      2 - w < Real.sqrt (r ^ 2 - d ^ 2) ∧ Real.sqrt (r ^ 2 - d ^ 2) < w / 2 ∧
      0 < X' + τ' * Real.sqrt (r ^ 2 - d' ^ 2) ∧ X' + τ' * Real.sqrt (r ^ 2 - d' ^ 2) < w := by
    rcases h with ⟨h, h3, h4⟩ | h
    · obtain ⟨r, hr, a1, a2, a3, a4, a5, a6⟩ := base_r (K := w / 2) h2 hs (by linarith) (by rw [h]; nlinarith [sq_nonneg d']) hd3 (by linarith)
      rcases le_total X' (w / 2) with h5 | h5
      · exact ⟨r, 1, Or.inl rfl, hr, a1, a2, a3, a4, by linarith, by linarith⟩
      · exact ⟨r, -1, Or.inr rfl, hr, a1, a2, a3, a4, by linarith, by linarith⟩
    · obtain ⟨r, hr, a1, a2, a3, a4, a5, a6⟩ := base_r (K := w) h2 hs (by linarith) (by nlinarith [sq_nonneg d']) hd3 (by linarith)
      rcases h with h | h
      · exact ⟨r, 1, Or.inl rfl, hr, a1, a2, a3, a4, by linarith, by linarith⟩
      · exact ⟨r, -1, Or.inr rfl, hr, a1, a2, a3, a4, by linarith, by linarith⟩
  rcases le_total X (w / 2) with h5 | h5
  · exact ⟨r, 1, τ', Or.inl rfl, ht, hr, a1, a2, by linarith, by linarith, a5, a6⟩
  · exact ⟨r, -1, τ', Or.inr rfl, ht, hr, a1, a2, by linarith, by linarith, a5, a6⟩
theorem dmin {w a ε d1 : ℝ} (hε : ε = 1 ∨ ε = -1) (hd1 : 0 < d1) (h0 : 0 < ε * d1 + a) (h1 : ε * d1 + a < w) :
    ∃ m, 0 ≤ m ∧ m < d1 ∧ (∀ d, m < d → d < d1 → 0 < ε * d + a ∧ ε * d + a < w) ∧
      (∀ d, 0 ≤ d → 0 ≤ ε * d + a → ε * d + a ≤ w → m ≤ d) ∧
      ((m = 0 ∧ 0 ≤ ε * m + a ∧ ε * m + a ≤ w) ∨ ε * m + a = 0 ∨ ε * m + a = w) := by
  rcases hε with rfl | rfl
  · rcases le_total 0 a with h | h
    · exact ⟨0, le_rfl, hd1, fun d _ _ => ⟨by linarith, by linarith⟩, fun d h _ _ => h, Or.inl ⟨rfl, by linarith, by linarith⟩⟩
    · exact ⟨-a, by linarith, by linarith, fun d _ _ => ⟨by linarith, by linarith⟩, fun d _ _ _ => by linarith, Or.inr (Or.inl (by ring))⟩
  · rcases le_total a w with h | h
    · exact ⟨0, le_rfl, hd1, fun d _ _ => ⟨by linarith, by linarith⟩, fun d h _ _ => h, Or.inl ⟨rfl, by linarith, by linarith⟩⟩
    · exact ⟨a - w, by linarith, by linarith, fun d _ _ => ⟨by linarith, by linarith⟩, fun d _ _ _ => by linarith, Or.inr (Or.inr (by ring))⟩
def Wc (w σ s a b m η τ τ' : ℝ) : Set (R2 × ℝ) := {p | ((p.1 1) ^ 2 < p.2 ^ 2 ∧ (s * p.1 0 + b) ^ 2 < p.2 ^ 2) ∧
  (0 < σ * p.1 0 + τ * Real.sqrt (p.2 ^ 2 - (p.1 1) ^ 2) ∧ σ * p.1 0 + τ * Real.sqrt (p.2 ^ 2 - (p.1 1) ^ 2) < w) ∧
  (0 < σ * (-s * p.1 1 + a) + τ' * Real.sqrt (p.2 ^ 2 - (s * p.1 0 + b) ^ 2) ∧
    σ * (-s * p.1 1 + a) + τ' * Real.sqrt (p.2 ^ 2 - (s * p.1 0 + b) ^ 2) < w) ∧
  (-(s * p.1 0 + b) + (-p.1 1 - m) < p.2 - η ∧ 0 < p.2)}
theorem Wc_open (w σ s a b m η τ τ' : ℝ) : IsOpen (Wc w σ s a b m η τ τ') := by
  refine IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and ?_ ?_))) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)
def Sc (w σ s a b : ℝ) : Set R2 := {y | ((y 0 - σ) ^ 2 + (y 1) ^ 2 < 1 ∧ y 1 < 0) ∧
  (0 < σ * (-s * y 1 + a) ∧ σ * (-s * y 1 + a) < w) ∧ (-(w / 2) < s * y 0 + b ∧ s * y 0 + b < 0)}
theorem Sc_open (w σ s a b : ℝ) : IsOpen (Sc w σ s a b) := by
  refine IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and (IsOpen.and ?_ ?_) (IsOpen.and ?_ ?_)) <;>
    exact isOpen_lt (by fun_prop) (by fun_prop)
theorem nx {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (y : R2) : Nx (σ • (EuclideanSpace.single 0 1 : R2)) y = (y 1) ^ 2 := by
  unfold Nx
  rw [ine, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rcases hσ with rfl | rfl <;> ring
theorem nofixq {σ s a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s = 1 ∨ s = -1) {g : R2 → R2}
    (hg : ∀ x, (g x) 0 = -s * x 1 + a ∧ (g x) 1 = s * x 0 + b) (p q : ℝ)
    (h : g (p • (σ • (EuclideanSpace.single 0 1 : R2)) + q • (EuclideanSpace.single 1 1 : R2)) - g 0 =
        p • (σ • (EuclideanSpace.single 0 1 : R2)) + q • (EuclideanSpace.single 1 1 : R2) ∨
      g (p • (σ • (EuclideanSpace.single 0 1 : R2)) + q • (EuclideanSpace.single 1 1 : R2)) - g 0 =
        -(p • (σ • (EuclideanSpace.single 0 1 : R2)) + q • (EuclideanSpace.single 1 1 : R2))) : p = 0 ∧ q = 0 := by
  set v : R2 := p • (σ • (EuclideanSpace.single 0 1 : R2)) + q • (EuclideanSpace.single 1 1 : R2) with hv
  have v0 : v 0 = p * σ := by rw [hv]; simp
  have v1 : v 1 = q := by rw [hv]; simp
  have e0 : (g v - g 0) 0 = -s * q := by rw [PiLp.sub_apply, (hg v).1, (hg 0).1, v1]; simp
  have e1 : (g v - g 0) 1 = s * (p * σ) := by rw [PiLp.sub_apply, (hg v).2, (hg 0).2, v0]; simp
  rcases h with h | h <;> rw [h] at e0 e1
  · rw [v0] at e0; rw [v1] at e1
    rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> constructor <;> linarith
  · rw [PiLp.neg_apply, v0] at e0; rw [PiLp.neg_apply, v1] at e1
    rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> constructor <;> linarith
theorem lines {S : Set R2} {x : R2} (h : x ∈ interior S) : ∃ t > 0, ∀ u v : ℝ, |u| ≤ t → |v| ≤ t →
    (WithLp.toLp 2 ![x 0 + u, x 1 + v] : R2) ∈ S := by
  have hc : Continuous fun p : ℝ × ℝ => (WithLp.toLp 2 ![x 0 + p.1, x 1 + p.2] : R2) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · change Continuous fun p : ℝ × ℝ => x 0 + p.1
      fun_prop
    · change Continuous fun p : ℝ × ℝ => x 1 + p.2
      fun_prop
  have h0 : (WithLp.toLp 2 ![x 0 + 0, x 1 + 0] : R2) = x := by
    apply ext2
    · change x 0 + 0 = x 0
      ring
    · change x 1 + 0 = x 1
      ring
  have h1 : (fun p : ℝ × ℝ => (WithLp.toLp 2 ![x 0 + p.1, x 1 + p.2] : R2)) ⁻¹' interior S ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
    hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (by rw [h0]; exact h))
  obtain ⟨t, ht, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  refine ⟨t, ht, fun u v hu hv => interior_subset (h2 (a := (u, v)) ?_)⟩
  rw [mem_closedBall_iff_norm]
  change ‖((u - 0, v - 0) : ℝ × ℝ)‖ ≤ t
  rw [Prod.norm_mk, sub_zero, sub_zero]
  exact max_le hu hv
theorem disc_bd {σ x y : ℝ} (hσ : σ = 1 ∨ σ = -1) (hy : y < 0) (h : (x - σ) ^ 2 + y ^ 2 ≤ 1) :
    -y ≤ 1 ∧ 0 < σ * x ∧ σ * x < 2 := by
  have h5 : 0 < y ^ 2 := by nlinarith
  refine ⟨by nlinarith [sq_nonneg (x - σ)], ?_, ?_⟩
  · rcases hσ with rfl | rfl
    · by_contra hc
      nlinarith [sq_nonneg x]
    · by_contra hc
      nlinarith [sq_nonneg x]
  · rcases hσ with rfl | rfl
    · by_contra hc
      nlinarith [sq_nonneg (x - 2)]
    · by_contra hc
      nlinarith [sq_nonneg (x + 2)]
def Cc (w σ s a b : ℝ) : Set R2 := {y | ((y 0 - σ) ^ 2 + (y 1) ^ 2 ≤ 1 ∧ y 1 ≤ 0) ∧
  (0 ≤ σ * (-s * y 1 + a) ∧ σ * (-s * y 1 + a) ≤ w) ∧ (-(w / 2) ≤ s * y 0 + b ∧ s * y 0 + b ≤ 0)}
theorem sub_Cc {σ s a b : ℝ} (P : Prop) {g : R2 → R2} (hg : ∀ x, (g x) 0 = -s * x 1 + a ∧ (g x) 1 = s * x 0 + b) :
    {y | y ∈ DF σ P ∧ g y ∈ QF σ P} ⊆ Cc (Real.sqrt Real.pi) σ s a b := by
  rintro y ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩
  rw [(hg y).1] at h3 h4
  rw [(hg y).2] at h5 h6
  exact ⟨⟨(nle _ _).1 h1, h2.elim le_of_lt fun h => h.2.le⟩, ⟨h3, h4⟩, h5, h6.elim le_of_lt fun h => h.2.le⟩
theorem Sc_sub {σ s a b : ℝ} (P : Prop) {g : R2 → R2} (hg : ∀ x, (g x) 0 = -s * x 1 + a ∧ (g x) 1 = s * x 0 + b) :
    Sc (Real.sqrt Real.pi) σ s a b ⊆ {y | y ∈ DF σ P ∧ g y ∈ QF σ P} := by
  rintro y ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
  refine ⟨⟨(nle _ _).2 h1.le, Or.inl h2⟩, ?_⟩
  change 0 ≤ σ * (g y) 0 ∧ σ * (g y) 0 ≤ _ ∧ _ ≤ (g y) 1 ∧ ((g y) 1 < 0 ∨ (P ∧ (g y) 1 = 0))
  rw [(hg y).1, (hg y).2]
  exact ⟨h3.le, h4.le, h5.le, Or.inl h6⟩
theorem int_facts {w σ s a b : ℝ} (hσ : σ = 1 ∨ σ = -1) (hs : s = 1 ∨ s = -1) {S : Set R2} {x : R2}
    (hS : S ⊆ Cc w σ s a b) (hx : x ∈ interior S) :
    (-(w / 2) < s * x 0 + b ∧ s * x 0 + b < 0) ∧ x 1 < 0 ∧
      (0 < σ * s * -x 1 + σ * a ∧ σ * s * -x 1 + σ * a < w) ∧ (x 0 - σ) ^ 2 + (x 1) ^ 2 ≤ 1 := by
  obtain ⟨t, ht, hl⟩ := lines hx
  have ht' : |t| ≤ t := (abs_of_pos ht).le
  have ht'' : |-t| ≤ t := by rw [abs_neg]; exact ht'
  have h00 : |(0 : ℝ)| ≤ t := by rw [abs_zero]; exact ht.le
  obtain ⟨-, -, a1, a2⟩ := hS (hl t 0 ht' h00)
  obtain ⟨-, -, a3, a4⟩ := hS (hl (-t) 0 ht'' h00)
  obtain ⟨⟨-, a5⟩, ⟨a6, a7⟩, -⟩ := hS (hl 0 t h00 ht')
  obtain ⟨-, ⟨a8, a9⟩, -⟩ := hS (hl 0 (-t) h00 ht'')
  change -(w / 2) ≤ s * (x 0 + t) + b at a1
  change s * (x 0 + t) + b ≤ 0 at a2
  change -(w / 2) ≤ s * (x 0 + -t) + b at a3
  change s * (x 0 + -t) + b ≤ 0 at a4
  change x 1 + t ≤ 0 at a5
  change 0 ≤ σ * (-s * (x 1 + t) + a) at a6
  change σ * (-s * (x 1 + t) + a) ≤ w at a7
  change 0 ≤ σ * (-s * (x 1 + -t) + a) at a8
  change σ * (-s * (x 1 + -t) + a) ≤ w at a9
  refine ⟨?_, by linarith, ?_, (hS (interior_subset hx)).1.1⟩
  · clear a5 a6 a7 a8 a9
    rcases hs with rfl | rfl <;> constructor <;> linarith
  · clear a1 a2 a3 a4 a5
    rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> constructor <;> linarith
theorem height {s b t m : ℝ} (hs : s = 1 ∨ s = -1) (ht1 : 0 ≤ t) (ht2 : t ≤ 1) {u y : R2} (h1 : s * u 0 + b ≤ 0)
    (h2 : s * y 0 + b ≤ 0) (h3 : m ≤ -u 1) (h4 : m ≤ -y 1) :
    inner ℝ (EuclideanSpace.single 1 1 : R2) (rq (t * (s * (Real.pi / 2))) (u - y)) ≤ -(s * y 0 + b) + (-y 1 - m) := by
  rw [inz, rq1, PiLp.sub_apply, PiLp.sub_apply, show t * (s * (Real.pi / 2)) = s * (t * (Real.pi / 2)) by ring]
  have hpi := Real.pi_pos
  have hθ : 0 ≤ t * (Real.pi / 2) := by positivity
  have hθ' : t * (Real.pi / 2) ≤ Real.pi / 2 := by nlinarith
  generalize t * (Real.pi / 2) = θ at hθ hθ'
  have c1 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hθ'⟩
  have c2 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ (by linarith)
  have c3 := Real.cos_le_one θ
  have c4 := Real.sin_le_one θ
  have c5 : Real.sin (s * θ) * (u 0 - y 0) + Real.cos (s * θ) * (u 1 - y 1) =
      Real.sin θ * ((s * u 0 + b) - (s * y 0 + b)) + Real.cos θ * (u 1 - y 1) := by
    rcases hs with rfl | rfl
    · rw [one_mul]; ring
    · rw [neg_one_mul, Real.sin_neg, Real.cos_neg]; ring
  rw [c5]
  have c6 : Real.sin θ * ((s * u 0 + b) - (s * y 0 + b)) ≤ 1 * -(s * y 0 + b) :=
    (mul_le_mul_of_nonneg_left (by linarith) c2).trans (mul_le_mul_of_nonneg_right c4 (by linarith))
  have c7 : Real.cos θ * (u 1 - y 1) ≤ 1 * (-y 1 - m) :=
    (mul_le_mul_of_nonneg_left (by linarith) c1).trans (mul_le_mul_of_nonneg_right c3 (by linarith))
  linarith
theorem mem_Wc {w σ s a b m η τ τ' r u : ℝ} (hr : 0 < r) (hη : η = (r + (s * u + b)) / 2) (r7 : -(s * u + b) < r)
    (r1 : m ^ 2 < r ^ 2) (r2 : (-(s * u + b)) ^ 2 < r ^ 2)
    (r3 : 0 < σ * u + τ * Real.sqrt (r ^ 2 - m ^ 2)) (r4 : σ * u + τ * Real.sqrt (r ^ 2 - m ^ 2) < w)
    (r5 : 0 < σ * s * m + σ * a + τ' * Real.sqrt (r ^ 2 - (-(s * u + b)) ^ 2))
    (r6 : σ * s * m + σ * a + τ' * Real.sqrt (r ^ 2 - (-(s * u + b)) ^ 2) < w) :
    ((WithLp.toLp 2 ![u, -m] : R2), r) ∈ Wc w σ s a b m η τ τ' := by
  change (((-m) ^ 2 < r ^ 2 ∧ (s * u + b) ^ 2 < r ^ 2) ∧
    (0 < σ * u + τ * Real.sqrt (r ^ 2 - (-m) ^ 2) ∧ σ * u + τ * Real.sqrt (r ^ 2 - (-m) ^ 2) < w) ∧
    (0 < σ * (-s * -m + a) + τ' * Real.sqrt (r ^ 2 - (s * u + b) ^ 2) ∧
      σ * (-s * -m + a) + τ' * Real.sqrt (r ^ 2 - (s * u + b) ^ 2) < w) ∧
    (-(s * u + b) + (- -m - m) < r - η ∧ 0 < r))
  rw [neg_sq] at r2 r5 r6
  rw [neg_sq, show σ * (-s * -m + a) = σ * s * m + σ * a by ring]
  exact ⟨⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩, by rw [hη]; linarith, hr⟩
theorem line_cont (u r : ℝ) : Continuous fun d : ℝ => ((WithLp.toLp 2 ![u, -d] : R2), r) := by
  refine Continuous.prodMk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) continuous_const
  fin_cases i
  · exact continuous_const
  · exact continuous_neg
theorem good2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) {g : R2 ≃ᵢ R2} (hg : Qt g)
    (hS : (interior {y | y ∈ DF σ P ∧ g y ∈ QF σ P}).Nonempty) :
    Good (σ • (EuclideanSpace.single 0 1 : R2)) (EuclideanSpace.single 1 1) (Real.sqrt Real.pi) 2 (Real.sqrt Real.pi) g
      {y | y ∈ DF σ P ∧ g y ∈ QF σ P} := by
  obtain ⟨s, a, b, hs, hg⟩ := hg
  have hS' := sub_Cc (σ := σ) P hg
  have hSc := Sc_sub (σ := σ) P hg
  obtain ⟨w1, w2⟩ := sqrt_bd
  generalize Real.sqrt Real.pi = w at w1 w2 hS' hSc ⊢
  obtain ⟨x, hx⟩ := hS
  obtain ⟨b1, b2, b3, b4⟩ := int_facts hσ hs hS' hx
  have hε : σ * s = 1 ∨ σ * s = -1 := by rcases hσ with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num
  obtain ⟨m, m0, m1, m2, m3, m4⟩ := dmin hε (neg_pos.2 b2) b3.1 b3.2
  have m3' : ∀ y ∈ Cc w σ s a b, m ≤ -y 1 := by
    rintro y ⟨⟨-, u2⟩, ⟨u3, u4⟩, -⟩
    exact m3 (-y 1) (by linarith) (by linarith) (by linarith)
  obtain ⟨hx1, hX⟩ := disc_bd hσ b2 b4
  obtain ⟨r, τ, τ', hτ, hτ', hr, r1, r2, r3, r4, r5, r6⟩ := base (X := σ * x 0) (X' := σ * s * m + σ * a) (d := m) (d' := -(s * x 0 + b))
    w1 w2 hX.1 hX.2 m0 (by linarith) (by linarith [b1.2]) (by linarith [b1.1]) m4
  have r7 : -(s * x 0 + b) < r := lt_of_pow_lt_pow_left₀ 2 hr.le r2
  obtain ⟨η, hη⟩ : ∃ η, η = (r + (s * x 0 + b)) / 2 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; linarith
  have hm := mem_Wc hr hη r7 r1 r2 r3 r4 r5 r6
  obtain ⟨δ, hδ, h5⟩ := Metric.isOpen_iff.1 ((Wc_open w σ s a b m η τ τ').preimage (line_cont (x 0) r)) m hm
  obtain ⟨d, hd1, hd2⟩ := exists_between (show m < min (m + δ) (-x 1) from lt_min (by linarith) m1)
  obtain ⟨hd2, hd3⟩ := lt_min_iff.1 hd2
  have h6 : ((WithLp.toLp 2 ![x 0, -d] : R2), r) ∈ Wc w σ s a b m η τ τ' := h5 (by
    rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith)
  obtain ⟨O1, V, hO1, hV, hy1, hrV, hOV⟩ := isOpen_prod_iff.1 (Wc_open w σ s a b m η τ τ') _ _ h6
  obtain ⟨δ', hδ', hV'⟩ := Metric.isOpen_iff.1 hV r hrV
  have hyS : (WithLp.toLp 2 ![x 0, -d] : R2) ∈ Sc w σ s a b := by
    change ((x 0 - σ) ^ 2 + (-d) ^ 2 < 1 ∧ -d < 0) ∧ (0 < σ * (-s * -d + a) ∧ σ * (-s * -d + a) < w) ∧
      (-(w / 2) < s * x 0 + b ∧ s * x 0 + b < 0)
    rw [show σ * (-s * -d + a) = σ * s * d + σ * a by ring]
    have h8 : (-d) ^ 2 < (x 1) ^ 2 := by nlinarith
    exact ⟨⟨by linarith, by linarith⟩, m2 d hd1 hd3, b1⟩
  refine ⟨O1 ∩ Sc w σ s a b, max 0 (r - δ'), r + δ', τ, τ', η, _, hO1.inter (Sc_open _ _ _ _ _), ⟨_, hy1, hyS⟩,
    fun y hy => hSc hy.2, le_max_left _ _, max_lt (by linarith) (by linarith), hη0, hτ, hτ', rq_path hs hg,
    nofixq hσ hs hg, ?_⟩
  rintro y ⟨hy1, hy2⟩ ρ ⟨hρ1, hρ2⟩
  have h7 : (y, ρ) ∈ Wc w σ s a b m η τ τ' := hOV ⟨hy1, hV' (by
    rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [(max_lt_iff.1 hρ1).2])⟩
  obtain ⟨⟨k1, k2⟩, ⟨k3, k4⟩, ⟨k5, k6⟩, k7, k8⟩ := h7
  rw [nx hσ, nx hσ, ine, ine, (hg y).1, (hg y).2]
  refine ⟨k1, k2, ?_⟩
  rintro D D' hD hD'
  have j1 : 0 < D := by rw [hD]; exact k3
  have j2 : D < w := by rw [hD]; exact k4
  have j3 : 0 < D' := by rw [hD']; exact k5
  have j4 : D' < w := by rw [hD']; exact k6
  refine ⟨j1, by linarith, j3, j4, by linarith, by linarith, ?_⟩
  rintro t ⟨ht1, ht2⟩ u hu
  have hy := hS' (hSc hy2)
  exact (height hs ht1 ht2 (hS' hu).2.2.2 hy.2.2.2 (m3' u (hS' hu)) (m3' y hy)).trans k7.le
theorem low_convex (P : Prop) : Convex ℝ {x : R2 | x 1 < 0 ∨ (P ∧ x 1 = 0)} := by
  intro x hx y hy p q hp hq hpq
  have h1 : (p • x + q • y : R2) 1 = p * x 1 + q * y 1 := by simp
  change _ ∨ _
  rw [h1]
  have key : ∀ u : R2, (u 1 < 0 ∨ (P ∧ u 1 = 0)) → u 1 ≤ 0 := fun u h => h.elim le_of_lt fun h => h.2.le
  have k1 := key x hx
  have k2 := key y hy
  by_cases hP : P
  · rcases (show p * x 1 + q * y 1 ≤ 0 by nlinarith).lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hP, h⟩
  · have j1 : x 1 < 0 := hx.elim id fun h => (hP h.1).elim
    have j2 : y 1 < 0 := hy.elim id fun h => (hP h.1).elim
    left
    rcases hp.eq_or_lt with h | h
    · obtain rfl : q = 1 := by linarith
      rw [← h]
      linarith
    · nlinarith
theorem QF_sub (σ : ℝ) (P : Prop) : QF σ P ⊆ fullQ σ := by
  rintro x ⟨h1, h2, h3, h4⟩
  have h5 := sqrt_bd.1
  refine ⟨h1, h2, h3, ?_⟩
  rcases h4 with h | h
  · linarith
  · linarith [h.2]
theorem DF_convex (σ : ℝ) (P : Prop) : Convex ℝ (DF σ P) := by
  have h : DF σ P = Metric.closedBall (EuclideanSpace.single 0 σ) 1 ∩ {x : R2 | x 1 < 0 ∨ (P ∧ x 1 = 0)} := by
    ext x
    rw [mem_inter_iff, mem_closedBall_iff_norm]
    rfl
  rw [h]
  refine (convex_closedBall _ _).inter ?_
  exact low_convex P
theorem QF_convex (σ : ℝ) (P : Prop) : Convex ℝ (QF σ P) := by
  have h : QF σ P = fullQ σ ∩ {x : R2 | x 1 < 0 ∨ (P ∧ x 1 = 0)} := by
    ext x
    constructor
    · exact fun h => ⟨QF_sub σ P h, h.2.2.2⟩
    · exact fun h => ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.2⟩
  rw [h]
  exact (fullQ_convex σ).inter (low_convex P)
theorem hdeg2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) (g : R2 ≃ᵢ R2) {x x' : R2} (hx : x ∈ DF σ P) (hx' : x' ∈ DF σ P)
    (hne : x' ≠ x) (h1 : x 1 ≠ 0) (h1' : x' 1 ≠ 0) (hg : g x ∈ QF σ P) (hg' : g x' ∈ QF σ P) :
    (interior {y | y ∈ DF σ P ∧ g y ∈ QF σ P}).Nonempty := by
  have hT : Convex ℝ (g ⁻¹' QF σ P) := Half.convex_pre g (QF_convex σ P)
  have hTi : (interior (g ⁻¹' QF σ P)).Nonempty := by
    obtain ⟨y, hy⟩ := int_QF hσ P
    refine ⟨g.symm y, ?_⟩
    have := preimage_interior_subset_interior_preimage g.continuous (t := QF σ P)
    refine this ?_
    change g (g.symm y) ∈ interior (QF σ P)
    rwa [g.apply_symm_apply]
  have hb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' ∈ interior (Metric.closedBall (EuclideanSpace.single 0 σ : R2) 1) :=
    strictConvex_closedBall ℝ _ _ (mem_closedBall_iff_norm.2 hx.1) (mem_closedBall_iff_norm.2 hx'.1) hne.symm
      (by norm_num) (by norm_num) (by norm_num)
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' ∈ g ⁻¹' QF σ P := hT hg hg' (by norm_num) (by norm_num) (by norm_num)
  have ho : IsOpen (interior (Metric.closedBall (EuclideanSpace.single 0 σ : R2) 1) ∩ {y : R2 | y 1 < 0}) :=
    isOpen_interior.inter (isOpen_lt (by fun_prop) (by fun_prop))
  have hl : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' : R2) 1 < 0 := by
    have a1 : x 1 < 0 := hx.2.elim id fun h => (h1 h.2).elim
    have a2 : x' 1 < 0 := hx'.2.elim id fun h => (h1' h.2).elim
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    linarith
  have hcl : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x' ∈ closure (interior (g ⁻¹' QF σ P)) := by
    rw [hT.closure_interior_eq_closure_of_nonempty_interior hTi]
    exact subset_closure hm
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.1 hcl _ ho ⟨hb, hl⟩
  refine ⟨y, interior_maximal ?_ (ho.inter isOpen_interior) ⟨hy, hy'⟩⟩
  rintro u ⟨⟨u1, u2⟩, u3⟩
  exact ⟨⟨mem_closedBall_iff_norm.1 (interior_subset u1), Or.inl u2⟩, (interior_subset u3 : u ∈ g ⁻¹' QF σ P)⟩
theorem Qt.shift {g g' : R2 ≃ᵢ R2} (h : Qt g) {u v : R2} (hg : ∀ x, g' x = g (x + u) + v) : Qt g' := by
  obtain ⟨s, a, b, hs, h⟩ := h
  refine ⟨s, -s * u 1 + a + v 0, s * u 0 + b + v 1, hs, fun x => ?_⟩
  rw [hg, PiLp.add_apply, PiLp.add_apply, (h _).1, (h _).2, PiLp.add_apply, PiLp.add_apply]
  constructor <;> ring
theorem DF_diff (σ : ℝ) (P : Prop) : DF σ P \ {x | inner ℝ (EuclideanSpace.single 1 1 : R2) x = 0} = DF σ False := by
  ext x
  simp only [mem_diff, mem_setOf_eq, inz, DF]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, Or.inl (h2.elim id fun h => (h3 h.2).elim)⟩
  · rintro ⟨h1, h2⟩
    have h4 := h2.elim id fun h => h.1.elim
    exact ⟨⟨h1, Or.inl h4⟩, h4.ne⟩
theorem QF_diff (σ : ℝ) (P : Prop) : QF σ P \ {x | inner ℝ (EuclideanSpace.single 1 1 : R2) x = 0} = QF σ False := by
  ext x
  simp only [mem_diff, mem_setOf_eq, inz, QF]
  constructor
  · rintro ⟨⟨h1, h2, h0, h4⟩, h3⟩
    exact ⟨h1, h2, h0, Or.inl (h4.elim id fun h => (h3 h.2).elim)⟩
  · rintro ⟨h1, h2, h0, h3⟩
    have h4 := h3.elim id fun h => h.1.elim
    exact ⟨⟨h1, h2, h0, Or.inl h4⟩, h4.ne⟩
theorem wdata2 {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (P : Prop) :
    WData (σ • (EuclideanSpace.single 0 1 : R2)) (EuclideanSpace.single 1 1) (Real.sqrt Real.pi) 2 (Real.sqrt Real.pi)
      (DF σ P) (QF σ P) := by
  obtain ⟨G, hG, hQ, hr⟩ := rel_half hσ
  have hz : (EuclideanSpace.single 1 1 : R2) ≠ 0 := by simp
  obtain ⟨G', Λ, hG', hΛ, hΛ', hsh, H⟩ := Half.generic_pieces2 MeasureTheory.volume (ι := Unit) (κ := Unit)
    (U := fun _ => DF σ P) (V := fun _ => QF σ P)
    (fun _ => DF_convex σ P) (fun _ => int_DF hσ P) (fun _ => (fullD_bdd hσ).subset fun x hx => hx.1)
    (fun _ => QF_convex σ P) (fun _ => int_QF hσ P) (fun _ => (fullQ_bdd hσ).subset fun x hx => QF_sub σ P hx)
    hG hz (by rw [iUnion_const, iUnion_const, DF_diff, QF_diff]; exact hr) (by
      rintro g - - - x hx h1 h2 - ⟨x', hx', hne, h1', h2', -⟩
      rw [inz] at h1 h1'
      exact hdeg2 hσ P g hx hx' hne h1 h1' h2 h2')
  rw [iUnion_const, iUnion_const] at H
  let G2 : Set (R2 ≃ᵢ R2) := {g | g ∈ G' ∧ (interior {y | y ∈ DF σ P ∧ g y ∈ QF σ P}).Nonempty}
  have hG2 : G2.Finite := hG'.subset fun g hg => hg.1
  haveI := hG2.fintype
  let e := Fintype.equivFin G2
  refine ⟨Fintype.card G2, fun i => (e.symm i : R2 ≃ᵢ R2), fun i => {y | y ∈ DF σ P ∧ (e.symm i : R2 ≃ᵢ R2) y ∈ QF σ P},
    Λ, hΛ, hΛ', fun i => ⟨fun x hx => hx.1, fun x hx => hx.2⟩, fun i => ?_, fun C hC C' hC' h1 h2 => ?_⟩
  · obtain ⟨g, hg, a, b, h⟩ := hsh _ (e.symm i).2.1
    exact good2 hσ P ((hQ g hg).shift h) (e.symm i).2.2
  · obtain ⟨f, hf⟩ := H C hC C' hC' h1 h2
    choose k hk i j k1 k2 k3 k4 using hf
    refine ⟨f, fun x => e ⟨k x, hk x, k4 x⟩, fun x => ?_⟩
    change ((x : R2) ∈ DF σ P ∧ (e.symm (e ⟨k x, hk x, k4 x⟩) : R2 ≃ᵢ R2) x ∈ QF σ P) ∧
      (f x : R2) = (e.symm (e ⟨k x, hk x, k4 x⟩) : R2 ≃ᵢ R2) x
    rw [e.symm_apply_apply]
    exact ⟨⟨k1 x, k3 x⟩, k2 x⟩
end Wd
namespace Wd
open Set
theorem avoid {B : Set ℝ} (hB : B.Countable) {a b : ℝ} (h : a < b) : ∃ t ∈ Ioo a b, t ∉ B := by
  obtain ⟨t, h1, h2⟩ := (hB.dense_compl ℝ).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨t, h2, h1⟩
theorem cnt_aff {T : Set ℝ} (hT : T.Countable) (c : ℝ) {h : ℝ} (hh : h ≠ 0) : {t : ℝ | c + t * h ∈ T}.Countable :=
  hT.preimage (f := fun t : ℝ => c + t * h) fun _ _ hst => mul_right_cancel₀ hh (add_left_cancel hst)
theorem cnt_quad {a b c : ℝ} (h : ¬ (a = 0 ∧ b = 0 ∧ c = 0)) : {t : ℝ | a * t ^ 2 + b * t + c = 0}.Countable := by
  rcases eq_empty_or_nonempty {t : ℝ | a * t ^ 2 + b * t + c = 0} with h0 | ⟨s, hs⟩
  · rw [h0]
    exact countable_empty
  · refine ((finite_singleton (-b / a - s)).insert s).countable.mono fun t ht => ?_
    have hs' : a * s ^ 2 + b * s + c = 0 := hs
    have ht' : a * t ^ 2 + b * t + c = 0 := ht
    have h1 : (t - s) * (a * (t + s) + b) = 0 := by linear_combination ht' - hs'
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact Or.inl (sub_eq_zero.1 h2)
    · by_cases ha : a = 0
      · subst ha
        have hb : b = 0 := by linarith
        subst hb
        exact (h ⟨rfl, rfl, by linarith⟩).elim
      · right
        change t = -b / a - s
        field_simp
        linarith
theorem seqc {A : Type*} [Countable A] (Q : A → A → ℝ → ℝ → Prop)
    (h1 : ∀ a b s, a ≠ b → {t | Q a b s t}.Countable) (h2 : ∀ a b t, a ≠ b → {s | Q a b s t}.Countable)
    (B : A → Set ℝ) (hB : ∀ a, (B a).Countable) (l u : A → ℝ) (hlu : ∀ a, l a < u a) :
    ∃ t : A → ℝ, ∀ a, (t a ∈ Ioo (l a) (u a) ∧ t a ∉ B a) ∧ ∀ b, a ≠ b → ¬ Q a b (t a) (t b) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat A
  have key : ∀ (b : A) (h : ∀ a, f a < f b → ℝ), ∃ s, s ∈ Ioo (l b) (u b) ∧ s ∉ B b ∧
      ∀ a (hab : f a < f b), ¬ Q a b (h a hab) s ∧ ¬ Q b a s (h a hab) := by
    intro b h
    obtain ⟨s, hs, hs'⟩ := avoid (B := B b ∪ ⋃ a, ⋃ hab : f a < f b, ({t | Q a b (h a hab) t} ∪ {t | Q b a t (h a hab)}))
      ((hB b).union (countable_iUnion fun a => countable_iUnion fun hab => by
        have hne : a ≠ b := fun h => by
          rw [h] at hab
          exact lt_irrefl _ hab
        exact (h1 a b _ hne).union (h2 b a _ hne.symm))) (hlu b)
    refine ⟨s, hs, fun h => hs' (Or.inl h), fun a hab => ⟨fun hq => hs' (Or.inr ?_), fun hq => hs' (Or.inr ?_)⟩⟩
    · exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨hab, Or.inl hq⟩⟩
    · exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨hab, Or.inr hq⟩⟩
  choose F hF using key
  have wf : WellFounded fun a b : A => f a < f b := InvImage.wf f Nat.lt_wfRel.wf
  obtain ⟨t, ht⟩ : ∃ t : A → ℝ, ∀ b, t b = F b fun a _ => t a :=
    ⟨wf.fix (C := fun _ => ℝ) fun b ih => F b ih, fun b => wf.fix_eq _ b⟩
  have hG := fun b => hF b fun a _ => t a
  refine ⟨t, fun a => ⟨?_, fun b hab hq => ?_⟩⟩
  · rw [ht a]
    exact ⟨(hG a).1, (hG a).2.1⟩
  · rcases lt_or_gt_of_ne (fun h => hab (hf h)) with h | h
    · refine ((hG b).2.2 a h).1 ?_
      rwa [← ht b]
    · refine ((hG a).2.2 b h).2 ?_
      rwa [← ht a]
theorem pickc {A κ : Type*} [Countable A] [Countable κ] {u c : κ → A → ℝ} {D : κ → κ → Set ℝ} {E : κ → Set ℝ}
    (hD : ∀ k k', (D k k').Countable) (hE : ∀ k, (E k).Countable) (hc : ∀ k a, c k a ≠ 0)
    (hcc : ∀ a k k', k ≠ k' → c k a ≠ c k' a ∨ D k k' = ∅) {B : A → Set ℝ} (hB : ∀ a, (B a).Countable)
    {δ : A → ℝ} (hδ : ∀ a, 0 < δ a) :
    ∃ t : A → ℝ, ∀ a, 0 < t a ∧ t a < δ a ∧ t a ∉ B a ∧ (∀ k, u k a + t a * c k a ∉ E k) ∧
      ∀ b k k', (u k a + t a * c k a) - (u k' b + t b * c k' b) ∈ D k k' → a = b ∧ k = k' := by
  have e1 : ∀ k k' a (s : ℝ), {t | s - (u k' a + t * c k' a) ∈ D k k'}.Countable := fun k k' a s => by
    refine (cnt_aff (hD k k') (s - u k' a) (neg_ne_zero.2 (hc k' a))).mono fun t ht => ?_
    change s - u k' a + t * -c k' a ∈ D k k'
    rw [show s - u k' a + t * -c k' a = s - (u k' a + t * c k' a) by ring]
    exact ht
  have e2 : ∀ k k' a (s : ℝ), {t | (u k a + t * c k a) - s ∈ D k k'}.Countable := fun k k' a s => by
    refine (cnt_aff (hD k k') (u k a - s) (hc k a)).mono fun t ht => ?_
    change u k a - s + t * c k a ∈ D k k'
    rw [show u k a - s + t * c k a = u k a + t * c k a - s by ring]
    exact ht
  have e3 : ∀ a k k', {t | k ≠ k' ∧ (u k a + t * c k a) - (u k' a + t * c k' a) ∈ D k k'}.Countable := fun a k k' => by
    by_cases hk : k = k'
    · exact countable_empty.mono fun t ht => ht.1 hk
    · rcases hcc a k k' hk with h | h
      · refine (cnt_aff (hD k k') (u k a - u k' a) (sub_ne_zero.2 h)).mono fun t ht => ?_
        change u k a - u k' a + t * (c k a - c k' a) ∈ D k k'
        rw [show u k a - u k' a + t * (c k a - c k' a) = u k a + t * c k a - (u k' a + t * c k' a) by ring]
        exact ht.2
      · rw [h]
        exact countable_empty.mono fun t ht => ht.2
  obtain ⟨t, ht⟩ := seqc (fun a b s t => ∃ k k', (u k a + s * c k a) - (u k' b + t * c k' b) ∈ D k k')
    (fun a b s _ => by
      simp only [setOf_exists]
      exact countable_iUnion fun k => countable_iUnion fun k' => e1 k k' b _)
    (fun a b t _ => by
      simp only [setOf_exists]
      exact countable_iUnion fun k => countable_iUnion fun k' => e2 k k' a _)
    (fun a => B a ∪ ((⋃ k, {t | u k a + t * c k a ∈ E k}) ∪
      ⋃ k, ⋃ k', {t | k ≠ k' ∧ (u k a + t * c k a) - (u k' a + t * c k' a) ∈ D k k'}))
    (fun a => (hB a).union ((countable_iUnion fun k => cnt_aff (hE k) _ (hc k a)).union
      (countable_iUnion fun k => countable_iUnion fun k' => e3 a k k')))
    (fun _ => 0) δ hδ
  refine ⟨t, fun a => ⟨(ht a).1.1.1, (ht a).1.1.2, fun h => (ht a).1.2 (Or.inl h),
    fun k h => (ht a).1.2 (Or.inr (Or.inl (mem_iUnion.2 ⟨k, h⟩))), fun b k k' h => ?_⟩⟩
  by_cases hab : a = b
  · subst hab
    exact ⟨rfl, by_contra fun hk => (ht a).1.2 (Or.inr (Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨k', hk, h⟩⟩)))⟩
  · exact ((ht a).2 b hab ⟨k, k', h⟩).elim
section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem dirs (s : List F) (h0 : ∀ v ∈ s, v ≠ 0) : ∃ w : F, ∀ v ∈ s, inner ℝ w v ≠ 0 := by
  induction s with
  | nil => exact ⟨0, fun v hv => (List.not_mem_nil hv).elim⟩
  | cons v s ih =>
    obtain ⟨w, hw⟩ := ih fun v hv => h0 v (List.mem_cons_of_mem _ hv)
    have hv := h0 v List.mem_cons_self
    have hc : ({t : ℝ | inner ℝ w v + t * inner ℝ v v ∈ ({0} : Set ℝ)} ∪
        ⋃ u ∈ {u | u ∈ s}, {t : ℝ | 0 * t ^ 2 + inner ℝ v u * t + inner ℝ w u = 0}).Countable :=
      (cnt_aff (countable_singleton 0) _ (inner_self_ne_zero.2 hv)).union
        (Set.Countable.biUnion s.finite_toSet.countable fun u hu => cnt_quad fun h => hw u hu h.2.2)
    obtain ⟨t, -, ht⟩ := avoid hc one_pos
    refine ⟨w + t • v, fun u hu h => ?_⟩
    rw [inner_add_left, real_inner_smul_left] at h
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ht (Or.inl h)
    · refine ht (Or.inr (mem_biUnion (x := u) hu ?_))
      change 0 * t ^ 2 + inner ℝ v u * t + inner ℝ w u = 0
      linarith
theorem linp (g : F ≃ᵢ F) : ∃ G : F ≃ₗᵢ[ℝ] F, (∀ x, G x = g x - g 0) ∧ (∀ x w (t : ℝ), g (x + t • w) = g x + t • G w) ∧
    ∀ (x w y : F) (t : ℝ), inner ℝ (g (x + t • w)) y = inner ℝ (g x) y + t * inner ℝ w (G.symm y) := by
  have h0 := g.toRealLinearIsometryEquiv_apply
  have h1 : ∀ x w (t : ℝ), g (x + t • w) = g x + t • g.toRealLinearIsometryEquiv w := by
    intro x w t
    have a := h0 (x + t • w)
    have b := h0 x
    rw [map_add, map_smul, b] at a
    rw [← eq_sub_iff_add_eq.1 a]
    abel
  refine ⟨g.toRealLinearIsometryEquiv, h0, h1, fun x w y t => ?_⟩
  rw [h1, inner_add_left, real_inner_smul_left, LinearIsometryEquiv.inner_map_eq_flip]
theorem nsq_ab {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) (a b : ℝ) : ‖a • e + b • z‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, he, hz, real_inner_smul_left, real_inner_smul_right, hez, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring
theorem nofx {e z : F} {g : F → F} {G : F ≃ₗᵢ[ℝ] F} (hG : ∀ x, G x = g x - g 0)
    (hg : ∀ a b : ℝ, (g (a • e + b • z) - g 0 = a • e + b • z ∨ g (a • e + b • z) - g 0 = -(a • e + b • z)) → a = 0 ∧ b = 0)
    {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) :
    (a • e + b • z) - G.symm (a • e + b • z) ≠ 0 ∧ (a • e + b • z) + G.symm (a • e + b • z) ≠ 0 := by
  constructor <;> intro h
  · refine hab (hg a b (Or.inl ?_))
    rw [← hG]
    have := congrArg G (sub_eq_zero.1 h)
    rwa [G.apply_symm_apply] at this
  · refine hab (hg a b (Or.inr ?_))
    rw [← hG]
    have := congrArg G (eq_neg_of_add_eq_zero_left h)
    rwa [map_neg, G.apply_symm_apply] at this
theorem nonorm {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) (G : F ≃ₗᵢ[ℝ] F)
    {a b a' b' : ℝ} (hab : a ^ 2 + b ^ 2 ≠ a' ^ 2 + b' ^ 2) : (a • e + b • z) - G.symm (a' • e + b' • z) ≠ 0 := by
  intro h
  have := congrArg (fun v => ‖v‖ ^ 2) (sub_eq_zero.1 h)
  simp only [LinearIsometryEquiv.norm_map] at this
  rw [nsq_ab he hz hez, nsq_ab he hz hez] at this
  exact hab this
theorem fn_eq (e z : F) (lam : ℝ) (g : F → F) (k : Fin 4) (p : F) : fn e z lam g k p = fn e z 0 g k p + lam * hh z g k p := by
  fin_cases k <;> simp only [fn, hh] <;> ring
theorem choose_eps {ι : Type*} [Finite ι] {e : ι → F} {z : F}
    {g : ι → F → F} {x : ι → F} (hx : Function.Injective fun a : ι × Fin 4 => hh z (g a.1) a.2 (x a.1))
    {T : AddSubgroup ℝ} (hT : (T : Set ℝ).Countable) {M ε₀ : ℝ} (hM : 0 < M) (hε₀ : 0 < ε₀) :
    ∃ ε, 0 < ε ∧ ε ≤ ε₀ ∧ ∀ a b : ι × Fin 4,
      fn (e a.1) z (40 * M / ε) (g a.1) a.2 (x a.1) - fn (e b.1) z (40 * M / ε) (g b.1) b.2 (x b.1) ∈ T → a = b := by
  have hc : (⋃ a : ι × Fin 4, ⋃ b : ι × Fin 4, {l : ℝ | a ≠ b ∧
      fn (e a.1) z l (g a.1) a.2 (x a.1) - fn (e b.1) z l (g b.1) b.2 (x b.1) ∈ T}).Countable := by
    refine countable_iUnion fun a => countable_iUnion fun b => ?_
    by_cases hab : a = b
    · exact countable_empty.mono fun t ht => ht.1 hab
    · refine (cnt_aff hT (fn (e a.1) z 0 (g a.1) a.2 (x a.1) - fn (e b.1) z 0 (g b.1) b.2 (x b.1))
        (sub_ne_zero.2 fun h => hab (hx h))).mono fun t ht => ?_
      have h2 := ht.2
      rw [fn_eq, fn_eq (e b.1)] at h2
      change _ + t * (hh z (g a.1) a.2 (x a.1) - hh z (g b.1) b.2 (x b.1)) ∈ (T : Set ℝ)
      refine (congrArg (fun y => y ∈ (T : Set ℝ)) ?_).mpr h2
      ring
  obtain ⟨ε, ⟨h1, h2⟩, h3⟩ := avoid (hc.preimage (f := fun ε : ℝ => 40 * M * ε⁻¹) fun s t h =>
    inv_injective (mul_left_cancel₀ (by positivity) h)) hε₀
  refine ⟨ε, h1, h2.le, fun a b h => by_contra fun hab => h3 ?_⟩
  exact mem_iUnion.2 ⟨a, mem_iUnion.2 ⟨b, hab, h⟩⟩
noncomputable def psi (f : Fin 4 → F → ℝ) (z : F) (g : F → F) : Fin 4 ⊕ Bool → F → ℝ
  | .inl k => f k
  | .inr false => fun p => inner ℝ z p
  | .inr true => fun p => inner ℝ z (g p)
def DD (T Z : Set ℝ) : Fin 4 ⊕ Bool → Fin 4 ⊕ Bool → Set ℝ
  | .inl _, .inl _ => T
  | .inr false, .inr false => Z
  | .inr true, .inr true => Z
  | _, _ => ∅
def EE (Z : Set ℝ) : Fin 4 ⊕ Bool → Set ℝ
  | .inl _ => ∅
  | .inr _ => Z
theorem DD_cnt {T Z : Set ℝ} (hT : T.Countable) (hZ : Z.Countable) (k k' : Fin 4 ⊕ Bool) : (DD T Z k k').Countable := by
  rcases k with k | (_ | _) <;> rcases k' with k' | (_ | _) <;> first | exact hT | exact hZ | exact countable_empty
theorem EE_cnt {Z : Set ℝ} (hZ : Z.Countable) (k : Fin 4 ⊕ Bool) : (EE Z k).Countable := by
  rcases k with k | b
  · exact countable_empty
  · exact hZ
theorem DD_ne {T Z : Set ℝ} {c : Fin 4 ⊕ Bool → ℝ} (hc : ∀ k k' : Fin 4, k ≠ k' → c (.inl k) ≠ c (.inl k'))
    (k k' : Fin 4 ⊕ Bool) (h : k ≠ k') : c k ≠ c k' ∨ DD T Z k k' = ∅ := by
  rcases k with k | (_ | _) <;> rcases k' with k' | (_ | _) <;>
    first | exact Or.inr rfl | exact (h rfl).elim | exact Or.inl (hc k k' fun h' => h (congrArg _ h'))
theorem slopes {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {g : F ≃ᵢ F}
    (hg : ∀ a b : ℝ, (g (a • e + b • z) - g 0 = a • e + b • z ∨ g (a • e + b • z) - g 0 = -(a • e + b • z)) → a = 0 ∧ b = 0)
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ (w : F) (c : Fin 4 ⊕ Bool → ℝ), (∀ k x t, psi (fn e z lam g) z g k (x + t • w) = psi (fn e z lam g) z g k x + t * c k) ∧
      (∀ k, c k ≠ 0) ∧ ∀ k k' : Fin 4, k ≠ k' → c (.inl k) ≠ c (.inl k') := by
  obtain ⟨G, hG, -, hG2⟩ := linp g
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz
    exact zero_ne_one hz
  have e1 : ∀ l : ℝ, (1 : ℝ) • e + l • z ≠ 0 := fun l h => by
    have := nsq_ab he hz hez 1 l
    rw [h, norm_zero] at this
    nlinarith [sq_nonneg l]
  have s0 : ∀ v : F, v ≠ 0 → G.symm v ≠ 0 := fun v hv h => hv (by
    have := congrArg G h
    rwa [G.apply_symm_apply, map_zero] at this)
  have d0 : ∀ l : ℝ, ((1 : ℝ) • e + l • z) - G.symm ((1 : ℝ) • e + l • z) ≠ 0 := fun l =>
    (nofx hG hg fun h => one_ne_zero h.1).1
  have hl2 := mul_pos hlam hlam
  obtain ⟨w, hw⟩ := dirs [z, G.symm z, (1 : ℝ) • e + lam • z, (1 : ℝ) • e + (2 * lam) • z, G.symm ((1 : ℝ) • e + lam • z),
      G.symm ((1 : ℝ) • e + (2 * lam) • z), ((1 : ℝ) • e + lam • z) - G.symm ((1 : ℝ) • e + lam • z),
      ((1 : ℝ) • e + (2 * lam) • z) - G.symm ((1 : ℝ) • e + (2 * lam) • z),
      ((1 : ℝ) • e + lam • z) - G.symm ((1 : ℝ) • e + (2 * lam) • z),
      ((1 : ℝ) • e + (2 * lam) • z) - G.symm ((1 : ℝ) • e + lam • z)] (by
    simp only [List.forall_mem_cons]
    exact ⟨z0, s0 _ z0, e1 _, e1 _, s0 _ (e1 _), s0 _ (e1 _), d0 _, d0 _, nonorm he hz hez G fun h => by nlinarith,
      nonorm he hz hez G fun h => by nlinarith, fun v hv => (List.not_mem_nil hv).elim⟩)
  simp only [List.forall_mem_cons, inner_sub_right, inner_add_right, real_inner_smul_right, map_add, map_smul, one_mul] at hw
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, -⟩ := hw
  have n01 : inner ℝ w e + lam * inner ℝ w z ≠ inner ℝ w e + 2 * lam * inner ℝ w z := fun h =>
    w1 ((mul_eq_zero.1 (show lam * inner ℝ w z = 0 by linarith)).resolve_left hlam.ne')
  have n23 : inner ℝ w (G.symm e) + lam * inner ℝ w (G.symm z) ≠ inner ℝ w (G.symm e) + 2 * lam * inner ℝ w (G.symm z) := fun h =>
    w2 ((mul_eq_zero.1 (show lam * inner ℝ w (G.symm z) = 0 by linarith)).resolve_left hlam.ne')
  have n02 := sub_ne_zero.1 w7
  have n13 := sub_ne_zero.1 w8
  have n03 := sub_ne_zero.1 w9
  have n12 := sub_ne_zero.1 w10
  refine ⟨w, Sum.elim ![inner ℝ w e + lam * inner ℝ w z, inner ℝ w e + 2 * lam * inner ℝ w z,
    inner ℝ w (G.symm e) + lam * inner ℝ w (G.symm z), inner ℝ w (G.symm e) + 2 * lam * inner ℝ w (G.symm z)]
    (fun b => cond b (inner ℝ w (G.symm z)) (inner ℝ w z)), ?_, ?_, ?_⟩
  · rintro (k | (_ | _)) x t
    · fin_cases k
      · change inner ℝ (x + t • w) e + lam * inner ℝ (x + t • w) z =
          inner ℝ x e + lam * inner ℝ x z + t * (inner ℝ w e + lam * inner ℝ w z)
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        ring
      · change inner ℝ (x + t • w) e + 2 * lam * inner ℝ (x + t • w) z =
          inner ℝ x e + 2 * lam * inner ℝ x z + t * (inner ℝ w e + 2 * lam * inner ℝ w z)
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        ring
      · change inner ℝ (g (x + t • w)) e + lam * inner ℝ (g (x + t • w)) z =
          inner ℝ (g x) e + lam * inner ℝ (g x) z + t * (inner ℝ w (G.symm e) + lam * inner ℝ w (G.symm z))
        rw [hG2, hG2]
        ring
      · change inner ℝ (g (x + t • w)) e + 2 * lam * inner ℝ (g (x + t • w)) z =
          inner ℝ (g x) e + 2 * lam * inner ℝ (g x) z + t * (inner ℝ w (G.symm e) + 2 * lam * inner ℝ w (G.symm z))
        rw [hG2, hG2]
        ring
    · change inner ℝ z (x + t • w) = inner ℝ z x + t * inner ℝ w z
      rw [inner_add_right, real_inner_smul_right, real_inner_comm w z]
    · change inner ℝ z (g (x + t • w)) = inner ℝ z (g x) + t * inner ℝ w (G.symm z)
      rw [real_inner_comm _ z, hG2, real_inner_comm _ z]
  · rintro (k | (_ | _))
    · fin_cases k
      · exact w3
      · exact w4
      · exact w5
      · exact w6
    · exact w1
    · exact w2
  · intro k k' hk
    fin_cases k <;> fin_cases k' <;>
      first | exact (hk rfl).elim | exact n01 | exact n01.symm | exact n23 | exact n23.symm | exact n02 | exact n02.symm |
        exact n13 | exact n13.symm | exact n03 | exact n03.symm | exact n12 | exact n12.symm
theorem small_step {O : Set F} (hO : IsOpen O) {x : F} (hx : x ∈ O) (w : F) : ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → x + t • w ∈ O := by
  have hc : Continuous fun t : ℝ => x + t • w := by fun_prop
  have h0 : (0 : ℝ) ∈ (fun t : ℝ => x + t • w) ⁻¹' O := by
    change x + (0 : ℝ) • w ∈ O
    rwa [zero_smul, add_zero]
  obtain ⟨δ, hδ, h⟩ := Metric.isOpen_iff.1 (hO.preimage hc) 0 h0
  refine ⟨δ, hδ, fun t ht ht' => h ?_⟩
  rw [mem_ball_iff_norm, sub_zero, Real.norm_eq_abs, abs_of_pos ht]
  exact ht'
theorem clusters [FiniteDimensional ℝ F] {ι : Type*} [Finite ι]
    {e : ι → F} {z : F}
    (he : ∀ i, ‖e i‖ = 1) (hz : ‖z‖ = 1) (hez : ∀ i, inner ℝ (e i) z = 0) {g : ι → (F ≃ᵢ F)} {x : ι → F} {O : ι → Set F}
    (hO : ∀ i, IsOpen (O i) ∧ x i ∈ O i)
    (hg : ∀ i, ∀ a b : ℝ, (g i (a • e i + b • z) - g i 0 = a • e i + b • z ∨ g i (a • e i + b • z) - g i 0 = -(a • e i + b • z)) →
      a = 0 ∧ b = 0)
    {T : AddSubgroup ℝ} (hT : (T : Set ℝ).Countable) {Z : Set ℝ} (hZ : Z.Countable) {lam : ℝ} (hlam : 0 < lam)
    (hx : ∀ a b : ι × Fin 4, fn (e a.1) z lam (g a.1) a.2 (x a.1) - fn (e b.1) z lam (g b.1) b.2 (x b.1) ∈ T → a = b)
    (hx1 : ∀ i, inner ℝ z (x i) ∉ Z ∧ inner ℝ z (g i (x i)) ∉ Z)
    (hx2 : ∀ i j, i ≠ j → inner ℝ z (x i) - inner ℝ z (x j) ∉ Z ∧ inner ℝ z (g i (x i)) - inner ℝ z (g j (x j)) ∉ Z) :
    ∃ K : ι → Set F, (∀ i, (K i).Countable ∧ x i ∈ K i ∧ x i ∈ closure (K i \ {x i}) ∧ K i ⊆ O i) ∧
      (∀ i, ∀ p ∈ K i, inner ℝ z p ∉ Z ∧ inner ℝ z (g i p) ∉ Z) ∧
      (∀ i j, ∀ p ∈ K i, ∀ q ∈ K j, inner ℝ z p - inner ℝ z q ∈ Z → i = j ∧ p = q) ∧
      (∀ i j, ∀ p ∈ K i, ∀ q ∈ K j, inner ℝ z (g i p) - inner ℝ z (g j q) ∈ Z → i = j ∧ p = q) ∧
      ∀ a b : ι × Fin 4, ∀ p ∈ K a.1, ∀ q ∈ K b.1,
        fn (e a.1) z lam (g a.1) a.2 p - fn (e b.1) z lam (g b.1) b.2 q ∈ T → a = b ∧ p = q := by
  choose w c c1 c2 c3 using fun i => slopes (he i) hz (hez i) (hg i) hlam
  have hδ : ∀ a : ι × ℕ, ∃ δ > 0, ∀ t : ℝ, 0 < t → t < δ → x a.1 + t • w a.1 ∈ O a.1 ∩ Metric.ball (x a.1) (1 / ((a.2 : ℝ) + 1)) :=
    fun a => small_step ((hO a.1).1.inter Metric.isOpen_ball) ⟨(hO a.1).2, Metric.mem_ball_self (by positivity)⟩ _
  choose δ hδ0 hδ using hδ
  let ps : ι → Fin 4 ⊕ Bool → F → ℝ := fun i => psi (fn (e i) z lam (g i)) z (g i)
  have cD := DD_cnt hT hZ
  obtain ⟨t, ht⟩ := pickc (A := ι × ℕ) (κ := Fin 4 ⊕ Bool) (u := fun k a => ps a.1 k (x a.1)) (c := fun k a => c a.1 k)
    (D := DD T Z) (E := EE Z) cD (EE_cnt hZ) (fun k a => c2 a.1 k) (fun a => DD_ne (c3 a.1))
    (B := fun a => ⋃ j, ⋃ k, ⋃ k', ({t | ps a.1 k (x a.1) - ps j k' (x j) + t * c a.1 k ∈ DD T Z k k'} ∪
      {t | ps j k (x j) - ps a.1 k' (x a.1) + t * -c a.1 k' ∈ DD T Z k k'}))
    (fun a => countable_iUnion fun j => countable_iUnion fun k => countable_iUnion fun k' =>
      (cnt_aff (cD k k') _ (c2 a.1 k)).union (cnt_aff (cD k k') _ (neg_ne_zero.2 (c2 a.1 k')))) hδ0
  let p : ι → Option ℕ → F := fun i o => o.elim (x i) fun n => x i + t (i, n) • w i
  have hb : ∀ i j k k', ps i k (x i) - ps j k' (x j) ∈ DD T Z k k' → i = j ∧ k = k' := by
    rintro i j (k | (_ | _)) (k' | (_ | _)) h
    · have h1 := hx (i, k) (j, k') h
      exact ⟨congrArg Prod.fst h1, congrArg (fun a : ι × Fin 4 => (.inl a.2 : Fin 4 ⊕ Bool)) h1⟩
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact ⟨by_contra fun hij => (hx2 i j hij).1 h, rfl⟩
    · exact h.elim
    · exact h.elim
    · exact h.elim
    · exact ⟨by_contra fun hij => (hx2 i j hij).2 h, rfl⟩
  have key : ∀ i j o o' k k', ps i k (p i o) - ps j k' (p j o') ∈ DD T Z k k' → i = j ∧ k = k' ∧ o = o' := by
    rintro i j (_ | n) (_ | m) k k' h
    · exact ⟨(hb i j k k' h).1, (hb i j k k' h).2, rfl⟩
    · refine ((ht (j, m)).2.2.1 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨k', Or.inr ?_⟩⟩⟩)).elim
      change ps i k (x i) - ps j k' (x j + t (j, m) • w j) ∈ DD T Z k k' at h
      rw [show ps j k' (x j + t (j, m) • w j) = _ from c1 j k' _ _] at h
      change ps i k (x i) - ps j k' (x j) + t (j, m) * -c j k' ∈ DD T Z k k'
      refine (congrArg (fun y => y ∈ DD T Z k k') ?_).mpr h
      ring
    · refine ((ht (i, n)).2.2.1 (mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨k', Or.inl ?_⟩⟩⟩)).elim
      change ps i k (x i + t (i, n) • w i) - ps j k' (x j) ∈ DD T Z k k' at h
      rw [show ps i k (x i + t (i, n) • w i) = _ from c1 i k _ _] at h
      change ps i k (x i) - ps j k' (x j) + t (i, n) * c i k ∈ DD T Z k k'
      refine (congrArg (fun y => y ∈ DD T Z k k') ?_).mpr h
      ring
    · change ps i k (x i + t (i, n) • w i) - ps j k' (x j + t (j, m) • w j) ∈ DD T Z k k' at h
      rw [show ps i k (x i + t (i, n) • w i) = _ from c1 i k _ _, show ps j k' (x j + t (j, m) • w j) = _ from c1 j k' _ _] at h
      obtain ⟨h1, h2⟩ := (ht (i, n)).2.2.2.2 (j, m) k k' h
      exact ⟨congrArg Prod.fst h1, h2, congrArg (fun a : ι × ℕ => some a.2) h1⟩
  have keyE : ∀ i o k, ps i k (p i o) ∉ EE Z k := by
    rintro i (_ | n) k h
    · rcases k with k | (_ | _)
      · exact h
      · exact (hx1 i).1 h
      · exact (hx1 i).2 h
    · change ps i k (x i + t (i, n) • w i) ∈ EE Z k at h
      rw [show ps i k (x i + t (i, n) • w i) = _ from c1 i k _ _] at h
      exact (ht (i, n)).2.2.2.1 k h
  refine ⟨fun i => range (p i), fun i => ⟨countable_range _, ⟨none, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have h1 := (hδ (i, n) _ (ht (i, n)).1 (ht (i, n)).2.1).2
    refine ⟨p i (some n), ⟨⟨some n, rfl⟩, fun h => ?_⟩, ?_⟩
    · have h2 : t (i, n) • w i = 0 := by
        have h3 : x i + t (i, n) • w i = x i := h
        exact left_eq_add.1 h3.symm
      have h3 := (smul_eq_zero.1 h2).resolve_left (ht (i, n)).1.ne'
      have h4 := c1 i (.inr false) (x i) 1
      rw [h3, smul_zero, add_zero, one_mul] at h4
      exact c2 i (.inr false) (left_eq_add.1 h4)
    · rw [dist_comm]
      exact lt_trans h1 hn
  · rintro _ ⟨_ | n, rfl⟩
    · exact (hO i).2
    · exact (hδ (i, n) _ (ht (i, n)).1 (ht (i, n)).2.1).1
  · rintro i _ ⟨o, rfl⟩
    exact ⟨keyE i o (.inr false), keyE i o (.inr true)⟩
  · rintro i j _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ h
    obtain ⟨rfl, -, rfl⟩ := key i j o o' (.inr false) (.inr false) h
    exact ⟨rfl, rfl⟩
  · rintro i j _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ h
    obtain ⟨rfl, -, rfl⟩ := key i j o o' (.inr true) (.inr true) h
    exact ⟨rfl, rfl⟩
  · rintro ⟨i, k⟩ ⟨j, k'⟩ _ ⟨o, rfl⟩ _ ⟨o', rfl⟩ h
    obtain ⟨h1, h2, h3⟩ := key i j o o' (.inl k) (.inl k') h
    subst h1 h3
    exact ⟨Prod.ext rfl (Sum.inl.inj h2), rfl⟩
theorem slopes2 {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {g : F ≃ᵢ F}
    (hg : ∀ a b : ℝ, (g (a • e + b • z) - g 0 = a • e + b • z ∨ g (a • e + b • z) - g 0 = -(a • e + b • z)) → a = 0 ∧ b = 0) :
    ∃ (w : F) (c : Fin 4 ⊕ Bool → ℝ) (q : ℝ), (∀ k x t, psi (hh z g) z g k (x + t • w) = psi (hh z g) z g k x + t * c k) ∧
      (∀ k, c k ≠ 0) ∧ (∀ k k' : Fin 4, k ≠ k' → c (.inl k) ≠ c (.inl k')) ∧ q ≠ 0 ∧
      ∀ x, ∃ b d, ∀ t : ℝ, Nx e (x + t • w) - Nx e (g (x + t • w)) = q * t ^ 2 + b * t + d := by
  obtain ⟨G, hG, hG1, hG2⟩ := linp g
  have ez : (0 : ℝ) • e + (1 : ℝ) • z = z := by rw [zero_smul, one_smul, zero_add]
  have ee : (1 : ℝ) • e + (0 : ℝ) • z = e := by rw [zero_smul, one_smul, add_zero]
  have ez2 : (0 : ℝ) • e + (2 : ℝ) • z = (2 : ℝ) • z := by rw [zero_smul, zero_add]
  have z0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hz
    exact zero_ne_one hz
  have s0 : G.symm z ≠ 0 := fun h => z0 (by
    have := congrArg G h
    rwa [G.apply_symm_apply, map_zero] at this)
  have d1 := nofx (a := 0) (b := 1) hG hg fun h => one_ne_zero h.2
  have d2 := nofx (a := 1) (b := 0) hG hg fun h => one_ne_zero h.1
  have d3 := nonorm (a := 0) (b := 1) (a' := 0) (b' := 2) he hz hez G (by norm_num)
  have d4 := nonorm (a := 0) (b := 2) (a' := 0) (b' := 1) he hz hez G (by norm_num)
  rw [ez] at d1
  rw [ee] at d2
  rw [ez, ez2] at d3
  rw [ez, ez2] at d4
  obtain ⟨w, hw⟩ := dirs [z, G.symm z, z - G.symm z, e - G.symm e, e + G.symm e, z - G.symm ((2 : ℝ) • z), (2 : ℝ) • z - G.symm z] (by
    simp only [List.forall_mem_cons]
    exact ⟨z0, s0, d1.1, d2.1, d2.2, d3, d4, fun v hv => (List.not_mem_nil hv).elim⟩)
  simp only [List.forall_mem_cons, inner_sub_right, inner_add_right, real_inner_smul_right, map_smul] at hw
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, -⟩ := hw
  have n01 : inner ℝ w z ≠ 2 * inner ℝ w z := fun h => w1 (by linarith)
  have n23 : inner ℝ w (G.symm z) ≠ 2 * inner ℝ w (G.symm z) := fun h => w2 (by linarith)
  have n02 := sub_ne_zero.1 w3
  have n13 : 2 * inner ℝ w z ≠ 2 * inner ℝ w (G.symm z) := fun h => w3 (by linarith)
  have n03 := sub_ne_zero.1 w6
  have n12 := sub_ne_zero.1 w7
  refine ⟨w, Sum.elim ![inner ℝ w z, 2 * inner ℝ w z, inner ℝ w (G.symm z), 2 * inner ℝ w (G.symm z)]
    (fun b => cond b (inner ℝ w (G.symm z)) (inner ℝ w z)),
    -((inner ℝ w e - inner ℝ w (G.symm e)) * (inner ℝ w e + inner ℝ w (G.symm e))), ?_, ?_, ?_, neg_ne_zero.2 (mul_ne_zero w4 w5), fun x => ?_⟩
  · rintro (k | (_ | _)) x t
    · fin_cases k
      · change inner ℝ (x + t • w) z = inner ℝ x z + t * inner ℝ w z
        rw [inner_add_left, real_inner_smul_left]
      · change 2 * inner ℝ (x + t • w) z = 2 * inner ℝ x z + t * (2 * inner ℝ w z)
        rw [inner_add_left, real_inner_smul_left]
        ring
      · exact hG2 x w z t
      · change 2 * inner ℝ (g (x + t • w)) z = 2 * inner ℝ (g x) z + t * (2 * inner ℝ w (G.symm z))
        rw [hG2]
        ring
    · change inner ℝ z (x + t • w) = inner ℝ z x + t * inner ℝ w z
      rw [inner_add_right, real_inner_smul_right, real_inner_comm w z]
    · change inner ℝ z (g (x + t • w)) = inner ℝ z (g x) + t * inner ℝ w (G.symm z)
      rw [real_inner_comm _ z, hG2, real_inner_comm _ z]
  · rintro (k | (_ | _))
    · fin_cases k
      · exact w1
      · exact mul_ne_zero two_ne_zero w1
      · exact w2
      · exact mul_ne_zero two_ne_zero w2
    · exact w1
    · exact w2
  · intro k k' hk
    fin_cases k <;> fin_cases k' <;>
      first | exact (hk rfl).elim | exact n01 | exact n01.symm | exact n23 | exact n23.symm | exact n02 | exact n02.symm |
        exact n13 | exact n13.symm | exact n03 | exact n03.symm | exact n12 | exact n12.symm
  · refine ⟨2 * inner ℝ x w - 2 * inner ℝ (g x) (G w) - 2 * inner ℝ x e * inner ℝ w e + 2 * inner ℝ (g x) e * inner ℝ w (G.symm e),
      ‖x‖ ^ 2 - inner ℝ x e ^ 2 - (‖g x‖ ^ 2 - inner ℝ (g x) e ^ 2), fun t => ?_⟩
    unfold Nx
    rw [hG2, hG1, norm_add_sq_real, norm_add_sq_real, norm_smul, norm_smul, G.norm_map, inner_add_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right]
    ring
theorem wcnt {a b u u' s s' N N' : ℝ} (hab : ¬ (a = 0 ∧ b = 0)) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1) (hN : N ≠ N') (c : ℝ) :
    {r : ℝ | (0 < r ∧ N < r ^ 2 ∧ N' < r ^ 2) ∧
      a * (u + s * Real.sqrt (r ^ 2 - N)) + b * (u' + s' * Real.sqrt (r ^ 2 - N')) = c}.Countable := by
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs2' : s' ^ 2 = 1 := by rcases hs' with rfl | rfl <;> norm_num
  refine MapsTo.countable_of_injOn (f := fun r => Real.sqrt (r ^ 2 - N))
    (t := {p : ℝ | (a ^ 2 - b ^ 2) * p ^ 2 + (-(2 * a * s * (c - a * u - b * u'))) * p +
      ((c - a * u - b * u') ^ 2 - b ^ 2 * (N - N')) = 0}) ?_ ?_ (cnt_quad ?_)
  · rintro r ⟨⟨-, h2, h3⟩, h4⟩
    have p2 := Real.sq_sqrt (sub_nonneg.2 h2.le)
    have q2 := Real.sq_sqrt (sub_nonneg.2 h3.le)
    change (a ^ 2 - b ^ 2) * Real.sqrt (r ^ 2 - N) ^ 2 + (-(2 * a * s * (c - a * u - b * u'))) * Real.sqrt (r ^ 2 - N) +
      ((c - a * u - b * u') ^ 2 - b ^ 2 * (N - N')) = 0
    generalize Real.sqrt (r ^ 2 - N) = p at *
    generalize Real.sqrt (r ^ 2 - N') = q at *
    have h5 : b * s' * q = (c - a * u - b * u') - a * s * p := by linarith
    have h6 : b ^ 2 * q ^ 2 = ((c - a * u - b * u') - a * s * p) ^ 2 := by
      rw [← h5]
      linear_combination (-(b ^ 2 * q ^ 2)) * hs2'
    linear_combination (-1 : ℝ) * h6 - a ^ 2 * p ^ 2 * hs2 - b ^ 2 * p2 + b ^ 2 * q2
  · rintro r ⟨⟨h1, h2, -⟩, -⟩ r' ⟨⟨h1', h2', -⟩, -⟩ h
    have h3 := (Real.sqrt_inj (sub_nonneg.2 h2.le) (sub_nonneg.2 h2'.le)).1 h
    exact (sq_eq_sq₀ h1.le h1'.le).1 (by linarith)
  · rintro ⟨h1, h2, h3⟩
    have hbN : b ^ 2 ≠ 0 → c - a * u - b * u' ≠ 0 := fun hb h => by
      rw [h] at h3
      have : b ^ 2 * (N - N') = 0 := by linarith
      exact (mul_ne_zero hb (sub_ne_zero.2 hN)) this
    by_cases ha : a = 0
    · subst ha
      exact hab ⟨rfl, pow_eq_zero_iff two_ne_zero |>.1 (by linarith)⟩
    · have hb : b ^ 2 ≠ 0 := by
        rw [← sub_eq_zero.1 h1]
        exact pow_ne_zero 2 ha
      have hs0 : s ≠ 0 := fun h => by
        rw [h] at hs2
        norm_num at hs2
      exact (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hs0) (hbN hb))) h2
noncomputable def cw : Fin 5 → ℝ × ℝ := ![(1, 0), (0, 1), (1 / 2, 1 / 2), (3 / 4, 1 / 4), (1 / 4, 3 / 4)]
theorem cw_ne (m : Fin 5) : ¬ ((cw m).1 = 0 ∧ (cw m).2 = 0) := by
  fin_cases m <;> simp [cw]
theorem place_cases (D D' : ℝ) : ∃ m : Fin 5, (D + D') / 2 + |D - D'| / 2 / 2 = (cw m).1 * D + (cw m).2 * D' := by
  rcases le_total D D' with h | h
  · refine ⟨4, ?_⟩
    change _ = 1 / 4 * D + 3 / 4 * D'
    rw [abs_of_nonpos (by linarith)]
    ring
  · refine ⟨3, ?_⟩
    change _ = 3 / 4 * D + 1 / 4 * D'
    rw [abs_of_nonneg (by linarith)]
    ring
theorem markers {ι : Type*} [Finite ι] {e : ι → F} {z : F}
    (he : ∀ i, ‖e i‖ = 1) (hz : ‖z‖ = 1) (hez : ∀ i, inner ℝ (e i) z = 0) {L Lu Lv : ℝ} {g : ι → (F ≃ᵢ F)} {S : ι → Set F}
    (hG : ∀ i, Good (e i) z L Lu Lv (g i) (S i)) {Z : Set ℝ} (hZ : Z.Countable) :
    ∃ (x : ι → F) (O : ι → Set F) (r η D D' : ι → ℝ) (A : ι → ℝ → F → F),
      (∀ i, IsOpen (O i) ∧ x i ∈ O i ∧ O i ⊆ S i ∧ 0 < r i ∧ 0 < η i ∧ Half.IsPath (g i) (A i) ∧
        Nx (e i) (x i) < r i ^ 2 ∧ Nx (e i) (g i (x i)) < r i ^ 2 ∧
        (inner ℝ (x i) (e i) - D i) ^ 2 + Nx (e i) (x i) = r i ^ 2 ∧
        (inner ℝ (g i (x i)) (e i) - D' i) ^ 2 + Nx (e i) (g i (x i)) = r i ^ 2 ∧
        0 < D i ∧ D i < Lu ∧ 0 < D' i ∧ D' i < Lv ∧ (D i + D' i) / 2 + |D i - D' i| / 2 / 2 < L ∧
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ S i, inner ℝ z (A i t (s - x i)) ≤ r i - η i) ∧
      Function.Injective D ∧ Function.Injective D' ∧
      (∀ i k, D i ≠ D' i → (D i + D' i) / 2 ≠ D k) ∧ (∀ i k, D i ≠ D' i → (D i + D' i) / 2 ≠ D' k) ∧
      (∀ i k, i ≠ k → D i ≠ D' i → D k ≠ D' k → (D i + D' i) / 2 ≠ (D k + D' k) / 2) ∧
      (∀ i k, i ≠ k → D i ≠ D' i → D k ≠ D' k →
        (D i + D' i) / 2 + |D i - D' i| / 2 / 2 ≠ (D k + D' k) / 2 + |D k - D' k| / 2 / 2) ∧
      (Function.Injective fun a : ι × Fin 4 => hh z (g a.1) a.2 (x a.1)) ∧
      (∀ i, inner ℝ z (x i) ∉ Z ∧ inner ℝ z (g i (x i)) ∉ Z) ∧
      ∀ i j, i ≠ j → inner ℝ z (x i) - inner ℝ z (x j) ∉ Z ∧ inner ℝ z (g i (x i)) - inner ℝ z (g j (x j)) ∉ Z := by
  choose O lo hi σ σ' η A hO hOn hOS hlo hlh hη hσ hσ' hA hg hr using hG
  choose o ho using hOn
  choose w c q c1 c2 c3 hq hN using fun i => slopes2 (he i) hz (hez i) (hg i)
  choose b d hN using fun i => hN i (o i)
  choose δ hδ0 hδ using fun i => small_step (hO i) (ho i) (w i)
  let ps : ι → Fin 4 ⊕ Bool → F → ℝ := fun i => psi (hh z (g i)) z (g i)
  obtain ⟨t, ht⟩ := pickc (A := ι) (κ := Fin 4 ⊕ Bool) (u := fun k i => ps i k (o i)) (c := fun k i => c i k)
    (D := DD {0} Z) (E := EE Z) (DD_cnt (countable_singleton 0) hZ) (EE_cnt hZ) (fun k i => c2 i k) (fun i => DD_ne (c3 i))
    (B := fun i => {t | q i * t ^ 2 + b i * t + d i = 0}) (fun i => cnt_quad fun h => hq i h.1) hδ0
  obtain ⟨x, hx⟩ : ∃ x : ι → F, ∀ i, x i = o i + t i • w i := ⟨_, fun i => rfl⟩
  have hxO : ∀ i, x i ∈ O i := fun i => by
    rw [hx]
    exact hδ i _ (ht i).1 (ht i).2.1
  have hxN : ∀ i, Nx (e i) (x i) ≠ Nx (e i) (g i (x i)) := fun i h => (ht i).2.2.1 (by
    change q i * t i ^ 2 + b i * t i + d i = 0
    rw [← hN, ← hx, h, sub_self])
  have hp : ∀ i k, ps i k (x i) = ps i k (o i) + t i * c i k := fun i k => by
    rw [hx]
    exact c1 i k _ _
  have hE : ∀ i k, ps i k (x i) ∉ EE Z k := fun i k => by
    rw [hp]
    exact (ht i).2.2.2.1 k
  have hP : ∀ i j k k', ps i k (x i) - ps j k' (x j) ∈ DD {0} Z k k' → i = j ∧ k = k' := fun i j k k' h => by
    rw [hp, hp] at h
    exact (ht i).2.2.2.2 j k k' h
  let V : ι → Fin 5 → ℝ → ℝ := fun i m r => (cw m).1 * (inner ℝ (x i) (e i) + σ i * Real.sqrt (r ^ 2 - Nx (e i) (x i))) +
    (cw m).2 * (inner ℝ (g i (x i)) (e i) + σ' i * Real.sqrt (r ^ 2 - Nx (e i) (g i (x i))))
  have hV : ∀ i m a, {r | r ∈ Ioo (lo i) (hi i) ∧ V i m r = a}.Countable := fun i m a =>
    (wcnt (u := inner ℝ (x i) (e i)) (u' := inner ℝ (g i (x i)) (e i)) (cw_ne m) (hσ i) (hσ' i) (hxN i) a).mono fun r h =>
      by exact ⟨⟨(hlo i).trans_lt h.1.1, (hr i _ (hxO i) r h.1).1, (hr i _ (hxO i) r h.1).2.1⟩, h.2⟩
  obtain ⟨r, hrr⟩ := seqc (fun i k s t => s ∈ Ioo (lo i) (hi i) ∧ t ∈ Ioo (lo k) (hi k) ∧ ∃ m m', V i m s = V k m' t)
    (fun i k s _ => (countable_iUnion fun m => countable_iUnion fun m' => hV k m' (V i m s)).mono fun t h => by
      obtain ⟨-, h2, m, m', h3⟩ := h
      exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨m', h2, h3.symm⟩⟩)
    (fun i k s _ => (countable_iUnion fun m => countable_iUnion fun m' => hV i m (V k m' s)).mono fun t h => by
      obtain ⟨h2, -, m, m', h3⟩ := h
      exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨m', h2, h3⟩⟩)
    (fun _ => ∅) (fun _ => countable_empty) lo hi hlh
  have hrI := fun i => (hrr i).1.1
  obtain ⟨D, hD⟩ : ∃ D : ι → ℝ, ∀ i, D i = inner ℝ (x i) (e i) + σ i * Real.sqrt (r i ^ 2 - Nx (e i) (x i)) := ⟨_, fun i => rfl⟩
  obtain ⟨D', hD'⟩ : ∃ D' : ι → ℝ, ∀ i, D' i = inner ℝ (g i (x i)) (e i) + σ' i * Real.sqrt (r i ^ 2 - Nx (e i) (g i (x i))) :=
    ⟨_, fun i => rfl⟩
  have sep : ∀ i k, i ≠ k → ∀ m m', (cw m).1 * D i + (cw m).2 * D' i ≠ (cw m').1 * D k + (cw m').2 * D' k := by
    intro i k hik m m' h
    rw [hD, hD, hD', hD'] at h
    exact (hrr i).2 k hik ⟨hrI i, hrI k, m, m', h⟩
  have s0 : ∀ i, (cw 0).1 * D i + (cw 0).2 * D' i = D i := fun i => by
    change 1 * D i + 0 * D' i = D i
    ring
  have s1 : ∀ i, (cw 1).1 * D i + (cw 1).2 * D' i = D' i := fun i => by
    change 0 * D i + 1 * D' i = D' i
    ring
  have s2 : ∀ i, (cw 2).1 * D i + (cw 2).2 * D' i = (D i + D' i) / 2 := fun i => by
    change 1 / 2 * D i + 1 / 2 * D' i = _
    ring
  have hsq : ∀ (a s u N : ℝ), (s = 1 ∨ s = -1) → N < u ^ 2 → (a - (a + s * Real.sqrt (u ^ 2 - N))) ^ 2 + N = u ^ 2 := by
    intro a s u N hs h
    have h1 := Real.sq_sqrt (sub_nonneg.2 h.le)
    rcases hs with rfl | rfl <;> linear_combination h1
  refine ⟨x, O, r, η, D, D', A, fun i => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hr i _ (hxO i) _ (hrI i)
    obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := h3 _ _ (hD i) (hD' i)
    refine ⟨hO i, hxO i, hOS i, (hlo i).trans_lt (hrI i).1, hη i, hA i, h1, h2, ?_, ?_, j1, j2, j3, j4, ?_, j7⟩
    · rw [hD]
      exact hsq _ _ _ _ (hσ i) h1
    · rw [hD']
      exact hsq _ _ _ _ (hσ' i) h2
    · rcases abs_cases (D i - D' i) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  · intro i k h
    by_contra hik
    refine sep i k hik 0 0 ?_
    rw [s0, s0]
    exact h
  · intro i k h
    by_contra hik
    refine sep i k hik 1 1 ?_
    rw [s1, s1]
    exact h
  · intro i k hi h
    by_cases hik : i = k
    · subst hik
      exact hi (by linarith)
    · refine sep i k hik 2 0 ?_
      rw [s2, s0]
      exact h
  · intro i k hi h
    by_cases hik : i = k
    · subst hik
      exact hi (by linarith)
    · refine sep i k hik 2 1 ?_
      rw [s2, s1]
      exact h
  · intro i k hik _ _ h
    refine sep i k hik 2 2 ?_
    rw [s2, s2]
    exact h
  · intro i k hik _ _ h
    obtain ⟨m, hm⟩ := place_cases (D i) (D' i)
    obtain ⟨m', hm'⟩ := place_cases (D k) (D' k)
    exact sep i k hik m m' (by rw [← hm, ← hm', h])
  · rintro ⟨i, k⟩ ⟨j, k'⟩ h
    obtain ⟨h1, h2⟩ := hP i j (.inl k) (.inl k') (by
      change _ - _ = (0 : ℝ)
      exact sub_eq_zero.2 h)
    exact Prod.ext h1 (Sum.inl.inj h2)
  · exact fun i => ⟨hE i (.inr false), hE i (.inr true)⟩
  · exact fun i j hij => ⟨fun h => hij (hP i j (.inr false) (.inr false) h).1, fun h => hij (hP i j (.inr true) (.inr true) h).1⟩
end
end Wd
namespace Asm
open Set Filter Topology
theorem split0 {T : Set ℝ} (h : (0 : ℝ) ∈ closure (T ∩ Ioi 0)) : ∃ T₁ T₂ : Set ℝ, T₁ ⊆ T ∩ Ioi 0 ∧ T₂ ⊆ T ∩ Ioi 0 ∧
    Disjoint T₁ T₂ ∧ (0 : ℝ) ∈ closure T₁ ∧ (0 : ℝ) ∈ closure T₂ := by
  have hne : (T ∩ Ioi 0).Nonempty := by
    rw [← closure_nonempty_iff]; exact ⟨0, h⟩
  have hglb : IsGLB (T ∩ Ioi 0) 0 := by
    refine isGLB_of_mem_closure (fun t ht => le_of_lt ht.2) h
  obtain ⟨u, hu, hu0, hlim, hmem⟩ := hglb.exists_seq_strictAnti_tendsto_of_notMem (fun h => lt_irrefl (0 : ℝ) h.2) hne
  refine ⟨range fun n => u (2 * n), range fun n => u (2 * n + 1), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨n, rfl⟩; exact hmem _
  · rintro _ ⟨n, rfl⟩; exact hmem _
  · rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨k, hk⟩
    have := hu.injective hk
    omega
  · refine mem_closure_of_tendsto (hlim.comp (StrictMono.tendsto_atTop (φ := fun n => 2 * n) (fun a b h => by dsimp; omega))) (Eventually.of_forall fun n => ?_)
    exact ⟨n, rfl⟩
  · refine mem_closure_of_tendsto (hlim.comp (StrictMono.tendsto_atTop (φ := fun n => 2 * n + 1) (fun a b h => by dsimp; omega)))
      (Eventually.of_forall fun n => ?_)
    exact ⟨n, rfl⟩
theorem class_group : ∃ (T : AddSubgroup ℝ) (φ : T →+ ZMod 2), (T : Set ℝ).Countable ∧
    Dense {x : ℝ | ∃ h : x ∈ T, φ ⟨x, h⟩ = 1} := by
  let f : ℤ × ℤ →+ ℝ :=
    { toFun := fun a => a.1 + a.2 * Real.sqrt 2
      map_zero' := by simp
      map_add' := fun a b => by push_cast [Prod.fst_add, Prod.snd_add]; ring }
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, b⟩ h
    have h' : (a : ℝ) + b * Real.sqrt 2 = 0 := h
    by_cases hb : b = 0
    · subst hb
      simp at h'
      simp [h']
    · exfalso
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      refine irrational_sqrt_two ⟨-a / b, ?_⟩
      push_cast
      rw [div_eq_iff hb']
      linarith
  let ψ : ℤ × ℤ →+ ZMod 2 := (Int.castAddHom (ZMod 2)).comp (AddMonoidHom.fst ℤ ℤ)
  let eqv := AddMonoidHom.ofInjective hf
  refine ⟨f.range, ψ.comp eqv.symm.toAddMonoidHom, ?_, ?_⟩
  · rw [AddMonoidHom.coe_range]; exact countable_range f
  · have hd : Dense (AddSubgroup.closure {2, Real.sqrt 2} : Set ℝ) := by
      rw [dense_addSubgroupClosure_pair_iff]
      have : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
        rw [div_eq_iff (by positivity)]; norm_num
      rw [this]; exact irrational_sqrt_two
    have hd' := (Homeomorph.addLeft (1 : ℝ)).surjective.denseRange.dense_image (Homeomorph.addLeft (1 : ℝ)).continuous hd
    refine hd'.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨k, l, hkl⟩ := AddSubgroup.mem_closure_pair.1 hy
    have hy' : (Homeomorph.addLeft (1 : ℝ)) y = f (1 + 2 * k, l) := by
      change 1 + y = ((1 + 2 * k : ℤ) : ℝ) + l * Real.sqrt 2
      rw [← hkl]; push_cast; simp; ring
    refine ⟨⟨_, hy'.symm⟩, ?_⟩
    have h1 : (⟨(Homeomorph.addLeft (1 : ℝ)) y, ⟨_, hy'.symm⟩⟩ : f.range) = eqv (1 + 2 * k, l) := Subtype.ext hy'
    rw [h1]
    change ψ (eqv.symm (eqv (1 + 2 * k, l))) = 1
    rw [AddEquiv.symm_apply_apply]
    change ((1 + 2 * k : ℤ) : ZMod 2) = 1
    push_cast
    have : (2 : ZMod 2) = 0 := rfl
    rw [this]; simp
theorem dust_places {X : Type*} [Finite X] (P : X → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (H : AddSubgroup ℝ) (T T₁ T₂ : Set ℝ), (∀ x, P x ∈ H) ∧ T ⊆ Ioo (-δ) δ ∧ (0 : ℝ) ∈ T ∧ T.Infinite ∧
      (∀ τ ∈ T, τ ∈ closure (T \ {τ})) ∧ (∀ τ ∈ T, ∀ τ' ∈ T, τ - τ' ∈ H → τ = τ') ∧ T₁ ⊆ T ∩ Ioi 0 ∧ T₂ ⊆ T ∩ Ioi 0 ∧
      Disjoint T₁ T₂ ∧ (0 : ℝ) ∈ closure T₁ ∧ (0 : ℝ) ∈ closure T₂ := by
  classical
  have := Fintype.ofFinite X
  let h : (X → ℤ) →+ ℝ :=
    { toFun := fun a => ∑ x, a x * P x
      map_zero' := by simp
      map_add' := fun a b => by simp [add_mul, Finset.sum_add_distrib] }
  have hc : (h.range : Set ℝ).Countable := by
    rw [AddMonoidHom.coe_range]; exact countable_range h
  obtain ⟨T, -, h1, h2, h3, h4, h5⟩ := Numb.dust h.range hc hδ
  obtain ⟨T₁, T₂, a1, a2, a3, a4, a5⟩ := split0 h5
  refine ⟨h.range, T, T₁, T₂, fun x => ⟨Pi.single x 1, ?_⟩, h1, h2, ?_, h3, h4, a1, a2, a3, a4, a5⟩
  · change ∑ y, ((Pi.single x 1 : X → ℤ) y : ℝ) * P y = P x
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [Pi.single_eq_of_ne hy]
    · simp
  · intro hfin
    have := h3 0 h2
    rw [(hfin.sdiff).isClosed.closure_eq] at this
    exact this.2 rfl
end Asm
namespace Asm
open Set
structure Gen {I : Type*} (D q κ₁ κ₂ ρ : I → ℝ) : Prop where
  dd : ∀ i k, i ≠ k → D i ≠ D k
  qq : ∀ i k, i ≠ k → q i ≠ q k
  ww : ∀ i k, i ≠ k → q i + κ₁ i ≠ q k + κ₁ k
  ee : ∀ i k, i ≠ k → q i + ρ i ≠ q k + ρ k
  vv : ∀ i k, i ≠ k → q i + κ₁ i + κ₂ i / 2 ≠ q k + κ₁ k + κ₂ k / 2
  qw : ∀ i k, q i ≠ q k + κ₁ k
  qd : ∀ i k, q i ≠ D k
  eq : ∀ i k, q i + ρ i ≠ q k
  ew : ∀ i k, q i + ρ i ≠ q k + κ₁ k
  ed : ∀ i k, q i + ρ i ≠ D k
  wd : ∀ i k, q i + κ₁ i ≠ D k
  vq : ∀ i k, q i + κ₁ i + κ₂ i / 2 ≠ q k
  ve : ∀ i k, q i + κ₁ i + κ₂ i / 2 ≠ q k + ρ k
theorem gen_of {I : Type*} {D D' κ₁ κ₂ q ρ : I → ℝ} {L g₀ : ℝ} (hn : Numb.Numbers D D' κ₁ κ₂ q ρ L g₀ {0})
    (hD : Function.Injective D) (hD' : Function.Injective D') : Gen D q κ₁ κ₂ ρ ∧ Gen D' q κ₁ κ₂ ρ := by
  have key : ∀ {a b : ℝ}, a - b ∉ ({0} : Set ℝ) → a ≠ b := fun h h' => h (by simp [h'])
  refine ⟨⟨fun i k h => hD.ne h, ?_, hn.w_w, ?_, hn.v_v, ?_, ?_, ?_, ?_, ?_, hn.w_D, hn.v_q, hn.v_e⟩,
    ⟨fun i k h => hD'.ne h, ?_, hn.w_w, ?_, hn.v_v, ?_, ?_, ?_, ?_, ?_, hn.w_D', hn.v_q, hn.v_e⟩⟩
  · exact fun i k h => key (hn.q_q i k h)
  · exact fun i k h => key (hn.e_e i k h)
  · exact fun i k => key (hn.q_w i k)
  · exact fun i k => key (hn.q_D i k)
  · exact fun i k => key (hn.e_q i k)
  · exact fun i k => key (hn.e_w i k)
  · exact fun i k => key (hn.e_D i k)
  · exact fun i k h => key (hn.q_q i k h)
  · exact fun i k h => key (hn.e_e i k h)
  · exact fun i k => key (hn.q_w i k)
  · exact fun i k => key (hn.q_D' i k)
  · exact fun i k => key (hn.e_q i k)
  · exact fun i k => key (hn.e_w i k)
  · exact fun i k => key (hn.e_D' i k)
noncomputable def cd (D q κ₁ κ₂ ρ : ℝ) (m : ℕ) : Option (Chain.Jt m) → ℝ × ℤ
  | none => (q + κ₁ + κ₂ / 2, -(m : ℤ))
  | some (.inl false) => (D, 0)
  | some (.inl true) => (q + κ₁, 0)
  | some (.inr (.inl j)) => (q, ((j : ℕ) : ℤ) - (m : ℤ))
  | some (.inr (.inr j)) => (q + ρ, ((j : ℕ) : ℤ) - (m : ℤ))
theorem cd_ne {I : Type*} {D q κ₁ κ₂ ρ : I → ℝ} (h : Gen D q κ₁ κ₂ ρ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {i k : I} (hik : i ≠ k)
    (o : Option (Chain.Jt m)) (o' : Option (Chain.Jt m')) :
    cd (D i) (q i) (κ₁ i) (κ₂ i) (ρ i) m o ≠ cd (D k) (q k) (κ₁ k) (κ₂ k) (ρ k) m' o' := by
  intro hh
  rcases o with _ | (_ | _) | (j | j) <;> rcases o' with _ | (_ | _) | (j' | j') <;> simp only [cd, Prod.mk.injEq] at hh <;>
    obtain ⟨h1, h2⟩ := hh <;>
    first
    | omega
    | exact h.dd _ _ hik h1
    | exact h.qq _ _ hik h1
    | exact h.ww _ _ hik h1
    | exact h.ee _ _ hik h1
    | exact h.vv _ _ hik h1
    | exact h.qw _ _ h1
    | exact h.qw _ _ h1.symm
    | exact h.qd _ _ h1
    | exact h.qd _ _ h1.symm
    | exact h.eq _ _ h1
    | exact h.eq _ _ h1.symm
    | exact h.ew _ _ h1
    | exact h.ew _ _ h1.symm
    | exact h.ed _ _ h1
    | exact h.ed _ _ h1.symm
    | exact h.wd _ _ h1
    | exact h.wd _ _ h1.symm
    | exact h.vq _ _ h1
    | exact h.vq _ _ h1.symm
    | exact h.ve _ _ h1
    | exact h.ve _ _ h1.symm
theorem cd_inj {I : Type*} {D q κ₁ κ₂ ρ : I → ℝ} (h : Gen D q κ₁ κ₂ ρ) {m : ℕ} (hm : 0 < m) (i : I) :
    Function.Injective (cd (D i) (q i) (κ₁ i) (κ₂ i) (ρ i) m) := by
  intro o o' hh
  rcases o with _ | (_ | _) | (j | j) <;> rcases o' with _ | (_ | _) | (j' | j') <;> simp only [cd, Prod.mk.injEq] at hh <;>
    obtain ⟨h1, h2⟩ := hh <;>
    first
    | rfl
    | (exfalso; omega)
    | (obtain rfl : j = j' := Fin.ext (by omega)); rfl
    | exact absurd h1 (h.qw _ _)
    | exact absurd h1.symm (h.qw _ _)
    | exact absurd h1 (h.qd _ _)
    | exact absurd h1.symm (h.qd _ _)
    | exact absurd h1 (h.eq _ _)
    | exact absurd h1.symm (h.eq _ _)
    | exact absurd h1 (h.ew _ _)
    | exact absurd h1.symm (h.ew _ _)
    | exact absurd h1 (h.ed _ _)
    | exact absurd h1.symm (h.ed _ _)
    | exact absurd h1 (h.wd _ _)
    | exact absurd h1.symm (h.wd _ _)
    | exact absurd h1 (h.vq _ _)
    | exact absurd h1.symm (h.vq _ _)
    | exact absurd h1 (h.ve _ _)
    | exact absurd h1.symm (h.ve _ _)
abbrev Pt (ι ι' : Type*) (m m' : ℕ) := (ι × Option (Chain.Jt m)) ⊕ (ι' × Option (Chain.Jt m'))
noncomputable def cdd {ι ι' : Type*} (D q κ₁ κ₂ ρ : ι ⊕ ι' → ℝ) (m m' : ℕ) : Pt ι ι' m m' → ℝ × ℤ
  | .inl a => cd (D (.inl a.1)) (q (.inl a.1)) (κ₁ (.inl a.1)) (κ₂ (.inl a.1)) (ρ (.inl a.1)) m a.2
  | .inr a => cd (D (.inr a.1)) (q (.inr a.1)) (κ₁ (.inr a.1)) (κ₂ (.inr a.1)) (ρ (.inr a.1)) m' a.2
theorem cdd_inj {ι ι' : Type*} {D q κ₁ κ₂ ρ : ι ⊕ ι' → ℝ} (h : Gen D q κ₁ κ₂ ρ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') :
    Function.Injective (cdd D q κ₁ κ₂ ρ m m') := by
  rintro (⟨i, o⟩ | ⟨i, o⟩) (⟨k, o'⟩ | ⟨k, o'⟩) hh
  · by_cases hik : i = k
    · subst hik
      exact congrArg (fun o => Sum.inl (i, o)) (cd_inj h hm (.inl i) hh)
    · exact absurd hh (cd_ne h hm hm (fun h => hik (Sum.inl.inj h)) o o')
  · exact absurd hh (cd_ne h hm hm' (by simp) o o')
  · exact absurd hh (cd_ne h hm' hm (by simp) o o')
  · by_cases hik : i = k
    · subst hik
      exact congrArg (fun o => Sum.inr (i, o)) (cd_inj h hm' (.inr i) hh)
    · exact absurd hh (cd_ne h hm' hm' (fun h => hik (Sum.inr.inj h)) o o')
noncomputable def pl {ι ι' : Type*} (D q κ₁ κ₂ ρ : ι ⊕ ι' → ℝ) (m m' : ℕ) (b : ℝ) (x : Pt ι ι' m m') : ℝ :=
  (cdd D q κ₁ κ₂ ρ m m' x).1 + (cdd D q κ₁ κ₂ ρ m m' x).2 * b
theorem pl_inj {ι ι' : Type*} {D q κ₁ κ₂ ρ : ι ⊕ ι' → ℝ} (h : Gen D q κ₁ κ₂ ρ) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m') {b : ℝ}
    (hb : 0 < b) {S : Set ℝ} (hS : ∀ x : Pt ι ι' m m', (cdd D q κ₁ κ₂ ρ m m' x).1 ∈ S)
    (hG : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ n : ℤ, s - t ≠ n * b) : Function.Injective (pl D q κ₁ κ₂ ρ m m' b) := by
  intro x y hxy
  unfold pl at hxy
  apply cdd_inj h hm hm'
  have h1 : (cdd D q κ₁ κ₂ ρ m m' x).1 = (cdd D q κ₁ κ₂ ρ m m' y).1 := by
    by_contra hne
    refine hG _ (hS x) _ (hS y) hne ((cdd D q κ₁ κ₂ ρ m m' y).2 - (cdd D q κ₁ κ₂ ρ m m' x).2) ?_
    push_cast; linarith
  refine Prod.ext h1 ?_
  rw [h1] at hxy
  have h2 : (((cdd D q κ₁ κ₂ ρ m m' x).2 : ℝ) - (cdd D q κ₁ κ₂ ρ m m' y).2) * b = 0 := by linarith
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast sub_eq_zero.1 h3
  · exact absurd h3 hb.ne'
theorem cd_bd {D q κ₁ κ₂ ρ L W b : ℝ} {m : ℕ} (hD : 0 < D) (hDW : D < W) (hLW : L ≤ W) (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁) (hρ : 0 < ρ)
    (hv : q + κ₁ + κ₂ / 2 < L) (he : q + ρ < L) (hb : 0 < b) (hq : m * b < q) (o : Option (Chain.Jt m)) :
    0 < (cd D q κ₁ κ₂ ρ m o).1 + (cd D q κ₁ κ₂ ρ m o).2 * b ∧ (cd D q κ₁ κ₂ ρ m o).1 + (cd D q κ₁ κ₂ ρ m o).2 * b < W := by
  have hmb : 0 ≤ (m : ℝ) * b := by positivity
  rcases o with _ | (_ | _) | (j | j) <;> simp only [cd] <;> push_cast
  · constructor <;> nlinarith
  · constructor <;> linarith
  · constructor <;> linarith
  · have h1 : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 j.2
    have h2 : 0 ≤ ((j : ℕ) : ℝ) * b := by positivity
    have h3 : ((j : ℕ) : ℝ) * b ≤ m * b := mul_le_mul_of_nonneg_right h1 hb.le
    constructor <;> nlinarith
  · have h1 : ((j : ℕ) : ℝ) ≤ m := by exact_mod_cast j.2.le
    have h2 : 0 ≤ ((j : ℕ) : ℝ) * b := by positivity
    have h3 : ((j : ℕ) : ℝ) * b ≤ m * b := mul_le_mul_of_nonneg_right h1 hb.le
    constructor <;> nlinarith
theorem places {ι ι' : Type*} [Finite ι] [Finite ι'] {D D' κ₁ κ₂ q ρ : ι ⊕ ι' → ℝ} {L Lu Lv g₀ : ℝ}
    (hn : Numb.Numbers D D' κ₁ κ₂ q ρ L g₀ {0}) (hD : Function.Injective D) (hD' : Function.Injective D')
    (hLu : L ≤ Lu) (hLv : L ≤ Lv) (h0 : ∀ i, 0 < D i ∧ D i < Lu ∧ 0 < D' i ∧ D' i < Lv) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    {b₁ : ℝ} (hb₁ : 0 < b₁) : ∃ b, 0 < b ∧ b ≤ b₁ ∧ Function.Injective (pl D q κ₁ κ₂ ρ m m' b) ∧
      Function.Injective (pl D' q κ₁ κ₂ ρ m m' b) ∧ ∃ δ > 0, ∀ x, (δ < pl D q κ₁ κ₂ ρ m m' b x ∧ pl D q κ₁ κ₂ ρ m m' b x + δ < Lu) ∧
        (δ < pl D' q κ₁ κ₂ ρ m m' b x ∧ pl D' q κ₁ κ₂ ρ m m' b x + δ < Lv) := by
  obtain ⟨g, g'⟩ := gen_of hn hD hD'
  obtain ⟨b₂, hb₂, hb₂'⟩ := Numb.small (fun i => q i / (m + m' + 1)) fun i => div_pos (hn.q_pos i) (by positivity)
  let S := range (fun x => (cdd D q κ₁ κ₂ ρ m m' x).1) ∪ range (fun x => (cdd D' q κ₁ κ₂ ρ m m' x).1)
  have hS : S.Countable := ((finite_range _).union (finite_range _)).countable
  obtain ⟨b, hb, hb', hG⟩ := Build.exists_bar hS (lt_min hb₁ hb₂)
  have hρ : ∀ i, 0 < ρ i := fun i => by linarith [hn.ρ_big i, hn.g_pos]
  have hbq : ∀ i, (m + m' + 1) * b < q i := fun i => by
    have := (hb'.trans (min_le_right _ _)).trans_lt (hb₂' i)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hq : ∀ i, m * b < q i ∧ m' * b < q i := fun i => by
    have := hbq i
    have h1 : 0 ≤ (m : ℝ) * b := by positivity
    have h2 : 0 ≤ (m' : ℝ) * b := by positivity
    constructor <;> nlinarith
  have bd : ∀ x, 0 < pl D q κ₁ κ₂ ρ m m' b x ∧ pl D q κ₁ κ₂ ρ m m' b x < Lu := by
    rintro (⟨i, o⟩ | ⟨i, o⟩)
    · exact cd_bd (h0 _).1 (h0 _).2.1 hLu (hn.κ₂_pos _) (hn.κ_lt _) (hρ _) (hn.v_lt _) (hn.e_lt _) hb (hq _).1 o
    · exact cd_bd (h0 _).1 (h0 _).2.1 hLu (hn.κ₂_pos _) (hn.κ_lt _) (hρ _) (hn.v_lt _) (hn.e_lt _) hb (hq _).2 o
  have bd' : ∀ x, 0 < pl D' q κ₁ κ₂ ρ m m' b x ∧ pl D' q κ₁ κ₂ ρ m m' b x < Lv := by
    rintro (⟨i, o⟩ | ⟨i, o⟩)
    · exact cd_bd (h0 _).2.2.1 (h0 _).2.2.2 hLv (hn.κ₂_pos _) (hn.κ_lt _) (hρ _) (hn.v_lt _) (hn.e_lt _) hb (hq _).1 o
    · exact cd_bd (h0 _).2.2.1 (h0 _).2.2.2 hLv (hn.κ₂_pos _) (hn.κ_lt _) (hρ _) (hn.v_lt _) (hn.e_lt _) hb (hq _).2 o
  obtain ⟨δ, hδ, hδ'⟩ := Numb.small (fun x => min (min (pl D q κ₁ κ₂ ρ m m' b x) (Lu - pl D q κ₁ κ₂ ρ m m' b x))
    (min (pl D' q κ₁ κ₂ ρ m m' b x) (Lv - pl D' q κ₁ κ₂ ρ m m' b x))) fun x =>
      lt_min (lt_min (bd x).1 (sub_pos.2 (bd x).2)) (lt_min (bd' x).1 (sub_pos.2 (bd' x).2))
  refine ⟨b, hb, hb'.trans (min_le_left _ _), pl_inj g hm hm' hb (fun x => .inl ⟨x, rfl⟩) hG, pl_inj g' hm hm' hb (fun x => .inr ⟨x, rfl⟩) hG,
    δ, hδ, fun x => ?_⟩
  have h1 := hδ' x
  simp only [lt_min_iff] at h1
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h1
  exact ⟨⟨h1, by linarith⟩, h3, by linarith⟩
theorem restrict {I J : Type*} {D D' κ₁ κ₂ q ρ : I → ℝ} {L g₀ : ℝ} {G : Set ℝ} (hn : Numb.Numbers D D' κ₁ κ₂ q ρ L g₀ G) (f : J → I)
    (hf : Function.Injective f) :
    Numb.Numbers (fun i => D (f i)) (fun i => D' (f i)) (fun i => κ₁ (f i)) (fun i => κ₂ (f i)) (fun i => q (f i)) (fun i => ρ (f i)) L g₀ G where
  g_pos := hn.g_pos
  κ₂_pos _ := hn.κ₂_pos _
  κ_lt _ := hn.κ_lt _
  start _ := hn.start _
  stop _ := hn.stop _
  q_pos _ := hn.q_pos _
  e_lt _ := hn.e_lt _
  ρ_big _ := hn.ρ_big _
  κ_le _ _ := hn.κ_le _ _
  ρ_gap _ _ h := hn.ρ_gap _ _ (hf.ne h)
  q_q _ _ h := hn.q_q _ _ (hf.ne h)
  q_w _ _ := hn.q_w _ _
  q_D _ _ := hn.q_D _ _
  q_D' _ _ := hn.q_D' _ _
  e_e _ _ h := hn.e_e _ _ (hf.ne h)
  e_q _ _ := hn.e_q _ _
  e_w _ _ := hn.e_w _ _
  e_D _ _ := hn.e_D _ _
  e_D' _ _ := hn.e_D' _ _
  w_w _ _ h := hn.w_w _ _ (hf.ne h)
  w_D _ _ := hn.w_D _ _
  w_D' _ _ := hn.w_D' _ _
  w_free _ _ h := hn.w_free _ _ h
  v_v _ _ h := hn.v_v _ _ (hf.ne h)
  v_lt _ := hn.v_lt _
  v_q _ _ := hn.v_q _ _
  v_e _ _ := hn.v_e _ _
end Asm
namespace Asm
open Set Wd
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem solids {e z : F} {n : ℕ} {g : Fin n → (F ≃ᵢ F)} {S : Fin n → Set F} {U V C C' Ax Ax' : Set F} {lam : ℝ} {s : ℝ → ZMod 2}
    (f : (U \ C : Set F) ≃ (V \ C' : Set F)) (κ : (U \ C : Set F) → Fin n)
    (hf : ∀ x : (U \ C : Set F), (x : F) ∈ S (κ x) ∧ (f x : F) = g (κ x) x)
    (K : Fin n × (Fin 4 → ZMod 2) → Set F)
    (hC : C = Ax ∪ ⋃ a, K a) (hC' : C' = Ax' ∪ ⋃ a, g a.1 '' K a)
    (hKU : ∀ a, ∀ p ∈ K a, p ∈ U) (hKV : ∀ a, ∀ p ∈ K a, g a.1 p ∈ V) (hKS : ∀ a, ∀ p ∈ K a, p ∈ S a.1)
    (hKA : ∀ a, ∀ p ∈ K a, p ∉ Ax) (hKA' : ∀ a, ∀ p ∈ K a, g a.1 p ∉ Ax')
    (hKd : ∀ a b, ∀ p ∈ K a, p ∈ K b → a = b) (hKd' : ∀ a b, ∀ p ∈ K a, ∀ q ∈ K b, g a.1 p = g b.1 q → a = b)
    (hKs : ∀ a k, ∀ p ∈ K a, s (fn e z lam (g a.1) k p) = a.2 k) :
    ∃ P : Fin n × (Fin 4 → ZMod 2) → Set F, (∀ a, K a ⊆ P a) ∧
      (∀ a, ∀ p ∈ P a, p ∈ S a.1 ∧ p ∈ U ∧ g a.1 p ∈ V ∧ p ∉ Ax ∧ g a.1 p ∉ Ax' ∧ ∀ k, s (fn e z lam (g a.1) k p) = a.2 k) ∧
      (Pairwise fun a b => Disjoint (P a) (P b)) ∧ (Pairwise fun a b => Disjoint (g a.1 '' P a) (g b.1 '' P b)) ∧
      (⋃ a, P a) = U \ Ax ∧ (⋃ a, g a.1 '' P a) = V \ Ax' := by
  let Q : Fin n × (Fin 4 → ZMod 2) → Set F := fun a =>
    {p | ∃ h : p ∈ U \ C, κ ⟨p, h⟩ = a.1 ∧ ∀ k, s (fn e z lam (g a.1) k p) = a.2 k}
  have hKC : ∀ a, ∀ p ∈ K a, p ∈ C := fun a p hp => by rw [hC]; exact .inr (mem_iUnion.2 ⟨a, hp⟩)
  have hKC' : ∀ a, ∀ p ∈ K a, g a.1 p ∈ C' := fun a p hp => by rw [hC']; exact .inr (mem_iUnion.2 ⟨a, p, hp, rfl⟩)
  have hAC : ∀ p, p ∉ C → p ∉ Ax := fun p hp h => hp (by rw [hC]; exact .inl h)
  have hAC' : ∀ p, p ∉ C' → p ∉ Ax' := fun p hp h => hp (by rw [hC']; exact .inl h)
  have hQf : ∀ a, ∀ p, (h : p ∈ U \ C) → κ ⟨p, h⟩ = a → g a p = f ⟨p, h⟩ := fun a p h h1 => by
    rw [(hf ⟨p, h⟩).2, h1]
  have hQQ : ∀ a b, ∀ p, p ∈ Q a → p ∈ Q b → a = b := by
    rintro ⟨a, c⟩ ⟨b, d⟩ p ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩
    obtain rfl : a = b := h1.symm.trans h1'
    exact Prod.ext rfl (funext fun k => (h2 k).symm.trans (h2' k))
  have hprop : ∀ a, ∀ p ∈ K a ∪ Q a, p ∈ S a.1 ∧ p ∈ U ∧ g a.1 p ∈ V ∧ p ∉ Ax ∧ g a.1 p ∉ Ax' ∧
      ∀ k, s (fn e z lam (g a.1) k p) = a.2 k := by
    rintro a p (hp | ⟨h, h1, h2⟩)
    · exact ⟨hKS a p hp, hKU a p hp, hKV a p hp, hKA a p hp, hKA' a p hp, fun k => hKs a k p hp⟩
    · have h3 := hQf a.1 p h h1
      have h4 := (f ⟨p, h⟩).2
      refine ⟨h1 ▸ (hf ⟨p, h⟩).1, h.1, h3 ▸ h4.1, hAC p h.2, hAC' _ (h3 ▸ h4.2), h2⟩
  refine ⟨fun a => K a ∪ Q a, fun a => subset_union_left, hprop, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    rw [Set.disjoint_left]
    rintro p (hp | hp) (hq | hq)
    · exact hab (hKd a b p hp hq)
    · exact hq.1.2 (hKC a p hp)
    · exact hp.1.2 (hKC b p hq)
    · exact hab (hQQ a b p hp hq)
  · intro a b hab
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp | ⟨h, h1, h2⟩, rfl⟩ ⟨q, hq | ⟨h', h1', h2'⟩, hpq⟩
    · exact hab (hKd' a b p hp q hq hpq.symm)
    · refine (f ⟨q, h'⟩).2.2 ?_
      rw [← hQf b.1 q h' h1', hpq]; exact hKC' a p hp
    · refine (f ⟨p, h⟩).2.2 ?_
      rw [← hQf a.1 p h h1, ← hpq]; exact hKC' b q hq
    · have h3 := hQf a.1 p h h1
      have h4 := hQf b.1 q h' h1'
      have h5 : f ⟨p, h⟩ = f ⟨q, h'⟩ := Subtype.ext (h3.symm.trans (hpq.symm.trans h4))
      have h6 : p = q := congrArg Subtype.val (f.injective h5)
      subst h6
      exact hab (hQQ a b p ⟨h, h1, h2⟩ ⟨h', h1', h2'⟩)
  · ext p
    rw [mem_iUnion]
    constructor
    · rintro ⟨a, hp⟩; exact ⟨(hprop a p hp).2.1, (hprop a p hp).2.2.2.1⟩
    · rintro ⟨hp, hA⟩
      by_cases hc : p ∈ C
      · rw [hC] at hc
        obtain ⟨a, ha⟩ := mem_iUnion.1 (hc.resolve_left hA)
        exact ⟨a, .inl ha⟩
      · exact ⟨(κ ⟨p, hp, hc⟩, fun k => s (fn e z lam (g (κ ⟨p, hp, hc⟩)) k p)), .inr ⟨⟨hp, hc⟩, rfl, fun k => rfl⟩⟩
  · ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨a, p, hp, rfl⟩; exact ⟨(hprop a p hp).2.2.1, (hprop a p hp).2.2.2.2.1⟩
    · rintro ⟨hy, hA⟩
      by_cases hc : y ∈ C'
      · rw [hC'] at hc
        obtain ⟨a, p, ha, rfl⟩ := mem_iUnion.1 (hc.resolve_left hA)
        exact ⟨a, p, .inl ha, rfl⟩
      · obtain ⟨⟨p, h⟩, hp⟩ := f.surjective ⟨y, hy, hc⟩
        refine ⟨(κ ⟨p, h⟩, fun k => s (fn e z lam (g (κ ⟨p, h⟩)) k p)), p, .inr ⟨h, rfl, fun k => rfl⟩, ?_⟩
        rw [hQf _ p h rfl, hp]
theorem trn_axis {e z : F} (he : ‖e‖ = 1) (hez : inner ℝ e z = 0) (t : ℝ) :
    Turn.trn e z (-Real.pi) (t • (-e)) = t • e := by
  have h1 : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hez
  have h2 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  simp only [Turn.trn, inner_smul_right, inner_neg_right, h1, h2, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  module
theorem trn_low {e z : F} (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {p : F} (h : inner ℝ z p < 0) :
    0 < inner ℝ z (Turn.trn e z (-Real.pi) p) := by
  rw [Turn.inner_v hz hez, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]; linarith
theorem set_eq {e : F} {U W : Set F} {a a' : Set ℝ} (h : ∀ t, t = 0 ∨ t ∈ a ∨ t ∈ a' → t • e ∈ U) :
    ((U \ {y | ∃ t : ℝ, (t = 0 ∨ t ∈ a ∨ t ∈ a') ∧ y = t • e}) ∪ {y | ∃ t ∈ a, y = t • e}) ∪ (W ∪ {y | ∃ t ∈ a', y = t • e}) ∪ {0} =
      U ∪ W := by
  ext y
  constructor
  · rintro (((hy | ⟨t, ht, rfl⟩) | (hy | ⟨t, ht, rfl⟩)) | hy)
    · exact .inl hy.1
    · exact .inl (h t (.inr (.inl ht)))
    · exact .inr hy
    · exact .inl (h t (.inr (.inr ht)))
    · rw [mem_singleton_iff] at hy
      subst hy
      have := h 0 (.inl rfl)
      rw [zero_smul] at this
      exact .inl this
  · rintro (hy | hy)
    · by_cases hy' : ∃ t : ℝ, (t = 0 ∨ t ∈ a ∨ t ∈ a') ∧ y = t • e
      · obtain ⟨t, rfl | ht | ht, rfl⟩ := hy'
        · exact .inr (by simp)
        · exact .inl (.inl (.inr ⟨t, ht, rfl⟩))
        · exact .inl (.inr (.inr ⟨t, ht, rfl⟩))
      · exact .inl (.inl (.inl ⟨hy, hy'⟩))
    · exact .inl (.inr (.inl hy))
end Asm
namespace Asm
open Set World Motion Run Lock Build
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ}
def ax (p : ι × Option (Jt m) → ℝ) (T T₀ : Set ℝ) : Set ℝ := {t | (∃ x, ∃ τ ∈ T, t = p x + τ) ∨ t ∈ T₀}
theorem disj_of {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {D : Dat F ι m} {H : AddSubgroup ℝ}
    {p : ι × Option (Jt m) → ℝ} (hp : Function.Injective p) (hpH : ∀ x, p x ∈ H) (hp0 : ∀ x, p x ≠ 0)
    (hJ : ∀ i u, D.J i u = (p (i, some u), 0)) (hc : ∀ i, D.c i = p (i, none))
    (hT : ∀ τ ∈ D.T, ∀ τ' ∈ D.T, τ - τ' ∈ H → τ = τ') (hT₀ : D.T₀ ⊆ D.T) (hP : Pairwise fun i j => Disjoint (D.P i) (D.P j))
    (ha : ∀ i, ∀ y ∈ D.P i, ∀ t ∈ ax p D.T D.T₀, y ≠ t • e) :
    (Pairwise fun a b : ι × Jt m => Sep D.T (D.J a.1 a.2) (D.J b.1 b.2)) ∧
      Pairwise fun k l => Disjoint (D.set e z k) (D.set e z l) := by
  have h1 : Pairwise fun a b : ι × Jt m => Sep D.T (D.J a.1 a.2) (D.J b.1 b.2) := by
    intro a b hab
    rw [hJ, hJ]
    refine sep_of_group hT (hpH _) (hpH _) (hp.ne ?_)
    intro h
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    exact hab (Prod.ext h.1 h.2)
  refine ⟨h1, dust_disj he hz hez hP h1 ?_ ?_ ?_ ?_ ?_⟩
  · intro a i
    rw [hJ, hc]
    refine sep_of_group hT (hpH _) (hpH _) (hp.ne ?_)
    simp
  · intro a _ τ hτ h
    rw [hJ] at h
    have h2 : p (a.1, some a.2) = 0 := by
      have h3 := hT _ (hT₀ h) τ hτ (by simpa using hpH (a.1, some a.2))
      simpa using h3
    exact hp0 _ h2
  · intro i y hy a τ hτ h
    refine ha i y hy (p (a.1, some a.2) + τ) (.inl ⟨_, τ, hτ, rfl⟩) ?_
    rw [h, hJ, emb_add]; simp [emb]
  · intro i y hy k τ hτ h
    refine ha i y hy (p (k, none) + τ) (.inl ⟨_, τ, hτ, rfl⟩) ?_
    rw [h, hc]
  · intro i y hy τ hτ h
    exact ha i y hy τ (.inr hτ) h
theorem union_of {e z : F} {D : Dat F ι m} {p : ι × Option (Jt m) → ℝ}
    (hJ : ∀ i u, D.J i u = (p (i, some u), 0)) (hc : ∀ i, D.c i = p (i, none)) :
    (⋃ k, D.set e z k) = (⋃ i, D.P i) ∪ {y | ∃ t ∈ ax p D.T D.T₀, y = t • e} := by
  ext y
  rw [mem_iUnion]
  constructor
  · rintro ⟨i | a | _, hy⟩
    · exact .inl (mem_iUnion.2 ⟨i, hy⟩)
    · obtain ⟨τ, hτ, rfl⟩ := hy
      refine .inr ⟨p (a.1, some a.2) + τ, .inl ⟨_, τ, hτ, rfl⟩, ?_⟩
      dsimp only
      rw [hJ, emb_add]; simp [emb]
    · rcases hy with hy | ⟨τ, hτ, rfl⟩
      · obtain ⟨i, τ, hτ, rfl⟩ := mem_iUnion.1 hy
        exact .inr ⟨p (i, none) + τ, .inl ⟨_, τ, hτ, rfl⟩, by dsimp only; rw [hc]⟩
      · exact .inr ⟨τ, .inr hτ, rfl⟩
  · rintro (hy | ⟨t, ⟨⟨i, u⟩, τ, hτ, rfl⟩ | ht, rfl⟩)
    · obtain ⟨i, hy⟩ := mem_iUnion.1 hy
      exact ⟨.inl i, hy⟩
    · rcases u with _ | u
      · refine ⟨.inr (.inr ()), .inl (mem_iUnion.2 ⟨i, τ, hτ, ?_⟩)⟩
        dsimp only; rw [hc]
      · refine ⟨.inr (.inl (i, u)), τ, hτ, ?_⟩
        dsimp only
        rw [hJ, emb_add]; simp [emb]
    · exact ⟨.inr (.inr ()), .inr ⟨t, ht, rfl⟩⟩
theorem fl_cd (D q κ₁ κ₂ ρ b : ℝ) (u : Jt m) :
    fl D q κ₁ ρ m b u = (cd D q κ₁ κ₂ ρ m (some u)).1 + (cd D q κ₁ κ₂ ρ m (some u)).2 * b := by
  rcases u with (_ | _) | (j | j) <;> simp [fl, cd]
theorem J_cd {e z x : F} {D r κ₁ κ₂ ρ q b : ℝ} (hm : 0 < m) (hb : 0 < b) (hκ : 0 < κ₂) (hκ' : κ₂ < κ₁)
    (hD : D = q + κ₁ + κ₂ ∨ D = q + κ₁ - κ₂) (u : Jt m) : (mkCh e z x D r κ₁ κ₂ ρ q).J m b 0 0 0 u =
      ((cd D q κ₁ κ₂ ρ m (some u)).1 + (cd D q κ₁ κ₂ ρ m (some u)).2 * b, 0) := by
  have h := flat_J (C := mkCh e z x D r κ₁ κ₂ ρ q) hm hb hκ hκ'
    (by simp only [mkCh]; rcases hD with h | h <;> [left; right] <;> linarith) u
  rw [h]
  have h2 : (mkCh e z x D r κ₁ κ₂ ρ q).D - (mkCh e z x D r κ₁ κ₂ ρ q).D₀ = q := by simp only [mkCh]; ring
  rw [h2, ← fl_cd]; rfl
theorem c_cd {e z x : F} {D r κ₁ κ₂ ρ q b : ℝ} : (mkCh e z x D r κ₁ κ₂ ρ q).D - (mkCh e z x D r κ₁ κ₂ ρ q).D₀ - m * b +
    (mkCh e z x D r κ₁ κ₂ ρ q).v = (cd D q κ₁ κ₂ ρ m none).1 + (cd D q κ₁ κ₂ ρ m none).2 * b := by
  simp only [mkCh, Ch.v, cd]; push_cast; ring
end Asm
namespace Asm
open Set World Motion Run Lock Build
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {ι : Type*} {m : ℕ}
theorem side_of {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {D D' r κ₁ κ₂ ρ q : ι → ℝ} (hm : 0 < m) {b : ℝ}
    (hb : 0 < b) (hκ : ∀ i, 0 < κ₂ i) (hκ' : ∀ i, κ₂ i < κ₁ i)
    (h1 : ∀ i, D i = q i + κ₁ i + κ₂ i ∨ D i = q i + κ₁ i - κ₂ i) (h2 : ∀ i, D' i = q i + κ₁ i + κ₂ i ∨ D' i = q i + κ₁ i - κ₂ i)
    {x : ι → F} {g : ι → F → F} {A : ι → ℝ → F → F} {η M ε δ δ' : ℝ} {s : ℝ → ZMod 2} {H : AddSubgroup ℝ} {T T₀ : Set ℝ}
    {p p' : ι × Option (Jt m) → ℝ}
    (hp : ∀ i o, p (i, o) = (cd (D i) (q i) (κ₁ i) (κ₂ i) (ρ i) m o).1 + (cd (D i) (q i) (κ₁ i) (κ₂ i) (ρ i) m o).2 * b)
    (hp' : ∀ i o, p' (i, o) = (cd (D' i) (q i) (κ₁ i) (κ₂ i) (ρ i) m o).1 + (cd (D' i) (q i) (κ₁ i) (κ₂ i) (ρ i) m o).2 * b)
    (hpi : Function.Injective p) (hpi' : Function.Injective p') (hpH : ∀ x, p x ∈ H ∧ p' x ∈ H) (hpδ : ∀ x, δ' < p x ∧ δ' < p' x)
    (hδ : 0 < δ') (hδδ : δ' ≤ δ) (hT : T ⊆ Ioo (-δ') δ') (hT0 : (0 : ℝ) ∈ T) (hTi : T.Infinite)
    (hTc : ∀ τ ∈ T, τ ∈ closure (T \ {τ})) (hTH : ∀ τ ∈ T, ∀ τ' ∈ T, τ - τ' ∈ H → τ = τ') (hT₀ : T₀ ⊆ T ∩ Ioi 0)
    (hT₀c : (0 : ℝ) ∈ closure T₀) {P : ι → Set F} (hx : ∀ i, x i ∈ P i ∧ x i ∈ closure (P i \ {x i}))
    (hP : Pairwise fun i j => Disjoint (P i) (P j)) (hP' : Pairwise fun i j => Disjoint (g i '' P i) (g j '' P j))
    (ha : ∀ i, ∀ y ∈ P i, ∀ t ∈ ax p T T₀, y ≠ t • e) (ha' : ∀ i, ∀ y ∈ P i, ∀ t ∈ ax p' T T₀, g i y ≠ t • e)
    (hr : ∀ i, ∀ y ∈ P i, 0 < inner ℝ e y ∧ inner ℝ z y ≤ 0)
    (hr' : ∀ i, ∀ y ∈ P i, inner ℝ z (g i y) ≤ 0 ∧ (0 < inner ℝ e (g i y) ∨ (inner ℝ e (g i y) = 0 ∧ inner ℝ z (g i y) < 0)))
    (hM : ∀ i, ∀ y ∈ P i, ‖y‖ ≤ M ∧ ‖g i y‖ ≤ M)
    (hs : ∃ c : ι → Fin 4 → ZMod 2, ∀ i k, ∀ y ∈ P i, s (Wd.fn e z (40 * M / ε) (g i) k y) = c i k)
    (hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ P i, inner ℝ z (A i t (y - x i)) ≤ r i - η) :
    ∃ E : Dat F ι m, Side E e z (fun i => mkCh e z (x i) (D i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i))
        (fun i => mkCh e z (g i (x i)) (D' i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)) x g A η M ε b δ s ∧
      (⋃ k, E.set e z k) = (⋃ i, P i) ∪ {y | ∃ t ∈ ax p T T₀, y = t • e} ∧
      (⋃ k, (E.mv g fun i => (mkCh e z (g i (x i)) (D' i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)).J m b 0 0 0).set e z k) =
        (⋃ i, g i '' P i) ∪ {y | ∃ t ∈ ax p' T T₀, y = t • e} := by
  obtain ⟨o, ho0, ho, hoi⟩ := offsets hT0 hTi
  let E : Dat F ι m :=
    { P := P
      x := x
      J := fun i => (mkCh e z (x i) (D i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)).J m b 0 0 0
      c := fun i => (mkCh e z (x i) (D i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)).D - (mkCh e z (x i) (D i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)).D₀ -
        m * b + (mkCh e z (x i) (D i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)).v
      T := T
      T₀ := T₀
      o := o }
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hze : inner ℝ z e = (0 : ℝ) := by rw [real_inner_comm]; exact hez
  have hJ : ∀ i u, E.J i u = (p (i, some u), 0) := fun i u => by
    rw [hp]; exact J_cd hm hb (hκ i) (hκ' i) (h1 i) u
  have hJ' : ∀ i u, (E.mv g fun i => (mkCh e z (g i (x i)) (D' i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)).J m b 0 0 0).J i u =
      (p' (i, some u), 0) := fun i u => by
    rw [hp']; exact J_cd hm hb (hκ i) (hκ' i) (h2 i) u
  have hc : ∀ i, E.c i = p (i, none) := fun i => by rw [hp]; exact c_cd
  have hc' : ∀ i, E.c i = p' (i, none) := fun i => by rw [hp']; exact c_cd (D := D i)
  have hT₀T : T₀ ⊆ T := fun t ht => (hT₀ ht).1
  have pos : ∀ (p₀ : ι × Option (Jt m) → ℝ), (∀ x, δ' < p₀ x) → ∀ t ∈ ax p₀ T T₀, 0 < t := by
    rintro p₀ hp₀ t (⟨x, τ, hτ, rfl⟩ | ht)
    · have := (hT hτ).1; have := hp₀ x; linarith
    · exact (hT₀ ht).2
  obtain ⟨hS, hd⟩ := disj_of (D := E) he hz hez hpi (fun x => (hpH x).1) (fun x => (hδ.trans (hpδ x).1).ne') hJ hc hTH hT₀T hP ha
  obtain ⟨-, hd'⟩ := disj_of (D := E.mv g fun i => (mkCh e z (g i (x i)) (D' i) (r i) (κ₁ i) (κ₂ i) (ρ i) (q i)).J m b 0 0 0)
    he hz hez hpi' (fun x => (hpH x).2) (fun x => (hδ.trans (hpδ x).2).ne') hJ' hc' hTH hT₀T hP'
    (by rintro i _ ⟨y, hy, rfl⟩ t ht; exact ha' i y hy t ht)
  have hu := union_of (e := e) (z := z) hJ hc
  have hu' := union_of (e := e) (z := z) hJ' hc'
  obtain ⟨c, hcs⟩ := hs
  refine ⟨E, ?_, hu, hu'⟩
  exact
    { hx := rfl
      hJ := fun i => rfl
      hc := fun i => rfl
      hci := fun i j h => by
        rw [hc, hc] at h
        exact congrArg Prod.fst (hpi h)
      ho0 := ho0
      ho := ho
      hoi := hoi
      hT := hTc
      hδ := fun τ hτ => (abs_lt.2 ⟨(hT hτ).1, (hT hτ).2⟩).trans_le hδδ
      hT0 := hT₀c
      hT0' := fun τ hτ => (hT₀ hτ).2
      hq := fun i τ hτ => by
        have h3 := (hpδ (i, some (.inr (.inl 0)))).1
        have h4 := (hT hτ).1
        rw [hp] at h3
        simp only [cd, Fin.val_zero, Nat.cast_zero, zero_sub] at h3
        push_cast at h3
        simp only [mkCh]
        linarith
      hS := hS
      hxP := fun i => (hx i).1
      hxc := fun i => (hx i).2
      dis := hd
      dis' := hd'
      reg := fun k y hy => by
        have hy' : y ∈ ⋃ k, E.set e z k := mem_iUnion.2 ⟨k, hy⟩
        rw [hu] at hy'
        rcases hy' with hy' | ⟨t, ht, rfl⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 hy'
          exact hr i y hi
        · rw [inner_smul_right, inner_smul_right, hee, hze]
          have := pos p (fun x => (hpδ x).1) t ht
          constructor <;> linarith
      reg' := fun k y hy => by
        have hy' := mem_iUnion.2 ⟨k, hy⟩
        rw [hu'] at hy'
        rcases hy' with hy' | ⟨t, ht, rfl⟩
        · obtain ⟨i, w, hi, rfl⟩ := mem_iUnion.1 hy'
          exact hr' i w hi
        · rw [inner_smul_right, inner_smul_right, hee, hze]
          have := pos p' (fun x => (hpδ x).2) t ht
          refine ⟨by linarith, .inl (by linarith)⟩
      hs := ⟨fun i => c i 0, fun i => c i 1, fun i y hy => ⟨(hM i y hy).1, hcs i 0 y hy, hcs i 1 y hy⟩⟩
      hs' := ⟨fun i => c i 2, fun i => c i 3, fun i y hy => ⟨(hM i y hy).2, hcs i 2 y hy, hcs i 3 y hy⟩⟩
      hA := hA }
theorem inj_J {e z : F} {D r κ₁ κ₂ ρ q : ι → ℝ} (hm : 0 < m) {b : ℝ}
    (hb : 0 < b) (hκ : ∀ i, 0 < κ₂ i) (hκ' : ∀ i, κ₂ i < κ₁ i)
    (h1 : ∀ i, D i = q i + κ₁ i + κ₂ i ∨ D i = q i + κ₁ i - κ₂ i) (x : ι → F) {p : ι × Option (Jt m) → ℝ}
    (hp : ∀ i o, p (i, o) = (cd (D i) (q i) (κ₁ i) (κ₂ i) (ρ i) m o).1 + (cd (D i) (q i) (κ₁ i) (κ₂ i) (ρ i) m o).2 * b)
    (hpi : Function.Injective p) :
    Function.Injective fun a : ι × Jt m => (mkCh e z (x a.1) (D a.1) (r a.1) (κ₁ a.1) (κ₂ a.1) (ρ a.1) (q a.1)).J m b 0 0 0 a.2 := by
  intro a a' h
  dsimp only at h
  rw [J_cd hm hb (hκ _) (hκ' _) (h1 _), J_cd hm hb (hκ _) (hκ' _) (h1 _), ← hp, ← hp] at h
  have h3 := hpi (congrArg Prod.fst h)
  simp only [Prod.mk.injEq, Option.some.injEq] at h3
  exact Prod.ext h3.1 h3.2
end Asm
namespace Asm
open Set World Motion Run Lock Build
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem places2 {ι ι' : Type*} [Finite ι] [Finite ι'] {D D' κ₁ κ₂ q ρ : ι ⊕ ι' → ℝ} {L Lu Lv g₀ : ℝ}
    (hn : Numb.Numbers D D' κ₁ κ₂ q ρ L g₀ {0}) (hD : Function.Injective D) (hD' : Function.Injective D')
    (hLu : L ≤ Lu) (hLv : L ≤ Lv) (h0 : ∀ i, 0 < D i ∧ D i < Lu ∧ 0 < D' i ∧ D' i < Lv) {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    {b₁ : ℝ} (hb₁ : 0 < b₁) : ∃ b, 0 < b ∧ b ≤ b₁ ∧ ∃ (p p' : ι × Option (Jt m) → ℝ) (u u' : ι' × Option (Jt m') → ℝ),
      (∀ i o, p (i, o) = (cd (D (.inl i)) (q (.inl i)) (κ₁ (.inl i)) (κ₂ (.inl i)) (ρ (.inl i)) m o).1 +
        (cd (D (.inl i)) (q (.inl i)) (κ₁ (.inl i)) (κ₂ (.inl i)) (ρ (.inl i)) m o).2 * b) ∧
      (∀ i o, p' (i, o) = (cd (D' (.inl i)) (q (.inl i)) (κ₁ (.inl i)) (κ₂ (.inl i)) (ρ (.inl i)) m o).1 +
        (cd (D' (.inl i)) (q (.inl i)) (κ₁ (.inl i)) (κ₂ (.inl i)) (ρ (.inl i)) m o).2 * b) ∧
      (∀ i o, u (i, o) = (cd (D (.inr i)) (q (.inr i)) (κ₁ (.inr i)) (κ₂ (.inr i)) (ρ (.inr i)) m' o).1 +
        (cd (D (.inr i)) (q (.inr i)) (κ₁ (.inr i)) (κ₂ (.inr i)) (ρ (.inr i)) m' o).2 * b) ∧
      (∀ i o, u' (i, o) = (cd (D' (.inr i)) (q (.inr i)) (κ₁ (.inr i)) (κ₂ (.inr i)) (ρ (.inr i)) m' o).1 +
        (cd (D' (.inr i)) (q (.inr i)) (κ₁ (.inr i)) (κ₂ (.inr i)) (ρ (.inr i)) m' o).2 * b) ∧
      Function.Injective p ∧ Function.Injective p' ∧ Function.Injective u ∧ Function.Injective u' ∧
      (∀ x y, p x ≠ u y) ∧ (∀ x y, p' x ≠ u' y) ∧ ∃ δ > 0,
        (∀ x, (δ < p x ∧ p x + δ < Lu) ∧ (δ < p' x ∧ p' x + δ < Lv)) ∧ ∀ x, (δ < u x ∧ u x + δ < Lu) ∧ (δ < u' x ∧ u' x + δ < Lv) := by
  obtain ⟨b, hb, hbb, h1, h2, δ, hδ, h3⟩ := places hn hD hD' hLu hLv h0 hm hm' hb₁
  exact ⟨b, hb, hbb, fun x => pl D q κ₁ κ₂ ρ m m' b (.inl x), fun x => pl D' q κ₁ κ₂ ρ m m' b (.inl x),
    fun x => pl D q κ₁ κ₂ ρ m m' b (.inr x), fun x => pl D' q κ₁ κ₂ ρ m m' b (.inr x), fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, h1.comp Sum.inl_injective, h2.comp Sum.inl_injective, h1.comp Sum.inr_injective,
    h2.comp Sum.inr_injective, fun x y => h1.ne (by simp), fun x y => h2.ne (by simp), δ, hδ, fun x => h3 _, fun x => h3 _⟩
theorem ax_bd {ι : Type*} {m : ℕ} {p : ι × Option (Jt m) → ℝ} {T T₀ : Set ℝ} {δ L W : ℝ} (hp : ∀ x, δ < p x ∧ p x + δ < W) (hδ : δ ≤ L)
    (hL : L ≤ W) (hT : T ⊆ Ioo (-δ) δ) (hT₀ : T₀ ⊆ T ∩ Ioi 0) : ∀ t ∈ ax p T T₀, 0 < t ∧ t < W := by
  rintro t (⟨x, τ, hτ, rfl⟩ | ht)
  · have h1 := (hT hτ).1; have h2 := (hT hτ).2; have h3 := hp x
    constructor <;> linarith [h3.1, h3.2]
  · have h1 := hT₀ ht
    exact ⟨h1.2, (hT h1.1).2.trans_le (hδ.trans hL)⟩
theorem ax_disj {ι ι' : Type*} {m m' : ℕ} {p : ι × Option (Jt m) → ℝ} {u : ι' × Option (Jt m') → ℝ} {T T₁ T₂ : Set ℝ} {H : AddSubgroup ℝ}
    (hp : ∀ x, p x ∈ H) (hu : ∀ x, u x ∈ H) (hpu : ∀ x y, p x ≠ u y) (hp0 : ∀ x, 0 < p x) (hu0 : ∀ x, 0 < u x)
    (hT : ∀ τ ∈ T, ∀ τ' ∈ T, τ - τ' ∈ H → τ = τ') (h1 : T₁ ⊆ T ∩ Ioi 0) (h2 : T₂ ⊆ T ∩ Ioi 0) (h12 : Disjoint T₁ T₂) :
    ∀ t ∈ ax p T T₁, t ∉ ax u T T₂ := by
  rintro t (⟨x, τ, hτ, rfl⟩ | ht) (⟨y, τ', hτ', h⟩ | ht')
  · have h3 : τ' - τ ∈ H := by
      have : τ' - τ = p x - u y := by linarith
      rw [this]; exact H.sub_mem (hp x) (hu y)
    have h4 := hT _ hτ' _ hτ h3
    exact hpu x y (by linarith)
  · have h4 := hT _ (h2 ht').1 _ hτ (by simpa using hp x)
    have := hp0 x
    linarith
  · subst h
    have h4 := hT _ (h1 ht).1 _ hτ' (by simpa using hu y)
    have := hu0 y
    linarith
  · exact Set.disjoint_left.1 h12 ht ht'
theorem cls_fun {I : Type*} {T : AddSubgroup ℝ} (φ : T →+ ZMod 2) (K : I → Set F) (h : I → Fin 4 → F → ℝ)
    (hT : ∀ a b : I × Fin 4, ∀ p ∈ K a.1, ∀ q ∈ K b.1, h a.1 a.2 p - h b.1 b.2 q ∈ T → a = b ∧ p = q) (c : I → Fin 4 → ZMod 2) :
    ∃ s : ℝ → ZMod 2, (∀ x (τ : T), s (x + τ) = s x + φ τ) ∧ ∀ i k, ∀ p ∈ K i, s (h i k p) = c i k := by
  classical
  let W : Set ℝ := {w | ∃ a : I × Fin 4, ∃ p ∈ K a.1, w = h a.1 a.2 p}
  let v : ℝ → ZMod 2 := fun w => if hw : w ∈ W then c hw.choose.1 hw.choose.2 else 0
  obtain ⟨s, hs, hsv⟩ := Helper6.exists_class_function T φ W (by
    rintro _ ⟨a, p, hp, rfl⟩ _ ⟨b, q, hq, rfl⟩ hab
    obtain ⟨rfl, rfl⟩ := hT a b p hp q hq hab
    rfl) v
  refine ⟨s, hs, fun i k p hp => ?_⟩
  have hw : h i k p ∈ W := ⟨(i, k), p, hp, rfl⟩
  rw [hsv _ hw]
  change (if hw : h i k p ∈ W then c hw.choose.1 hw.choose.2 else 0) = c i k
  rw [dif_pos hw]
  obtain ⟨q, hq, hpq⟩ := hw.choose_spec
  have h1 := (hT (i, k) hw.choose p hp q hq (by rw [← hpq]; simp [T.zero_mem])).1
  rw [← h1]
theorem small_of {z : F} {Λ : Set F} {Z : Set ℝ} (hΛ : ∀ v ∈ Λ, v = 0 ∨ inner ℝ z v ≠ 0)
    (hZ0 : (0 : ℝ) ∈ Z) (hZ : ∀ v ∈ Λ, inner ℝ z v ∈ Z ∧ -inner ℝ z v ∈ Z) {X B : Set F} (hX : ∀ c ∈ X, inner ℝ z c = 0)
    (hB : ∀ c ∈ B, inner ℝ z c ∉ Z) (hBB : ∀ c ∈ B, ∀ c' ∈ B, inner ℝ z c - inner ℝ z c' ∈ Z → c = c') :
    ∀ c ∈ X ∪ B, ∀ c' ∈ X ∪ B, c - c' ∈ Λ → c = c' := by
  rintro c (hc | hc) c' (hc' | hc') h
  · rcases hΛ _ h with h1 | h1
    · exact sub_eq_zero.1 h1
    · rw [inner_sub_right, hX c hc, hX c' hc', sub_zero] at h1
      exact absurd rfl h1
  · have h1 := (hZ _ h).2
    rw [inner_sub_right, hX c hc, zero_sub, neg_neg] at h1
    exact absurd h1 (hB c' hc')
  · have h1 := (hZ _ h).1
    rw [inner_sub_right, hX c' hc', sub_zero] at h1
    exact absurd h1 (hB c hc)
  · have h1 := (hZ _ h).1
    rw [inner_sub_right] at h1
    exact hBB c hc c' hc' h1
theorem trn_union {e z : F} (he : ‖e‖ = 1) (hez : inner ℝ e z = 0) (W : Set F) (a : Set ℝ) :
    Turn.trn e z (-Real.pi) '' (W ∪ {y | ∃ t ∈ a, y = t • (-e)}) = Turn.trn e z (-Real.pi) '' W ∪ {y | ∃ t ∈ a, y = t • e} := by
  rw [image_union]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, trn_axis he hez t⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, ⟨t, ht, rfl⟩, trn_axis he hez t⟩
theorem cross {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {U W : Set F} {a a' : Set ℝ}
    (hU : ∀ p ∈ U, inner ℝ z p ≤ 0) (hW : ∀ p ∈ W, inner ℝ z p < 0) (haa : ∀ t ∈ a, t ∉ a') :
    Disjoint ((U \ {y | ∃ t : ℝ, (t = 0 ∨ t ∈ a ∨ t ∈ a') ∧ y = t • e}) ∪ {y | ∃ t ∈ a, y = t • e})
      (Turn.trn e z (-Real.pi) '' W ∪ {y | ∃ t ∈ a', y = t • e}) := by
  have hze : inner ℝ z e = (0 : ℝ) := by rw [real_inner_comm]; exact hez
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  rw [Set.disjoint_left]
  rintro y (hy | ⟨t, ht, rfl⟩) (⟨w, hw, h⟩ | ⟨t', ht', h⟩)
  · have := trn_low hz hez (hW w hw)
    rw [h] at this
    linarith [hU y hy.1]
  · exact hy.2 ⟨t', .inr (.inr ht'), h⟩
  · have := trn_low hz hez (hW w hw)
    rw [h, inner_smul_right, hze, mul_zero] at this
    exact lt_irrefl _ this
  · have := smul_left_injective ℝ he0 h
    subst this
    exact haa _ ht ht'
theorem heights {z : F} {Λ Λ' : Set F} (hΛ : Λ.Countable) (hΛ' : Λ'.Countable) : ∃ Z : Set ℝ, Z.Countable ∧ (0 : ℝ) ∈ Z ∧
    (∀ v ∈ Λ, inner ℝ z v ∈ Z ∧ -inner ℝ z v ∈ Z) ∧ ∀ v ∈ Λ', inner ℝ z v ∈ Z ∧ -inner ℝ z v ∈ Z := by
  refine ⟨{0} ∪ ((fun v => inner ℝ z v) '' (Λ ∪ Λ') ∪ (fun v => -inner ℝ z v) '' (Λ ∪ Λ')), ?_, .inl rfl, ?_, ?_⟩
  · exact (countable_singleton _).union (((hΛ.union hΛ').image _).union ((hΛ.union hΛ').image _))
  · exact fun v hv => ⟨.inr (.inl ⟨v, .inl hv, rfl⟩), .inr (.inr ⟨v, .inl hv, rfl⟩)⟩
  · exact fun v hv => ⟨.inr (.inl ⟨v, .inr hv, rfl⟩), .inr (.inr ⟨v, .inr hv, rfl⟩)⟩
end Asm
namespace Wd
open Set Turn
set_option maxHeartbeats 2000000 in
theorem assemble {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {e z : F}
    (he : ‖e‖ = 1) (hz : ‖z‖ = 1) (hez : inner ℝ e z = 0) {L Lu Lv R : ℝ} (hL : 0 < L) (hLu : L ≤ Lu) (hLv : L ≤ Lv)
    {U V U' V' : Set F} (hR : ∀ p, p ∈ U ∨ p ∈ V ∨ p ∈ U' ∨ p ∈ V' → ‖p‖ ≤ R)
    (haU : ∀ t : ℝ, 0 ≤ t → t < Lu → t • e ∈ U) (haV : ∀ t : ℝ, 0 ≤ t → t < Lv → t • e ∈ V)
    (hU : ∀ p ∈ U, p ≠ 0 → 0 < inner ℝ e p ∧ inner ℝ z p ≤ 0)
    (hV : ∀ p ∈ V, p ≠ 0 → inner ℝ z p ≤ 0 ∧ (0 < inner ℝ e p ∨ (inner ℝ e p = 0 ∧ inner ℝ z p < 0)))
    (hU' : ∀ p ∈ U', 0 < inner ℝ (-e) p ∧ inner ℝ z p < 0)
    (hV' : ∀ p ∈ V', inner ℝ z p < 0 ∧ 0 ≤ inner ℝ (-e) p)
    (hW : WData e z L Lu Lv U V) (hW' : WData (-e) z L Lu Lv U' V') :
    OMA.S_mo_431130.HingedDissection (U ∪ trn e z (-Real.pi) '' U') (V ∪ trn e z (-Real.pi) '' V') := by
  classical
  obtain ⟨T, φ, hTc, hTd⟩ := Asm.class_group
  obtain ⟨n, g, S, Λ, hΛ, hΛ0, hS, hG, hf⟩ := hW
  obtain ⟨n', g', S', Λ', hΛ', hΛ0', hS', hG', hf'⟩ := hW'
  have hne : ‖-e‖ = 1 := (norm_neg e).trans he
  have hnez : inner ℝ (-e) z = 0 := by rw [inner_neg_left, hez, neg_zero]
  have hze : inner ℝ z e = (0 : ℝ) := by rw [real_inner_comm]; exact hez
  obtain ⟨Z, hZ, hZ0, hZΛ, hZΛ'⟩ := Asm.heights (z := z) hΛ hΛ'
  let ec : (Fin n × (Fin 4 → ZMod 2)) ⊕ (Fin n' × (Fin 4 → ZMod 2)) → F := Sum.elim (fun _ => e) (fun _ => -e)
  let gc : (Fin n × (Fin 4 → ZMod 2)) ⊕ (Fin n' × (Fin 4 → ZMod 2)) → (F ≃ᵢ F) := Sum.elim (fun a => g a.1) (fun a => g' a.1)
  let Sc : (Fin n × (Fin 4 → ZMod 2)) ⊕ (Fin n' × (Fin 4 → ZMod 2)) → Set F := Sum.elim (fun a => S a.1) (fun a => S' a.1)
  have hec : ∀ i, ‖ec i‖ = 1 := by
    rintro (a | a)
    · exact he
    · exact hne
  have hecz : ∀ i, inner ℝ (ec i) z = 0 := by
    rintro (a | a)
    · exact hez
    · exact hnez
  have hGc : ∀ i, Good (ec i) z L Lu Lv (gc i) (Sc i) := by
    rintro (a | a)
    · exact hG a.1
    · exact hG' a.1
  obtain ⟨x, O, r, η, D, D', A, hm, hDi, hDi', hm1, hm2, hm3, hm4, hhh, hx1, hx2⟩ := markers hec hz hecz hGc hZ
  choose mO mx mOS mr mη mA mN mN' mD mD' mD0 mDu mD0' mDv mL mfree using hm
  obtain ⟨κ₁, κ₂, q, ρ, g₀, hn⟩ := Numb.numbers mD0 mD0' mL hm1 hm2 hm3 hm4 (countable_singleton (0 : ℝ)) rfl
  obtain ⟨η₀, hη₀, hη₀'⟩ := Numb.small η mη
  have hnR := Asm.restrict hn Sum.inl Sum.inl_injective
  have hnL := Asm.restrict hn Sum.inr Sum.inr_injective
  have hAg : ∀ i v, A i 1 v = gc i (x i + v) - gc i (x i) := fun i v => by
    rw [(mA i).2.2.2.2 v, add_comm, Half.iso_sub]
  obtain ⟨M₁, hM₁⟩ := Build.plan_of_numbers he hz hez (x := fun a => x (.inl a)) (g := fun a => ⇑(g a.1))
    (fun a => (g a.1).isometry) hnR (r := fun a => r (.inl a)) (fun a => mr _) (fun a => mN (.inl a)) (fun a => mN' (.inl a))
    (fun a => mD (.inl a)) (fun a => mD' (.inl a)) (A := fun a => A (.inl a)) hη₀ (fun a => (mA _).1) (fun a => (mA _).2.1)
    (fun a => (mA _).2.2.1) (fun a => (mA _).2.2.2.1) (fun a v => hAg (.inl a) v)
  obtain ⟨M₂, hM₂⟩ := Build.plan_of_numbers hne hz hnez (x := fun a => x (.inr a)) (g := fun a => ⇑(g' a.1))
    (fun a => (g' a.1).isometry) hnL (r := fun a => r (.inr a)) (fun a => mr _) (fun a => mN (.inr a)) (fun a => mN' (.inr a))
    (fun a => mD (.inr a)) (fun a => mD' (.inr a)) (A := fun a => A (.inr a)) hη₀ (fun a => (mA _).1) (fun a => (mA _).2.1)
    (fun a => (mA _).2.2.1) (fun a => (mA _).2.2.2.1) (fun a v => hAg (.inr a) v)
  obtain ⟨M, hMM₁, hMM₂, hMR, hM1⟩ : ∃ M : ℝ, M₁ ≤ M ∧ M₂ ≤ M ∧ R ≤ M ∧ 1 ≤ M :=
    ⟨max (max M₁ M₂) (max R 1), (le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  have hM0 : 0 < M := by linarith
  obtain ⟨ε₀, hε₀, HH⟩ := Build.hinged_of_plans hTd (hM₁ M hMM₁) (hM₂ M hMM₂)
  obtain ⟨ε, hε, hεε, hεx⟩ := choose_eps (e := ec) (g := fun i => ⇑(gc i)) hhh hTc hM0 hε₀
  obtain ⟨m, hm0, b₀, hb₀, m', hm0', b₀', hb₀', HH⟩ := HH ε hε hεε ε hε hεε
  obtain ⟨b, hb, hbb, p, p', u, u', hp, hp', hu, hu', hpi, hpi', hui, hui', hpu, hpu', δ₁, hδ₁, hpδ, huδ⟩ :=
    Asm.places2 hn hDi hDi' hLu hLv (fun i => ⟨mD0 i, mDu i, mD0' i, mDv i⟩) hm0 hm0' (lt_min hb₀ hb₀')
  have i1 := Asm.inj_J (e := e) (z := z) (D := fun a => D (.inl a)) (r := fun a => r (.inl a)) (κ₁ := fun a => κ₁ (.inl a))
    (κ₂ := fun a => κ₂ (.inl a)) (ρ := fun a => ρ (.inl a)) (q := fun a => q (.inl a)) hm0 hb hnR.κ₂_pos hnR.κ_lt hnR.start
    (fun a => x (.inl a)) hp hpi
  have i2 := Asm.inj_J (e := e) (z := z) (D := fun a => D' (.inl a)) (r := fun a => r (.inl a)) (κ₁ := fun a => κ₁ (.inl a))
    (κ₂ := fun a => κ₂ (.inl a)) (ρ := fun a => ρ (.inl a)) (q := fun a => q (.inl a)) hm0 hb hnR.κ₂_pos hnR.κ_lt hnR.stop
    (fun a => g a.1 (x (.inl a))) hp' hpi'
  have i3 := Asm.inj_J (e := (-e)) (z := z) (D := fun a => D (.inr a)) (r := fun a => r (.inr a)) (κ₁ := fun a => κ₁ (.inr a))
    (κ₂ := fun a => κ₂ (.inr a)) (ρ := fun a => ρ (.inr a)) (q := fun a => q (.inr a)) hm0' hb hnL.κ₂_pos hnL.κ_lt hnL.start
    (fun a => x (.inr a)) hu hui
  have i4 := Asm.inj_J (e := (-e)) (z := z) (D := fun a => D' (.inr a)) (r := fun a => r (.inr a)) (κ₁ := fun a => κ₁ (.inr a))
    (κ₂ := fun a => κ₂ (.inr a)) (ρ := fun a => ρ (.inr a)) (q := fun a => q (.inr a)) hm0' hb hnL.κ₂_pos hnL.κ_lt hnL.stop
    (fun a => g' a.1 (x (.inr a))) hu' hui'
  obtain ⟨δ, hδ, HH⟩ := HH b hb (hbb.trans (min_le_left _ _)) b hb (hbb.trans (min_le_right _ _)) i1 i2 i3 i4
  obtain ⟨δ₂, hδ₂, hδ₂1, hδ₂δ, hδ₂L⟩ : ∃ δ₂ : ℝ, 0 < δ₂ ∧ δ₂ ≤ δ₁ ∧ δ₂ ≤ δ ∧ δ₂ ≤ L :=
    ⟨min δ₁ (min δ L), lt_min hδ₁ (lt_min hδ hL), min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨Hg, Td, T₁, T₂, hH, hTd1, hTd0, hTdi, hTdc, hTdH, hT₁, hT₂, hT12, hT₁c, hT₂c⟩ :=
    Asm.dust_places (Sum.elim (Sum.elim p p') (Sum.elim u u')) hδ₂
  have Hp : ∀ x, p x ∈ Hg := fun x => hH (.inl (.inl x))
  have Hp' : ∀ x, p' x ∈ Hg := fun x => hH (.inl (.inr x))
  have Hu : ∀ x, u x ∈ Hg := fun x => hH (.inr (.inl x))
  have Hu' : ∀ x, u' x ∈ Hg := fun x => hH (.inr (.inr x))
  have bp := Asm.ax_bd (p := p) (T₀ := T₁) (fun x => ⟨hδ₂1.trans_lt (hpδ x).1.1, by linarith [(hpδ x).1.2]⟩) hδ₂L hLu hTd1 hT₁
  have bp' := Asm.ax_bd (p := p') (T₀ := T₁) (fun x => ⟨hδ₂1.trans_lt (hpδ x).2.1, by linarith [(hpδ x).2.2]⟩) hδ₂L hLv hTd1 hT₁
  have bu := Asm.ax_bd (p := u) (T₀ := T₂) (fun x => ⟨hδ₂1.trans_lt (huδ x).1.1, by linarith [(huδ x).1.2]⟩) hδ₂L hLu hTd1 hT₂
  have bu' := Asm.ax_bd (p := u') (T₀ := T₂) (fun x => ⟨hδ₂1.trans_lt (huδ x).2.1, by linarith [(huδ x).2.2]⟩) hδ₂L hLv hTd1 hT₂
  have dpu := Asm.ax_disj Hp Hu hpu (fun x => hδ₁.trans (hpδ x).1.1) (fun x => hδ₁.trans (huδ x).1.1) hTdH hT₁ hT₂ hT12
  have dpu' := Asm.ax_disj Hp' Hu' hpu' (fun x => hδ₁.trans (hpδ x).2.1) (fun x => hδ₁.trans (huδ x).2.1) hTdH hT₁ hT₂ hT12
  generalize ha₁ : Asm.ax p Td T₁ = a₁ at bp dpu
  generalize ha₁' : Asm.ax p' Td T₁ = a₁' at bp' dpu'
  generalize ha₂ : Asm.ax u Td T₂ = a₂ at bu dpu
  generalize ha₂' : Asm.ax u' Td T₂ = a₂' at bu' dpu'
  have axU : ∀ t, t = 0 ∨ t ∈ a₁ ∨ t ∈ a₂ → t • e ∈ U := by
    rintro t (rfl | ht | ht)
    · exact haU 0 le_rfl (hL.trans_le hLu)
    · exact haU t (bp t ht).1.le (bp t ht).2
    · exact haU t (bu t ht).1.le (bu t ht).2
  have axV : ∀ t, t = 0 ∨ t ∈ a₁' ∨ t ∈ a₂' → t • e ∈ V := by
    rintro t (rfl | ht | ht)
    · exact haV 0 le_rfl (hL.trans_le hLv)
    · exact haV t (bp' t ht).1.le (bp' t ht).2
    · exact haV t (bu' t ht).1.le (bu' t ht).2
  have hlin : ∀ i, ∀ a b : ℝ, (gc i (a • ec i + b • z) - gc i 0 = a • ec i + b • z ∨
      gc i (a • ec i + b • z) - gc i 0 = -(a • ec i + b • z)) → a = 0 ∧ b = 0 := fun i => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hGc i
    exact h
  have hlam : 0 < 40 * M / ε := by positivity
  obtain ⟨K, hK, hKZ, hKz, hKz', hKT⟩ := clusters hec hz hecz (g := gc) (x := x) (O := O) (fun i => ⟨mO i, mx i⟩) hlin hTc hZ hlam
    hεx hx1 hx2
  obtain ⟨s, hs, hsK⟩ := Asm.cls_fun φ K (fun i k y => fn (ec i) z (40 * M / ε) (gc i) k y) hKT
    (Sum.elim (fun a => a.2) (fun a => a.2))
  have hKS : ∀ i, ∀ y ∈ K i, y ∈ Sc i := fun i y hy => mOS i ((hK i).2.2.2 hy)
  have X0 : ∀ (a a' : Set ℝ), ∀ c ∈ {y : F | ∃ t : ℝ, (t = 0 ∨ t ∈ a ∨ t ∈ a') ∧ y = t • e}, inner ℝ z c = 0 := by
    rintro a a' c ⟨t, -, rfl⟩
    rw [inner_smul_right, hze, mul_zero]
  have dg : ∀ i j, ∀ y ∈ K i, ∀ w ∈ K j, gc i y = gc j w → i = j := fun i j y hy w hw h =>
    (hKz' i j y hy w hw (by rw [h, sub_self]; exact hZ0)).1
  have ds : ∀ i j, ∀ y ∈ K i, y ∈ K j → i = j := fun i j y hy hw => (hKz i j y hy y hw (by rw [sub_self]; exact hZ0)).1
  obtain ⟨f, κ, hκ⟩ := hf ({y | ∃ t : ℝ, (t = 0 ∨ t ∈ a₁ ∨ t ∈ a₂) ∧ y = t • e} ∪ ⋃ a : Fin n × (Fin 4 → ZMod 2), K (.inl a))
    (by
      rintro y (⟨t, ht, rfl⟩ | hy)
      · exact axU t ht
      · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
        exact (hS a.1).1 (hKS (.inl a) y ha))
    ({y | ∃ t : ℝ, (t = 0 ∨ t ∈ a₁' ∨ t ∈ a₂') ∧ y = t • e} ∪ ⋃ a : Fin n × (Fin 4 → ZMod 2), g a.1 '' K (.inl a))
    (by
      rintro y (⟨t, ht, rfl⟩ | hy)
      · exact axV t ht
      · obtain ⟨a, w, ha, rfl⟩ := mem_iUnion.1 hy
        exact (hS a.1).2 w (hKS (.inl a) w ha))
    (Asm.small_of hΛ0 hZ0 hZΛ (X0 _ _)
      (by
        intro c hc
        obtain ⟨a, ha⟩ := mem_iUnion.1 hc
        exact (hKZ (.inl a) c ha).1)
      (by
        intro c hc c' hc' h
        obtain ⟨a, ha⟩ := mem_iUnion.1 hc
        obtain ⟨a', ha'⟩ := mem_iUnion.1 hc'
        exact (hKz _ _ c ha c' ha' h).2))
    (Asm.small_of hΛ0 hZ0 hZΛ (X0 _ _)
      (by
        intro c hc
        obtain ⟨a, w, ha, rfl⟩ := mem_iUnion.1 hc
        exact (hKZ (.inl a) w ha).2)
      (by
        intro c hc c' hc' h
        obtain ⟨a, w, ha, rfl⟩ := mem_iUnion.1 hc
        obtain ⟨a', w', ha', rfl⟩ := mem_iUnion.1 hc'
        obtain ⟨h1, h2⟩ := hKz' (.inl a) (.inl a') w ha w' ha' h
        obtain rfl := Sum.inl.inj h1
        rw [h2]))
  obtain ⟨P, hKP, hPp, hPd, hPd', hPU, hPV⟩ := Asm.solids (e := e) (z := z) (lam := 40 * M / ε) (s := s) (g := g) (S := S) f κ hκ
    (fun a => K (.inl a)) rfl rfl (fun a y hy => (hS a.1).1 (hKS (.inl a) y hy)) (fun a y hy => (hS a.1).2 y (hKS (.inl a) y hy))
    (fun a y hy => hKS (.inl a) y hy) (fun a y hy h => (hKZ (.inl a) y hy).1 (by rw [X0 _ _ y h]; exact hZ0))
    (fun a y hy h => (hKZ (.inl a) y hy).2 (by
      have h1 := X0 _ _ _ h
      change inner ℝ z (g a.1 y) ∈ Z
      rw [h1]; exact hZ0))
    (fun a a' y hy hy' => Sum.inl.inj (ds _ _ y hy hy')) (fun a a' y hy w hw h => Sum.inl.inj (dg (.inl a) (.inl a') y hy w hw h))
    (fun a k y hy => hsK (.inl a) k y hy)
  obtain ⟨f', κ', hκ'⟩ := hf' (∅ ∪ ⋃ a : Fin n' × (Fin 4 → ZMod 2), K (.inr a))
    (by
      rintro y (hy | hy)
      · exact hy.elim
      · obtain ⟨a, ha⟩ := mem_iUnion.1 hy
        exact (hS' a.1).1 (hKS (.inr a) y ha))
    (∅ ∪ ⋃ a : Fin n' × (Fin 4 → ZMod 2), g' a.1 '' K (.inr a))
    (by
      rintro y (hy | hy)
      · exact hy.elim
      · obtain ⟨a, w, ha, rfl⟩ := mem_iUnion.1 hy
        exact (hS' a.1).2 w (hKS (.inr a) w ha))
    (Asm.small_of hΛ0' hZ0 hZΛ' (fun c hc => hc.elim)
      (by
        intro c hc
        obtain ⟨a, ha⟩ := mem_iUnion.1 hc
        exact (hKZ (.inr a) c ha).1)
      (by
        intro c hc c' hc' h
        obtain ⟨a, ha⟩ := mem_iUnion.1 hc
        obtain ⟨a', ha'⟩ := mem_iUnion.1 hc'
        exact (hKz _ _ c ha c' ha' h).2))
    (Asm.small_of hΛ0' hZ0 hZΛ' (fun c hc => hc.elim)
      (by
        intro c hc
        obtain ⟨a, w, ha, rfl⟩ := mem_iUnion.1 hc
        exact (hKZ (.inr a) w ha).2)
      (by
        intro c hc c' hc' h
        obtain ⟨a, w, ha, rfl⟩ := mem_iUnion.1 hc
        obtain ⟨a', w', ha', rfl⟩ := mem_iUnion.1 hc'
        obtain ⟨h1, h2⟩ := hKz' (.inr a) (.inr a') w ha w' ha' h
        obtain rfl := Sum.inr.inj h1
        rw [h2]))
  obtain ⟨P', hKP', hPp', hPd1, hPd1', hPU', hPV'⟩ := Asm.solids (e := -e) (z := z) (lam := 40 * M / ε) (s := s) (g := g') (S := S')
    f' κ' hκ' (fun a => K (.inr a)) rfl rfl (fun a y hy => (hS' a.1).1 (hKS (.inr a) y hy))
    (fun a y hy => (hS' a.1).2 y (hKS (.inr a) y hy)) (fun a y hy => hKS (.inr a) y hy) (fun a y hy h => h.elim) (fun a y hy h => h.elim)
    (fun a a' y hy hy' => Sum.inr.inj (ds _ _ y hy hy')) (fun a a' y hy w hw h => Sum.inr.inj (dg (.inr a) (.inr a') y hy w hw h))
    (fun a k y hy => hsK (.inr a) k y hy)
  obtain ⟨E, hE, hEu, hEu'⟩ := Asm.side_of he hz hez hm0 hb hnR.κ₂_pos hnR.κ_lt hnR.start hnR.stop (x := fun a => x (.inl a))
    (g := fun a => ⇑(g a.1)) (A := fun a => A (.inl a)) (r := fun a => r (.inl a)) (η := η₀) (M := M) (ε := ε) (s := s) hp hp' hpi hpi'
    (fun x => ⟨Hp x, Hp' x⟩) (fun x => ⟨hδ₂1.trans_lt (hpδ x).1.1, hδ₂1.trans_lt (hpδ x).2.1⟩) hδ₂ hδ₂δ hTd1 hTd0 hTdi hTdc hTdH hT₁ hT₁c
    (P := P) (fun a => ⟨hKP a (hK (.inl a)).2.1, closure_mono (sdiff_subset_sdiff_left (hKP a)) (hK (.inl a)).2.2.1⟩) hPd hPd'
    (fun a y hy t ht h => (hPp a y hy).2.2.2.1 ⟨t, .inr (.inl (ha₁ ▸ ht)), h⟩)
    (fun a y hy t ht h => (hPp a y hy).2.2.2.2.1 ⟨t, .inr (.inl (ha₁' ▸ ht)), h⟩)
    (fun a y hy => hU y (hPp a y hy).2.1 fun h => (hPp a y hy).2.2.2.1 ⟨0, .inl rfl, by rw [h, zero_smul]⟩)
    (fun a y hy => hV _ (hPp a y hy).2.2.1 fun h => (hPp a y hy).2.2.2.2.1 ⟨0, .inl rfl, by rw [h, zero_smul]⟩)
    (fun a y hy => ⟨(hR _ (.inl (hPp a y hy).2.1)).trans hMR, (hR _ (.inr (.inl (hPp a y hy).2.2.1))).trans hMR⟩)
    ⟨fun a => a.2, fun a k y hy => (hPp a y hy).2.2.2.2.2 k⟩
    (fun a t ht y hy => (mfree (.inl a) t ht y (hPp a y hy).1).trans (by linarith [hη₀' (.inl a)]))
  have hzne : inner ℝ z (-e) = (0 : ℝ) := by rw [inner_neg_right, hze, neg_zero]
  obtain ⟨E', hE', hEv, hEv'⟩ := Asm.side_of hne hz hnez hm0' hb hnL.κ₂_pos hnL.κ_lt hnL.start hnL.stop (x := fun a => x (.inr a))
    (g := fun a => ⇑(g' a.1)) (A := fun a => A (.inr a)) (r := fun a => r (.inr a)) (η := η₀) (M := M) (ε := ε) (s := s) hu hu' hui hui'
    (fun x => ⟨Hu x, Hu' x⟩) (fun x => ⟨hδ₂1.trans_lt (huδ x).1.1, hδ₂1.trans_lt (huδ x).2.1⟩) hδ₂ hδ₂δ hTd1 hTd0 hTdi hTdc hTdH hT₂ hT₂c
    (P := P') (fun a => ⟨hKP' a (hK (.inr a)).2.1, closure_mono (sdiff_subset_sdiff_left (hKP' a)) (hK (.inr a)).2.2.1⟩) hPd1 hPd1'
    (fun a y hy t ht h => by
      have h1 := (hU' y (hPp' a y hy).2.1).2
      rw [h, inner_smul_right, hzne, mul_zero] at h1
      exact lt_irrefl _ h1)
    (fun a y hy t ht h => by
      have h1 := (hV' _ (hPp' a y hy).2.2.1).1
      rw [h, inner_smul_right, hzne, mul_zero] at h1
      exact lt_irrefl _ h1)
    (fun a y hy => ⟨(hU' y (hPp' a y hy).2.1).1, (hU' y (hPp' a y hy).2.1).2.le⟩)
    (fun a y hy => ⟨(hV' _ (hPp' a y hy).2.2.1).1.le, (lt_or_eq_of_le (hV' _ (hPp' a y hy).2.2.1).2).elim .inl
      fun h => .inr ⟨h.symm, (hV' _ (hPp' a y hy).2.2.1).1⟩⟩)
    (fun a y hy => ⟨(hR _ (.inr (.inr (.inl (hPp' a y hy).2.1)))).trans hMR, (hR _ (.inr (.inr (.inr (hPp' a y hy).2.2.1)))).trans hMR⟩)
    ⟨fun a => a.2, fun a k y hy => (hPp' a y hy).2.2.2.2.2 k⟩
    (fun a t ht y hy => (mfree (.inr a) t ht y (hPp' a y hy).1).trans (by linarith [hη₀' (.inr a)]))
  rw [hPU, ha₁] at hEu
  rw [hPV, ha₁'] at hEu'
  rw [hPU', sdiff_empty, ha₂] at hEv
  rw [hPV', sdiff_empty, ha₂'] at hEv'
  have hEw := (image_iUnion (f := trn e z (-Real.pi)) (s := fun k => E'.set (-e) z k)).symm.trans
    ((congrArg (fun Y => trn e z (-Real.pi) '' Y) hEv).trans (Asm.trn_union he hez U' a₂))
  have hEw' := (image_iUnion (f := trn e z (-Real.pi))).symm.trans
    ((congrArg (fun Y => trn e z (-Real.pi) '' Y) hEv').trans (Asm.trn_union he hez V' a₂'))
  have hz0 : ∀ {Y : Set F} {Q : F → Prop}, (∀ p ∈ Y, p ≠ 0 → inner ℝ z p ≤ 0) → ∀ p ∈ Y, inner ℝ z p ≤ 0 := fun h p hp => by
    by_cases h0 : p = 0
    · rw [h0, inner_zero_right]
    · exact h p hp h0
  have c1 := Asm.cross he hz hez (W := U') (hz0 (Q := fun _ => True) fun p hp h => (hU p hp h).2) (fun p hp => (hU' p hp).2) dpu
  have c2 := Asm.cross he hz hez (W := V') (hz0 (Q := fun _ => True) fun p hp h => (hV p hp h).1) (fun p hp => (hV' p hp).1) dpu'
  have h := HH s hs E E' hE hE' (fun k l => c1.mono ((subset_iUnion _ k).trans hEu.subset) ((subset_iUnion _ l).trans hEw.subset))
    (fun k l => c2.mono ((subset_iUnion _ k).trans hEu'.subset) ((subset_iUnion _ l).trans hEw'.subset))
    (congrArg₂ (· ∪ ·) hEu hEw) (congrArg₂ (· ∪ ·) hEu' hEw')
  rw [Asm.set_eq axU, Asm.set_eq axV] at h
  exact h
end Wd
namespace Wd
open Set Turn
theorem trn_pi {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e z x : F) :
    trn e z (-Real.pi) x = x - (2 * inner ℝ e x) • e - (2 * inner ℝ z x) • z := by
  simp only [trn, Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
  module
theorem mem_trn {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e z : F} (he : ‖e‖ = 1) (hz : ‖z‖ = 1)
    (hez : inner ℝ e z = 0) (U : Set F) (x : F) : x ∈ trn e z (-Real.pi) '' U ↔ trn e z (-Real.pi) x ∈ U := by
  have hze : inner ℝ z e = 0 := by rw [real_inner_comm]; exact hez
  have h : ∀ y, trn e z (-Real.pi) (trn e z (-Real.pi) y) = y := fun y => by
    rw [trn_pi, trn_pi]
    simp only [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, he, hz, hez, hze]
    module
  exact ⟨fun ⟨y, hy, hyx⟩ => by rw [← hyx, h]; exact hy, fun hx => ⟨_, hx, h x⟩⟩
noncomputable abbrev s3 (i : Fin 3) (c : ℝ) : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i c
set_option maxHeartbeats 2000000 in
theorem ball_part : OMA.S_mo_431130.HingedDissection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (Metric.closedBall (-OMA.S_mo_431130.e₀) 1 ∪ Metric.closedBall OMA.S_mo_431130.e₀ 1) := by
  have sq : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 3)), ‖y - s3 0 c‖ ≤ 1 ↔
      (y 0 - c) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2 ≤ 1 := fun c y => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp
  have he : ‖(s3 0 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have hz : ‖(s3 2 1 : EuclideanSpace ℝ (Fin 3))‖ = 1 := by simp
  have ie : ∀ y : EuclideanSpace ℝ (Fin 3), inner ℝ (s3 0 1) y = y 0 := fun y => by simp [EuclideanSpace.inner_single_left]
  have iz : ∀ y : EuclideanSpace ℝ (Fin 3), inner ℝ (s3 2 1) y = y 2 := fun y => by simp [EuclideanSpace.inner_single_left]
  have hez : inner ℝ (s3 0 1 : EuclideanSpace ℝ (Fin 3)) (s3 2 1) = 0 := by
    rw [ie]; simp
  have t : ∀ y : EuclideanSpace ℝ (Fin 3), (trn (s3 0 1) (s3 2 1) (-Real.pi) y) 0 = - y 0 ∧
      (trn (s3 0 1) (s3 2 1) (-Real.pi) y) 1 = y 1 ∧
      (trn (s3 0 1) (s3 2 1) (-Real.pi) y) 2 = - y 2 := fun y => by
    rw [trn_pi, ie, iz]
    refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring
  have h1 := wdata3 (σ := 1) (Or.inl rfl) True
  have h2 := wdata3 (σ := -1) (Or.inr rfl) False
  rw [one_smul] at h1
  rw [neg_one_smul] at h2
  have m : ∀ (σ c : ℝ) (P : Prop) (x : EuclideanSpace ℝ (Fin 3)), x ∈ HF σ c P ↔
      ((x 0 - σ * c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 ∧ (x 2 < 0 ∨ (P ∧ x 2 = 0))) := fun σ c P x => and_congr_left' (sq _ x)
  have m0 : ∀ x : EuclideanSpace ℝ (Fin 3), x ≠ 0 → ¬ (x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0) := fun x hx h => hx (by
    ext i; fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2)
  have key : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ c, 1 ≤ c → (x 0 - 1 * c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 → x ≠ 0 → 0 < x 0 := by
    intro x c hc h hx
    by_contra h0
    push Not at h0
    have h3 : c * x 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h0
    have a1 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have a2 : x 1 ^ 2 + x 2 ^ 2 ≤ 0 := by nlinarith
    exact m0 x hx ⟨a1, by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)], by nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]⟩
  have key' : ∀ x : EuclideanSpace ℝ (Fin 3), ∀ c, 1 ≤ c → (x 0 - -1 * c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 ≤ 1 → x 2 < 0 → x 0 < 0 := by
    intro x c hc h hx
    by_contra h0
    push Not at h0
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), mul_nonneg (by linarith : 0 ≤ c) h0, mul_pos_of_neg_of_neg hx hx]
  have H := assemble (e := s3 0 1) (z := s3 2 1) he hz hez (R := 4) two_pos le_rfl
    (by norm_num : (2 : ℝ) ≤ 4) (U := HF 1 1 True) (V := HF 1 1 True ∪ HF 1 3 True) (U' := HF (-1) 1 False)
    (V' := HF (-1) 1 False ∪ HF (-1) 3 False) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h1 h2
  · have H2 := Build.hinged_congr (IsometryEquiv.addRight (s3 0 (-1) : EuclideanSpace ℝ (Fin 3))) H
    have H3 := Build.hinged_translate (s3 0 (-1) : EuclideanSpace ℝ (Fin 3)) H2
    have im : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) x, x ∈ (IsometryEquiv.addRight
        (s3 0 (-1) : EuclideanSpace ℝ (Fin 3))) '' S ↔ x + s3 0 1 ∈ S := fun S x => by
      have e1 : (s3 0 (-1) : EuclideanSpace ℝ (Fin 3)) = - s3 0 1 := by
        ext i; fin_cases i <;> simp
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y + s3 0 (-1) + s3 0 1 ∈ S
        rwa [e1, neg_add_cancel_right]
      · intro h
        refine ⟨_, h, ?_⟩
        change x + s3 0 1 + s3 0 (-1) = x
        rw [e1, add_neg_cancel_right]
    have p0 : ∀ x : EuclideanSpace ℝ (Fin 3), (x + s3 0 1) 0 = x 0 + 1 ∧ (x + s3 0 1) 1 = x 1 ∧
        (x + s3 0 1) 2 = x 2 := fun x => by refine ⟨?_, ?_, ?_⟩ <;> simp
    have E1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 = (IsometryEquiv.addRight (s3 0 (-1))) '' (HF 1 1 True ∪ trn (s3 0 1) (s3 2 1) (-Real.pi) '' HF (-1) 1 False) := by
      ext x
      rw [im, mem_union, mem_trn he hz hez, m, m]
      obtain ⟨a0, a1, a2⟩ := t (x + s3 0 1)
      obtain ⟨b0, b1, b2⟩ := p0 x
      rw [a0, a1, a2, b0, b1, b2, mem_closedBall_iff_norm, show (0 : EuclideanSpace ℝ (Fin 3)) = s3 0 0 by ext i; simp, sq]
      constructor
      · intro h
        rcases lt_trichotomy (x 2) 0 with h3 | h3 | h3
        · exact Or.inl ⟨by nlinarith, Or.inl h3⟩
        · exact Or.inl ⟨by nlinarith, Or.inr ⟨trivial, h3⟩⟩
        · exact Or.inr ⟨by nlinarith, Or.inl (by linarith)⟩
      · rintro (h | h) <;> nlinarith [h.1]
    have E2 : Metric.closedBall (-OMA.S_mo_431130.e₀) 1 ∪ Metric.closedBall OMA.S_mo_431130.e₀ 1 = (fun x => x + s3 0 (-1)) '' ((IsometryEquiv.addRight (s3 0 (-1))) '' (HF 1 1 True ∪ HF 1 3 True ∪ trn (s3 0 1) (s3 2 1) (-Real.pi) '' (HF (-1) 1 False ∪ HF (-1) 3 False))) := by
      ext x
      change _ ↔ x ∈ (IsometryEquiv.addRight (s3 0 (-1) : EuclideanSpace ℝ (Fin 3))) '' _
      rw [im, im]
      rw [mem_union, mem_union, mem_trn he hz hez, mem_union, mem_union, m, m, m, m]
      obtain ⟨a0, a1, a2⟩ := t (x + s3 0 1 + s3 0 1)
      obtain ⟨b0, b1, b2⟩ := p0 (x + s3 0 1)
      obtain ⟨c0, c1, c2⟩ := p0 x
      rw [a0, a1, a2, b0, b1, b2, c0, c1, c2, mem_closedBall_iff_norm, mem_closedBall_iff_norm,
        show -OMA.S_mo_431130.e₀ = s3 0 (-1) by unfold OMA.S_mo_431130.e₀; ext i; fin_cases i <;> simp,
        show OMA.S_mo_431130.e₀ = s3 0 1 from rfl, sq, sq]
      constructor
      · rintro (h | h)
        · rcases lt_trichotomy (x 2) 0 with h3 | h3 | h3
          · exact Or.inl (Or.inl ⟨by nlinarith, Or.inl h3⟩)
          · exact Or.inl (Or.inl ⟨by nlinarith, Or.inr ⟨trivial, h3⟩⟩)
          · exact Or.inr (Or.inl ⟨by nlinarith, Or.inl (by linarith)⟩)
        · rcases lt_trichotomy (x 2) 0 with h3 | h3 | h3
          · exact Or.inl (Or.inr ⟨by nlinarith, Or.inl h3⟩)
          · exact Or.inl (Or.inr ⟨by nlinarith, Or.inr ⟨trivial, h3⟩⟩)
          · exact Or.inr (Or.inr ⟨by nlinarith, Or.inl (by linarith)⟩)
      · rintro ((h | h) | (h | h))
        · exact Or.inl (by nlinarith [h.1])
        · exact Or.inr (by nlinarith [h.1])
        · exact Or.inl (by nlinarith [h.1])
        · exact Or.inr (by nlinarith [h.1])
    rw [E1, E2]
    exact H3
  · have bd : ∀ (c d : ℝ) (P : Prop) (x : EuclideanSpace ℝ (Fin 3)), |c * d| ≤ 3 → x ∈ HF c d P → ‖x‖ ≤ 4 := fun c d P x hc hx => by
      have h3 := norm_sub_norm_le x (s3 0 (c * d))
      have h4 : ‖(s3 0 (c * d) : EuclideanSpace ℝ (Fin 3))‖ = |c * d| := by simp
      have h5 : ‖x - s3 0 (c * d)‖ ≤ 1 := hx.1
      linarith
    rintro p (h | (h | h) | h | (h | h)) <;> exact bd _ _ _ p (by norm_num) h
  · intro s h0 h3
    rw [m]
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, Or.inr ⟨trivial, by simp⟩⟩
    simp
    rw [abs_le]
    constructor <;> linarith
  · intro s h0 h3
    rw [mem_union, m, m]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rcases le_total s 2 with h4 | h4
    · refine Or.inl ⟨?_, Or.inr ⟨trivial, by simp⟩⟩
      simp
      rw [abs_le]
      constructor <;> linarith
    · refine Or.inr ⟨?_, Or.inr ⟨trivial, by simp⟩⟩
      simp
      rw [abs_le]
      constructor <;> linarith
  · intro p hp h0
    rw [ie, iz]
    rw [m] at hp
    exact ⟨key p 1 le_rfl hp.1 h0, hp.2.elim le_of_lt fun h => h.2.le⟩
  · intro p hp h0
    rw [ie, iz]
    rw [mem_union, m, m] at hp
    rcases hp with hp | hp
    · exact ⟨hp.2.elim le_of_lt fun h => h.2.le, Or.inl (key p 1 le_rfl hp.1 h0)⟩
    · exact ⟨hp.2.elim le_of_lt fun h => h.2.le, Or.inl (key p 3 (by norm_num) hp.1 h0)⟩
  · intro p hp
    rw [inner_neg_left, ie, iz]
    rw [m] at hp
    have h3 : p 2 < 0 := hp.2.elim id fun h => h.1.elim
    exact ⟨by linarith [key' p 1 le_rfl hp.1 h3], h3⟩
  · intro p hp
    rw [inner_neg_left, ie, iz]
    rw [mem_union, m, m] at hp
    rcases hp with hp | hp <;> have h3 : p 2 < 0 := hp.2.elim id fun h => h.1.elim
    · exact ⟨h3, by linarith [key' p 1 le_rfl hp.1 h3]⟩
    · exact ⟨h3, by linarith [key' p 3 (by norm_num) hp.1 h3]⟩
end Wd
namespace Wd
open Set Turn
noncomputable abbrev s2 (i : Fin 2) (c : ℝ) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i c
theorem square_part : OMA.S_mo_431130.HingedDissection (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc 0 (Real.sqrt Real.pi)} := by
  have sq : ∀ (c : ℝ) (y : EuclideanSpace ℝ (Fin 2)), ‖y - s2 0 c‖ ≤ 1 ↔
      (y 0 - c) ^ 2 + (y 1) ^ 2 ≤ 1 := fun c y => by
    rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  have he : ‖(s2 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have hz : ‖(s2 1 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have ie : ∀ y : EuclideanSpace ℝ (Fin 2), inner ℝ (s2 0 1) y = y 0 := fun y => by simp [EuclideanSpace.inner_single_left]
  have iz : ∀ y : EuclideanSpace ℝ (Fin 2), inner ℝ (s2 1 1) y = y 1 := fun y => by simp [EuclideanSpace.inner_single_left]
  have hez : inner ℝ (s2 0 1 : EuclideanSpace ℝ (Fin 2)) (s2 1 1) = 0 := by
    rw [ie]; simp
  have t : ∀ y : EuclideanSpace ℝ (Fin 2), (trn (s2 0 1) (s2 1 1) (-Real.pi) y) 0 = - y 0 ∧
      (trn (s2 0 1) (s2 1 1) (-Real.pi) y) 1 = - y 1 := fun y => by
    rw [trn_pi, ie, iz]
    refine ⟨?_, ?_⟩ <;> simp <;> ring
  have w1 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have w2 : Real.sqrt Real.pi < 2 := by
    rw [Real.sqrt_lt' two_pos]
    linarith [Real.pi_lt_four]
  have h1 := wdata2 (σ := 1) (Or.inl rfl) True
  have h2 := wdata2 (σ := -1) (Or.inr rfl) False
  rw [one_smul] at h1
  rw [neg_one_smul] at h2
  have m : ∀ (σ : ℝ) (P : Prop) (x : EuclideanSpace ℝ (Fin 2)), x ∈ DF σ P ↔
      ((x 0 - σ) ^ 2 + (x 1) ^ 2 ≤ 1 ∧ (x 1 < 0 ∨ (P ∧ x 1 = 0))) := fun σ P x => and_congr_left' (sq _ x)
  have mq : ∀ (σ : ℝ) (P : Prop) (x : EuclideanSpace ℝ (Fin 2)), x ∈ QF σ P ↔ 0 ≤ σ * x 0 ∧ σ * x 0 ≤ Real.sqrt Real.pi ∧
      -(Real.sqrt Real.pi / 2) ≤ x 1 ∧ (x 1 < 0 ∨ (P ∧ x 1 = 0)) := fun σ P x => Iff.rfl
  have m0 : ∀ x : EuclideanSpace ℝ (Fin 2), x ≠ 0 → ¬ (x 0 = 0 ∧ x 1 = 0) := fun x hx h => hx (by
    ext i; fin_cases i
    · exact h.1
    · exact h.2)
  have H := assemble (e := s2 0 1) (z := s2 1 1) he hz hez (R := 4) w1 w2.le le_rfl
    (U := DF 1 True) (V := QF 1 True) (U' := DF (-1) False) (V' := QF (-1) False) ?_ ?_ ?_ ?_ ?_ ?_ ?_ h1 h2
  · have H2 := Build.hinged_congr (IsometryEquiv.addRight (s2 0 (-1) : EuclideanSpace ℝ (Fin 2))) H
    have H3 := Build.hinged_translate (s2 0 1 + s2 1 (Real.sqrt Real.pi / 2) :
      EuclideanSpace ℝ (Fin 2)) H2
    have e1 : (s2 0 (-1) : EuclideanSpace ℝ (Fin 2)) = - s2 0 1 := by
      ext i; fin_cases i <;> simp
    have im : ∀ (S : Set (EuclideanSpace ℝ (Fin 2))) x, x ∈ (IsometryEquiv.addRight
        (s2 0 (-1) : EuclideanSpace ℝ (Fin 2))) '' S ↔ x + s2 0 1 ∈ S := fun S x => by
      constructor
      · rintro ⟨y, hy, rfl⟩
        change y + s2 0 (-1) + s2 0 1 ∈ S
        rwa [e1, neg_add_cancel_right]
      · intro h
        refine ⟨_, h, ?_⟩
        change x + s2 0 1 + s2 0 (-1) = x
        rw [e1, add_neg_cancel_right]
    have p0 : ∀ x : EuclideanSpace ℝ (Fin 2), (x + s2 0 1) 0 = x 0 + 1 ∧
        (x + s2 0 1) 1 = x 1 := fun x => by refine ⟨?_, ?_⟩ <;> simp
    have q0 : ∀ x : EuclideanSpace ℝ (Fin 2), (x - s2 1 (Real.sqrt Real.pi / 2)) 0 = x 0 ∧
        (x - s2 1 (Real.sqrt Real.pi / 2)) 1 = x 1 - Real.sqrt Real.pi / 2 := fun x => by
      refine ⟨?_, ?_⟩ <;> simp
    have E1 : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 = (IsometryEquiv.addRight (s2 0 (-1))) '' (DF 1 True ∪ trn (s2 0 1) (s2 1 1) (-Real.pi) '' DF (-1) False) := by
      ext x
      rw [im, mem_union, mem_trn he hz hez, m, m]
      obtain ⟨a0, a1⟩ := t (x + s2 0 1)
      obtain ⟨b0, b1⟩ := p0 x
      rw [a0, a1, b0, b1, mem_closedBall_iff_norm, show (0 : EuclideanSpace ℝ (Fin 2)) = s2 0 0 by ext i; simp, sq]
      constructor
      · intro h
        rcases lt_trichotomy (x 1) 0 with h3 | h3 | h3
        · exact Or.inl ⟨by nlinarith, Or.inl h3⟩
        · exact Or.inl ⟨by nlinarith, Or.inr ⟨trivial, h3⟩⟩
        · exact Or.inr ⟨by nlinarith, Or.inl (by linarith)⟩
      · rintro (h | h) <;> nlinarith [h.1]
    have E2 : {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Icc 0 (Real.sqrt Real.pi)} = (fun x => x + (s2 0 1 + s2 1 (Real.sqrt Real.pi / 2))) '' ((IsometryEquiv.addRight (s2 0 (-1))) '' (QF 1 True ∪ trn (s2 0 1) (s2 1 1) (-Real.pi) '' QF (-1) False)) := by
      ext x
      have hx : x ∈ (fun y => y + (s2 0 1 + s2 1 (Real.sqrt Real.pi / 2) :
          EuclideanSpace ℝ (Fin 2))) '' ((IsometryEquiv.addRight (s2 0 (-1) : EuclideanSpace ℝ (Fin 2))) ''
          (QF 1 True ∪ trn (s2 0 1) (s2 1 1) (-Real.pi) '' QF (-1) False)) ↔
          x - s2 1 (Real.sqrt Real.pi / 2) ∈
          QF 1 True ∪ trn (s2 0 1) (s2 1 1) (-Real.pi) '' QF (-1) False := by
        constructor
        · rintro ⟨y, hy, rfl⟩
          rw [im] at hy
          convert hy using 1
          dsimp only
          abel
        · intro h
          refine ⟨x - s2 1 (Real.sqrt Real.pi / 2) - s2 0 1, ?_, ?_⟩
          · rw [im, sub_add_cancel]
            exact h
          · dsimp only
            abel
      rw [hx, mem_union, mem_trn he hz hez, mq, mq]
      obtain ⟨a0, a1⟩ := t (x - s2 1 (Real.sqrt Real.pi / 2))
      obtain ⟨b0, b1⟩ := q0 x
      rw [a0, a1, b0, b1]
      change (∀ i, 0 ≤ x i ∧ x i ≤ Real.sqrt Real.pi) ↔ _
      rw [Fin.forall_fin_two]
      constructor
      · rintro ⟨⟨h3, h4⟩, h5, h6⟩
        rcases lt_trichotomy (x 1 - Real.sqrt Real.pi / 2) 0 with h7 | h7 | h7
        · exact Or.inl ⟨by linarith, by linarith, by linarith, Or.inl h7⟩
        · exact Or.inl ⟨by linarith, by linarith, by linarith, Or.inr ⟨trivial, h7⟩⟩
        · exact Or.inr ⟨by linarith, by linarith, by linarith, Or.inl (by linarith)⟩
      · rintro (⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5, h6⟩)
        · have h7 : x 1 - Real.sqrt Real.pi / 2 ≤ 0 := h6.elim le_of_lt fun h => h.2.le
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
        · have h7 : -(x 1 - Real.sqrt Real.pi / 2) ≤ 0 := h6.elim le_of_lt fun h => h.2.le
          exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    rw [E1, E2]
    exact H3
  · have n4 : ∀ p : EuclideanSpace ℝ (Fin 2), (p 0) ^ 2 ≤ 4 → (p 1) ^ 2 ≤ 4 → ‖p‖ ≤ 4 := fun p h3 h4 => by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      linarith
    rintro p (h | h | h | h)
    · rw [m] at h
      have h3 := h.1
      exact n4 p (by nlinarith [sq_nonneg (p 0 - 2), sq_nonneg (p 1)]) (by nlinarith [sq_nonneg (p 0 - 1)])
    · rw [mq] at h
      obtain ⟨h3, h4, h5, h6⟩ := h
      have h7 : p 1 ≤ 0 := h6.elim le_of_lt fun h => h.2.le
      exact n4 p (by nlinarith) (by nlinarith)
    · rw [m] at h
      have h3 := h.1
      exact n4 p (by nlinarith [sq_nonneg (p 0 + 2), sq_nonneg (p 1)]) (by nlinarith [sq_nonneg (p 0 + 1)])
    · rw [mq] at h
      obtain ⟨h3, h4, h5, h6⟩ := h
      have h7 : p 1 ≤ 0 := h6.elim le_of_lt fun h => h.2.le
      exact n4 p (by nlinarith) (by nlinarith)
  · intro s h0 h3
    rw [m]
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, Or.inr ⟨trivial, by simp⟩⟩
    simp
    rw [abs_le]
    constructor <;> linarith
  · intro s h0 h3
    rw [mq]
    simp only [PiLp.smul_apply, smul_eq_mul]
    refine ⟨?_, ?_, ?_, Or.inr ⟨trivial, by simp⟩⟩
    · simpa using h0
    · simpa using h3.le
    · simp
      try positivity
  · intro p hp h0
    rw [ie, iz]
    rw [m] at hp
    refine ⟨?_, hp.2.elim le_of_lt fun h => h.2.le⟩
    by_contra h3
    push Not at h3
    have a1 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), hp.1]
    exact m0 p h0 ⟨a1, by have := hp.1; rw [a1] at this; nlinarith [sq_nonneg (p 1)]⟩
  · intro p hp h0
    rw [ie, iz]
    rw [mq, one_mul] at hp
    refine ⟨hp.2.2.2.elim le_of_lt fun h => h.2.le, ?_⟩
    rcases hp.1.lt_or_eq with h3 | h3
    · exact Or.inl h3
    · refine Or.inr ⟨h3.symm, ?_⟩
      rcases hp.2.2.2 with h4 | h4
      · exact h4
      · exact absurd ⟨h3.symm, h4.2⟩ (m0 p h0)
  · intro p hp
    rw [inner_neg_left, ie, iz]
    rw [m] at hp
    have h3 : p 1 < 0 := hp.2.elim id fun h => h.1.elim
    refine ⟨?_, h3⟩
    have := hp.1
    nlinarith [sq_nonneg (p 0), mul_pos_of_neg_of_neg h3 h3]
  · intro p hp
    rw [inner_neg_left, ie, iz]
    rw [mq] at hp
    exact ⟨hp.2.2.2.elim id fun h => h.1.elim, by linarith [hp.1]⟩
end Wd
open OMA.S_mo_431130
theorem OMA.solution : type_of% @OMA.S_mo_431130.main := ⟨Wd.ball_part, Wd.square_part⟩
