import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
import Mathlib
/-! Real-weight Razborov independent-set cap, by maximum independent set and two fractional fillings. An independent proof of the known theorem; credit Razborov, @iskamag merged R2 finite proof, and @damred weighted adaptation. -/
namespace WeightedMantelAnti29
open Finset
variable {V:Type} [Fintype V] [DecidableEq V]
def qval(A:V→ V→ Bool)(w:V→ℝ):ℝ:=∑i,∑j,if A i j then w i*w j else 0
def total(w:V→ℝ):ℝ:=∑i,w i
theorem mantle(A:V→ V→ Bool)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)(w:V→ℝ)(nn:∀i,0≤ w i):
 2*qval A w≤(total w)^2:=by
 classical
 by_cases hn:(univ:Finset V).Nonempty
 · let d(i:V):ℝ:=∑j,if A i j then w j else 0
   obtain ⟨k,_,maxi⟩:=univ.exists_max_image d hn
   let S:=univ.filter (fun j=> A k j=true)
   let D:=d k
   have dm:(∑j∈S,w j)=D:=by
    unfold S D d
    rw[sum_filter]
   have co:(∑j∈Sᶜ,w j)=total w-D:=by
    have e:=sum_add_sum_compl S w;rw[dm]at e
    change D+_=total w at e;linarith
   have ind:∀i∈S,∀j∈S,A i j=false:=fun i hi j hj=> tri k i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
   have ds:∀i∈S,d i≤ total w-D:=by
    intro i hi;unfold d
    rw[←sum_add_sum_compl S (fun j=> if A i j then w j else 0),←co]
    have z:(∑j∈S,if A i j then w j else 0)=0:=by
     apply sum_eq_zero;intro j hj;simp[ind i hi j hj]
    rw[z,zero_add];apply sum_le_sum;intro j _
    split <;> simp[nn j]
   have q:qval A w=∑i,w i*d i:=by
    unfold qval d;apply sum_congr rfl;intro i _;rw[mul_sum]
    apply sum_congr rfl;intro j _;split <;> simp
   have f1:(∑i∈S,w i*d i)≤ D*(total w-D):=by
    calc _≤∑i∈S,w i*(total w-D):=sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left (ds i hi) (nn i)
         _=_:=by rw[←sum_mul,dm]
   have f2:(∑i∈Sᶜ,w i*d i)≤(total w-D)*D:=by
    calc _≤∑i∈Sᶜ,w i*D:=sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (maxi i (mem_univ i)) (nn i)
         _=_:=by rw[←sum_mul,co]
   rw[q,←sum_add_sum_compl S (fun i=> w i*d i)]
   nlinarith only[f1,f2,sq_nonneg (total w-2*D)]
 · have e:(univ:Finset V)=∅:=not_nonempty_iff_eq_empty.mp hn
   simp only[qval,total,e,sum_empty,mul_zero];positivity

def Sol(A:V→ V→ Bool)(w:V→ℝ):Prop:=∃x:V→ℝ,(∀i,0≤ x i∧x i≤ w i)∧total x=total w/2∧25*qval A x≤(total w)^2

theorem largeAnti(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)
 (w:V→ℝ)(nn:∀i,0≤ w i)(tp:0< total w)(bad:¬Sol A w)
 (S N:Finset V)(dis:Disjoint S N)(ind:∀i∈S,∀j∈S,A i j=false)
 (hood:∀i∈S,∀j,A i j=true→ j∈N)
 (large:5*total w≤23*(∑i∈S,w i)):
 total w<2*(∑i∈N,w i):=by
 classical
 let R:Finset V:=(S∪N)ᶜ
 let a:ℝ:=∑i∈S,w i
 let b:ℝ:=∑i∈N,w i
 let c:ℝ:=∑i∈R,w i
 have an:0≤ a:=sum_nonneg (fun i _=> nn i)
 have ac: a+b+c=total w:=by
  dsimp only[a,b,c,R,total];rw[←sum_union dis,sum_add_sum_compl]
 have ca:a< total w/2:=by
  by_contra! h
  have ap:0< a:=by linarith
  let r:=total w/(2*a)
  have f:0≤ r∧r≤1:=⟨div_nonneg tp.le (by positivity),(div_le_one₀ (by positivity)).mpr (by linarith)⟩
  let x:V→ℝ:=fun i=> if i∈S then r*w i else 0
  apply bad;refine ⟨x,?_ ,?_ ,?_⟩
  · intro i;by_cases e:i∈S <;> simp[x,e,nn i,mul_nonneg f.1 (nn i),mul_le_of_le_one_left (nn i) f.2]
  · unfold total x;simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter]
    have eq:univ.filter (fun i:V=> i∈S)=S:=by ext i;simp
    rw[eq];change r*a=total w/2;dsimp only[r];field_simp
  · have z:qval A x=0:=by
     unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
     by_cases si:i∈S <;> by_cases sj:j∈S <;> simp[x,si,sj,ind]
    rw[z];nlinarith only[sq_nonneg (total w)]
 by_contra! hc
 let t:=total w/2-a
 have tn:0< t:=by dsimp only[t];linarith
 have tc:t≤ c:=by dsimp only[t];change 2*b≤ total w at hc;linarith
 have cp:0< c:=tn.trans_le tc
 let r:=t/c
 have f:0≤ r∧r≤1:=⟨div_nonneg tn.le cp.le,(div_le_one₀ cp).mpr tc⟩
 let y:V→ℝ:=fun i=> if i∈R then r*w i else 0
 let x:V→ℝ:=fun i=> if i∈S then w i else y i
 have yn:∀i,0≤ y i:=fun i=> by unfold y;split <;> positivity [nn i,f.1]
 have ym:total y=t:=by
  unfold total y;simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter]
  have eq:univ.filter (fun i:V=> i∈R)=R:=by ext i;simp
  rw[eq];change r*c=t;dsimp only[r];field_simp
 have y0(i)(hi:i∈S):y i=0:=by
  have n:i∉R:=by simp[R,hi]
  simp[y,n]
 have q:qval A x=qval A y:=by
  unfold qval
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  by_cases e:A i j=true
  · simp only[e,if_true]
    by_cases si:i∈S
    · have nj:j∈N:=hood i si j e
      have sj:j∉S:=fun h=> Bool.false_ne_true (ind i si j h|>.symm.trans e)
      have nr:j∉R:=by simp[R,nj]
      simp[x,y,si,sj,nr,y0 i si]
    · by_cases sj:j∈S
      · have ni:i∈N:=hood j sj i ((sy j i).trans e)
        have nr:i∉R:=by simp[R,ni]
        simp[x,y,si,sj,nr,y0 j sj]
      · simp[x,si,sj]
  · have ne:A i j=false:=Bool.eq_false_of_not_eq_true e;simp[ne]
 have m:=mantle A tri y yn
 rw[ym]at m
 have tu:t≤13*total w/46:=by change 5*total w≤23*a at large;dsimp only[t];linarith only[large]
 have lim:25*t^2≤2*(total w)^2:=by
  have u:=mul_nonneg (sub_nonneg.mpr tu) (show 0≤13*total w/46+t by positivity)
  nlinarith only[u,sq_nonneg (total w)]
 apply bad;refine ⟨x,?_ ,?_ ,?_⟩
 · intro i
   by_cases e:i∈S
   · simp[x,e,nn i]
   · by_cases g:i∈R <;> simp[x,y,e,g,nn i,mul_nonneg f.1 (nn i),mul_le_of_le_one_left (nn i) f.2]
 · have eq(i:V):x i=(if i∈S then w i else 0)+y i:=by
    by_cases e:i∈S
    · simp[x,e,y0 i e]
    · simp[x,e]
   unfold total;simp_rw[eq];rw[sum_add_distrib,←sum_filter]
   have em:univ.filter (fun i:V=> i∈S)=S:=by ext i;simp
   rw[em];change a+total y=total w/2;rw[ym];dsimp only[t];ring
 · rw[q];linarith only[m,lim]
end WeightedMantelAnti29
namespace WeightedRobustAnti29
open Finset WeightedMantelAnti29
variable {V:Type} [Fintype V] [DecidableEq V]
def form(A:V→ V→ Bool)(u v:V→ℝ):ℝ:=∑i,∑j,if A i j then u i*v j else 0
omit [DecidableEq V] in
lemma symForm(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(u v:V→ℝ):form A u v=form A v u:=by
 unfold form;rw[sum_comm];apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;rw[sy];ring_nf
omit [DecidableEq V] in
lemma addEnergy(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(u v:V→ℝ):
 qval A (fun i=> u i+v i)=qval A u+2*form A u v+qval A v:=by
 have e(i j:V):(if A i j then (u i+v i)*(u j+v j) else 0)=
  (if A i j then u i*u j else 0)+(if A i j then u i*v j else 0)+(if A i j then v i*u j else 0)+(if A i j then v i*v j else 0):=by
     by_cases h:A i j=true
     · simp[h];ring
     · simp[h]
 unfold qval; simp_rw[e,sum_add_distrib]
 change qval A u+form A u v+form A v u+qval A v=qval A u+2*form A u v+qval A v
 rw[symForm A sy v u];ring
omit [DecidableEq V] in
lemma crossBound(A:V→ V→ Bool)(u v:V→ℝ)(un:∀i,0≤ u i)(vn:∀i,0≤ v i):
 form A u v≤ total u*total v:=by
 unfold form total;rw[sum_mul];apply sum_le_sum;intro i _;rw[mul_sum]
 apply sum_le_sum;intro j _;split <;> simp[mul_nonneg (un i) (vn j)]
lemma restrictMass(S:Finset V)(w:V→ℝ):
 total (fun i=> if i∈S then w i else 0)=∑i∈S,w i:=by
 unfold total;rw[←sum_filter];congr 1;ext i;simp

theorem scalar(T a d:ℝ)(tp:0≤ T)(large:5*T≤23*a)(cap:5*a≤2*T)
 (_dn:0≤ d)(dl:5*d≤ a-5*T/23):
 (T/2-a-d)^2+d^2+4*d*(T/2-d)≤2*T^2/25:=by
 let x:=a-5*T/23
 let t:=T/2-a
 have xn:0≤ x:=by dsimp only[x];linarith
 have xu:x≤21*T/115:=by dsimp only[x];linarith
 have tt:t=13*T/46-x:=by dsimp only[x,t];ring
 have tn:0≤ T-t:=by dsimp only[t];linarith
 have up:T-t≤9*T/10:=by dsimp only[t];linarith
 have c1:=mul_le_mul_of_nonneg_right (show d≤ x/5 by dsimp only[x];linarith only[dl]) tn
 have c2:=mul_le_mul_of_nonneg_left up (div_nonneg xn (by norm_num:0≤(5:ℝ)))
 have c3:=mul_le_mul_of_nonneg_right xu xn
 have gap:t^2+44*T*x/115≤(13*T/46)^2:=by rw[tt];nlinarith only[c3]
 have endp:(13*T/46)^2≤2*T^2/25:=by nlinarith only[sq_nonneg T]
 change (t-d)^2+d^2+4*d*(T/2-d)≤2*T^2/25
 have xt:=mul_nonneg tp xn
 nlinarith only[c1,c2,gap,endp,xt,sq_nonneg d]

theorem robust(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)
 (tri:∀i j k,A i j=true→ A i k=true→ A j k=false)
 (w:V→ℝ)(nn:∀i,0≤ w i)(tp:0< total w)(bad:¬Sol A w)
 (S N:Finset V)(dis:Disjoint S N)(ind:∀i∈S,∀j∈S,A i j=false)
 (hood:∀i∈S,∀j,A i j=true→ j∈N)
 (large:5*total w≤23*(∑i∈S,w i))(cap:5*(∑i∈S,w i)≤2*total w):
 46*(∑i∈S,w i)+105*total w<230*(∑i∈N,w i):=by
 classical
 let T:=total w
 let a:ℝ:=∑i∈S,w i
 let b:ℝ:=∑i∈N,w i
 let R:Finset V:=(S∪N)ᶜ
 let c:ℝ:=∑i∈R,w i
 have b0:=largeAnti A sy tri w nn tp bad S N dis ind hood large
 change T<2*b at b0
 by_contra! h
 change 230*b≤46*a+105*T at h
 let d:=b-T/2
 have dp:0< d:=by dsimp only[d];linarith
 have bp:0< b:=by linarith
 have db:d≤ b:=by dsimp only[d];linarith
 have dcap:5*d≤ a-5*T/23:=by dsimp only[d];linarith only[h]
 have ac:a+b+c=T:=by dsimp only[a,b,c,R,T,total];rw[←sum_union dis,sum_add_sum_compl]
 let u:V→ℝ:=fun i=> if i∈S then w i else 0
 let v:V→ℝ:=fun i=> if i∈R then w i else 0
 let y:V→ℝ:=fun i=> u i+v i
 let r:=d/b
 let z:V→ℝ:=fun i=> if i∈N then r*w i else 0
 let x:V→ℝ:=fun i=> y i+z i
 have un:∀i,0≤ u i:=fun i=> by unfold u;split <;> positivity [nn i]
 have vn:∀i,0≤ v i:=fun i=> by unfold v;split <;> positivity [nn i]
 have yn:∀i,0≤ y i:=fun i=> add_nonneg (un i) (vn i)
 have rb:0≤ r∧r≤1:=⟨div_nonneg dp.le bp.le,(div_le_one₀ bp).mpr db⟩
 have zn:∀i,0≤ z i:=fun i=> by unfold z;split <;> positivity [nn i,rb.1]
 have ym:total y=T-b:=by
  unfold total y;rw[sum_add_distrib]
  change total u+total v=T-b
  rw[restrictMass,restrictMass];change a+c=T-b;linarith
 have zm:total z=d:=by
  unfold total z;simp only[←mul_ite_zero];rw[←mul_sum,←sum_filter]
  have e:univ.filter (fun i:V=> i∈N)=N:=by ext i;simp
  rw[e];change r*b=d;dsimp only[r];field_simp
 have bx(i):0≤ x i∧x i≤ w i:=by
  refine ⟨add_nonneg (yn i) (zn i),?_⟩
  by_cases a:i∈S
  · have hn:i∉N:=Finset.disjoint_left.mp dis a
    have hr:i∉R:=by simp[R,a]
    simp[x,y,u,v,z,a,hn,hr]
  · by_cases b:i∈N
    · have hr:i∉R:=by simp[R,b]
      simp[x,y,u,v,z,a,b,hr,mul_le_of_le_one_left (nn i) rb.2]
    · have hr:i∈R:=by simp[R,a,b]
      simp[x,y,u,v,z,a,b,hr]
 have xm:total x=T/2:=by
  unfold total x;rw[sum_add_distrib];change total y+total z=T/2;rw[ym,zm];dsimp only[d];ring
 have uq:qval A u=0:=by
  unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases a:i∈S <;> by_cases b:j∈S <;> simp[u,a,b,ind]
 have uv:form A u v=0:=by
  unfold form;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
  by_cases a:i∈S
  · by_cases e:A i j=true
    · have hr:j∉R:=by simp[R,hood i a j e]
      simp[e,v,hr]
    · simp[e]
  · simp[u,a]
 have yq:2*qval A y≤ c^2:=by
  have vq:=mantle A tri v vn
  rw[restrictMass]at vq
  dsimp only[y];rw[addEnergy A sy u v,uq,uv]
  change 2*(0+2*0+qval A v)≤ c^2
  linarith only[vq]
 have zq:=mantle A tri z zn
 rw[zm]at zq
 have yz:=crossBound A y z yn zn
 rw[ym,zm]at yz
 have cq:c=T/2-a-d:=by dsimp only[d];linarith
 have q:=scalar T a d tp.le large cap dp.le dcap
 have bound:2*qval A x≤2*T^2/25:=by
  dsimp only[x];rw[addEnergy A sy y z]
  rw[cq]at yq
  have bb:T-b=T/2-d:=by dsimp only[d];ring
  rw[bb]at yz
  nlinarith only[yq,zq,yz,q]
 apply bad
 exact ⟨x,bx,xm,by linarith only[bound]⟩
end WeightedRobustAnti29
namespace WeightedIndependenceCap30
open Finset WeightedMantelAnti29 WeightedRobustAnti29
variable {V:Type} [Fintype V] [DecidableEq V]
def m(w:V→ℝ)(S:Finset V):ℝ:=∑i∈S,w i
def restrict(w:V→ℝ)(S:Finset V):V→ℝ:=fun i=> if i∈S then w i else 0
def e(A:V→ V→ Bool)(w:V→ℝ)(S R:Finset V):ℝ:=form A (restrict w S) (restrict w R)
def independent(A:V→ V→ Bool)(S:Finset V):Prop:=∀i∈S,∀j∈S,A i j=false
instance(A:V→ V→ Bool)(S:Finset V):Decidable (independent A S):=by unfold independent;infer_instance
omit [Fintype V] [DecidableEq V] in
lemma mNonneg(w:V→ℝ)(nn:∀i,0≤ w i)(S:Finset V):0≤ m w S:=sum_nonneg (fun i _=> nn i)
omit [Fintype V] [DecidableEq V] in
lemma mMono(w:V→ℝ)(nn:∀i,0≤ w i){S R:Finset V}(h:S⊆R):m w S≤ m w R:=sum_le_sum_of_subset_of_nonneg h (fun i _ _=> nn i)
omit [Fintype V] in
lemma rn(w:V→ℝ)(nn:∀i,0≤ w i)(S:Finset V)(i:V):0≤ restrict w S i:=by unfold restrict;split <;> simp[nn i]
lemma tm(w:V→ℝ)(S:Finset V):total (restrict w S)=m w S:=restrictMass S w
lemma qZero(A:V→ V→ Bool)(w:V→ℝ)(S:Finset V)(ind:independent A S):qval A (restrict w S)=0:=by
 unfold qval;apply sum_eq_zero;intro i _;apply sum_eq_zero;intro j _
 by_cases hi:i∈S
 · by_cases hj:j∈S
   · simp[ind i hi j hj]
   · simp[restrict,hj]
 · simp[restrict,hi]
lemma eEval(A:V→ V→ Bool)(w:V→ℝ)(S R:Finset V):e A w S R=∑i∈S,w i*(∑j∈R.filter (fun j=> A i j=true),w j):=by
 unfold e form restrict
 have eS:(univ:Finset V).filter (fun i=> i∈S)=S:=by ext i;simp
 conv_rhs=> rw[←eS,sum_filter]
 apply sum_congr rfl;intro i _
 by_cases hi:i∈S
 · simp only[hi,if_true]
   rw[mul_sum]
   have er:(univ:Finset V).filter (fun j=> j∈R∧A i j=true)=R.filter (fun j=> A i j=true):=by ext j;simp
   conv_rhs=> rw[←er,Finset.sum_filter]
   apply sum_congr rfl;intro j _
   by_cases hj:j∈R <;> by_cases ha:A i j=true <;> simp[hj,ha]
 · simp[hi]

lemma eSym(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(w:V→ℝ)(S R:Finset V):e A w S R=e A w R S:=symForm A sy _ _
lemma eNonneg(A:V→ V→ Bool)(w:V→ℝ)(nn:∀i,0≤ w i)(S R:Finset V):0≤ e A w S R:=by
 rw[eEval];exact sum_nonneg (fun i _=> mul_nonneg (nn i) (sum_nonneg fun j _=> nn j))
lemma eBound(A:V→ V→ Bool)(w:V→ℝ)(nn:∀i,0≤ w i)(S R:Finset V)(a:ℝ)(bd:∀i∈S,m w (R.filter fun j=> A i j=true)≤ a):e A w S R≤ m w S*a:=by
 unfold m;rw[eEval,sum_mul];exact sum_le_sum (fun i hi=> mul_le_mul_of_nonneg_left (bd i hi) (nn i))
lemma eUnion(A:V→ V→ Bool)(w:V→ℝ)(S R Q:Finset V)(d:Disjoint R Q):e A w S (R∪Q)=e A w S R+e A w S Q:=by
 simp only[eEval,filter_union,Finset.sum_union (d.mono (filter_subset _ _) (filter_subset _ _)),mul_add,sum_add_distrib]
omit [DecidableEq V] in
lemma scaleForm(A:V→ V→ Bool)(u v:V→ℝ)(c:ℝ):form A u (fun i=> c*v i)=c*form A u v:=by
 unfold form;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;split <;> ring
omit [DecidableEq V] in
lemma scaleQ(A:V→ V→ Bool)(u:V→ℝ)(c:ℝ):qval A (fun i=> c*u i)=c^2*qval A u:=by
 unfold qval;rw[mul_sum];apply sum_congr rfl;intro i _;rw[mul_sum];apply sum_congr rfl;intro j _;split <;> ring
set_option maxHeartbeats 3000000 in
theorem fillCost(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(w:V→ℝ)(nn:∀i,0≤ w i)(S R:Finset V)(d:Disjoint S R)
 (ind:independent A S)(r:ℝ)(rp:0≤ r)(rm:r≤1)(sz:m w S+r*m w R=total w/2)
 (bad:¬Sol A w): (total w)^2<25*(2*r*e A w S R+r^2*e A w R R):=by
 let u:=restrict w S;let v:=restrict w R
 have bx(i):0≤ u i+r*v i∧u i+r*v i≤ w i:=by
  constructor
  · exact add_nonneg (rn w nn S i) (mul_nonneg rp (rn w nn R i))
  · by_cases hi:i∈S
    · have h:i∉R:=fun q=> disjoint_left.mp d hi q;simp[u,v,restrict,hi,h]
    · by_cases hj:i∈R
      · simp[u,v,restrict,hi,hj,mul_le_of_le_one_left (nn i) rm]
      · simp[u,v,restrict,hi,hj,nn i]
 have t:total (fun i=> u i+r*v i)=total w/2:=by
  unfold total;rw[sum_add_distrib,←mul_sum];change total u+r*total v=_;rw[tm,tm,sz];rfl
 have q:qval A (fun i=> u i+r*v i)=2*r*e A w S R+r^2*e A w R R:=by
  rw[addEnergy A sy,qZero A w S ind,scaleForm,scaleQ];change 0+2*(r*e A w S R)+r^2*e A w R R=_;ring
 by_contra! h;apply bad;refine ⟨_,bx,t,?_⟩;rw[q];exact h
set_option maxHeartbeats 3000000 in
theorem scalar(a M r s E F D:ℝ)(ap:0< a)(mp:0< M)(rp:0< r)(rs:r≤ s)(ms:M=r+s)(_dn:0≤ D)
 (h1:E+F+D≤ M*a)(h2:E≤ a*r)(h3:a*M^2<2*M*E+r*D)(h4:a*r*M^2<2*s*M*F+s^2*D):False:=by
 have sp:0< s:=rp.trans_le rs
 have c1:=mul_lt_mul_of_pos_left h3 (show 0< s*(M+r) by positivity)
 have c2:=mul_lt_mul_of_pos_left h4 rp
 have b1:=mul_le_mul_of_nonneg_left h1 (show 0≤2*M*s*r by positivity)
 have b2:=mul_le_mul_of_nonneg_left h2 (show 0≤2*M*s*M by positivity)
 have id:s*(M+r)*(2*M*E+r*D)+r*(2*s*M*F+s^2*D)=2*M*s*r*(E+F+D)+2*M*s*M*E:=by rw[ms];ring
 have lo:0≤ a*M^2*(s-r)^2:=by positivity
 have id2:s*(M+r)*(a*M^2)+r*(a*r*M^2)-4*a*M^2*s*r=a*M^2*(s-r)^2:=by rw[ms];ring
 nlinarith only[c1,c2,b1,b2,id,id2,lo]

set_option maxHeartbeats 5000000 in
theorem independenceCap(A:V→ V→ Bool)(sy:∀i j,A i j=A j i)(_loop:∀i,A i i=false)(tri:∀i j k,A i j=true→ A i k=true→ A j k=false)
 (w:V→ℝ)(nn:∀i,0≤ w i)(tp:0< total w)(bad:¬Sol A w)(I0:Finset V)(ind:independent A I0):5*m w I0<2*total w:=by
 classical
 by_contra! h
 let T:=total w
 let Is:Finset (Finset V):=univ.filter (independent A)
 obtain ⟨I,hI,maxI⟩:=Is.exists_max_image (m w) (show Is.Nonempty from ⟨I0,mem_filter.mpr ⟨mem_univ _,ind⟩⟩)
 let a:=m w I
 have ia:independent A I:=(mem_filter.mp hI).2
 have maximum(J:Finset V)(iJ:independent A J):m w J≤ a:=maxI J (mem_filter.mpr ⟨mem_univ _,iJ⟩)
 have cap:2*T≤5*a:=by have hm:=maximum I0 ind;change 2*T≤5*m w I0 at h;linarith
 have ap:0< a:=by change 0< T at tp;linarith
 have alt:a< T/2:=by
  by_contra! hz
  let r:=T/(2*a)
  have rp:0≤ r:=div_nonneg tp.le (by positivity)
  have rm:r≤1:=(div_le_one₀ (by positivity)).mpr (by linarith)
  let x:V→ℝ:=fun i=> r*restrict w I i
  have t:total x=T/2:=by unfold total x;rw[←mul_sum];change r*total (restrict w I)=_;rw[tm];change r*a=_;dsimp[r];field_simp
  have q:qval A x=0:=by change qval A (fun i=> r*restrict w I i)=0;rw[scaleQ,qZero A w I ia,mul_zero]
  apply bad;refine ⟨x,fun i=>⟨mul_nonneg rp (rn w nn I i),?_⟩,t,?_⟩
  · by_cases hi:i∈I <;> simp[x,restrict,hi,nn i,mul_le_of_le_one_left (nn i) rm]
  · rw[q,mul_zero];exact sq_nonneg _
 let r:=T/2-a
 have rp:0< r:=by dsimp only[r];linarith
 have threshold:25*(a*r)≤ T^2:=by
  have q:=mul_nonneg (show 0≤5*a-2*T by linarith) (show 0≤10*a-T by linarith)
  dsimp only[r];nlinarith only[q]
 let R:=univ\I
 let R0:=R.filter (fun i=>2*m w (I.filter fun j=> A i j=true)≤ a)
 let R1:=R.filter (fun i=> a<2*m w (I.filter fun j=> A i j=true))
 have d0:Disjoint I R0:=disjoint_left.mpr fun i hi hj=>(mem_sdiff.mp (mem_filter.mp hj).1).2 hi
 have d1:Disjoint I R1:=disjoint_left.mpr fun i hi hj=>(mem_sdiff.mp (mem_filter.mp hj).1).2 hi
 have d01:Disjoint R0 R1:=disjoint_left.mpr fun i hi hj=>(not_lt_of_ge (mem_filter.mp hi).2) (mem_filter.mp hj).2
 have part:R0∪R1=R:=by
  ext i;simp only[R0,R1,mem_union,mem_filter];constructor
  · rintro (⟨h,_⟩|⟨h,_⟩)<;> exact h
  · intro h;by_cases z:2*m w (I.filter fun j=> A i j=true)≤ a
    · exact Or.inl ⟨h,z⟩
    · exact Or.inr ⟨h,lt_of_not_ge z⟩
 have i1:independent A R1:=by
  intro i hi j hj;by_contra h
  have he:A i j=true:=Bool.eq_true_of_not_eq_false h
  have di:Disjoint (I.filter (fun x=> A i x=true)) (I.filter (fun x=> A j x=true)):=by
   apply disjoint_left.mpr;intro x hx hy;have q:=tri i j x he (mem_filter.mp hx).2;exact Bool.noConfusion (q.symm.trans (mem_filter.mp hy).2)
  have u:=mMono w nn (union_subset (filter_subset _ _) (filter_subset _ _) : I.filter (fun x=> A i x=true)∪I.filter (fun x=> A j x=true)⊆I)
  unfold m at u;rw[sum_union di]at u
  have p: a<2*m w (I.filter fun x=> A i x=true):=(mem_filter.mp hi).2
  have q: a<2*m w (I.filter fun x=> A j x=true):=(mem_filter.mp hj).2
  change m w (I.filter fun x=> A i x=true)+m w (I.filter fun x=> A j x=true)≤ a at u
  linarith
 let M:=m w R0;let b:=m w R1;let s:=T/2-b
 have hma:b≤ a:=maximum R1 i1
 have rs:r≤ s:=by dsimp only[r,s];linarith
 have sp:0< s:=rp.trans_le rs
 have ms:M=r+s:=by
  have q:=sum_add_sum_compl I w
  have q':m w R0+m w R1=m w R:=by unfold m;rw[←sum_union d01,part]
  have q'':m w R=∑i∈Iᶜ,w i:=by unfold R m;rfl
  rw[q'']at q';change a+(∑i∈Iᶜ,w i)=T at q
  dsimp only[M,b,r,s];linarith
 have Mp:0< M:=by linarith
 let Js:=R0.powerset.filter (independent A)
 obtain ⟨J,hJ,maxJ⟩:=Js.exists_max_image (m w) (show Js.Nonempty from ⟨∅,by simp[Js,independent]⟩)
 have jsub:J⊆R0:=mem_powerset.mp (mem_filter.mp hJ).1
 have ij:independent A J:=(mem_filter.mp hJ).2
 let beta:=m w J
 have maximumJ(K:Finset V)(sub:K⊆R0)(iK:independent A K):m w K≤ beta:=maxJ K (mem_filter.mpr ⟨mem_powerset.mpr sub,iK⟩)
 by_cases hbeta:r≤ beta
 · have bp:0< beta:=rp.trans_le hbeta
   let c:=r/beta
   have cp:0≤ c:=div_nonneg rp.le bp.le
   have cm:c≤1:=(div_le_one₀ bp).mpr hbeta
   have ct:c*beta=r:=div_mul_cancel₀ _ bp.ne'
   have u:=fillCost A sy w nn I J (d0.mono_right jsub) ia c cp cm (by change a+c*beta=T/2;rw[ct];dsimp only[r];ring) bad
   have eb:e A w I J≤ beta*(a/2):=by
    rw[eSym A sy];apply eBound _ _ nn J I (a/2)
    intro i hi;have z:2*m w (I.filter fun j=> A i j=true)≤ a:=(mem_filter.mp (jsub hi)).2;linarith
   have z:e A w J J=0:=qZero A w J ij
   rw[z,mul_zero,add_zero]at u
   have z1:=mul_le_mul_of_nonneg_left eb (show 0≤2*c by positivity)
   have z2:2*c*(beta*(a/2))=a*r:=by
    calc _=a*(c*beta):=by ring
         _=a*r:=by rw[ct]
   rw[z2]at z1;nlinarith only[u,z1,threshold]
 · have hb:beta< r:=lt_of_not_ge hbeta
   let E:=e A w I R0;let F:=e A w R1 R0;let D:=e A w R0 R0
   have dn:0≤ D:=eNonneg A w nn _ _
   have h1:E+F+D≤ M*a:=by
    have un: I∪R=univ:=by ext i;simp[R]
    have dd:Disjoint R0 R1:=d01
    have dr:Disjoint I R:=disjoint_left.mpr fun i hi hj=>(mem_sdiff.mp hj).2 hi
    have e1:e A w R0 (I∪R)=e A w R0 I+e A w R0 R:=eUnion _ _ _ _ _ dr
    have e2:e A w R0 R=e A w R0 R0+e A w R0 R1:=by rw[←part,eUnion _ _ _ _ _ dd]
    have ed:e A w R0 univ≤ M*a:=by
      apply eBound _ _ nn;intro i hi;apply maximum
      intro j hj k hk;exact tri i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
    rw[un,e2,eSym A sy w R0 I,eSym A sy w R0 R1]at e1
    change e A w R0 univ=E+(D+F) at e1
    unfold M;linarith only[ed,e1]
   have h2:E≤ a*r:=by
    have z:e A w I R0≤ a*beta:=by
     apply eBound _ _ nn;intro i hi;apply maximumJ _ (filter_subset _ _)
     intro j hj k hk;exact tri i j k (mem_filter.mp hj).2 (mem_filter.mp hk).2
    exact z.trans (mul_le_mul_of_nonneg_left hb.le ap.le)
   let p:=r/M;let q:=s/M
   have pp:0≤ p:=div_nonneg rp.le Mp.le
   have qp:0≤ q:=div_nonneg sp.le Mp.le
   have pm:p≤1:=(div_le_one₀ Mp).mpr (by linarith)
   have qm:q≤1:=(div_le_one₀ Mp).mpr (by linarith)
   have pt:p*M=r:=div_mul_cancel₀ _ Mp.ne'
   have qt:q*M=s:=div_mul_cancel₀ _ Mp.ne'
   have f3:=fillCost A sy w nn I R0 d0 ia p pp pm (by change a+p*M=T/2;rw[pt];dsimp only[r];ring) bad
   have f4:=fillCost A sy w nn R1 R0 d01.symm i1 q qp qm (by change b+q*M=T/2;rw[qt];dsimp only[s];ring) bad
   change T^2<25*(2*p*E+p^2*D) at f3
   change T^2<25*(2*q*F+q^2*D) at f4
   have b3:a*r<2*p*E+p^2*D:=by linarith only[f3,threshold]
   have b4:a*r<2*q*F+q^2*D:=by linarith only[f4,threshold]
   have r3:=mul_lt_mul_of_pos_left b3 (sq_pos_of_pos Mp)
   have r4:=mul_lt_mul_of_pos_left b4 (sq_pos_of_pos Mp)
   have pe:M^2*(2*p*E+p^2*D)=r*(2*M*E+r*D):=by
    calc _=2*M*(p*M)*E+(p*M)^2*D:=by ring
         _=_:=by rw[pt];ring
   have qe:M^2*(2*q*F+q^2*D)=2*s*M*F+s^2*D:=by
    calc _=2*M*(q*M)*F+(q*M)^2*D:=by ring
         _=_:=by rw[qt];ring
   rw[pe]at r3;rw[qe]at r4
   have h3:a*M^2<2*M*E+r*D:=by
    apply lt_of_mul_lt_mul_left (a:=r) _ rp.le;linarith only[r3]
   have h4:a*r*M^2<2*s*M*F+s^2*D:=by linarith only[r4]
   exact scalar a M r s E F D ap Mp rp rs ms dn h1 h2 h3 h4
end WeightedIndependenceCap30
namespace Ramsey13OriginalCapPhysical30
open Finset

def A(i j:Fin 13):Bool:=((#[4386,581,1162,2324,4648,1105,2210,4420,649,1298,2596,5192,2193]:Array ℕ)[i.val]?.getD 0).testBit j.val
lemma sym:∀i j:Fin 13,A i j=A j i:=by decide +kernel
lemma loop:∀i:Fin 13,A i i=false:=by decide +kernel
lemma tri:∀i j k:Fin 13,A i j=true→ A i k=true→ A j k=false:=by decide +kernel
end Ramsey13OriginalCapPhysical30

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2:=by
 classical
 intro w nn tot ex
 by_contra h
 let A:=Ramsey13OriginalCapPhysical30.A
 have bad:¬WeightedMantelAnti29.Sol A w:=by
  intro good;apply h
  obtain ⟨x,bd,sz,pay⟩:=good
  change (∑i,x i)=(∑i,w i)/2 at sz
  change 25*(∑i,∑j,if A i j then x i*x j else 0)≤(∑i,w i)^2 at pay
  rw[tot]at sz pay
  exact ⟨x,bd,sz,by simpa only[A,Ramsey13OriginalCapPhysical30.A,one_pow]using pay⟩
 obtain ⟨I,ind,ge⟩:=ex
 have t:0< WeightedMantelAnti29.total w:=by unfold WeightedMantelAnti29.total;rw[tot];norm_num
 have q:=WeightedIndependenceCap30.independenceCap A Ramsey13OriginalCapPhysical30.sym Ramsey13OriginalCapPhysical30.loop Ramsey13OriginalCapPhysical30.tri w nn t bad I ind
 unfold WeightedIndependenceCap30.m WeightedMantelAnti29.total at q;rw[tot]at q;change 2<5*(∑i∈I,w i)at ge;linarith
