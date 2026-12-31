import OMAReductions.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# A sparse half after deleting at most 2,001 of every 10,000 vertices to obtain a bipartite graph
This standalone reduction uses only the exact already merged parent in its imports. It handles
the full interval of graph sizes and all triangle-free graphs in that deletion regime: no lower
bound on the edge count, no near-regularity, no balanced retained shores, and no divisibility
are needed for the new analytic theorem. H1 retains the intermediate deletion window and H2
retains the complementary regime above one quarter, with all inherited hypotheses explicit.

Credit: @damred for the two-shore deficit, two-sided concentration and asymmetric-cut proof;
the parent's exact sparse-seed and finite rounding facts derive from Razborov's independent-set
bound, @iskamag's original reduction, @bigdegenenergy and @ashnewmanjones. The inherited
already-proved pentagon-edit neighbourhood is from @Need17Bread and @damred. This concerns
a vertex deletion budget, not the edge-bipartisation profile, and is not unrestricted Erdős 128.
-/
/-! # Finite weighted mass and ordered adjacency forms for a bipartite core. -/
namespace ShoreForm31
open Finset
open scoped Classical
noncomputable section
variable {V:Type}
private abbrev W (V:Type):=V→ℚ
private def mass(w:W V)(S:Finset V):ℚ:=∑x∈S,w x
private def on(w:W V)(S:Finset V)(x:V):ℚ:=if x∈S then w x else 0
private def N(R:V→V→Prop)(S:Finset V)(v:V):Finset V:=S.filter (R v)
private def d(w:W V)(R:V→V→Prop)(S:Finset V)(v:V):ℚ:=mass w (N R S v)
private def cross(w:W V)(R:V→V→Prop)(S T:Finset V):ℚ:=∑x∈S,w x*d w R T x
private def massU [Fintype V](w:W V):ℚ:=∑x,w x
private def F [Fintype V](R:V→V→Prop)(f g:W V):ℚ:=∑x,∑y,if R x y then f x*g y else 0
lemma nn (w:W V)(s:Finset V)(wn:∀i,0≤ w i):0≤ mass w s:=Finset.sum_nonneg fun i _=> wn i
lemma mono (w:W V)(wn:∀i,0≤ w i){s t:Finset V}(h:s⊆t):mass w s≤ mass w t:=Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _=> wn i)
lemma partition (w:W V){s t:Finset V}(h:s⊆t):mass w s+mass w (t\s)=mass w t:=by
  unfold mass;rw[add_comm,Finset.sum_sdiff h]
lemma split (w:W V)(s t:Finset V):mass w (s∩t)+mass w (s\t)=mass w s:=by
  have h:=partition w (Finset.inter_subset_left : s∩t⊆s)
  have q:s\(s∩t)=s\t:=by ext x;simp only[mem_sdiff,mem_inter];tauto
  rwa[q] at h
lemma massUnion (w:W V){s t:Finset V}(h:Disjoint s t):mass w (s∪t)=mass w s+mass w t:=Finset.sum_union h
lemma meanOn [Fintype V](w:W V)(s:Finset V):massU (on w s)=mass w s:=by
  unfold massU on mass;rw[←Finset.sum_filter];simp
lemma dnon (w:W V)(R:V→V→Prop)(wn:∀i,0≤ w i)(s:Finset V)(v:V):0≤ d w R s v:=nn _ _ wn
lemma dbound (w:W V)(R:V→V→Prop)(wn:∀i,0≤ w i)(s:Finset V)(v:V):d w R s v≤ mass w s:=mono _ wn (Finset.filter_subset _ _)
lemma dsub(w:W V)(R:V→V→Prop)(wn:∀i,0≤ w i){s t:Finset V}(h:s⊆t)(v:V):d w R s v≤ d w R t v:=mono _ wn (fun _ hi=> mem_filter.mpr ⟨h (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩)
lemma cum (w:W V)(R:V→V→Prop)(wn:∀i,0≤ w i){a b s t:Finset V}(ab:a⊆b)(st:s⊆t):cross w R a s≤ cross w R b t:=by
  unfold cross
  calc
   _≤∑x∈a,w x*d w R t x:=Finset.sum_le_sum fun i _=> mul_le_mul_of_nonneg_left (dsub _ _ wn st i) (wn i)
   _≤_:=Finset.sum_le_sum_of_subset_of_nonneg ab (fun i _ _=> mul_nonneg (wn i) (dnon _ _ wn _ _))
lemma non (w:W V)(R:V→V→Prop)(wn:∀i,0≤ w i)(s t:Finset V):0≤ cross w R s t:=Finset.sum_nonneg fun i _=> mul_nonneg (wn i) (dnon _ _ wn _ _)
lemma emptyCross (w:W V)(R:V→V→Prop)(s t:Finset V)(e:∀x∈s,∀y∈t,¬R x y):cross w R s t=0:=by
  apply Finset.sum_eq_zero;intro x hx
  have h : N R t x=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun z hz=> e x hx z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
  simp[d,h,mass]
lemma complement (w:W V)(R:V→V→Prop)(s t:Finset V):cross w R s t+cross w (fun x y=>¬R x y) s t=mass w s*mass w t:=by
  unfold cross mass;rw[←Finset.sum_add_distrib,Finset.sum_mul];apply Finset.sum_congr rfl;intro x _
  rw[←mul_add];congr 1
  have di:Disjoint (N R t x) (N (fun u v=>¬R u v) t x):=by
    apply Finset.disjoint_left.mpr;intro z a b;simp only[N,mem_filter] at a b;exact b.2 a.2
  have co: N R t x∪N (fun u v=>¬R u v) t x=t:=by ext z;simp only[N,mem_union,mem_filter];by_cases e:R x z <;> simp[e]
  have hh:=massUnion w di;rw[co]at hh;exact hh.symm
lemma missing (w:W V)(R:V→V→Prop)(wn:∀i,0≤ w i){s t a b:Finset V}(sa:s⊆a)(tb:t⊆b)(e:∀x∈s,∀y∈t,¬R x y):
 mass w s*mass w t≤ mass w a*mass w b-cross w R a b:=by
  have h:=cum w (fun x y=>¬R x y) wn sa tb
  have k:=complement w R s t;have l:=complement w R a b;have z:=emptyCross w R s t e;linarith
lemma double [Fintype V](w:W V)(R:V→V→Prop)(s t:Finset V):F R (on w s) (on w t)=cross w R s t:=by
  have filter (S:Finset V)(f:W V) : (∑i,if i∈S then f i else 0)=∑i∈S,f i:=by rw[←Finset.sum_filter];simp
  unfold cross;rw[←filter];unfold F
  apply Finset.sum_congr rfl;intro x _
  by_cases xs:x∈s
  · rw[if_pos xs];unfold d mass;rw[←filter (N R t x) w,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro y _;by_cases yt:y∈t <;> by_cases e:R x y <;> simp [on,xs,yt,e,N]
  · simp [on,xs]
lemma flip [Fintype V](R:V→V→Prop)(sy:∀x y,R x y↔R y x)(f g:W V):F R f g=F R g f:=by
  unfold F;rw[Finset.sum_comm];apply Finset.sum_congr rfl;intro y _;apply Finset.sum_congr rfl;intro x _
  by_cases e:R x y
  · simp [e,(sy _ _).mp e,mul_comm]
  · simp [e,mt (sy _ _).mpr e]
lemma crossFlip [Fintype V](w:W V)(R:V→V→Prop)(sy:∀x y,R x y↔R y x)(s t:Finset V):cross w R s t=cross w R t s:=by
  simpa only[double] using flip R sy (on w s) (on w t)
lemma leftAdd [Fintype V](R:V→V→Prop)(f g k:W V):F R (fun x=> f x+g x) k=F R f k+F R g k:=by
  unfold F;rw[←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro x _;rw[←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro y _;by_cases e:R x y <;> simp[e,add_mul]
lemma leftScale [Fintype V](R:V→V→Prop)(t:ℚ)(f k:W V):F R (fun x=> t*f x) k=t*F R f k:=by
  unfold F;rw[Finset.mul_sum];apply Finset.sum_congr rfl;intro x _;rw[Finset.mul_sum]
  apply Finset.sum_congr rfl;intro y _;by_cases e:R x y <;> simp[e,mul_assoc]
lemma rightAdd [Fintype V](R:V→V→Prop)(sy:∀x y,R x y↔R y x)(f g k:W V):F R f (fun x=> g x+k x)=F R f g+F R f k:=by
  rw[flip R sy f _,leftAdd,flip R sy g f,flip R sy k f]
lemma rightScale [Fintype V](R:V→V→Prop)(sy:∀x y,R x y↔R y x)(t:ℚ)(f k:W V):F R f (fun x=> t*k x)=t*F R f k:=by
  rw[flip R sy f _,leftScale,flip R sy k f]
lemma formMon [Fintype V](R:V→V→Prop){f g h k:W V}(fn:∀i,0≤ f i)(hn:∀i,0≤ h i)(fg:∀i,f i≤ g i)(hk:∀i,h i≤ k i):F R f h≤ F R g k:=by
  apply Finset.sum_le_sum;intro x _;apply Finset.sum_le_sum;intro y _;by_cases e:R x y
  · simp only[e,if_true];exact mul_le_mul (fg x) (hk y) (hn y) ((fn x).trans (fg x))
  · simp[e]
lemma crossRow (w:W V)(R:V→V→Prop)(s t:Finset V){k:ℚ}(wn:∀i,0≤ w i)(le:∀x∈s,d w R t x≤ k):cross w R s t≤ k*mass w s:=by
  unfold cross mass;rw[Finset.mul_sum];apply Finset.sum_le_sum;intro x hx;rw[mul_comm k];exact mul_le_mul_of_nonneg_left (le _ hx) (wn _)
lemma crossUnionL (w:W V)(R:V→V→Prop){a b:Finset V}(t:Finset V)(h:Disjoint a b):cross w R (a∪b) t=cross w R a t+cross w R b t:=Finset.sum_union h
lemma crossPartL (w:W V)(R:V→V→Prop){s t:Finset V}(B:Finset V)(h:s⊆t):cross w R s B+cross w R (t\s) B=cross w R t B:=by unfold cross;rw[add_comm,Finset.sum_sdiff h]
lemma crossUnionR [Fintype V](w:W V)(R:V→V→Prop)(sy:∀x y,R x y↔R y x)(s:Finset V){a b:Finset V}(h:Disjoint a b):cross w R s (a∪b)=cross w R s a+cross w R s b:=by rw[crossFlip w R sy s _,crossUnionL _ _ _ h,crossFlip w R sy a s,crossFlip w R sy b s]
end
end ShoreForm31

/-! # Exact scalar certificates for the positive vertex-transversal window. -/
namespace ShoreBudget31
private abbrev eps : ℚ := 1/500000
private abbrev tiny : ℚ := 1/7500
private abbrev dull : ℚ := 1/40
/-- The deletion mass and the two half-filling coefficients stay uniformly
    separated from zero. The variables p,q are defined by multiplication. -/
theorem window {a b c p q : ℚ} (tot : a+b+c=1) (aa : a<2/5) (bb:b<2/5)
 (budget:c≤1/5+(1/500000:ℚ)) (pp:p*c=1/2-a) (qq:q*c=1/2-b) :
  1/5< c ∧ 2/5-(1/500000:ℚ)≤ a ∧ 2/5-(1/500000:ℚ)≤ b ∧ p+q=1 ∧ 49/100≤ p ∧ p≤51/100 ∧ 49/100≤ q ∧ q≤51/100 := by
  have cp:1/5< c:=by linarith
  have cpos:0< c:=by linarith
  have pc:(p+q-1)*c=0:=by nlinarith only [pp,qq,tot]
  have eq:p+q=1:=by rcases mul_eq_zero.mp pc with h|h <;> linarith
  have pl : 49/100≤ p := by by_contra! h;nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) cpos.le,pp,budget,aa]
  have ql : 49/100≤ q := by by_contra! h;nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) cpos.le,qq,budget,bb]
  exact ⟨cp,by linarith,by linarith,eq,pl,by linarith,ql,by linarith⟩
/-- Dividing each fractional-plan inequality by its own coefficient gives
    at least 0.08 edges per ambient squared order. -/
theorem two_mean {X Y Z p q : ℚ} (pp:0< p) (qq:0< q) (eq:p+q=1)
 (ax:1/50< p*X+p^2*Z) (byy:1/50< q*Y+q^2*Z) : 2/25< X+Y+Z := by
  have l:1/50/p< X+p*Z:=(div_lt_iff₀ pp).2 (by nlinarith only[ax])
  have r:1/50/q< Y+q*Z:=(div_lt_iff₀ qq).2 (by nlinarith only[byy])
  have inv : 2/25≤1/50/p+1/50/q := by
    apply le_of_mul_le_mul_right (a:=p*q) _ (mul_pos pp qq)
    have hp : (1/50/p)*(p*q)=q/50:=by field_simp [ne_of_gt pp]
    have hq : (1/50/q)*(p*q)=p/50:=by field_simp [ne_of_gt qq]
    rw [add_mul,hp,hq];nlinarith only[eq,sq_nonneg (p-q),congrArg (fun x:ℚ=> x^2) eq]
  have z:(p+q)*Z=Z:=by rw[eq,one_mul]
  nlinarith only[l,r,inv,z]
/-- In a bad graph the outside induced energy is (1/7500:ℚ) and each of the two
    cross-degree means is within (1/500000:ℚ) of (outside mass)/5. -/
theorem concentration {a b c X Y Z p q : ℚ} (tot:a+b+c=1) (aa:a<2/5) (bb:b<2/5)
 (budget:c≤1/5+(1/500000:ℚ)) (pp:p*c=1/2-a) (qq:q*c=1/2-b)
 (ax:1/50< p*X+p^2*Z) (byy:1/50< q*Y+q^2*Z) (zn:0≤ Z) (degree:X+Y+2*Z≤(2/5)*c) :
 Z<(2/5)*(1/500000:ℚ) ∧ c/5-(1/500000:ℚ)< X ∧ X< c/5+(1/500000:ℚ) ∧ c/5-(1/500000:ℚ)< Y ∧ Y< c/5+(1/500000:ℚ) := by
  obtain ⟨cp,al,bl,eq,pl,ph,ql,qh⟩:=window tot aa bb budget pp qq
  have ppos:0< p:=by linarith
  have qpos:0< q:=by linarith
  have sumlo:=two_mean ppos qpos eq ax byy
  have zs:Z<(2/5)*(1/500000:ℚ):=by linarith
  have lower (x u t:ℚ) (tu:t*c=1/2-u) (ul:2/5-(1/500000:ℚ)≤ u) (tl:0< t) (th:t≤51/100) (cost:1/50< t*x+t^2*Z) : c/5-(1/500000:ℚ)< x := by
    have ug: (1/5-2*(1/500000:ℚ))*(1/2-u)≤1/50 := by nlinarith only[mul_nonneg (by norm_num:0≤1/5-2*(1/500000:ℚ)) (sub_nonneg.mpr ul)]
    have g : (1/5-2*(1/500000:ℚ))*c< x+t*Z := lt_of_mul_lt_mul_left (a:=t) (by nlinarith only[cost,ug,congrArg (fun v:ℚ=>(1/5-2*(1/500000:ℚ))*v) tu]) tl.le
    nlinarith only[g,budget,zs,mul_nonneg (sub_nonneg.mpr th) zn]
  have lx:=lower X a p pp al ppos ph ax
  have ly:=lower Y b q qq bl qpos qh byy
  exact ⟨zs,lx,by linarith,ly,by linarith⟩
/-- Giving extra fractional weight to low-degree outside vertices bounds
    their mass. All four terms of the perturbed plan are displayed. -/
theorem lowMass {a c X Z p g l k : ℚ} (cp:1/5< c) (al:2/5-(1/500000:ℚ)≤ a) (pc:p*c=1/2-a)
 (pn:0≤ p) (ph:p≤51/100) (xl:c/5-(1/500000:ℚ)< X) (xh:X< c/5+(1/500000:ℚ)) (zn:Z<(2/5)*(1/500000:ℚ))
 (gn:50*(1/500000:ℚ)≤ g) (ln:0≤ l) (kc:k*c=l) (kn:0≤ k)
 (cost:1/50< p*X+(l*(1/5-g)-k*X)/4+Z) : l*g<5*(1/500000:ℚ) := by
  have px:=mul_le_mul_of_nonneg_left xh.le pn
  have kx:=mul_le_mul_of_nonneg_left xl.le kn
  have ke:k≤5*l:=by nlinarith only[mul_nonneg kn (sub_nonneg.mpr cp.le),kc]
  have tinyCost : l*(g-5*(1/500000:ℚ))<(111/25)*(1/500000:ℚ):=by nlinarith only[cost,px,kx,ke,pc,kc,al,ph,zn]
  have gbound:=mul_nonneg ln (sub_nonneg.mpr gn)
  nlinarith only[tinyCost,gbound]
/-- The total missing area in each of two rectangles at the reference pivot. -/
theorem missing {a s b x : ℚ} (al:2/5-(1/500000:ℚ)≤ a) (ah:a≤2/5) (sl:1/5-(1/7500:ℚ)≤ s)
 (bl:0≤ b) (bh:b≤1/5+(1/7500:ℚ)) (cost:b/50 < (1/2-a)*x) : (a-s)*b-x≤14*(1/500000:ℚ) := by
  have h : (1/5-2*(1/500000:ℚ))*b < x := by
    by_contra! bad
    have y:=mul_le_mul_of_nonneg_left bad (show 0≤1/2-a by linarith)
    have z:=mul_nonneg (mul_nonneg (by norm_num:0≤1/5-2*(1/500000:ℚ)) bl) (sub_nonneg.mpr al)
    nlinarith only[cost,y,z,bl]
  have z:=mul_nonneg bl (sub_nonneg.mpr sl)
  have y:=mul_nonneg bl (sub_nonneg.mpr ah)
  nlinarith only[h,z,y,bh]
/-- Near-empty cross rectangles force every ordinary outside vertex into
    exactly one of two useful low-error orientations. -/
theorem orientation {a b x y : ℚ} (al:7/40≤ a) (bl:7/40≤ b) (xn:0≤ x) (yn:0≤ y)
 (xa:x≤ a) (yb:y≤ b) (r:x*(b-y)≤14*(1/500000:ℚ)) (s:(a-x)*y≤14*(1/500000:ℚ)) :
 (2/25≤ x → b-y≤175*(1/500000:ℚ) ∧ a-x≤83*(1/500000:ℚ) ∧ (a-x)+(b-y)≤260*(1/500000:ℚ)) ∧
 (x<2/25 → y≤148*(1/500000:ℚ) ∧ x≤83*(1/500000:ℚ) ∧ x+y≤260*(1/500000:ℚ)) := by
 constructor
 · intro h
   have ld : b-y≤175*(1/500000:ℚ):=by nlinarith only[r,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr yb)]
   have yh:17/100≤ y:=by linarith
   have ad:a-x≤83*(1/500000:ℚ):=by nlinarith only[s,mul_nonneg (sub_nonneg.mpr xa) (sub_nonneg.mpr yh)]
   exact ⟨ld,ad,by linarith⟩
 · intro h
   have ad:19/200≤ a-x:=by linarith
   have low:y≤148*(1/500000:ℚ):=by nlinarith only[s,mul_nonneg (sub_nonneg.mpr ad) yn]
   have bd:17/100≤ b-y:=by linarith
   have xx:x≤83*(1/500000:ℚ):=by nlinarith only[r,mul_nonneg xn (sub_nonneg.mpr bd)]
   exact ⟨low,xx,by linarith⟩
end ShoreBudget31

/-! # Actual fractional fillings of two independent shores. -/
namespace ShorePlans31
open Finset ShoreForm31
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private def Stable (R:V→V→Prop)(s:Finset V):Prop:=∀x∈s,∀y∈s,¬R x y
private def Fails (R:V→V→Prop)(w:W V):Prop:=∀ f:W V,(∀v,0≤ f v∧f v≤ w v)→massU f=1/2→1/50< F R f f/2
lemma meanAdd (f g:W V):massU (fun x=> f x+g x)=massU f+massU g:=Finset.sum_add_distrib
lemma meanScale (t:ℚ)(f:W V):massU (fun x=> t*f x)=t*massU f:=by unfold massU;rw[Finset.mul_sum]
omit [Fintype V] in
lemma onNN (w:W V)(wn:∀x,0≤ w x)(s:Finset V)(i:V):0≤ on w s i:=by by_cases h:i∈s <;> simp [on,h,wn]
omit [Fintype V] in
lemma fill {w:W V}(wn:∀x,0≤ w x){S C:Finset V}(dis:Disjoint S C){g:W V}
 (gn:∀x,0≤ g x)(gu:∀x,g x≤ on w C x) :∀x,0≤ on w S x+g x ∧ on w S x+g x≤ w x:=by
  intro x;refine ⟨add_nonneg (onNN _ wn _ _) (gn _),?_⟩
  by_cases xs:x∈S
  · have xc:x∉C:=Finset.disjoint_left.mp dis xs
    have g0:g x≤0:=by simpa only[on,if_neg xc] using gu x
    simp only[on,if_pos xs];linarith only[g0]
  · simp only[on,if_neg xs,zero_add];by_cases xc:x∈C
    · simpa only[on,if_pos xc] using gu x
    · exact (show g x≤0 by simpa only[on,if_neg xc] using gu x).trans (wn _)
lemma splitting(R:V→V→Prop)(sy:∀x y,R x y↔R y x)(w:W V)(S:Finset V)(st:Stable R S)(g:W V):
 F R (fun x=> on w S x+g x) (fun x=> on w S x+g x)/2=F R (on w S) g+F R g g/2:=by
  rw[leftAdd,rightAdd R sy,rightAdd R sy,double,emptyCross w R S S st,flip R sy g (on w S)];ring
/-- Fill the stable shore S, then take a constant fraction of a disjoint C.
    No independence is assumed for C. -/
theorem constant(R:V→V→Prop)(sy:∀x y,R x y↔R y x)(w:W V)(wn:∀v,0≤ w v)(fail:Fails R w)
 (S C:Finset V)(st:Stable R S)(dis:Disjoint S C)(p:ℚ)(pn:0≤ p)(pu:p≤1)(h:mass w S+p*mass w C=1/2):
 1/50< p*cross w R S C+p^2*(cross w R C C/2):=by
  let g:W V:=fun x=> p*on w C x
  have gn(x):0≤ g x:=mul_nonneg pn (onNN w wn C x)
  have gu(x):g x≤ on w C x:=by exact mul_le_of_le_one_left (onNN w wn C x) pu
  have fm : massU (fun x=> on w S x+g x)=1/2:=by rw[meanAdd,meanOn];unfold g;rw[meanScale,meanOn];exact h
  have z:=fail _ (fill wn dis gn gu) fm
  rw[splitting R sy w S st]at z
  dsimp only[g]at z;rw[rightScale R sy,leftScale,rightScale R sy,double,double]at z;nlinarith only[z]
/-- Give an extra quarter of a coordinate to the low-degree set L and
    compensate uniformly across C. This is a genuine boxed half. -/
theorem tilt(R:V→V→Prop)(sy:∀x y,R x y↔R y x)(w:W V)(wn:∀v,0≤ w v)(fail:Fails R w)
 (S C L:Finset V)(st:Stable R S)(dis:Disjoint S C)(sub:L⊆C)(p k g:ℚ)
 (pl:49/100≤ p)(ph:p≤51/100)(kl:0≤ k)(kh:k≤1)(kc:k*mass w C=mass w L)
 (h:mass w S+p*mass w C=1/2)(low:∀x∈L,d w R S x≤1/5-g):
 1/50< p*cross w R S C+(mass w L*(1/5-g)-k*cross w R S C)/4+cross w R C C/2:=by
  let t:=p-k/4;let u:W V:=fun x=> t*on w C x+(1/4)*on w L x
  have tn:0≤ t:=by dsimp[t];linarith
  have tu:t+1/4≤1:=by dsimp[t];linarith
  have un(x):0≤ u x:=add_nonneg (mul_nonneg tn (onNN w wn C x)) (mul_nonneg (by norm_num) (onNN w wn L x))
  have ul(x):u x≤ on w C x:=by
    by_cases xl:x∈L
    · have xc:=sub xl;dsimp[u];simp only[on,if_pos xl,if_pos xc]
      nlinarith only[mul_nonneg (wn x) (sub_nonneg.mpr tu)]
    · dsimp[u];simp only[on,if_neg xl,mul_zero,add_zero]
      by_cases xc:x∈C
      · simp only[if_pos xc];exact mul_le_of_le_one_left (wn x) (by linarith)
      · simp [xc]
  have hm:massU (fun x=> on w S x+u x)=1/2:=by
    rw[meanAdd,meanOn];unfold u;rw[meanAdd,meanScale,meanScale,meanOn,meanOn];dsimp[t];nlinarith only[h,kc]
  have cert:=fail _ (fill wn dis un ul) hm
  rw[splitting R sy w S st]at cert
  have interior: F R u u≤ cross w R C C:=by rw[←double];exact formMon R un un ul ul
  have crossId : F R (on w S) u=t*cross w R S C+(1/4)*cross w R S L:=by
    unfold u;rw[rightAdd R sy,rightScale R sy,rightScale R sy,double,double]
  have lval:=crossRow w R L S wn low
  rw[crossFlip w R sy L S]at lval;rw[crossId]at cert;dsimp only [t] at cert;nlinarith only [cert,interior,lval]
end
end ShorePlans31

/-! # Exact scalar certificates for the positive vertex-transversal window. -/
namespace ShoreBudget32
private abbrev eps : ℚ := 1/10000
private abbrev tiny : ℚ := 17/20000
private abbrev dull : ℚ := 3/50
/-- The deletion mass and the two half-filling coefficients stay uniformly
    separated from zero. The variables p,q are defined by multiplication. -/
theorem window {a b c p q : ℚ} (tot : a+b+c=1) (aa : a<2/5) (bb:b<2/5)
 (budget:c≤1/5+(1/10000:ℚ)) (pp:p*c=1/2-a) (qq:q*c=1/2-b) :
  1/5< c ∧ 2/5-(1/10000:ℚ)≤ a ∧ 2/5-(1/10000:ℚ)≤ b ∧ p+q=1 ∧ 49/100≤ p ∧ p≤51/100 ∧ 49/100≤ q ∧ q≤51/100 := by
  have cp:1/5< c:=by linarith
  have cpos:0< c:=by linarith
  have pc:(p+q-1)*c=0:=by nlinarith only [pp,qq,tot]
  have eq:p+q=1:=by rcases mul_eq_zero.mp pc with h|h <;> linarith
  have pl : 49/100≤ p := by by_contra! h;nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) cpos.le,pp,budget,aa]
  have ql : 49/100≤ q := by by_contra! h;nlinarith only [mul_nonneg (sub_nonneg.mpr h.le) cpos.le,qq,budget,bb]
  exact ⟨cp,by linarith,by linarith,eq,pl,by linarith,ql,by linarith⟩
/-- Dividing each fractional-plan inequality by its own coefficient gives
    at least 0.08 edges per ambient squared order. -/
theorem two_mean {X Y Z p q : ℚ} (pp:0< p) (qq:0< q) (eq:p+q=1)
 (ax:1/50< p*X+p^2*Z) (byy:1/50< q*Y+q^2*Z) : 2/25< X+Y+Z := by
  have l:1/50/p< X+p*Z:=(div_lt_iff₀ pp).2 (by nlinarith only[ax])
  have r:1/50/q< Y+q*Z:=(div_lt_iff₀ qq).2 (by nlinarith only[byy])
  have inv : 2/25≤1/50/p+1/50/q := by
    apply le_of_mul_le_mul_right (a:=p*q) _ (mul_pos pp qq)
    have hp : (1/50/p)*(p*q)=q/50:=by field_simp [ne_of_gt pp]
    have hq : (1/50/q)*(p*q)=p/50:=by field_simp [ne_of_gt qq]
    rw [add_mul,hp,hq];nlinarith only[eq,sq_nonneg (p-q),congrArg (fun x:ℚ=> x^2) eq]
  have z:(p+q)*Z=Z:=by rw[eq,one_mul]
  nlinarith only[l,r,inv,z]
/-- In a bad graph the outside induced energy is (17/20000:ℚ) and each of the two
    cross-degree means is within (1/10000:ℚ) of (outside mass)/5. -/
theorem concentration {a b c X Y Z p q : ℚ} (tot:a+b+c=1) (aa:a<2/5) (bb:b<2/5)
 (budget:c≤1/5+(1/10000:ℚ)) (pp:p*c=1/2-a) (qq:q*c=1/2-b)
 (ax:1/50< p*X+p^2*Z) (byy:1/50< q*Y+q^2*Z) (zn:0≤ Z) (degree:X+Y+2*Z≤(2/5)*c) :
 Z<(2/5)*(1/10000:ℚ) ∧ c/5-(1/10000:ℚ)< X ∧ X< c/5+(1/10000:ℚ) ∧ c/5-(1/10000:ℚ)< Y ∧ Y< c/5+(1/10000:ℚ) := by
  obtain ⟨cp,al,bl,eq,pl,ph,ql,qh⟩:=window tot aa bb budget pp qq
  have ppos:0< p:=by linarith
  have qpos:0< q:=by linarith
  have sumlo:=two_mean ppos qpos eq ax byy
  have zs:Z<(2/5)*(1/10000:ℚ):=by linarith
  have lower (x u t:ℚ) (tu:t*c=1/2-u) (ul:2/5-(1/10000:ℚ)≤ u) (tl:0< t) (th:t≤51/100) (cost:1/50< t*x+t^2*Z) : c/5-(1/10000:ℚ)< x := by
    have ug: (1/5-2*(1/10000:ℚ))*(1/2-u)≤1/50 := by nlinarith only[mul_nonneg (by norm_num:0≤1/5-2*(1/10000:ℚ)) (sub_nonneg.mpr ul)]
    have g : (1/5-2*(1/10000:ℚ))*c< x+t*Z := lt_of_mul_lt_mul_left (a:=t) (by nlinarith only[cost,ug,congrArg (fun v:ℚ=>(1/5-2*(1/10000:ℚ))*v) tu]) tl.le
    nlinarith only[g,budget,zs,mul_nonneg (sub_nonneg.mpr th) zn]
  have lx:=lower X a p pp al ppos ph ax
  have ly:=lower Y b q qq bl qpos qh byy
  exact ⟨zs,lx,by linarith,ly,by linarith⟩
/-- Sharp probability range needed to balance the two independent perturbations. -/
theorem probabilities {a b c p q:ℚ}(tot:a+b+c=1)(aa:a<2/5)(bb:b<2/5)(budget:c≤1/5+eps)(pc:p*c=1/2-a)(qc:q*c=1/2-b):
 1999/4000≤ p ∧ p≤2001/4000 ∧ 1999/4000≤ q ∧ q≤2001/4000:=by
 obtain ⟨cl,_,_,one,_,_,_,_⟩:=window tot aa bb budget pc qc
 change c≤1/5+(1/10000:ℚ) at budget
 have p0:1999/4000≤ p:=by by_contra! h;nlinarith only[mul_nonneg (sub_nonneg.mpr h.le) (show 0≤ c by linarith only[cl]),pc,aa,budget]
 have q0:1999/4000≤ q:=by by_contra! h;nlinarith only[mul_nonneg (sub_nonneg.mpr h.le) (show 0≤ c by linarith only[cl]),qc,bb,budget]
 exact ⟨p0,by linarith only[one,q0],q0,by linarith only[one,p0]⟩
/-- Pointwise upper bound on the positive part of either deviation of the
    aggregate cross cost from one fifth times the total deleted mass. -/
theorem dev {a c x y Z q:ℚ}(a0:a≤2/5)(al:2/5-eps≤ a)(_c0:0≤ c)(cu:c≤1/5+eps)(qn:0< q)(qu:q≤2001/4000)
 (qc:q*c=1/2-a)(trial:1/50< q*y+q^2*Z)(zn:0≤ Z)(degree:x+y+2*Z≤(2/5)*c):
 x-c/5≤(2001/5000)*eps-(14997/10000)*Z:=by
 let t:=2/5-a
 have tn:0≤ t:=sub_nonneg.mpr a0
 have te:t≤ eps:=by dsimp[t];linarith only[al]
 have u:(1/5-2*t)*(1/2-a)≤1/50:=by dsimp[t];nlinarith only[sq_nonneg (2/5-a)]
 have k:(1/5-2*t)*c< y+q*Z:=by
  apply lt_of_mul_lt_mul_left (a:=q) _ qn.le
  nlinarith only[trial,u,congrArg (fun z:ℚ=>(1/5-2*t)*z) qc]
 have tc:=mul_le_mul cu te tn (by norm_num[eps]:0≤(1/5:ℚ)+eps)
 have zz:=mul_le_mul_of_nonneg_right qu zn
 change _≤(2001/5000)*(1/10000:ℚ)-(14997/10000)*Z
 change c*t≤(1/5+(1/10000:ℚ))*(1/10000:ℚ) at tc
 nlinarith only[k,tc,zz,zn,degree]
/-- Bounding the two drift terms together: at most one deviation is positive. -/
theorem envelope {x y z a b m M d:ℚ}(zn:0≤ z)(xy:x+y≤-2*z)(xd:x≤ d)(yd:y≤ d)
 (mn:0≤ m)(ma:m≤ a)(aM:a≤ M)(mb:m≤ b)(bM:b≤ M):
 a*x+b*y≤-2*m*z+(M-m)*max 0 d:=by
 have mm:0≤ M-m:=sub_nonneg.mpr (ma.trans aM)
 have core:=mul_le_mul_of_nonneg_left xy mn
 by_cases xn:0≤ x
 · have yn:y≤0:=by linarith only[xn,xy,zn]
   have xx:=mul_le_mul (sub_le_sub_right aM m) (xd.trans (le_max_right 0 d)) xn mm
   have yy:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mb) yn
   nlinarith only[core,xx,yy]
 · have xx:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ma) (le_of_not_ge xn)
   by_cases yn:0≤ y
   · have yy:=mul_le_mul (sub_le_sub_right bM m) (yd.trans (le_max_right 0 d)) yn mm
     nlinarith only[core,xx,yy]
   · have yy:=mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mb) (le_of_not_ge yn)
     nlinarith only[core,xx,yy,mul_nonneg mm (le_max_left 0 d)]
/-- Aggregate concentration: the two amplitudes 0.48 and 0.12 cover the
    three numerical regimes for the internal cost of the deleted class. -/
theorem aggregate {x y z L p q k j:ℚ}(zn:0≤ z)(zu:z≤(2/5)*eps)(xy:x+y≤-2*z)
 (xd:x≤(2001/5000)*eps-(14997/10000)*z)(yd:y≤(2001/5000)*eps-(14997/10000)*z)
 (p0:1999/4000≤ p)(p1:p≤2001/4000)(q0:1999/4000≤ q)(q1:q≤2001/4000)(k0:0≤ k)(k1:k≤1)(j0:0≤ j)(j1:j≤1)
 (cost:∀ t:ℚ,t=12/25∨t=3/25→t*L< eps/5+2*(2001/4000+t)^2*z+(p-t*k)*x+(q-t*j)*y):L<(17/10)*eps:=by
 have base (t:ℚ) (tn:0≤ t)(tu:t≤1999/4000)(fee:t*L< eps/5+2*(2001/4000+t)^2*z+(p-t*k)*x+(q-t*j)*y):
    t*L< eps/5+(2*(2001/4000+t)^2-2*(1999/4000-t))*z+(2001/4000-(1999/4000-t))*max 0 ((2001/5000)*eps-(14997/10000)*z):=by
  have d:=envelope zn xy xd yd (sub_nonneg.mpr tu)
    (show 1999/4000-t≤ p-t*k by nlinarith only[p0,mul_nonneg tn (sub_nonneg.mpr k1)])
    (show p-t*k≤2001/4000 by nlinarith only[p1,mul_nonneg tn k0])
    (show 1999/4000-t≤ q-t*j by nlinarith only[q0,mul_nonneg tn (sub_nonneg.mpr j1)])
    (show q-t*j≤2001/4000 by nlinarith only[q1,mul_nonneg tn j0])
  nlinarith only[fee,d]
 let d:ℚ:=(2001/5000)*eps-(14997/10000)*z
 by_cases lo:z≤ eps/5
 · have b:=base (12/25) (by norm_num) (by norm_num) (cost _ (Or.inl rfl))
   have e:max 0 d≤(2001/5000)*eps:=max_le (by norm_num[eps]) (by dsimp[d];linarith only[zn])
   dsimp[d,eps]at e;dsimp[eps]at b lo ⊢;linarith only[b,e,lo]
 by_cases hi:z≤(27/100)*eps
 · have b:=base (12/25) (by norm_num) (by norm_num) (cost _ (Or.inl rfl))
   have e:max 0 d≤(101/1000)*eps:=max_le (by norm_num[eps]) (by dsimp[d,eps];dsimp[eps]at lo;linarith only[lt_of_not_ge lo])
   dsimp[d,eps]at e;dsimp[eps]at b hi ⊢;linarith only[b,e,hi]
 · have b:=base (3/25) (by norm_num) (by norm_num) (cost _ (Or.inr rfl))
   have e:max 0 d=0:=max_eq_left (by dsimp[d,eps];dsimp[eps]at hi;linarith only[lt_of_not_ge hi])
   dsimp[d,eps]at e;dsimp[eps]at b zu ⊢;linarith only[b,e,zu]
/-- Precise rectangle price; using a−.02/(.5−a)≤.2+(.4−a) saves a full ε. -/
theorem missing {a s b x:ℚ}(al:2/5-eps≤ a)(ah:a≤2/5)(sl:1/5-tiny≤ s)
 (bn:0≤ b)(bh:b≤1/5+tiny)(cost:b/50<(1/2-a)*x):(a-s)*b-x≤(191/100)*eps:=by
 have r:(2*a-3/5)*b< x:=by
  by_contra! bs
  have h:=mul_le_mul_of_nonneg_left bs (show 0≤1/2-a by linarith only[ah])
  nlinarith only[cost,h,mul_nonneg (sq_nonneg (2/5-a)) bn]
 have s₁:=mul_le_mul_of_nonneg_right al bn
 have s₂:=mul_le_mul_of_nonneg_right sl bn
 dsimp[eps,tiny]at s₁ s₂ bh ⊢;nlinarith only[r,s₁,s₂,bh]
theorem orientation {a b x y:ℚ}(al:7/50≤ a)(bl:7/50≤ b)(xn:0≤ x)(yn:0≤ y)(xa:x≤ a)(yb:y≤ b)
 (r:x*(b-y)≤(191/100)*eps)(s:(a-x)*y≤(191/100)*eps):
 (7/100≤ x → b-y≤14*eps ∧ a-x≤14*eps ∧ (a-x)+(b-y)≤28*eps) ∧
 (x<7/100 → y≤14*eps ∧ x≤14*eps ∧ x+y≤28*eps):=by
 dsimp[eps]at *
 constructor
 · intro h
   have e:b-y≤273/10*(1/10000:ℚ):=by nlinarith only[r,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr yb)]
   have ey:137/1000≤ y:=by linarith only[e,bl]
   have xa':a-x≤14*(1/10000:ℚ):=by nlinarith only[s,mul_nonneg (sub_nonneg.mpr xa) (sub_nonneg.mpr ey)]
   have ex:137/1000≤ x:=by linarith only[xa',al]
   have yb':b-y≤14*(1/10000:ℚ):=by nlinarith only[r,mul_nonneg (sub_nonneg.mpr ex) (sub_nonneg.mpr yb)]
   exact ⟨yb',xa',by linarith⟩
 · intro h
   have ad:7/100≤ a-x:=by linarith only[al,h]
   have e:y≤273/10*(1/10000:ℚ):=by nlinarith only[s,mul_nonneg (sub_nonneg.mpr ad) yn]
   have ey:137/1000≤ b-y:=by linarith only[e,bl]
   have xx:x≤14*(1/10000:ℚ):=by nlinarith only[r,mul_nonneg xn (sub_nonneg.mpr ey)]
   have ex:137/1000≤ a-x:=by linarith only[xx,al]
   have yy:y≤14*(1/10000:ℚ):=by nlinarith only[s,mul_nonneg (sub_nonneg.mpr ex) yn]
   exact ⟨yy,xx,by linarith⟩
end ShoreBudget32

/-! # Any of two tilt amplitudes; retain the square of the maximal C density. -/
namespace ShorePlans32
open Finset ShoreForm31 ShorePlans31
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
theorem tiltFlex(R:V→V→Prop)(sy:∀x y,R x y↔R y x)(w:W V)(wn:∀v,0≤ w v)(fail:Fails R w)
 (S C L:Finset V)(st:Stable R S)(dis:Disjoint S C)(sub:L⊆C)(p k g t:ℚ)
 (pl:49/100≤ p)(ph:p≤51/100)(kl:0≤ k)(kh:k≤1)(kc:k*mass w C=mass w L)(tn:0≤ t)(tu:t≤12/25)
 (h:mass w S+p*mass w C=1/2)(low:∀x∈L,d w R S x≤1/5-g):
 1/50< p*cross w R S C+t*(mass w L*(1/5-g)-k*cross w R S C)+(p+t)^2*(cross w R C C/2):=by
 let z:=p-t*k;let u:W V:=fun x=> z*on w C x+t*on w L x
 have zk:=mul_le_mul_of_nonneg_left kh tn
 have zn:0≤ z:=by dsimp[z];nlinarith only[zk,pl,tu]
 have zp:z≤ p:=by dsimp[z];nlinarith only[mul_nonneg tn kl]
 have subOn(x):on w L x≤ on w C x:=by by_cases l:x∈L;simp only[on,if_pos l,if_pos (sub l),le_rfl];simpa only[on,if_neg l] using onNN w wn C x
 have un(x):0≤ u x:=add_nonneg (mul_nonneg zn (onNN w wn C x)) (mul_nonneg tn (onNN w wn L x))
 have big(x):u x≤(p+t)*on w C x:=by dsimp[u];rw[add_mul];exact add_le_add (mul_le_mul_of_nonneg_right zp (onNN _ wn _ _)) (mul_le_mul_of_nonneg_left (subOn x) tn)
 have ul(x):u x≤ on w C x:=(big x).trans (mul_le_mul_of_nonneg_right (show p+t≤1 by linarith only[ph,tu]) (onNN _ wn _ _) |>.trans_eq (one_mul _))
 have size:massU (fun x=> on w S x+u x)=1/2:=by
  rw[meanAdd,meanOn];unfold u;rw[meanAdd,meanScale,meanScale,meanOn,meanOn];dsimp[z];nlinarith only[h,congrArg (fun y:ℚ=> t*y) kc]
 have cert:=fail _ (fill wn dis un ul) size
 rw[splitting R sy w S st]at cert
 have inside:=formMon R un un big big
 rw[leftScale,rightScale R sy,double]at inside
 have crossId : F R (on w S) u=z*cross w R S C+t*cross w R S L:=by
  unfold u;rw[rightAdd R sy,rightScale R sy,rightScale R sy,double,double]
 have lval:=crossRow w R L S wn low
 rw[crossFlip w R sy L S]at lval;rw[crossId]at cert;dsimp only [z]at cert
 nlinarith only[cert,inside,mul_le_mul_of_nonneg_left lval tn]
end
end ShorePlans32

/-! # Concentrating actual capacities of the two stable shores and the deleted set. -/
namespace ShoreConcentrate32
open Finset ShoreForm31 ShorePlans31 ShoreBudget32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
/-- The arithmetic is done on normalized finite (possibly weighted) graphs.
    No maximum-minimum support or atom condition is built into this witness. -/
private structure Setup (V:Type) [Fintype V] where
 R : V→V→Prop
 sy : ∀u v,R u v↔R v u
 tri : ∀v x y,R v x→R v y→¬R x y
 w : W V
 wn : ∀v,0≤ w v
 norm : mass w univ=1
 A : Finset V
 B : Finset V
 C : Finset V
 ab : Disjoint A B
 ac : Disjoint A C
 bc : Disjoint B C
 cover : A∪B∪C=univ
 sta : Stable R A
 stb : Stable R B
 cap : ∀S:Finset V,Stable R S→mass w S<2/5
 fail : Fails R w
 budget : mass w C≤1/5+eps
namespace Setup
variable (K:Setup V)
private abbrev a:=mass K.w K.A
private abbrev b:=mass K.w K.B
private abbrev c:=mass K.w K.C
private abbrev X:=cross K.w K.R K.A K.C
private abbrev Y:=cross K.w K.R K.B K.C
private abbrev Z:=cross K.w K.R K.C K.C/2
private abbrev p:=(1/2-K.a)/K.c
private abbrev q:=(1/2-K.b)/K.c
lemma split_mass : K.a+K.b+K.c=1:=by
  calc
   _=mass K.w (K.A∪K.B∪K.C):=by rw[massUnion _ (Finset.disjoint_union_left.mpr ⟨K.ac,K.bc⟩),massUnion _ K.ab]
   _=1:=K.cover ▸ K.norm
lemma smallA:K.a<2/5:=K.cap _ K.sta
lemma smallB:K.b<2/5:=K.cap _ K.stb
lemma cpos : 0< K.c:=by linarith only[K.split_mass,K.smallA,K.smallB]
lemma pc : K.p*K.c=1/2-K.a:=div_mul_cancel₀ _ K.cpos.ne'
lemma qc : K.q*K.c=1/2-K.b:=div_mul_cancel₀ _ K.cpos.ne'
lemma feasible : 1/5< K.c ∧ 2/5-eps≤ K.a ∧ 2/5-eps≤ K.b ∧ K.p+K.q=1 ∧ 49/100≤ K.p ∧ K.p≤51/100 ∧ 49/100≤ K.q ∧ K.q≤51/100 :=
 ShoreBudget32.window K.split_mass K.smallA K.smallB K.budget K.pc K.qc
lemma degree (v:V):d K.w K.R univ v <2/5 := by
  apply K.cap;intro u hu z hz;exact K.tri v u z (mem_filter.mp hu).2 (mem_filter.mp hz).2
lemma tow (v:V) : d K.w K.R K.A v + d K.w K.R K.B v≤2/5 := by
  have ds:Disjoint (N K.R K.A v) (N K.R K.B v):=Finset.disjoint_left.mpr (fun x ha hb=> Finset.disjoint_left.mp K.ab (mem_filter.mp ha).1 (mem_filter.mp hb).1)
  have sub:N K.R K.A v∪N K.R K.B v⊆N K.R univ v:=by
    intro x h;rcases Finset.mem_union.mp h with h|h <;> exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
  exact (massUnion K.w ds).symm.le.trans ((mono K.w K.wn sub).trans (K.degree v).le)
lemma degreeSum : K.X+K.Y+2*K.Z≤(2/5)*K.c:=by
  have dcap:=crossRow K.w K.R K.C univ K.wn (fun i _=>(K.degree i).le)
  rw[←K.cover,crossUnionR K.w K.R K.sy K.C (Finset.disjoint_union_left.mpr ⟨K.ac,K.bc⟩),crossUnionR K.w K.R K.sy K.C K.ab,crossFlip K.w K.R K.sy K.C K.A,crossFlip K.w K.R K.sy K.C K.B]at dcap
  change K.X+K.Y+2*(cross K.w K.R K.C K.C/2)≤_;linarith only[dcap]
lemma means : K.Z<(2/5)*eps ∧ K.c/5-eps< K.X ∧ K.X< K.c/5+eps ∧ K.c/5-eps< K.Y ∧ K.Y< K.c/5+eps := by
  obtain ⟨_,_,_,_,pl,ph,ql,qh⟩:=K.feasible
  have ap:=constant K.R K.sy K.w K.wn K.fail K.A K.C K.sta K.ac K.p (by linarith) (by linarith) (by linarith only[K.pc])
  have bq:=constant K.R K.sy K.w K.wn K.fail K.B K.C K.stb K.bc K.q (by linarith) (by linarith) (by linarith only[K.qc])
  exact ShoreBudget32.concentration K.split_mass K.smallA K.smallB K.budget K.pc K.qc ap bq (div_nonneg (non K.w K.R K.wn K.C K.C) (by norm_num)) K.degreeSum
private def low (S:Finset V)(g:ℚ):Finset V:=K.C.filter fun x=> d K.w K.R S x<1/5-g
private def good (g:ℚ):Finset V:=K.C.filter fun x=>1/5-g≤ d K.w K.R K.A x ∧ 1/5-g≤ d K.w K.R K.B x
private abbrev lowShare(S:Finset V)(g:ℚ):=mass K.w (K.low S g)/K.c
lemma share(S:Finset V)(g:ℚ):0≤ K.lowShare S g ∧ K.lowShare S g≤1 ∧ K.lowShare S g*K.c=mass K.w (K.low S g):=by
 have sub:K.low S g⊆K.C:=filter_subset _ _
 exact ⟨div_nonneg (nn _ _ K.wn) K.cpos.le,(div_le_one K.cpos).mpr (mono K.w K.wn sub),div_mul_cancel₀ _ K.cpos.ne'⟩
lemma totalLow(g:ℚ):(mass K.w (K.low K.A g)+mass K.w (K.low K.B g))*g<(17/10)*eps:=by
 let l:=mass K.w (K.low K.A g);let r:=mass K.w (K.low K.B g)
 let k:=K.lowShare K.A g;let j:=K.lowShare K.B g
 obtain ⟨ep,al,bl,_,pl,ph,ql,qh⟩:=K.feasible
 obtain ⟨p0,p1,q0,q1⟩:=ShoreBudget32.probabilities K.split_mass K.smallA K.smallB K.budget K.pc K.qc
 have ap:=constant K.R K.sy K.w K.wn K.fail K.A K.C K.sta K.ac K.p (by linarith only[pl]) (by linarith only[ph]) (by linarith only[K.pc])
 have bq:=constant K.R K.sy K.w K.wn K.fail K.B K.C K.stb K.bc K.q (by linarith only[ql]) (by linarith only[qh]) (by linarith only[K.qc])
 have zn:0≤ K.Z:=div_nonneg (non _ _ K.wn _ _) (by norm_num)
 have A:=ShoreBudget32.dev K.smallB.le bl K.cpos.le K.budget (show 0< K.q by linarith only[ql]) q1 K.qc bq zn K.degreeSum
 have B:=ShoreBudget32.dev K.smallA.le al K.cpos.le K.budget (show 0< K.p by linarith only[pl]) p1 K.pc ap zn (show K.Y+K.X+2*K.Z≤2/5*K.c by linarith only[K.degreeSum])
 obtain ⟨k0,k1,kc⟩:=K.share K.A g;obtain ⟨j0,j1,jc⟩:=K.share K.B g
 change k*K.c=l at kc;change j*K.c=r at jc
 apply ShoreBudget32.aggregate zn K.means.1.le (show K.X-K.c/5+(K.Y-K.c/5)≤-2*K.Z by linarith only[K.degreeSum]) A B p0 p1 q0 q1 k0 k1 j0 j1
 intro t ht
 have tn:0≤ t:=by rcases ht with e|e <;> rw[e] <;> norm_num
 have tu:t≤12/25:=by rcases ht with rfl|rfl <;> norm_num
 have a:=ShorePlans32.tiltFlex K.R K.sy K.w K.wn K.fail K.A K.C (K.low K.A g) K.sta K.ac (filter_subset _ _) K.p k g t pl ph k0 k1 kc tn tu (by linarith only[K.pc]) (fun i hi=>(mem_filter.mp hi).2.le)
 have b:=ShorePlans32.tiltFlex K.R K.sy K.w K.wn K.fail K.B K.C (K.low K.B g) K.stb K.bc (filter_subset _ _) K.q j g t ql qh j0 j1 jc tn tu (by linarith only[K.qc]) (fun i hi=>(mem_filter.mp hi).2.le)
 change 1/50< K.p*K.X+t*(l*(1/5-g)-k*K.X)+(K.p+t)^2*K.Z at a
 change 1/50< K.q*K.Y+t*(r*(1/5-g)-j*K.Y)+(K.q+t)^2*K.Z at b
 have zA:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0≤ K.p+t by linarith only[pl,tn]) (show K.p+t≤2001/4000+t by linarith only[p1]) 2) zn
 have zB:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (show 0≤ K.q+t by linarith only[ql,tn]) (show K.q+t≤2001/4000+t by linarith only[q1]) 2) zn
 change t*((l+r)*g)<_
 nlinarith only[a,b,zA,zB,K.pc,K.qc,K.split_mass,K.budget,congrArg (fun u:ℚ=> t*u) kc,congrArg (fun u:ℚ=> t*u) jc]
lemma badMass (g:ℚ)(h:0≤ g):mass K.w (K.C\K.good g)*g<(17/10)*eps:=by
 have sub:K.C\K.good g⊆K.low K.A g ∪ K.low K.B g:=by
  intro x hx;obtain ⟨xc,xg⟩:=mem_sdiff.mp hx
  by_cases al:1/5-g≤ d K.w K.R K.A x
  · apply mem_union_right;apply mem_filter.mpr;refine ⟨xc,lt_of_not_ge ?_⟩;intro bl;exact xg (mem_filter.mpr ⟨xc,al,bl⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨xc,lt_of_not_ge al⟩)
 have mun : mass K.w (K.low K.A g ∪ K.low K.B g)≤ mass K.w (K.low K.A g)+mass K.w (K.low K.B g):=by
   have su : K.low K.A g⊆K.low K.A g∪K.low K.B g:=Finset.subset_union_left
   have mas:=ShoreForm31.partition K.w su
   have ss : (K.low K.A g∪K.low K.B g)\K.low K.A g⊆K.low K.B g:=by intro x hx;exact (mem_union.mp (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2
   linarith only[mas,mono K.w K.wn ss]
 have p:mass K.w (K.C\K.good g)≤ mass K.w (K.low K.A g)+mass K.w (K.low K.B g):=(mono K.w K.wn sub).trans mun
 exact (mul_le_mul_of_nonneg_right p h).trans_lt (K.totalLow g)
lemma reference : (K.good tiny).Nonempty:=by
 by_contra h;have e:K.good tiny=∅:=Finset.not_nonempty_iff_eq_empty.mp h
 have bad:=K.badMass tiny (by norm_num[tiny]);rw[e,Finset.sdiff_empty]at bad
 change K.c*(17/20000:ℚ)<(17/10)*(1/10000:ℚ) at bad;linarith only[K.feasible.1,bad]
lemma rejectedMass :mass K.w (K.C\K.good dull)≤(85/3)*eps:=by
 have b:=K.badMass dull (by norm_num[dull]);dsimp[dull,eps]at b ⊢;linarith only[b]
end Setup
end
end ShoreConcentrate32

/-! # A good pivot and its two almost-full cross rectangles. -/
namespace ShoreConcentrate32.Setup
open Finset ShoreForm31 ShorePlans31 ShoreBudget32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] (K:Setup V)
private abbrev A₁(o:V):=N K.R K.A o
private abbrev B₁(o:V):=N K.R K.B o
private abbrev A₀(o:V):=K.A\K.A₁ o
private abbrev B₀(o:V):=K.B\K.B₁ o
lemma a₁sub(o:V):K.A₁ o⊆K.A:=filter_subset _ _
lemma b₁sub(o:V):K.B₁ o⊆K.B:=filter_subset _ _
lemma a₀sub(o:V):K.A₀ o⊆K.A:=Finset.sdiff_subset
lemma b₀sub(o:V):K.B₀ o⊆K.B:=Finset.sdiff_subset
lemma forbids (o:V) :∀x∈K.A₁ o,∀y∈K.B₁ o,¬K.R x y:=fun x hx y hy=> K.tri o x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
lemma quarter (o:V)(h:o∈K.good tiny):
 (1/5-tiny≤ mass K.w (K.A₁ o) ∧ mass K.w (K.A₁ o)≤1/5+tiny) ∧
 (1/5-tiny≤ mass K.w (K.B₁ o) ∧ mass K.w (K.B₁ o)≤1/5+tiny) ∧
 mass K.w (K.A₀ o)≤1/5+tiny ∧ mass K.w (K.B₀ o)≤1/5+tiny :=by
  obtain ⟨_,al,bl⟩:=mem_filter.mp h
  have deg:=K.tow o;have am:=ShoreForm31.partition K.w (K.a₁sub o);have bm:=ShoreForm31.partition K.w (K.b₁sub o)
  change 1/5-tiny≤ mass K.w (K.A₁ o) at al;change 1/5-tiny≤ mass K.w (K.B₁ o) at bl
  change mass K.w (K.A₁ o)+mass K.w (K.B₁ o)≤2/5 at deg
  exact ⟨⟨al,by linarith⟩,⟨bl,by linarith⟩,by linarith only[am,al,K.smallA],by linarith only[bm,bl,K.smallB]⟩
/-- Fill a stable shore S and use only neighbours in the other stable shore;
    their opposite quarter by triangle-freeness must be almost complete. -/
lemma rect (S Q J:Finset V)(stable:Stable K.R S)(stJ:Stable K.R J)(dj:Disjoint S J)(sub:Q⊆S)
 (forbid:∀x∈Q,∀y∈J,¬K.R x y)(al:2/5-eps≤ mass K.w S)(ah:mass K.w S≤2/5)
 (ql:1/5-tiny≤ mass K.w Q)(jl:1/5-tiny≤ mass K.w J)(jh:mass K.w J≤1/5+tiny):
 mass K.w (S\Q)*mass K.w J-cross K.w K.R (S\Q) J≤(191/100)*eps:=by
  let j:=mass K.w J;let p:=(1/2-mass K.w S)/j
  have jp:0< j:=by change 1/5-(17/20000:ℚ)≤ j at jl;linarith
  have pn:0≤ p:=div_nonneg (by linarith) jp.le
  have pu:p≤1:=(div_le_one jp).mpr (by change 2/5-(1/10000:ℚ)≤ mass K.w S at al;change 1/5-(17/20000:ℚ)≤ j at jl;linarith)
  have pj:p*j=1/2-mass K.w S:=div_mul_cancel₀ _ jp.ne'
  have c:=constant K.R K.sy K.w K.wn K.fail S J stable dj p pn pu (by linarith only[pj])
  rw[emptyCross K.w K.R J J stJ]at c
  have cost : j/50<(1/2-mass K.w S)*cross K.w K.R S J:=by
    have g:=mul_lt_mul_of_pos_right c jp;have factor:=congrArg (fun t:ℚ=> t*cross K.w K.R S J) pj;nlinarith only[g,factor]
  have com:=crossPartL K.w K.R J sub;rw[emptyCross K.w K.R Q J forbid,zero_add]at com
  rw[←com]at cost
  have part:=ShoreForm31.partition K.w sub
  have sm:mass K.w (S\Q)=mass K.w S-mass K.w Q:=by linarith only[part]
  rw[sm];exact ShoreBudget32.missing al ah ql (nn _ _ K.wn) jh cost
lemma rectangleA(o:V)(h:o∈K.good tiny):
 mass K.w (K.A₀ o)*mass K.w (K.B₁ o)-cross K.w K.R (K.A₀ o) (K.B₁ o)≤(191/100)*eps := by
  obtain ⟨qa,qb,_⟩:=K.quarter o h
  exact K.rect K.A (K.A₁ o) (K.B₁ o) K.sta (fun u hu v hv=> K.stb u (K.b₁sub o hu) v (K.b₁sub o hv))
    (Finset.disjoint_left.mpr fun x hx hy=> Finset.disjoint_left.mp K.ab hx (K.b₁sub o hy))
    (K.a₁sub o) (K.forbids o) K.feasible.2.1 K.smallA.le qa.1 qb.1 qb.2
lemma rectangleB(o:V)(h:o∈K.good tiny):
 mass K.w (K.A₁ o)*mass K.w (K.B₀ o)-cross K.w K.R (K.A₁ o) (K.B₀ o)≤(191/100)*eps := by
  obtain ⟨qa,qb,_⟩:=K.quarter o h
  have z:=K.rect K.B (K.B₁ o) (K.A₁ o) K.stb (fun u hu v hv=> K.sta u (K.a₁sub o hu) v (K.a₁sub o hv))
    (Finset.disjoint_left.mpr fun x hx hy=> Finset.disjoint_left.mp K.ab (K.a₁sub o hy) hx)
    (K.b₁sub o) (fun u hu v hv e=> K.forbids o v hv u hu ((K.sy _ _).mp e)) K.feasible.2.2.1 K.smallB.le qb.1 qa.1 qa.2
  rw[mul_comm (mass K.w (K.B₀ o)),crossFlip K.w K.R K.sy (K.B₀ o) (K.A₁ o)]at z;exact z
omit [Fintype V] in
lemma neighHit {R:V→V→Prop}{s t:Finset V}(h:t⊆s)(v:V):N R t v=N R s v∩t:=by
  ext z;constructor
  · intro hz;obtain ⟨ts,e⟩:=mem_filter.mp hz;exact mem_inter.mpr ⟨mem_filter.mpr ⟨h ts,e⟩,ts⟩
  · intro hz;obtain ⟨hs,ht⟩:=mem_inter.mp hz;exact mem_filter.mpr ⟨ht,(mem_filter.mp hs).2⟩
omit [Fintype V] in
lemma neighMiss {R:V→V→Prop}(s t:Finset V)(v:V):N R (s\t) v=N R s v\t:=by ext z;simp only[N,mem_filter,mem_sdiff];tauto
private abbrev xa(o v:V):=mass K.w (K.A₁ v∩K.A₁ o)
private abbrev yb(o v:V):=mass K.w (K.B₁ v∩K.B₁ o)
lemma goodDirections (o v:V)(og:o∈K.good tiny)(vg:v∈K.good dull):
 (7/100≤ K.xa o v→d K.w K.R (K.A₀ o) v+d K.w K.R (K.B₀ o) v≤28*eps) ∧
 (K.xa o v<7/100→d K.w K.R (K.A₁ o) v≤14*eps ∧ d K.w K.R (K.B₁ o) v≤14*eps ∧ d K.w K.R (K.A₁ o) v+d K.w K.R (K.B₁ o) v≤28*eps):=by
  let x:=K.xa o v;let y:=K.yb o v;let a:=mass K.w (K.A₁ v);let b:=mass K.w (K.B₁ v)
  have spA:=ShoreForm31.split K.w (K.A₁ v) (K.A₁ o);have spB:=ShoreForm31.split K.w (K.B₁ v) (K.B₁ o)
  have za : mass K.w (K.A₁ v\K.A₁ o)=a-x:=by change x+mass K.w (K.A₁ v\K.A₁ o)=a at spA;linarith only[spA]
  have zb : mass K.w (K.B₁ v\K.B₁ o)=b-y:=by change y+mass K.w (K.B₁ v\K.B₁ o)=b at spB;linarith only[spB]
  have ag : 7/50≤ a:=by have z:=(mem_filter.mp vg).2.1;change 1/5-(3/50:ℚ)≤ a at z;linarith only[z]
  have bg : 7/50≤ b:=by have z:=(mem_filter.mp vg).2.2;change 1/5-(3/50:ℚ)≤ b at z;linarith only[z]
  have r : x*(b-y)≤(191/100)*eps:=by
    rw[←zb];apply (ShoreForm31.missing K.w K.R K.wn (a:=K.A₁ o) (b:=K.B₀ o)
      (s:=K.A₁ v∩K.A₁ o) (t:=K.B₁ v\K.B₁ o) Finset.inter_subset_right
      (fun z hz=> mem_sdiff.mpr ⟨K.b₁sub v (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩)
      (fun i hi j hj=> K.forbids v i (mem_inter.mp hi).1 j (mem_sdiff.mp hj).1)).trans
    exact K.rectangleB o og
  have s : (a-x)*y≤(191/100)*eps:=by
    rw[←za];apply (ShoreForm31.missing K.w K.R K.wn (a:=K.A₀ o) (b:=K.B₁ o)
      (s:=K.A₁ v\K.A₁ o) (t:=K.B₁ v∩K.B₁ o)
      (fun z hz=> mem_sdiff.mpr ⟨K.a₁sub v (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩)
      Finset.inter_subset_right (fun i hi j hj=> K.forbids v i (mem_sdiff.mp hi).1 j (mem_inter.mp hj).1)).trans
    exact K.rectangleA o og
  have dir:=ShoreBudget32.orientation ag bg (nn K.w _ K.wn) (nn K.w _ K.wn)
     (mono K.w K.wn (Finset.inter_subset_left : K.A₁ v∩K.A₁ o⊆K.A₁ v))
     (mono K.w K.wn (Finset.inter_subset_left : K.B₁ v∩K.B₁ o⊆K.B₁ v)) r s
  constructor
  · intro h;have q:=(dir.1 h).2.2;unfold d;rw[neighMiss,neighMiss,za,zb];exact q
  · intro h;have q:=dir.2 h;unfold d;rw[neighHit (K.a₁sub o),neighHit (K.b₁sub o)];exact ⟨q.2.1,q.1,q.2.2⟩
end
end ShoreConcentrate32.Setup

/-! # Charging all exceptional edges and bounding the opposite rectangle. -/
namespace ShoreConcentrate32.Setup
open Finset ShoreForm31 ShorePlans31 ShoreBudget32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] (K:Setup V)
lemma badSub {P:V→V→Prop}(sub:∀x y,P x y→K.R x y)(t u:Finset V)(tu:t⊆u)(v:V):
 d K.w P t v≤ d K.w K.R u v:=mono K.w K.wn (fun i hi=> mem_filter.mpr ⟨tu (mem_filter.mp hi).1,sub v i (mem_filter.mp hi).2⟩)
lemma energySub {P:V→V→Prop}(sub:∀x y,P x y→K.R x y)(s t:Finset V):cross K.w P s t≤ cross K.w K.R s t:=
 Finset.sum_le_sum (fun i _=> mul_le_mul_of_nonneg_left (K.badSub sub t t (fun _ a=> a) i) (K.wn _))
/-- Sum all wrong edges exactly once. Stable shores, ordinary outside
    leakage, nongood outside mass and inside-C cost are kept separate. -/
theorem charge {P:V→V→Prop}(sy:∀x y,P x y↔P y x)(sub:∀x y,P x y→K.R x y)
 (b:ℚ)(nnB:0≤ b)(row:∀v∈K.good dull,d K.w P (K.A∪K.B) v≤28*eps)
 (other:∀v∈K.C\K.good dull,d K.w P (K.A∪K.B) v≤ b):
 cross K.w P univ univ/2≤ cross K.w P K.A K.B+(2/5+28*(1/5+eps)+b*(85/3))*eps:=by
  let D:=K.A∪K.B;let I:=K.good dull
  have di:Disjoint D K.C:=Finset.disjoint_union_left.mpr ⟨K.ac,K.bc⟩
  have cv:D∪K.C=univ:=K.cover
  have zeroA:=emptyCross K.w P K.A K.A (fun i hi j hj e=> K.sta i hi j hj (sub _ _ e))
  have zeroB:=emptyCross K.w P K.B K.B (fun i hi j hj e=> K.stb i hi j hj (sub _ _ e))
  have dd:cross K.w P D D=2*cross K.w P K.A K.B:=by
    unfold D;rw[crossUnionL K.w P _ K.ab,crossUnionR K.w P sy _ K.ab,crossUnionR K.w P sy _ K.ab,zeroA,zeroB,crossFlip K.w P sy K.B K.A];ring
  have whole:cross K.w P univ univ/2=cross K.w P K.A K.B+cross K.w P K.C D+cross K.w P K.C K.C/2:=by
    rw[←cv,crossUnionL K.w P _ di,crossUnionR K.w P sy D di,crossUnionR K.w P sy K.C di,dd,crossFlip K.w P sy D K.C];ring
  have iz:I⊆K.C:=Finset.filter_subset _ _
  have cut:=crossPartL K.w P D iz
  have g:=crossRow K.w P I D K.wn row
  have bg:=crossRow K.w P (K.C\I) D K.wn other
  have m:=mono K.w K.wn iz
  have c1:=K.budget;have bi:=K.rejectedMass;have ie:=K.energySub sub K.C K.C;have inside:=K.means.1
  have bg':=mul_le_mul_of_nonneg_left bi nnB
  change mass K.w I≤ K.c at m
  change mass K.w (K.C\I)≤(85/3)*(1/10000:ℚ) at bi;change K.c≤1/5+(1/10000:ℚ) at c1
  change cross K.w K.R K.C K.C/2<2/5*(1/10000:ℚ) at inside
  change cross K.w P I D≤28*(1/10000:ℚ)*mass K.w I at g
  change b*(mass K.w (K.C\I))≤ b*((85/3)*(1/10000:ℚ)) at bg'
  rw[whole];dsimp[eps];nlinarith only[cut,g,bg,m,c1,bg',ie,inside]
lemma oppRect (o v:V)(og:o∈K.good tiny)(vg:v∈K.good dull)(minus:K.xa o v<7/100):
 cross K.w K.R (K.A₀ o) (K.B₀ o)≤(249/4000)*(402/1000):=by
  let A:=K.A₀ o;let B:=K.B₀ o
  let J:=K.A₁ v∩A;let L:=K.B₁ v∩B
  have ja:J⊆A:=Finset.inter_subset_right;have lb:L⊆B:=Finset.inter_subset_right
  have miss:=ShoreForm31.missing K.w K.R K.wn ja lb (fun i hi j hj=> K.forbids v i (mem_inter.mp hi).1 j (mem_inter.mp hj).1)
  have mz:=K.goodDirections o v og vg;obtain ⟨xa,yb,_⟩:=mz.2 minus
  have v0:1/5-dull≤ mass K.w (K.A₁ v):=(mem_filter.mp vg).2.1
  have v1:1/5-dull≤ mass K.w (K.B₁ v):=(mem_filter.mp vg).2.2
  have eqA : J=K.A₁ v\K.A₁ o:=by
    ext x;constructor
    · intro hx;exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    · intro hx;exact mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_sdiff.mpr ⟨K.a₁sub v (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩⟩
  have eqB : L=K.B₁ v\K.B₁ o:=by
    ext x;constructor
    · intro hx;exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    · intro hx;exact mem_inter.mpr ⟨(mem_sdiff.mp hx).1,mem_sdiff.mpr ⟨K.b₁sub v (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩⟩
  have speA:=ShoreForm31.split K.w (K.A₁ v) (K.A₁ o);have speB:=ShoreForm31.split K.w (K.B₁ v) (K.B₁ o)
  rw[←eqA]at speA;rw[←eqB]at speB
  unfold d at xa yb;rw[neighHit (K.a₁sub o)]at xa;rw[neighHit (K.b₁sub o)]at yb
  obtain ⟨_,_,a0,b0⟩:=K.quarter o og
  change mass K.w A≤1/5+(17/20000:ℚ) at a0;change mass K.w B≤1/5+(17/20000:ℚ) at b0
  change 1/5-(3/50:ℚ)≤_ at v0 v1;change _≤14*(1/10000:ℚ) at xa;change _≤14*(1/10000:ℚ) at yb
  have lossA : mass K.w A-mass K.w J≤249/4000:=by linarith only[a0,xa,v0,speA]
  have lossB : mass K.w B-mass K.w L≤249/4000:=by linarith only[b0,yb,v1,speB]
  have jsmall:mass K.w J≤201/1000:=(mono K.w K.wn ja).trans (by linarith only[a0])
  have bsmall:mass K.w B≤201/1000:=by linarith only[b0]
  have l0:0≤ mass K.w A-mass K.w J:=sub_nonneg.mpr (mono K.w K.wn ja)
  have u:=mul_le_mul lossA bsmall (nn _ _ K.wn) (by norm_num:0≤(249/4000:ℚ))
  have h:=mul_le_mul jsmall lossB (sub_nonneg.mpr (mono K.w K.wn lb)) (by norm_num:0≤(201/1000:ℚ))
  nlinarith only[miss,u,h]
end
end ShoreConcentrate32.Setup

/-! # The finite pentagon-label versus two-colour certificate. -/
namespace ShoreConcentrate32.Setup
open Finset ShoreForm31 ShorePlans31 ShoreBudget32
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V] (K:Setup V)
private def label (o x:V):Fin 5:=if x∈K.A then if x∈K.A₁ o then 1 else 3 else if x∈K.B then if x∈K.B₁ o then 4 else 2 else if x∈K.good dull then 0 else if d K.w K.R K.B x≤ d K.w K.R K.A x then 2 else 3
private def side (o x:V):Bool:=if x∈K.A then decide (x∈K.A₁ o) else if x∈K.B then decide (x∈K.B₁ o) else decide (K.xa o x<7/100)
lemma la (o:V){x:V}(xA:x∈K.A):K.label o x=(if x∈K.A₁ o then 1 else 3):=by simp[label,xA]
lemma lb (o:V){x:V}(xB:x∈K.B):K.label o x=(if x∈K.B₁ o then 4 else 2):=by have h:=Finset.disjoint_left.mp K.ab.symm xB;simp[label,xB,h]
lemma lc (o:V){x:V}(gg:x∈K.good dull):K.label o x=0:=by
 have xC: x∈K.C:=(mem_filter.mp gg).1;have a:=Finset.disjoint_left.mp K.ac.symm xC;have b:=Finset.disjoint_left.mp K.bc.symm xC;simp[label,a,b,gg]
lemma lex(o:V){x:V}(xC:x∈K.C)(xx:x∉K.good dull):K.label o x=(if d K.w K.R K.B x≤ d K.w K.R K.A x then 2 else 3):=by
 have a:=Finset.disjoint_left.mp K.ac.symm xC;have b:=Finset.disjoint_left.mp K.bc.symm xC;simp[label,a,b,xx]
lemma sa (o:V){x:V}(xA:x∈K.A):K.side o x=decide (x∈K.A₁ o):=by simp[side,xA]
lemma sb (o:V){x:V}(xB:x∈K.B):K.side o x=decide (x∈K.B₁ o):=by have h:=Finset.disjoint_left.mp K.ab.symm xB;simp[side,xB,h]
lemma sc (o:V){x:V}(xC:x∈K.C):K.side o x=decide (K.xa o x<7/100):=by have a:=Finset.disjoint_left.mp K.ac.symm xC;have b:=Finset.disjoint_left.mp K.bc.symm xC;simp[side,a,b]
omit [Fintype V] in
private lemma memN' (R:V→V→Prop)(s:Finset V)(v x:V): x∈N R s v ↔ x∈s ∧ R v x:=by simp only[N,Finset.mem_filter]
lemma rowSub {P:V→V→Prop}(sub:∀x y,P x y→K.R x y)(q t:Finset V)(qt:Disjoint q t)(v:V)
 (qa:∀u∈K.A,P v u→u∈q)(tb:∀u∈K.B,P v u→u∈t):d K.w P (K.A∪K.B) v≤ d K.w K.R q v+d K.w K.R t v:=by
  have dij:Disjoint (N K.R q v) (N K.R t v):=disjoint_left.mpr fun _ h h'=> disjoint_left.mp qt (mem_filter.mp h).1 (mem_filter.mp h').1
  unfold d;rw[←massUnion K.w dij];apply mono K.w K.wn;intro x hx;obtain ⟨ab,p⟩:=mem_filter.mp hx
  rcases mem_union.mp ab with a|b
  · exact mem_union_left _ (mem_filter.mpr ⟨qa x a p,sub _ _ p⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨tb x b p,sub _ _ p⟩)
lemma crossPartR(P:V→V→Prop)(sy:∀x y,P x y↔P y x)(s:Finset V){a b:Finset V}(h:a⊆b):
 cross K.w P s a+cross K.w P s (b\a)=cross K.w P s b:=by
 rw[crossFlip K.w P sy s a,crossFlip K.w P sy s (b\a),crossFlip K.w P sy s b];exact crossPartL _ _ _ h
/-- The order on the pentagon labels is C,A+,B−,A−,B+. -/
theorem pent (o:V)(og:o∈K.good tiny)(plus:∀v∈K.good dull,7/100≤ K.xa o v):
 let P:=fun x y=> K.R x y ∧ ¬(K.label o x+1=K.label o y ∨ K.label o y+1=K.label o x)
 cross K.w P univ univ/2≤1/1000:=by
  intro P
  have sy:∀x y,P x y↔P y x:=by intro x y;change (_ ∧ ¬(_∨_))↔(_∧¬(_∨_));rw[K.sy x y,or_comm]
  have sub:∀x y,P x y→K.R x y:=fun _ _ h=> h.1
  have costAB:cross K.w P K.A K.B=0:=by
    apply emptyCross;intro x hx y hy ed
    by_cases xa:x∈K.A₁ o
    · by_cases yb:y∈K.B₁ o
      · exact K.forbids o _ xa _ yb ed.1
      · apply ed.2;left;rw[K.la o hx,K.lb o hy,if_pos xa,if_neg yb];decide
    · by_cases yb:y∈K.B₁ o
      · apply ed.2;left;rw[K.la o hx,K.lb o hy,if_neg xa,if_pos yb];decide
      · apply ed.2;right;rw[K.la o hx,K.lb o hy,if_neg xa,if_neg yb];decide
  have row(v:V)(vg:v∈K.good dull):d K.w P (K.A∪K.B) v≤28*eps:=by
    have qt:Disjoint (K.A₀ o) (K.B₀ o):=disjoint_left.mpr fun _ ha hb=> disjoint_left.mp K.ab (K.a₀sub o ha) (K.b₀sub o hb)
    apply (K.rowSub sub (K.A₀ o) (K.B₀ o) qt v ?_ ?_).trans ((K.goodDirections o v og vg).1 (plus v vg))
    · intro u hu e;apply mem_sdiff.mpr;refine ⟨hu,?_⟩;intro ua;apply e.2;left;rw[K.lc o vg,K.la o hu,if_pos ua];decide
    · intro u hu e;apply mem_sdiff.mpr;refine ⟨hu,?_⟩;intro ub;apply e.2;right;rw[K.lb o hu,K.lc o vg,if_pos ub];decide
  have other(v:V)(bad:v∈K.C\K.good dull):d K.w P (K.A∪K.B) v≤7/50:=by
    obtain ⟨vc,ng⟩:=mem_sdiff.mp bad
    have low:¬(7/50≤ d K.w K.R K.A v ∧ 7/50≤ d K.w K.R K.B v):=by
      intro z;apply ng;apply mem_filter.mpr;refine ⟨vc,?_,?_⟩ <;> dsimp[dull] <;> linarith only[z.1,z.2]
    by_cases h:d K.w K.R K.B v≤ d K.w K.R K.A v
    · have cover:N P (K.A∪K.B) v⊆N K.R K.B v:=by
        intro u hu;obtain ⟨ab,p⟩:=(memN' P _ _ _).mp hu;refine (memN' K.R _ _ _).mpr ⟨?_,p.1⟩
        rcases mem_union.mp ab with a|b
        · exfalso;apply p.2;rw[K.lex o vc ng,if_pos h,K.la o a];split <;> decide
        · exact b
      exact (mono K.w K.wn cover).trans (le_of_lt (lt_of_not_ge (fun no=> low ⟨no.trans h,no⟩)))
    · have cover:N P (K.A∪K.B) v⊆N K.R K.A v:=by
        intro u hu;obtain ⟨ab,p⟩:=(memN' P _ _ _).mp hu;refine (memN' K.R _ _ _).mpr ⟨?_,p.1⟩
        rcases mem_union.mp ab with a|b
        · exact a
        · exfalso;apply p.2;rw[K.lex o vc ng,if_neg h,K.lb o b];split <;> decide
      exact (mono K.w K.wn cover).trans (le_of_lt (lt_of_not_ge (fun no=> low ⟨no,no.trans (le_of_not_ge h)⟩)))
  have z:=K.charge sy sub (7/50) (by norm_num) row other;rw[costAB,zero_add]at z;exact z.trans (by norm_num[eps])
/-- In the opposite orientation the retained six groups form a bipartite
    model and the exceptional edge budget is even below 1/50. -/
theorem cut (o v:V)(og:o∈K.good tiny)(vg:v∈K.good dull)(minus:K.xa o v<7/100):
 let P:=fun x y=> K.R x y ∧ K.side o x=K.side o y
 let Q:=fun x y=> K.R x y ∧ K.side o x=true ∧ K.side o y=true
 cross K.w P univ univ/2≤27/1000 ∧ cross K.w Q univ univ/2≤1/500:=by
  intro P Q
  have sy:∀x y,P x y↔P y x:=by intro x y;exact and_congr (K.sy x y) eq_comm
  have sub:∀x y,P x y→K.R x y:=fun _ _ h=> h.1
  have first:cross K.w P (K.A₁ o) K.B=0:=by
    apply emptyCross;intro x hx y hy ed;by_cases yy:y∈K.B₁ o
    · exact K.forbids o x hx y yy ed.1
    · have h:=ed.2;rw[K.sa o (K.a₁sub o hx),K.sb o hy]at h;simp[hx,yy]at h
  have second:cross K.w P (K.A₀ o) (K.B₁ o)=0:=by
    apply emptyCross;intro x hx y hy ed;have h:=ed.2;rw[K.sa o (K.a₀sub o hx),K.sb o (K.b₁sub o hy)]at h;simp[hy,(mem_sdiff.mp hx).2]at h
  have chA:=crossPartL K.w P K.B (K.a₁sub o);have chB:=K.crossPartR P sy (K.A₀ o) (K.b₁sub o)
  rw[first,zero_add]at chA;rw[second,zero_add]at chB
  have fee:=K.energySub sub (K.A₀ o) (K.B₀ o);have small:=K.oppRect o v og vg minus
  have costAB:cross K.w P K.A K.B≤(249/4000)*(402/1000):=by rw[←chA,←chB];exact fee.trans small
  have row(dv:V)(dg:dv∈K.good dull):d K.w P (K.A∪K.B) dv≤28*eps:=by
    have dc:dv∈K.C:=(mem_filter.mp dg).1
    by_cases plus:7/100≤ K.xa o dv
    · have qt:Disjoint (K.A₀ o) (K.B₀ o):=disjoint_left.mpr fun _ ha hb=> disjoint_left.mp K.ab (K.a₀sub o ha) (K.b₀sub o hb)
      apply (K.rowSub sub _ _ qt dv ?_ ?_).trans ((K.goodDirections o dv og dg).1 plus)
      · intro u hu e;apply mem_sdiff.mpr;refine ⟨hu,?_⟩;intro ua;have h:=e.2;rw[K.sc o dc,K.sa o hu]at h;simp[not_lt.mpr plus,ua]at h
      · intro u hu e;apply mem_sdiff.mpr;refine ⟨hu,?_⟩;intro ub;have h:=e.2;rw[K.sc o dc,K.sb o hu]at h;simp[not_lt.mpr plus,ub]at h
    · have mi:=lt_of_not_ge plus
      have qt:Disjoint (K.A₁ o) (K.B₁ o):=disjoint_left.mpr fun _ ha hb=> disjoint_left.mp K.ab (K.a₁sub o ha) (K.b₁sub o hb)
      apply (K.rowSub sub _ _ qt dv ?_ ?_).trans (((K.goodDirections o dv og dg).2 mi).2.2)
      · intro u hu e;by_contra nu;have h:=e.2;rw[K.sc o dc,K.sa o hu]at h;simp[mi,nu]at h
      · intro u hu e;by_contra nu;have h:=e.2;rw[K.sc o dc,K.sb o hu]at h;simp[mi,nu]at h
  have other(v:V)(_h:v∈K.C\K.good dull):d K.w P (K.A∪K.B) v≤2/5:=(K.badSub sub _ univ (Finset.subset_univ _) v).trans (K.degree v).le
  have z:=K.charge sy sub (2/5) (by norm_num) row other
  refine ⟨by dsimp[eps]at z;linarith only[z,costAB],?_⟩
  have qsub:∀x y,Q x y→ K.R x y:=fun _ _ h=> h.1
  have qsy:∀x y,Q x y↔Q y x:=by
    intro x y;exact ⟨fun h=>⟨(K.sy x y).mp h.1,h.2.2,h.2.1⟩,fun h=>⟨(K.sy x y).mpr h.1,h.2.2,h.2.1⟩⟩
  have comp(v:V):d K.w Q (K.A∪K.B) v≤ d K.w P (K.A∪K.B) v:=by
    apply mono K.w K.wn;intro x hx
    obtain ⟨hh,q⟩:=(memN' Q _ _ _).mp hx;exact (memN' P _ _ _).mpr ⟨hh,q.1,q.2.1.trans q.2.2.symm⟩
  have free:cross K.w Q K.A K.B=0:=by
    apply emptyCross;intro x xa y yb q
    have ax:=q.2.1;have byy:=q.2.2;rw[K.sa o xa]at ax;rw[K.sb o yb]at byy
    exact K.forbids o _ (of_decide_eq_true ax) _ (of_decide_eq_true byy) q.1
  have qr:=K.charge qsy qsub (2/5) (by norm_num) (fun v hv=>(comp v).trans (row v hv)) (fun v hv=>(comp v).trans (other v hv))
  rw[free,zero_add]at qr;exact qr.trans (by norm_num[eps])
/-- Genuine finite labelings, with normalized ordered errors divided by two. -/
theorem classifyRich : (∃f:V→Fin 5,cross K.w (fun x y=> K.R x y∧¬(f x+1=f y∨f y+1=f x)) univ univ/2≤1/1000) ∨
 (∃g:V→Bool,cross K.w (fun x y=> K.R x y∧g x=g y) univ univ/2≤27/1000 ∧ cross K.w (fun x y=> K.R x y∧g x=true∧g y=true) univ univ/2≤1/500):=by
  obtain ⟨o,og⟩:=K.reference
  by_cases op:∃v∈K.good dull,K.xa o v<7/100
  · obtain ⟨v,vg,h⟩:=op;exact Or.inr ⟨K.side o,K.cut o v og vg h⟩
  · exact Or.inl ⟨K.label o,K.pent o og (fun v hv=> le_of_not_gt fun h=> op ⟨v,hv,h⟩)⟩
theorem classify : (∃f:V→Fin 5,cross K.w (fun x y=> K.R x y∧¬(f x+1=f y∨f y+1=f x)) univ univ/2≤1/1000) ∨
 (∃g:V→Bool,cross K.w (fun x y=> K.R x y∧g x=g y) univ univ/2≤27/1000):=by
  rcases K.classifyRich with p|⟨g,b,_⟩
  · exact Or.inl p
  · exact Or.inr ⟨g,b⟩
end
end ShoreConcentrate32.Setup

/-! # Exact finite graph transfer, using the existing 1/2000 C₅ edit theorem.
    Razborov's independent-set bound is obtained here from the genuine merged
    finite sparse-seed theorem; fractional plans use its lossless rounding.
    No unproved imported case or new axiom is used. -/
namespace ShoreFinite31
open Finset SimpleGraph ShoreForm31 ShorePlans31
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
private abbrev n (V:Type) [Fintype V] : ℚ := Fintype.card V
private def unit (V:Type) [Fintype V] : W V := fun _=>(n V)⁻¹
private def goal(G:SimpleGraph V):Prop:=∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2
lemma wm(S:Finset V):mass (unit V) S=(S.card:ℚ)/(n V):=by simp[mass,unit,div_eq_mul_inv]
lemma normalized (np:0< n V):mass (unit V) univ=1:=by rw[wm,Finset.card_univ,div_self (ne_of_gt np)]
lemma unon (i:V):0≤ unit V i:=inv_nonneg.mpr (by unfold n;positivity)
lemma cap(G:SimpleGraph V)(tri:G.CliqueFree 3)(bad:¬goal G)(np:0< n V)(S:Finset V)(ind:Stable G.Adj S):mass (unit V) S<2/5:=by
  classical
  by_contra! h;rw[wm]at h;have hq:2*(n V)≤5*(S.card:ℚ):=by have hh:=(le_div_iff₀ np).mp h;linarith only[hh]
  have big:2*Fintype.card V≤5*S.card:=by exact_mod_cast hq
  apply bad
  by_cases large:Fintype.card V/2≤ S.card
  · exact independentFloor G S ind large
  apply robustSparseSeed G tri S big (by omega)
  have zz:=no_edges G S S ind;rw[partCount G S] at zz
  have nn:0≤ n V:=np.le
  have z:=mul_nonneg (show 0≤(S.card:ℚ)-(2/5)*n V by linarith only[hq]) (show 0≤(S.card:ℚ)-(1/10)*n V by linarith only[hq,nn])
  change _+(S.card:ℚ)*(n V/2-S.card)/2≤(n V)^2/50;nlinarith only[zz,z]
lemma fails(G:SimpleGraph V)(bad:¬goal G)(np:0< n V):Fails G.Adj (unit V):=by
  classical
  intro f box hm;by_contra! small
  let N:=n V;let h:W V:=fun x=> N*f x
  have hb:∀v,0≤ h v ∧ h v≤1:=by
    intro v;have a:=box v;refine ⟨mul_nonneg np.le a.1,?_⟩
    have b:=mul_le_mul_of_nonneg_left a.2 np.le
    change N*f v≤ N*N⁻¹ at b;exact b.trans (mul_inv_cancel₀ (show N≠0 from np.ne')).le
  have hmass:N/2≤ massU h:=by unfold h;rw[meanScale,hm];linarith
  have hcost:F G.Adj h h≤2*(N^2/50):=by
    unfold h;rw[leftScale,rightScale G.Adj (fun x y=> G.adj_comm _ _) ]
    have p:=mul_le_mul_of_nonneg_left small (sq_nonneg N);nlinarith only[p]
  obtain ⟨T,sz,fee⟩:=round_to G h (N^2/50) (by positivity) hb hmass hcost
  apply bad;refine ⟨T,sz,?_⟩;exact_mod_cast (show 50*((G.induce (T:Set V)).edgeSet.ncard:ℚ)≤(Fintype.card V:ℚ)^2 by change _≤ N^2;linarith only[fee])
/-- The arithmetic is normalized, but this identity recovers the actual
    number of ordered pairs in every indicated rectangle, exactly. -/
lemma crossCount(P:V→V→Prop)(S T:Finset V)(np:0< n V):
 cross (unit V) P S T*(n V)^2=((∑x∈S,(N P T x).card:ℕ):ℚ):=by
  unfold cross;rw[Finset.sum_mul,Nat.cast_sum];apply Finset.sum_congr rfl;intro x _
  unfold d;rw[wm];change ((n V)⁻¹*(_/(n V)))*(n V)^2=_;field_simp [np.ne']
lemma pentIff : ∀a b:Fin 5,((a.val+1)%5==b.val || (b.val+1)%5==a.val)=false ↔ ¬(a+1=b ∨ b+1=a):=by decide +kernel
lemma pentFinish(G:SimpleGraph V)(tri:G.CliqueFree 3)(np:0< n V)(f:V→Fin 5)
 (b:cross (unit V) (fun x y=> G.Adj x y ∧ ¬(f x+1=f y ∨ f y+1=f x)) univ univ/2≤1/2000):goal G:=by
  classical
  let P:=fun x y=> G.Adj x y ∧ ¬(f x+1=f y ∨ f y+1=f x)
  have cc:=crossCount P univ univ np
  have h:=mul_le_mul_of_nonneg_right b (sq_nonneg (n V))
  have hn:1000*(∑x:V,(N P univ x).card)≤(Fintype.card V)^2:=by
    exact_mod_cast (show (1000:ℚ)*((∑x:V,(N P univ x).card:ℕ):ℚ)≤(n V)^2 by change cross (unit V) P univ univ/2*(n V)^2≤_ at h;linarith only[h,cc])
  apply fullPentagon2000 G tri f
  have eq(x:V) : (univ.filter fun y=> G.Adj x y ∧ (((f x).val+1)%5==(f y).val || ((f y).val+1)%5==(f x).val)=false)=N P univ x:=by
    ext y;simp only[N,mem_filter,mem_univ,true_and];exact and_congr_right (fun _=> pentIff (f x) (f y))
  simpa only[eq] using hn
/-- A two-colour cut with few internal edges is enough: scale the larger
    colour class down to a fractional half and apply the actual rounding. -/
lemma cutFinish(G:SimpleGraph V)(np:0< n V)(bad:¬goal G)(f:V→Bool)
 (b:cross (unit V) (fun x y=> G.Adj x y ∧ f x=f y) univ univ/2≤11/1000):False:=by
  classical
  let P:=fun x y=> G.Adj x y ∧ f x=f y;let w:=unit V
  let s:Finset V:=univ.filter fun x=> f x=true
  have split:=ShoreForm31.partition w (Finset.subset_univ s);rw[normalized np] at split
  obtain ⟨t,c,tm,one⟩:∃t:Finset V, ∃c:Bool,1/2≤ mass w t ∧ (∀x∈t,f x=c):=by
    by_cases large:1/2≤ mass w s
    · exact ⟨s,true,large,fun x hx=>(mem_filter.mp hx).2⟩
    · refine ⟨univ\s,false,by linarith only[split,lt_of_not_ge large],?_⟩
      intro x hx;have nt: f x≠true:=fun h=>(mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩);cases he:f x <;> simp_all
  let p:ℚ:=(1/2)/mass w t
  have tp:0< mass w t:=by linarith only[tm]
  have pp:0≤ p:=div_nonneg (by norm_num) tp.le
  have pu:p≤1:=(div_le_one tp).2 tm
  have size:p*mass w t=1/2:=div_mul_cancel₀ _ tp.ne'
  have box:∀x,0≤ p*on w t x∧p*on w t x≤ w x:=by
    intro x;refine ⟨mul_nonneg pp (onNN _ unon _ _),?_⟩;by_cases xt:x∈t
    · simpa only[on,if_pos xt] using mul_le_of_le_one_left (unon x) pu
    · simp [on,xt,unon,w]
  have loss:=fails G bad np (fun x=> p*on w t x) box (by rw[meanScale,meanOn,size])
  rw[leftScale,rightScale G.Adj (fun x y=> G.adj_comm _ _),double] at loss
  have eq:cross w G.Adj t t=cross w P t t:=by
    unfold cross;apply Finset.sum_congr rfl;intro x hx;congr 1;unfold d;congr 1;ext y;simp only[N,mem_filter];constructor
    · rintro ⟨hy,e⟩;exact ⟨hy,e,(one x hx).trans (one y hy).symm⟩
    · rintro ⟨hy,ee⟩;exact ⟨hy,ee.1⟩
  rw [eq] at loss
  have nt:=non w P unon t t
  have rr:=cum w P unon (Finset.subset_univ t) (Finset.subset_univ t)
  have lo:=mul_le_of_le_one_left nt pu
  have z:=mul_le_of_le_one_left (mul_nonneg pp nt) pu
  change cross w P univ univ/2≤_ at b;linarith only[loss,lo,z,rr,b]
end
end ShoreFinite31

/-! # A one-sided bipartition criterion using only sparse seeds and rational rounding.
    A triangle-free graph with a two-colouring having at most n²/500 red-red
    edges and at most 27n²/1000 blue-blue edges has an actual sparse half. -/
namespace ShoreAsymmetricCut31
open Finset SimpleGraph ShoreForm31 ShorePlans31 ShoreFinite31
open OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
/-- The intensive mass normalisation. -/
lemma count (G:SimpleGraph V)(S:Finset V)(np:0< n V):
 cross (unit V) G.Adj S S*(n V)^2=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
 classical
 have h:=crossCount G.Adj S S np
 have c:((∑x∈S,(N G.Adj S x).card:ℕ):ℚ)=2*((G.induce (S:Set V)).edgeSet.ncard:ℚ):=by
   exact_mod_cast (two_mul_induce G S).symm
 exact h.trans c
lemma thin (G:SimpleGraph V)(bad:¬goal G)(np:0< n V)(S:Finset V)(m:1/2≤ mass (unit V) S)
 (cost:cross (unit V) G.Adj S S≤(4/25)*(mass (unit V) S)^2):False:=by
 let w:=unit V
 let a:=mass w S
 let p:ℚ:=(1/2)/a
 have ap:0< a:=by change 1/2≤ a at m;linarith only[m]
 have pp:0≤ p:=div_nonneg (by norm_num) ap.le
 have pu:p≤1:=(div_le_one ap).2 m
 have sz:p*a=1/2:=div_mul_cancel₀ _ ap.ne'
 have box:∀x,0≤ p*on w S x ∧ p*on w S x≤ w x:=by
   intro x;refine ⟨mul_nonneg pp (onNN _ unon _ _),?_⟩;by_cases hx:x∈S
   · simpa only[on,if_pos hx] using mul_le_of_le_one_left (unon x) pu
   · simp [on,hx,unon,w]
 have z:=fails G bad np (fun x=> p*on w S x) box (by rw[meanScale,meanOn];exact sz)
 rw[leftScale,rightScale G.Adj (fun x y=> G.adj_comm _ _),double] at z
 have mult:=mul_le_mul_of_nonneg_left cost (sq_nonneg p)
 have id:=congrArg (fun x:ℚ=> x^2) sz
 change p^2*cross w G.Adj S S≤ p^2*((4/25)*a^2)at mult
 change (p*a)^2=(1/2:ℚ)^2 at id
 nlinarith only[z,mult,id]
theorem sparse (G:SimpleGraph V)(tri:G.CliqueFree 3)(np:0< n V)(S:Finset V)
 (red:cross (unit V) G.Adj S S/2≤1/500)(blue:cross (unit V) G.Adj (univ\S) (univ\S)/2≤27/1000):goal G:=by
 classical
 by_contra bad
 let a:=mass (unit V) S;let b:=mass (unit V) (univ\S)
 have split:=ShoreForm31.partition (unit V) (Finset.subset_univ S);rw[normalized np]at split
 change a+b=1 at split
 by_cases r:1/2≤ a
 · apply thin G bad np S r
   have p:=mul_self_le_mul_self (by norm_num:0≤(1/2:ℚ)) r
   change _≤(4/25)*a^2;nlinarith only[p,red]
 by_cases sm:a≤5/12
 · have b1:7/12≤ b:=by linarith only[sm,split]
   apply thin G bad np (univ\S) (by change 1/2≤ b;linarith only[b1])
   have p:=mul_self_le_mul_self (by norm_num:0≤(7/12:ℚ)) b1
   change _≤(4/25)*b^2;nlinarith only[p,blue]
 have scale:a*(n V)=S.card:=by dsimp[a];rw[wm,div_mul_cancel₀ _ np.ne']
 have lo:5*(n V)<12*(S.card:ℚ):=by nlinarith only[scale,mul_pos (sub_pos.mpr (lt_of_not_ge sm)) np]
 have hi:2*(S.card:ℚ)< n V:=by nlinarith only[scale,mul_pos (sub_pos.mpr (lt_of_not_ge r)) np]
 have natlo:5*Fintype.card V<12*S.card:=by exact_mod_cast lo
 have nathi:2*S.card< Fintype.card V:=by exact_mod_cast hi
 apply bad;apply robustSparseSeed G tri S (by omega) (by omega)
 have re:=mul_le_mul_of_nonneg_right red (sq_nonneg (n V));have cn:=count G S np
 have prod:=mul_nonneg (show 0≤(S.card:ℚ)-5*n V/12 by linarith only[lo])
   (show 0≤(S.card:ℚ)-n V/12 by linarith only[lo,np])
 change _+(S.card:ℚ)*(n V/2-S.card)/2≤(n V)^2/50
 nlinarith only[re,cn,prod,sq_nonneg (n V)]
lemma slice {P:V→V→Prop}(G:SimpleGraph V)(S:Finset V)(sub:∀x∈S,∀y∈S,G.Adj x y→P x y):
 cross (unit V) G.Adj S S≤ cross (unit V) P univ univ:=by
 apply le_trans _ (cum (unit V) P unon (Finset.subset_univ S) (Finset.subset_univ S))
 apply Finset.sum_le_sum;intro x hx
 apply mul_le_mul_of_nonneg_left _ (unon x)
 apply mono _ unon;intro y hy;obtain ⟨ys,e⟩:=mem_filter.mp hy
 exact mem_filter.mpr ⟨ys,sub x hx y ys e⟩
theorem colour (G:SimpleGraph V)(tri:G.CliqueFree 3)(np:0< n V)(g:V→Bool)
 (total:cross (unit V) (fun x y=> G.Adj x y∧g x=g y) univ univ/2≤27/1000)
 (red:cross (unit V) (fun x y=> G.Adj x y∧g x=true∧g y=true) univ univ/2≤1/500):goal G:=by
 classical
 let S:=univ.filter fun x=> g x=true
 have yes:∀x∈S,g x=true:=fun _ h=>(mem_filter.mp h).2
 have no:∀x∈univ\S,g x=false:=by
   intro x h;have hh:g x≠true:=fun e=>(mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
   cases z:g x <;> simp_all
 apply sparse G tri np S
 · have q:=slice (P:=fun x y=> G.Adj x y∧g x=true∧g y=true) G S (fun x hx y hy e=>⟨e,yes _ hx,yes _ hy⟩)
   linarith only[q,red]
 · have q:=slice (P:=fun x y=> G.Adj x y∧g x=g y) G (univ\S) (fun x hx y hy e=>⟨e,(no _ hx).trans (no _ hy).symm⟩)
   linarith only[q,total]
/-- Convert a normalized forbidden-pentagon price into the **actual** exceptional edge set, not just a budget on degrees. -/
theorem pentCover (G:SimpleGraph V)(np:0< n V)(f:V→Fin 5)
 (b:cross (unit V) (fun x y=> G.Adj x y ∧ ¬(f x+1=f y ∨ f y+1=f x)) univ univ/2≤1/1000):
 ∃F:Finset (Sym2 V),(∀u v,G.Adj u v → s(u,v)∈F ∨ f u+1=f v ∨ f v+1=f u) ∧ 1000*F.card≤(Fintype.card V)^2:=by
 classical
 let P:=fun x y=> G.Adj x y ∧ ¬(f x+1=f y∨f y+1=f x)
 let H:SimpleGraph V:={Adj:=P,symm:=⟨fun x y h=>⟨h.1.symm,fun v=> h.2 v.symm⟩⟩,loopless:=⟨fun x h=> G.loopless.irrefl x h.1⟩}
 have row(x:V):(N P univ x).card=H.degree x:=by
   rw[←SimpleGraph.card_neighborFinset_eq_degree,H.neighborFinset_eq_filter];congr 1;ext y;simp only[N,mem_filter,mem_univ,true_and];rfl
 have cc:=crossCount P univ univ np
 have h:=mul_le_mul_of_nonneg_right b (sq_nonneg (n V))
 have hn:500*(∑x:V,(N P univ x).card)≤(Fintype.card V)^2:=by
   exact_mod_cast (show (500:ℚ)*((∑x:V,(N P univ x).card:ℕ):ℚ)≤(n V)^2 by change cross (unit V) P univ univ/2*(n V)^2≤_ at h;linarith only[h,cc])
 simp_rw[row]at hn;rw[H.sum_degrees_eq_twice_card_edges]at hn
 refine ⟨H.edgeFinset,?_,by omega⟩
 intro u v uv;by_cases ok:f u+1=f v∨f v+1=f u
 · exact Or.inr ok
 · exact Or.inl (H.mem_edgeFinset.mpr (H.mem_edgeSet.mpr ⟨uv,ok⟩))
end
end ShoreAsymmetricCut31

/-! # The 0.2001 vertex odd-cycle-transversal sparse-half theorem.
    Completes a positive explicit window beyond the elementary 1/5 threshold
    for induced bipartite cores. Uses the existing parent no-pentagon-edit hypothesis. No homomorphism, density, balance, divisibility
    or positivity assumptions; actual floor-half in the original finite graph. -/
namespace ShoreParentLocal32
open Finset SimpleGraph ShoreForm31 ShorePlans31 ShoreBudget32 ShoreFinite31
open scoped Classical
noncomputable section
variable {V:Type} [Fintype V]
/-- Delete a set and bipartition its induced complement. -/
private def VertexOCT (G:SimpleGraph V):Prop:=∃C:Finset V,10000*C.card≤2001*Fintype.card V ∧ ∃ f:V→Bool,∀x∉C,∀y∉C,G.Adj x y→f x≠f y
/-- The deletion budget is on vertices. No conditions are placed on edges
    involving the deleted set or on the sizes of the two remaining parts. -/
theorem sparse (G:SimpleGraph V)(tri:G.CliqueFree 3)(far:¬∃(f:V→Fin 5)(F:Finset (Sym2 V)),(∀u v,G.Adj u v → s(u,v)∈F ∨ f u+1=f v ∨ f v+1=f u) ∧ 1000*F.card≤(Fintype.card V)^2)(oct:VertexOCT G):goal G:=by
  classical
  by_contra bad
  have np:0< n V:=by
    by_contra! h;have nz:Fintype.card V=0:=by exact_mod_cast (show n V=0 by
      have hn:0≤ n V:=by unfold n;positivity
      linarith only[hn,h])
    apply bad;refine ⟨∅,by simp[nz],?_⟩
    have he:=OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.two_mul_induce G (∅:Finset V)
    simp only[Finset.sum_empty] at he;omega
  obtain ⟨C,c,side,bi⟩:=oct
  let A:=univ.filter fun x=> x∉C ∧ side x=true
  let B:=univ.filter fun x=> x∉C ∧ side x=false
  have ha{x:V}:x∈A↔x∉C ∧ side x=true:=by simp[A]
  have hb{x:V}:x∈B↔x∉C ∧ side x=false:=by simp[B]
  let K:ShoreConcentrate32.Setup V:={
    R:=G.Adj,sy:=fun x y=> G.adj_comm _ _,tri:=fun v x y a b e=> tri {v,x,y} (SimpleGraph.is3Clique_triple_iff.mpr ⟨a,b,e⟩),
    w:=unit V,wn:=unon,norm:=normalized np,A:=A,B:=B,C:=C,
    ab:=disjoint_left.mpr fun _ a b=> by have x:=(ha.mp a).2;have y:=(hb.mp b).2;simp_all,
    ac:=disjoint_left.mpr fun _ a c=>(ha.mp a).1 c,bc:=disjoint_left.mpr fun _ b c=>(hb.mp b).1 c,
    cover:=by ext x;simp only[mem_union,ha,hb,mem_univ,iff_true];by_cases hc:x∈C;exact Or.inr hc;left;cases side x <;> simp[hc],
    sta:=fun x hx y hy e=>(bi x (ha.mp hx).1 y (ha.mp hy).1 e) ((ha.mp hx).2.trans (ha.mp hy).2.symm),
    stb:=fun x hx y hy e=>(bi x (hb.mp hx).1 y (hb.mp hy).1 e) ((hb.mp hx).2.trans (hb.mp hy).2.symm),
    cap:=cap G tri bad np,fail:=fails G bad np,budget:=by
      rw[wm];apply (div_le_iff₀ np).2;change _≤(1/5+(1/10000:ℚ))*n V
      have z:10000*(C.card:ℚ)≤2001*n V:=by exact_mod_cast c
      linarith only[z]}
  rcases K.classifyRich with ⟨f,b⟩|⟨g,b,r⟩
  · obtain ⟨F,ok,sm⟩:=ShoreAsymmetricCut31.pentCover G np f b;exact far ⟨f,F,ok,sm⟩
  · exact bad (ShoreAsymmetricCut31.colour G tri np g b r)
end
end ShoreParentLocal32

namespace OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R2
open Finset SimpleGraph
/-- The outstanding intermediate vertex-deletion regime, with the original
   inherited assumptions preserved. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ¬(∃ C : Finset V, 10000*C.card ≤ 2001*Fintype.card V ∧ ∃ f : V → Bool, ∀ x ∉ C, ∀ y ∉ C, G.Adj x y → f x ≠ f y) →
    (∃ C : Finset V, 4*C.card ≤ Fintype.card V ∧ ∃ f : V → Bool, ∀ x ∉ C, ∀ y ∉ C, G.Adj x y → f x ≠ f y) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
/-- The complementary graphs requiring more than one vertex in four for bipartisation. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 2000*F.card≤(Fintype.card V)^2) →
    ¬ (∃ (C:V→ Fin 5) (F:Finset (Sym2 V)), (∀u v,G.Adj u v → s(u,v)∈F ∨ C u+1=C v ∨ C v+1=C u) ∧ 1000*F.card≤(Fintype.card V)^2) →
    4 ∣ Fintype.card V → (G.Colorable 3) →
    (∀ (φ : V → Fin 5) (F : Finset (Sym2 V)), (∀u v, G.Adj u v → s(u,v) ∈ F ∨ φ u + 1 = φ v ∨ φ v + 1 = φ u) → Fintype.card V^2 < 40000*F.card) →
    (¬ ∃ φ : V → Fin 8, ∀ u v : V, G.Adj u v →
      φ v - φ u = 3 ∨ φ v - φ u = 4 ∨ φ v - φ u = 5) →
    (∃ v : V, 3 * (G.neighborSet v).ncard ≤ Fintype.card V) →
    (2 * Fintype.card V ^ 2 < 25 * G.edgeSet.ncard) →
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → Fintype.card V ≤ 4 * I.card →
      Fintype.card V ^ 2 < 25 * I.card * (Fintype.card V - 2 * I.card)) →
    (∀ I : Finset V, I.Nonempty → G.IsIndepSet (I : Set V) →
      23 * I.card + 2 * Fintype.card V <
        25 * ({x : V | ∃ y ∈ I, G.Adj y x} : Set V).ncard) →
    (∃ τ : Equiv.Perm V, (∀ v, τ (τ v) = v) ∧ (∀ v, G.Adj v (τ v))) →
    (∀ D : Finset V, 24 * D.card ≤ Fintype.card V →
      ∃ σ : Equiv.Perm {v : V // v ∉ D}, ∀ v, G.Adj v.val (σ v).val) →
    ¬(∃ C : Finset V, 4*C.card ≤ Fintype.card V ∧ ∃ f : V → Bool, ∀ x ∉ C, ∀ y ∉ C, G.Adj x y → f x ≠ f y) →
    ∃ S : Set V, 2 * S.ncard + 1 ≥ Fintype.card V ∧
      50 * (G.induce S).edgeSet.ncard ≤ Fintype.card V ^ 2
theorem main : H1 → H2 → OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1.H2 :=by
  classical
  intro band far V fv G tri p2 p1 hd hc oldFar no8 low dense indep expand pair perm
  by_cases small : ShoreParentLocal32.VertexOCT G
  · obtain ⟨S,sz,pay⟩:=ShoreParentLocal32.sparse G tri p1 small
    exact ⟨(S:Set V),by rw[Set.ncard_coe_finset,sz];omega,pay⟩
  by_cases wide : (∃ C : Finset V, 4*C.card ≤ Fintype.card V ∧ ∃ f : V → Bool, ∀ x ∉ C, ∀ y ∉ C, G.Adj x y → f x ≠ f y)
  · exact band V G tri p2 p1 hd hc oldFar no8 low dense indep expand pair perm small wide
  · exact far V G tri p2 p1 hd hc oldFar no8 low dense indep expand pair perm wide
end OMA.R_Erdos128_erdos_128_R3_H1_R1_H2_R2_H2_R1_H2_R2
