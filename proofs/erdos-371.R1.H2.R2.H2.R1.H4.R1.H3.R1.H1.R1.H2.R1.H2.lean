import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman。多项式逼近与区间测试。
-/
open OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1 
section
open Filter Topology Real Finset
open scoped Classical SchwartzMap ComplexConjugate
def LocalBounds : Prop :=
  ∀ a b l u t v R:ℝ,0<a→ a≤b→0<l→ l≤u→0<t→0<v→0≤R→∀ x y w:𝓢(ℝ,ℝ),(∀ i,i≤a∨b< i→ x i=0)→(∀ i,i≤a∨b< i→ y i=0)→(∀ i,i≤l∨u< i→ w i=0)→∃ c:ℕ→ℝ,c 0=leading.choose∧0<c 0∧∃ d:ℕ,∃ e:ℕ→ℝ,Tendsto e atTop (𝓝 0)∧∀ h:ℝ,0<h→∃ m:ℕ,0< m∧∀ᶠ B:ℕ in atTop,∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0<Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→∀ T:ℝ,0<T→ v*T≤j→∀ S:Finset ℤ,(∀ k∈S,k∈grid.choose B t)→(∀ k∈S,log (exp ((k:ℝ)*t)/T)∈Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→∀ r:ℤ→ℝ,(∀ k∈S,|r k|≤R)→∀ g p:_→ℝ,(∀ i,|g i|≤1)→(∀ i,|p i|≤1)→ feature.choose a b l u t x y w c d m B j T S r g p≤e B+h*(T/j)*series.choose j
end
namespace OAI.JD
section
open ArithmeticFunction Finset
noncomputable def xcj (z:ℝ):ArithmeticFunction ℝ:=
⟨fun n => if Squarefree n then z^cardFactors n else 0,by simp⟩
noncomputable def xbb (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
⟨fun n => if n=0 then 0 else
    if n.primeFactors ⊆ E then (-z)^cardFactors n else 0,by simp⟩
@[simp] theorem xoE (E:Finset ℕ) (z:ℝ) :
    xbb E z 1=1:=by simp [xbb]
theorem xoC (E:Finset ℕ) (z:ℝ) :
    (xbb E z).IsMultiplicative:=by
  rw [IsMultiplicative.iff_ne_zero]
  refine ⟨xoE E z,fun {m n} hm hn _ => ?_⟩
  simp only [xbb,coe_mk,hm,hn,mul_ne_zero hm hn,
    ↓reduceIte,Nat.primeFactors_mul hm hn,union_subset_iff,
    cardFactors_mul hm hn,pow_add,ite_zero_mul_ite_zero]
noncomputable def xbl (E:Finset ℕ) (z:ℝ):ArithmeticFunction ℝ:=
⟨fun n => if Disjoint n.primeFactors E then xcj z n else 0,by simp⟩
theorem xoF (E:Finset ℕ) (z:ℝ) {p k:ℕ}
    (hp:p.Prime) (hk:k ≠ 0) :
    xbb E z (p^k)=if p∈E then (-z)^k else 0:=by
  rw [xbb,coe_mk,if_neg (pow_ne_zero k hp.ne_zero),
    Nat.primeFactors_pow p hk,hp.primeFactors]
  simp [cardFactors_apply_prime_pow hp]
end
section
open Filter Finset
open scoped Topology
noncomputable def xoU (z Y:ℝ):ℝ:=
  ∑ n∈ Ioc 0 ⌊Y⌋₊,xcj z n
noncomputable def xaN (z:ℝ):ℝ:=
  (∏' p : {p:ℕ // p.Prime},
    (1+z/(p.val:ℝ))*(1 - 1/(p.val:ℝ))^z)/Real.Gamma z
namespace PI
def xqd:Prop:=
  ∀ z:ℝ,z=1/4∨z=1/2→
    ∃ c:ℕ→ℝ,c 0=xaN z∧0 < c 0∧
      ∀ H:ℕ,∃ C:ℝ,0≤C∧∀ Y:ℝ,3≤Y→
        |xoU z Y -
          Y * ∑ j∈range (H+1),c j*(Real.log Y)^(z - 1 - j)| ≤
            C*Y*(Real.log Y)^(z - 2 - H)
def xae:Prop:=
  ∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→
    |(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def xaM:Prop:=
  Tendsto (fun x:ℝ => Real.log x *
    ∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1 - 1/(p:ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PI
end
section
open Filter Asymptotics
open scoped Topology
theorem xgX {a b:ℝ} (hab:a < b) :
    Tendsto (fun B:ℝ => B^a/B^b) atTop (𝓝 0):=by
  have h:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with B hB
  rw [← Real.rpow_sub hB]
  congr 1
  ring
theorem xgW {k:ℕ} (hk:k < 1000) :
    Tendsto (fun B:ℝ => B^k/B^(1000:ℕ)) atTop (𝓝 0):=by
  have h:(k:ℝ) < (1000:ℝ):=by exact_mod_cast hk
  have hlim:=xgX h
  change Tendsto (fun B:ℝ => B^(k:ℝ)/B^((1000:ℕ):ℝ))
    atTop (𝓝 0) at hlim
  simpa only [Real.rpow_natCast] using hlim
theorem xgT (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end
section
open Filter
open scoped Topology BigOperators
noncomputable def xaE (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end
section
open Filter Finset
open scoped Topology
noncomputable def xbs (x:ℝ):ℝ:=
  ∑ p∈Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem xdv (N:ℕ) :
    Nat.primesLE N=(Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem xmV
    (hM:PI.xae) :
    ∃ M:ℝ,Tendsto (fun x:ℝ => xbs x - Real.log (Real.log x))
      atTop (𝓝 M):=by
  obtain ⟨M,C,_,hC⟩ :=hM
  refine ⟨M,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hlim:Tendsto (fun x:ℝ => C/Real.log x) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop (2:ℝ)] with x hx
  simpa [Real.norm_eq_abs,xbs,xdv] using hC x hx
theorem xmb {N y:ℝ} (hy:0≤y) :
    xaE N y=Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [xaE,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem xgO {N y:ℝ} (hy:0≤y) (hyN:y≤N) :
    (∑ p∈xaE N y,1/(p:ℝ))=xbs N - xbs y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩ :=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [xmb hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PI
end PI
end
section
open scoped BigOperators
noncomputable def xac {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (S:Finset α):ℝ:=
  (∏ p∈S,q p) * ∏ p∈P \ S,(1 - q p)
theorem xbj {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α→ℝ} (hS:S ⊆ P)
    (hq : ∀ p∈P,0≤q p∧q p≤1) :
    0≤xac P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem xea {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) :
    ∑ S∈P.powerset,xac P q S=1:=by
  simp only [xac]
  rw [← Finset.prod_add]
  simp
theorem xeb {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α→ℝ) :
    ∑ S∈P.powerset,xac P q S*(∏ p∈S,v p) =
      ∏ p∈P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S∈P.powerset,
        (∏ p∈S,q p*v p) * ∏ p∈P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold xac
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem xeL {P:Finset ℕ} (hP : ∀ p∈P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p∈S,p) = ∏ p∈T,p):S=T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
noncomputable def xbI (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S∈P.powerset,if (∏ p∈S,p)=n then
    xac P (fun p => z/p) S else 0
theorem xhe {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p∈P,p.Prime) (hS:S ⊆ P) :
    xbI P z (∏ p∈S,p) =
      xac P (fun p => z/p) S:=by
  classical
  unfold xbI
  rw [Finset.sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p∈T,p) ≠ ∏ p∈S,p:=
      fun heq => hTS (xeL hP (Finset.mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (Finset.mem_powerset.mpr hS))
theorem xmT {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p∈S,p)) :
    xbI P z n=0:=by
  classical
  apply Finset.sum_eq_zero
  intro S hS
  have hne:(∏ p∈S,p) ≠ n:=fun heq =>
    hn (Finset.mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xlm {α:Type*} [DecidableEq α]
    {S T:Finset α} (hT:T ⊆ S) (L R:ℝ) (hR:0≤R) :
    (L*Real.sqrt R*(1/2:ℝ)^T.card) *
        (Real.sqrt R*(1/2:ℝ)^(S \ T).card) =
      L*R*(1/2:ℝ)^S.card:=by
  calc
    _=L*(Real.sqrt R*Real.sqrt R) *
        ((1/2:ℝ)^T.card*(1/2:ℝ)^(S \ T).card):=by ring
    _ = _:=by
      rw [Real.mul_self_sqrt hR,← pow_add,add_comm T.card,
        Finset.card_sdiff_add_card_eq_card hT]
end
section
open scoped BigOperators
noncomputable def xbC {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    (a : ∀ i,Ω i→ℝ) (x : ∀ i,Ω i):ℝ:=∏ i,a i (x i)
theorem xfm {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    (a : ∀ i,Ω i→ℝ) (ha : ∀ i x,0≤a i x) (x : ∀ i,Ω i) :
    0≤xbC a x:=
  Finset.prod_nonneg (fun i _ => ha i (x i))
theorem xfn {ι:Type*} [Fintype ι] [DecidableEq ι] {Ω:ι→ Type*}
    [∀ i,Fintype (Ω i)] (a : ∀ i,Ω i→ℝ)
    (ha : ∀ i,∑ x,a i x=1) : ∑ x,xbC a x=1:=by
  classical
  unfold xbC
  rw [← Fintype.prod_sum]
  simp only [ha,Finset.prod_const_one]
noncomputable def xbw (q:ℝ) (b:Bool):ℝ:=if b then q else 1 - q
theorem xiG (q:ℝ) : ∑ b,xbw q b=1:=by
  simp [xbw]
theorem xiF {q:ℝ} (hq:0≤q∧q≤1) (b:Bool) :
    0≤xbw q b:=by
  cases b <;> simp only [xbw,Bool.false_eq_true,↓reduceIte]
  · exact sub_nonneg.mpr hq.2
  · exact hq.1
noncomputable def xaX {α:Type*} [DecidableEq α] (P:Finset α) :
    P.powerset ≃ (P→ Bool) where
  toFun S i:=decide (i.val∈S.val)
  invFun f:=⟨P.filter (fun i => ∃ hi:i∈P,f ⟨i,hi⟩= true),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  left_inv S:=by
    apply Subtype.ext
    ext i
    simp only [Finset.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨_,_,hi⟩
      exact hi
    · intro hi
      have hiP:=Finset.mem_powerset.mp S.property hi
      exact ⟨hiP,hiP,hi⟩
  right_inv f:=by
    funext i
    change decide (i.val∈P.filter (fun j => ∃ hj:j∈P,f ⟨j,hj⟩= true))=f i
    cases hf:f i <;> simp [Finset.mem_filter,i.property,hf]
theorem xeY {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (S:P.powerset) :
    xbC (fun (i:P) => xbw (q i.val)) (xaX P S) =
      xac P q S.val:=by
  classical
  have hp:xbC (fun (i:P) => xbw (q i.val))
      (xaX P S) = ∏ i:P,if i.val∈S.val then q i.val else 1 - q i.val:=by
    unfold xbC
    apply Finset.prod_congr rfl
    intro i _
    simp [xbw,xaX]
  rw [hp,show (∏ i:P,if i.val∈S.val then q i.val else 1 - q i.val) =
    ∏ i∈P,if i∈S.val then q i else 1 - q i from
      Finset.prod_coe_sort P (fun i => if i∈S.val then q i else 1 - q i),Finset.prod_ite]
  have hs:P.filter (fun i => i∈S.val)=S.val:=by
    ext i
    simp only [Finset.mem_filter]
    exact and_iff_right_of_imp (fun hi => Finset.mem_powerset.mp S.property hi)
  have hc:P.filter (fun i => i ∉ S.val)=P \ S.val:=by
    ext i
    simp
  rw [hs,hc]
  rfl
end
section
open Finset
theorem xeq (Q:Finset ℕ) {N:ℕ} (hN:N ≠ 0)
    (hQ : ∀ q∈Q,N < q):(∑ q∈Q,1/(q:ℝ)^2)≤1/(N:ℝ):=by
  let M:=max N (Q.sup id)
  have hsub:Q ⊆ Ioc N M:=by
    intro q hq
    exact mem_Ioc.mpr ⟨hQ q hq,(le_sup (f:=id) hq).trans (le_max_right _ _)⟩
  calc
    _ ≤ ∑ q∈ Ioc N M,1/(q:ℝ)^2:=
      sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => by positivity)
    _≤1/(N:ℝ) - 1/(M:ℝ):=by
      simpa only [one_div] using (sum_Ioc_inv_sq_le_sub (α:=ℝ) hN (le_max_left _ _))
    _ ≤ _:=sub_le_self _ (by positivity)
end
section
open Finset
theorem xfx {x:ℝ} (hx:0≤x) (cD:x≤1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have aw : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply aw.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xfo {ι:Type*} (P:Finset ι) (x:ι→ℝ)
    (hx : ∀ i∈P,0≤x i∧x i≤1/2) :
    |Real.log (∏ i∈P,(1 - x i)) + ∑ i∈P,x i| ≤ 2 * ∑ i∈P,(x i)^2:=by
  rw [Real.log_prod (fun i hi => by linarith [(hx i hi).2]),← sum_add_distrib]
  calc
    _ ≤ ∑ i∈P,|Real.log (1 - x i)+x i|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ i∈P,2*(x i)^2:=sum_le_sum fun i hi =>
      xfx (hx i hi).1 (hx i hi).2
    _ = _:=(mul_sum _ _ _).symm
theorem xnb (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) {N:ℕ} (hN:N ≠ 0)
    (hcut : ∀ p∈P,N < p) :
    |Real.log (∏ p∈P,(1 - z/(p:ℝ)))+z * ∑ p∈P,1/(p:ℝ)| ≤
      2*z^2/(N:ℝ):=by
  have hx (p:ℕ) (hp:p∈P):0≤z/(p:ℝ)∧z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have h:=xfo P (fun p => z/(p:ℝ)) hx
  have heq:(∑ p∈P,(z/(p:ℝ))^2)=z^2 * ∑ p∈P,1/(p:ℝ)^2:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro p _
    simp only [div_pow,mul_one_div]
  rw [heq] at h
  have hlin:(∑ p∈P,z/(p:ℝ))=z * ∑ p∈P,1/(p:ℝ):=by
    simp only [mul_sum,mul_one_div]
  rw [hlin] at h
  calc
    _≤2*(z^2 * ∑ p∈P,1/(p:ℝ)^2):=h
    _≤2*(z^2*(1/(N:ℝ))):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (xeq P hN hcut) (sq_nonneg z))
        (by norm_num)
    _ = _:=by ring
theorem xfu {ι:Type*} (P:Finset ι) (x:ι→ℝ)
    (hx : ∀ i∈P,0≤x i∧x i≤1/2) :
    (∏ i∈P,(1 - x i)⁻¹)≤Real.exp (2 * ∑ i∈P,x i):=by
  have ax (i:ι) (hi:i∈P):(1 - x i)⁻¹≤Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=xfx (hx i hi).1 (hx i hi).2
    have hlog:Real.log ((1 - x i)⁻¹)≤2*x i:=by
      rw [Real.log_inv]
      have hmul:=mul_nonneg (hx i hi).1 (show 0≤1 - 2*x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _=Real.exp (Real.log ((1 - x i)⁻¹)):=(Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _:=Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i∈P,Real.exp (2*x i):=Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) ax
    _=Real.exp (∑ i∈P,2*x i):=(Real.exp_sum P (fun i => 2*x i)).symm
    _ = _:=by rw [← mul_sum]
end
section
open Filter Finset
open scoped Topology
noncomputable def xaI (P:Finset ℕ) (z:ℝ):ℝ:=
  ∏ p∈P,(1 - z/(p:ℝ))
theorem xfB
    (hM:PI.xae) :
    ∃ C:ℝ,0≤C∧∀ X Y:ℝ,2≤X→ X≤Y→
      |(∑ p∈xaE Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,aa⟩ :=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2≤Y:=hX.trans hXY
  have h₁ : |xbs X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [xbs,xdv] using aa X hX
  have h₂ : |xbs Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [xbs,xdv] using aa Y hY
  rw [xgO (by linarith) hXY]
  calc
    _ = |(xbs Y - Real.log (Real.log Y) - M) -
        (xbs X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |xbs Y - Real.log (Real.log Y) - M| +
        |xbs X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
theorem xmP
    (hM:PI.xae) :
    ∃ C:ℝ,0≤C∧∀ (N:ℕ) (Y z:ℝ),2≤N→(N:ℝ)≤Y→
      0≤z→ z≤1→
      |Real.log (xaI (xaE Y N) z) +
        z*Real.log (Real.log Y/Real.log N)| ≤
        2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
  obtain ⟨C,hC,hinterval⟩ :=xfB hM
  refine ⟨C,hC,fun N Y z hN hNY hz hz1 => ?_⟩
  have bC:(2:ℝ)≤N:=by exact_mod_cast hN
  have bY:0 < Real.log N:=Real.log_pos (by linarith)
  have ca:0 < Real.log Y:=Real.log_pos (by linarith)
  have hP : ∀ p∈xaE Y (N:ℝ),p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hcut : ∀ p∈xaE Y (N:ℝ),N < p:=by
    intro p hp
    exact_mod_cast (mem_filter.mp hp).2
  have h₁:=xnb (xaE Y N) hP hz hz1
    (show N ≠ 0 by omega) hcut
  have h₂:=hinterval (N:ℝ) Y bC hNY
  have hlog:Real.log (Real.log Y/Real.log N) =
      Real.log (Real.log Y) - Real.log (Real.log N):=
    Real.log_div ca.ne' bY.ne'
  let S:=∑ p∈xaE Y (N:ℝ),1/(p:ℝ)
  change |Real.log (xaI (xaE Y N) z)+z*Real.log (Real.log Y/Real.log N)| ≤ _
  calc
    _ = |(Real.log (xaI (xaE Y N) z)+z*S) +
        z*(Real.log (Real.log Y/Real.log N) - S)|:=by congr 1; ring
    _ ≤ |Real.log (xaI (xaE Y N) z)+z*S| +
        |z*(Real.log (Real.log Y/Real.log N) - S)|:=abs_add_le _ _
    _≤2*z^2/(N:ℝ)+z*(C/Real.log Y+C/Real.log N):=by
      apply add_le_add h₁
      rw [abs_mul,abs_of_nonneg hz,abs_sub_comm,hlog]
      exact mul_le_mul_of_nonneg_left h₂ hz
theorem xmQ
    (hM:PI.xae)
    (N:ℕ→ℕ) (Y:ℕ→ℝ) (hN:Tendsto N atTop atTop)
    (hY:Tendsto Y atTop atTop) (hNY : ∀ᶠ B in atTop,(N B:ℝ)≤Y B)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xaI (xaE (Y B) (N B)) z *
      (Real.log (Y B)/Real.log (N B))^z) atTop (𝓝 1):=by
  obtain ⟨C,_,aa⟩ :=xmP hM
  have bC:Tendsto (fun B => (N B:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp hN
  have hlim:Tendsto (fun B => 2*z^2/(N B:ℝ) +
      z*(C/Real.log (Y B)+C/Real.log (N B))) atTop (𝓝 0):=by
    have h₁:=(tendsto_const_nhds:Tendsto (fun _:ℕ => 2*z^2) atTop (𝓝 (2*z^2))).div_atTop bC
    have h₂:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp hY)
    have h₃:=(tendsto_const_nhds:Tendsto (fun _:ℕ => C) atTop (𝓝 C)).div_atTop
      (Real.tendsto_log_atTop.comp bC)
    simpa using h₁.add ((h₂.add h₃).const_mul z)
  let E:=fun B => Real.log (xaI (xaE (Y B) (N B)) z) +
    z*Real.log (Real.log (Y B)/Real.log (N B))
  have hE:Tendsto E atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ hlim
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    simpa [E,Real.norm_eq_abs] using aa (N B) (Y B) z hNB hNYB hz hz1
  have hexp:=Real.continuous_exp.continuousAt.tendsto.comp hE
  have heq:(fun B => Real.exp (E B)) =ᶠ[atTop]
      (fun B => xaI (xaE (Y B) (N B)) z *
        (Real.log (Y B)/Real.log (N B))^z):=by
    filter_upwards [hN.eventually (eventually_ge_atTop 2),hNY] with B hNB hNYB
    have hN2:(2:ℝ)≤N B:=by exact_mod_cast hNB
    have bY:0 < Real.log (N B):=Real.log_pos (by linarith)
    have ca:0 < Real.log (Y B):=Real.log_pos (by linarith)
    have ae:0 < xaI (xaE (Y B) (N B)) z:=by
      apply prod_pos
      intro p hp
      have ad:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      have hp0:(0:ℝ) < p:=by exact_mod_cast ad.pos
      have hp2:(2:ℝ)≤p:=by exact_mod_cast ad.two_le
      have bU:z/(p:ℝ) < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    dsimp [E]
    rw [Real.exp_add,Real.exp_log ae,
      Real.rpow_def_of_pos (div_pos ca bY)]
    congr 1
    congr 1
    ring
  simpa using hexp.congr' heq
end
section
open Finset
noncomputable def xcl (P:Finset ℕ) (q:ℕ→ℝ) (S:Finset ℕ):ℝ:=
  (∏ p∈P,(1 - q p)) * ∏ p∈S,q p
theorem xpH {P S:Finset ℕ} (q:ℕ→ℝ) (hS:S ⊆ P) :
    xcl P q S=xac P q S * ∏ p∈S,(1 - q p):=by
  unfold xcl xac
  rw [← prod_sdiff hS (f:=fun p => 1 - q p)]
  ring
end
section
open Finset ArithmeticFunction
theorem xhh (S:Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    Squarefree (∏ p∈S,p):=by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)
  · exact fun p hp => (hS p hp).squarefree
theorem xfA (S:Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    cardFactors (∏ p∈S,p)=S.card:=by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have aL:=hS p (mem_insert_self p S)
      have bK : ∀ q∈S,q.Prime:=fun q hq => hS q (mem_insert_of_mem hq)
      rw [prod_insert hp,cardFactors_mul aL.ne_zero
        (prod_ne_zero_iff.mpr (fun q hq => (bK q hq).ne_zero)),
        cardFactors_apply_prime aL,ih bK,card_insert_of_notMem hp]
      omega
theorem xpG {P S E:Finset ℕ} (z:ℝ)
    (hP : ∀ p∈P,p.Prime) (hS:S ⊆ P) (hE:Disjoint S E) :
    xcl P (fun p => z/p) S =
      xaI P z*xbl E z (∏ p∈S,p)/(∏ p∈S,p:ℕ):=by
  have hSP : ∀ p∈S,p.Prime:=fun p hp => hP p (hS hp)
  have ci:xbl E z (∏ p∈S,p)=z^S.card:=by
    simp only [xbl,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hSP,
      hE,if_pos,xcj,xhh S hSP,
      xfA S hSP]
  rw [ci]
  simp only [xcl,xaI,prod_div_distrib,prod_const,Nat.cast_prod]
  ring
noncomputable def xeQ (P:Finset ℕ) (z:ℝ) (n:ℕ):ℝ:=
  ∑ S∈P.powerset,if (∏ p∈S,p)=n then
    xcl P (fun p => z/p) S else 0
theorem xhQ {P S:Finset ℕ} (z:ℝ)
    (hP : ∀ p∈P,p.Prime) (hS:S ⊆ P) :
    xeQ P z (∏ p∈S,p)=xcl P (fun p => z/p) S:=by
  classical
  unfold xeQ
  rw [sum_eq_single S]
  · simp
  · intro T hT hTS
    have hne:(∏ p∈T,p) ≠ ∏ p∈S,p:=
      fun heq => hTS (xeL hP (mem_powerset.mp hT) hS heq)
    simp [hne]
  · intro hn
    exact False.elim (hn (mem_powerset.mpr hS))
theorem xpE {P:Finset ℕ} (z:ℝ) (n:ℕ)
    (hn:n ∉ P.powerset.image (fun S => ∏ p∈S,p)) :
    xeQ P z n=0:=by
  classical
  apply sum_eq_zero
  intro S hS
  have hne:(∏ p∈S,p) ≠ n:=fun heq => hn (mem_image.mpr ⟨S,hS,heq⟩)
  simp [hne]
theorem xpF {U:ℝ} {N n:ℕ}
    (hnU:(n:ℝ)≤U) (z:ℝ) :
    xeQ (xaE U N) z n =
      xaI (xaE U N) z*xbl (Nat.primesLE N) z n/n:=by
  classical
  let P:=xaE U N
  have hP : ∀ p∈P,p.Prime:=fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  by_cases hn:n∈P.powerset.image (fun S => ∏ p∈S,p)
  · obtain ⟨S,hSP,hSn⟩ :=mem_image.mp hn
    have hS:S ⊆ P:=mem_powerset.mp hSP
    have hd:Disjoint S (Nat.primesLE N):=by
      apply disjoint_left.mpr
      intro p hp ag
      have hgt:(N:ℝ) < p:=(mem_filter.mp (hS hp)).2
      have hle:p≤N:=(Nat.mem_primesLE.mp ag).1
      exact (not_lt_of_ge (by exact_mod_cast hle)) hgt
    rw [← hSn,xhQ z hP hS]
    exact xpG z hP hS hd
  · rw [xpE z n hn]
    by_cases hd:Disjoint n.primeFactors (Nat.primesLE N)
    · by_cases hsq:Squarefree n
      · have hsub:n.primeFactors ⊆ P:=by
          intro p hp
          have aL:=Nat.prime_of_mem_primeFactors hp
          have hpn:p≤n:=Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)
          have hpU:(p:ℝ)≤U:=(by exact_mod_cast hpn:(p:ℝ)≤n).trans hnU
          have hpN:N < p:=by
            by_contra hnot
            exact disjoint_left.mp hd hp (Nat.mem_primesLE.mpr ⟨by omega,aL⟩)
          exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpU,aL⟩,by exact_mod_cast hpN⟩
        exact False.elim (hn (mem_image.mpr ⟨n.primeFactors,mem_powerset.mpr hsub,
          Nat.prod_primeFactors_of_squarefree hsq⟩))
      · simp [xbl,hd,xcj,hsq]
    · simp [xbl,hd]
end
section
open Filter Finset
open scoped Topology
noncomputable def xbK (z:ℝ) (p:ℕ):ℝ:=
  (1+z/(p:ℝ))*(1 - 1/(p:ℝ))^z
noncomputable def xci (z:ℝ) (n:ℕ):ℝ:=
  if n.Prime then xbK z n else 1
theorem xmg {x:ℝ} (hx:0≤x) (cD:x≤1/2) :
    |Real.log (1+x) - x| ≤ 2*x^2:=by
  have h:=Real.abs_log_sub_add_sum_range_le
    (show |-x| < 1 by rw [abs_neg,abs_of_nonneg hx]; linarith) 1
  have aw : |Real.log (1+x) - x| ≤ x^2/(1 - x):=by
    simpa [abs_neg,abs_of_nonneg hx,sub_neg_eq_add,sub_eq_add_neg,add_comm] using h
  apply aw.trans
  apply (div_le_iff₀ (show 0 < 1 - x by linarith)).mpr
  nlinarith [mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem xoQ {z:ℝ} (hz:0≤z) {p:ℕ} (hp:p.Prime) :
    0 < xbK z p:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  apply mul_pos
  · have h:=div_nonneg hz hp0.le
    linarith
  · apply Real.rpow_pos_of_pos
    have h:=(div_lt_one hp0).mpr hp1
    linarith
theorem xoP {z:ℝ} (hz:0≤z) (hz1:z≤1)
    {p:ℕ} (hp:p.Prime) :
    |Real.log (xbK z p)| ≤ 4/(p:ℝ)^2:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
  have hp1:(1:ℝ) < p:=by exact_mod_cast hp.one_lt
  have hp2:(2:ℝ)≤p:=by exact_mod_cast hp.two_le
  have hsub:0 < 1 - 1/(p:ℝ):=by
    have h:=(div_lt_one hp0).mpr hp1
    linarith
  have hadd:0 < 1+z/(p:ℝ):=by positivity
  have bU:z/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have hrec:1/(p:ℝ)≤1/2:=(div_le_iff₀ hp0).mpr (by linarith)
  have h₁:=xmg (div_nonneg hz hp0.le) bU
  have h₂:=xfx (by positivity:(0:ℝ)≤1/p) hrec
  have heq:Real.log (xbK z p) =
      (Real.log (1+z/(p:ℝ)) - z/p)+z *
        (Real.log (1 - 1/(p:ℝ))+1/p):=by
    rw [xbK,Real.log_mul hadd.ne' (Real.rpow_pos_of_pos hsub z).ne',
      Real.log_rpow hsub]
    ring
  rw [heq]
  calc
    _ ≤ |Real.log (1+z/(p:ℝ)) - z/p| +
        |z*(Real.log (1 - 1/(p:ℝ))+1/p)|:=abs_add_le _ _
    _≤2*(z/(p:ℝ))^2+z*(2*(1/(p:ℝ))^2):=by
      rw [abs_mul,abs_of_nonneg hz]
      exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hz)
    _≤4/(p:ℝ)^2:=by
      have hzsq:z^2≤1:=by nlinarith
      field_simp
      nlinarith
theorem xha {z:ℝ} (hz:0≤z) (n:ℕ) :
    0 < xci z n:=by
  by_cases hn:n.Prime
  · simpa only [xci,if_pos hn] using xoQ hz hn
  · simp [xci,hn]
theorem xgZ {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Summable (fun n => Real.log (xci z n)):=by
  have hsum:=(Real.summable_one_div_nat_pow.mpr (by norm_num:1 < (2:ℕ))).mul_left 4
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsum
  intro n
  rw [Real.norm_eq_abs]
  by_cases hn:n.Prime
  · simpa only [xci,if_pos hn,mul_one_div] using xoP hz hz1 hn
  · simp [xci,hn]
theorem xmM {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Multipliable (xci z):=
  Real.multipliable_of_summable_log (xha hz) (xgZ hz hz1)
theorem xoT {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    0 < ∏' n:ℕ,xci z n:=by
  rw [← Real.rexp_tsum_eq_tprod (xha hz) (xgZ hz hz1)]
  exact Real.exp_pos _
theorem xhE (z:ℝ) :
    (∏' n:ℕ,xci z n) =
      ∏' p : {p:ℕ // p.Prime},xbK z p:=by
  calc
    _ = ∏' n:ℕ,({p:ℕ | p.Prime}.mulIndicator (xbK z)) n:=by
      apply tprod_congr
      intro n
      by_cases hn:n.Prime <;> simp [xci,Set.mulIndicator,hn]
    _ = _:=(tprod_subtype {p:ℕ | p.Prime} (xbK z)).symm
theorem xoR (z:ℝ) (N:ℕ) :
    (∏ n∈range (N+1),xci z n) =
      ∏ p∈Nat.primesLE N,xbK z p:=by
  have hset:(range (N+1)).filter Nat.Prime=Nat.primesLE N:=by
    ext p
    simp only [mem_filter,mem_range,Nat.mem_primesLE]
    constructor
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hpN,hp⟩
      exact ⟨by omega,hp⟩
  simp only [xci]
  rw [← prod_filter,hset]
theorem xoS {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun N => ∏ p∈Nat.primesLE N,xbK z p)
      atTop (𝓝 (∏' p : {p:ℕ // p.Prime},xbK z p)):=by
  have h:=(xmM hz hz1).tendsto_prod_tprod_nat.comp
    (tendsto_add_atTop_nat 1)
  simpa only [Function.comp_def,xoR,xhE] using h
end
section
open Finset
noncomputable def xbg (E:Finset ℕ) (z s:ℝ) (n:ℕ):ℝ:=
  xbb E z n/(n:ℝ)^s
@[simp] theorem xoK (E:Finset ℕ) (z s:ℝ) :
    xbg E z s 1=1:=by
  simp [xbg]
theorem xoJ (E:Finset ℕ) (z s:ℝ) {m n:ℕ}
    (hmn:m.Coprime n) :
    xbg E z s (m*n) =
      xbg E z s m*xbg E z s n:=by
  simp only [xbg,(xoC E z).map_mul_of_coprime hmn,
    Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
  ring
theorem xhB (E:Finset ℕ) (z s:ℝ) {p:ℕ}
    (hp:p.Prime) (k:ℕ) :
    xbg E z s (p^k) =
      (if p∈E then -z/(p:ℝ)^s else 0)^k:=by
  by_cases hk:k=0
  · simp [hk]
  simp only [xbg,xoF E z hp hk,Nat.cast_pow,
    ← Real.rpow_natCast_mul (Nat.cast_nonneg p),mul_comm (k:ℝ) s,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  split_ifs <;> simp [div_pow,hk]
theorem xhC (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) {p:ℕ} (hp:p.Prime) :
    ‖(if p∈E then -z/(p:ℝ)^s else 0)‖ < 1:=by
  by_cases hpE:p∈E
  · have hp1:(1:ℝ)≤p:=by exact_mod_cast hp.one_lt.le
    have hp0:(0:ℝ) < p:=by exact_mod_cast hp.pos
    have hpow:(1:ℝ)≤(p:ℝ)^s:=Real.one_le_rpow hp1 hs
    simp only [hpE,if_pos,Real.norm_eq_abs,abs_div,abs_neg,
      abs_of_pos (Real.rpow_pos_of_pos hp0 s)]
    exact (div_lt_one (Real.rpow_pos_of_pos hp0 s)).mpr (hz.trans_le hpow)
  · simp [hpE]
theorem xoL (E:Finset ℕ) (z s:ℝ) :
    Function.support (xbg E z s) ⊆ Nat.factoredNumbers E:=by
  intro n hn
  rw [Function.mem_support] at hn
  rw [Nat.mem_factoredNumbers_iff_primeFactors_subset]
  have hn0:n ≠ 0:=by
    intro h
    subst n
    simp [xbg] at hn
  refine ⟨hn0,?_⟩
  by_contra h
  simp [xbg,xbb,hn0,h] at hn
theorem xhz (E:Finset ℕ) {z s:ℝ}
    (hz : |z| < 1) (hs:0≤ s) :
    Summable (fun n => ‖xbg E z s n‖)∧
      HasSum (xbg E z s)
        (∏ p∈E with p.Prime,(1+z/(p:ℝ)^s)⁻¹):=by
  have ao : ∀ {p:ℕ},p.Prime→
      Summable (fun k => ‖xbg E z s (p^k)‖):=by
    intro p hp
    simp_rw [xhB E z s hp]
    exact summable_norm_geometric_of_norm_lt_one
      (xhC E hz hs hp)
  obtain ⟨aF,hsum⟩ :=
    EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
      (xoK E z s) (xoJ E z s) ao E
  have bw:=xoL E z s
  have cI:Function.support (fun n => ‖xbg E z s n‖) ⊆
      Nat.factoredNumbers E:=by
    intro n hn
    apply bw
    simpa only [Function.mem_support,norm_ne_zero_iff] using hn
  refine ⟨((hasSum_subtype_iff_of_support_subset cI).mp aF.hasSum).summable,?_⟩
  apply (hasSum_subtype_iff_of_support_subset bw).mp
  convert! hsum using 1
  apply prod_congr rfl
  intro p hp
  obtain ⟨_,ad⟩ :=mem_filter.mp hp
  simp_rw [xhB E z s ad]
  rw [(hasSum_geometric_of_norm_lt_one
    (xhC E hz hs ad)).tsum_eq]
  simp [mem_of_mem_filter p hp,sub_eq_add_neg,neg_div]
theorem xoH (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    HasSum (fun n => xbb E z n/(n:ℝ))
      (∏ p∈E with p.Prime,(1+z/(p:ℝ))⁻¹):=by
  have h:=(xhz E hz (by norm_num:(0:ℝ)≤1)).2
  have hf:xbg E z 1=fun n => xbb E z n/(n:ℝ):=by
    funext n
    simp [xbg]
  rw [hf] at h
  simpa using h
theorem xoI (E:Finset ℕ) {z:ℝ} (hz:0≤z)
    (s:ℝ) (n:ℕ) :
    |xbg E z s n| = xbg E (-z) s n:=by
  simp only [xbg,abs_div,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s),
    xbb,ArithmeticFunction.coe_mk]
  split_ifs <;> simp [abs_pow,abs_neg,abs_of_nonneg hz]
theorem xhy (E:Finset ℕ) {z s:ℝ}
    (hz:0≤z) (hz1:z < 1) (hs:0≤ s) :
    HasSum (fun n => |xbb E z n| / (n:ℝ)^s)
      (∏ p∈E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹):=by
  have hz' : |-z| < 1:=by simpa [abs_of_nonneg hz] using hz1
  have h:=(xhz E hz' hs).2
  have hf:xbg E (-z) s =
      fun n => |xbb E z n| / (n:ℝ)^s:=by
    funext n
    rw [← xoI E hz]
    simp [xbg,abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) s)]
  rw [hf] at h
  simpa [neg_div,sub_eq_add_neg] using h
theorem xoB (E S:Finset ℕ) {z s:ℝ}
    (hz:0≤z) (an:z≤1/2) (hs:0≤ s) :
    (∑ n∈S,|xbb E z n| / (n:ℝ)^s) ≤
      Real.exp (2*z * ∑ p∈E with p.Prime,1/(p:ℝ)^s):=by
  have hsum:=xhy E hz (by linarith) hs
  calc
    _ ≤ ∏ p∈E with p.Prime,(1 - z/(p:ℝ)^s)⁻¹:=by
      rw [← hsum.tsum_eq]
      exact hsum.summable.sum_le_tsum S (fun n _ =>
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) s))
    _≤Real.exp (2 * ∑ p∈E with p.Prime,z/(p:ℝ)^s):=by
      apply xfu
      intro p hp
      have hp1:(1:ℝ)≤p:=by exact_mod_cast (mem_filter.mp hp).2.one_lt.le
      have hpow:=Real.one_le_rpow hp1 hs
      refine ⟨div_nonneg hz (by positivity),?_⟩
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
    _ = _:=by
      congr 1
      simp only [div_eq_mul_inv,one_mul,← mul_sum]
      ring
end
section
open Filter Asymptotics
open scoped Topology
def xab (B:ℕ):ℕ:=B^1000
noncomputable def xbn (B:ℕ):ℝ:=Real.exp (4*(B:ℝ))
noncomputable def xaB (B:ℕ):ℝ:=
  (B:ℝ)/(1000*Real.log B)
noncomputable def xaa (B:ℕ):Finset ℕ:=
  xaE (xbn B) (xab B)
theorem xbQ:Tendsto xab atTop atTop:=
  tendsto_pow_atTop (by norm_num:(1000:ℕ) ≠ 0)
theorem xiw:Tendsto xbn atTop atTop:=
  Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num:(0:ℝ) < 4))
theorem xir :
    ∀ᶠ B in atTop,(xab B:ℝ)≤xbn B:=by
  have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by norm_num:(0:ℝ) < 4)).def
    (by norm_num:(0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
  have hpow:(0:ℝ)≤(B:ℝ)^1000:=pow_nonneg (Nat.cast_nonneg B) _
  simpa only [Real.norm_eq_abs,abs_of_nonneg hpow,
    abs_of_pos (Real.exp_pos _),one_mul,xab,xbn,
    Nat.cast_pow] using hB
theorem xdo {B:ℕ} (hB:1 < B):0 < xaB B:=by
  have aN:(1:ℝ) < B:=by exact_mod_cast hB
  exact div_pos (by linarith) (mul_pos (by norm_num) (Real.log_pos aN))
theorem xgd:Tendsto xaB atTop atTop:=by
  have hlim:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝 0):=by
    simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 1000
  have hpos : ∀ᶠ B:ℕ in atTop,0 < 1000*(Real.log B/(B:ℝ)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    have aN:(1:ℝ) < B:=by exact_mod_cast hB
    exact mul_pos (by norm_num) (div_pos (Real.log_pos aN) (by linarith))
  have hgt:Tendsto (fun B:ℕ => 1000*(Real.log B/(B:ℝ)))
      atTop (𝓝[>] 0):=tendsto_nhdsWithin_iff.mpr ⟨hlim,hpos⟩
  convert! hgt.inv_tendsto_nhdsGT_zero using 1
  ext B
  simp only [xaB,Pi.inv_apply,mul_inv_rev,inv_div]
  ring
theorem xiy (B:ℕ) :
    Real.log (xbn B)/Real.log (xab B) =
      4*xaB B:=by
  simp only [xbn,Real.log_exp,xab,Nat.cast_pow,
    Real.log_pow,xaB]
  ring
theorem xes
    (hM:PI.xae)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xaI (xaa B) z *
      xaB B^z) atTop (𝓝 ((4:ℝ)^(-z))):=by
  have h:=xmQ hM xab xbn
    xbQ xiw xir hz hz1
  simp_rw [xiy] at h
  have hdiv:=h.div_const ((4:ℝ)^z)
  have heq:(fun B => xaI (xaE (xbn B)
      (xab B)) z*(4*xaB B)^z/(4:ℝ)^z)
      =ᶠ[atTop] (fun B => xaI (xaa B) z*xaB B^z):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    rw [Real.mul_rpow (by norm_num:(0:ℝ)≤4) (xdo hB).le]
    change _=xaI (xaE (xbn B) (xab B)) z*_
    have eI:(4:ℝ)^z ≠ 0:=(Real.rpow_pos_of_pos (by norm_num) z).ne'
    field_simp
  simpa [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] using hdiv.congr' heq
end
section
open Filter Finset
open scoped Topology
theorem xnZ {p P:ℝ} (hp:0 < p) (hpP:p≤P)
    (hlog:0 < Real.log P) :
    1/p^(1 - 1/Real.log P)≤Real.exp 1/p:=by
  have hpow:p^(1/Real.log P)≤Real.exp 1:=by
    rw [Real.rpow_def_of_pos hp]
    apply Real.exp_le_exp.mpr
    have hle:Real.log p≤Real.log P:=Real.log_le_log hp hpP
    simpa only [mul_one_div] using (div_le_one hlog).mpr hle
  rw [Real.rpow_sub hp,Real.rpow_one]
  simpa only [one_div_div] using div_le_div_of_nonneg_right hpow hp.le
theorem xnY (P:ℕ) (hlog:0 < Real.log P) :
    (∑ p∈Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)) ≤
      Real.exp 1*xbs P:=by
  simp only [xbs,Nat.floor_natCast,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpP,ad⟩ :=Nat.mem_primesLE.mp hp
  simpa only [mul_one_div] using xnZ
    (by exact_mod_cast ad.pos) (by exact_mod_cast hpP) hlog
theorem xoG
    (hM:PI.xae) :
    ∃ A:ℝ,0 < A∧∀ (P:ℕ) (S:Finset ℕ) (z:ℝ),
      2≤P→1≤Real.log P→0≤z→ z≤1/2→
      (∑ n∈S,|xbb (Nat.primesLE P) z n| /
        (n:ℝ)^(1 - 1/Real.log P)) ≤
        A*(Real.log P)^(Real.exp 1):=by
  obtain ⟨M,C,hC,aa⟩ :=hM
  refine ⟨Real.exp (Real.exp 1*(|M| + C)),Real.exp_pos _,?_⟩
  intro P S z hP hlog hz an
  have ba:0 < Real.log P:=by linarith
  have cj:0≤1 - 1/Real.log P:=by
    have h:=(div_le_one ba).mpr hlog
    linarith
  have bN:xbs P≤Real.log (Real.log P) + |M| + C:=by
    have h:=(abs_le.mp (aa P (by exact_mod_cast hP))).2
    have ex:C/Real.log P≤C:=(div_le_iff₀ ba).mpr (by nlinarith)
    have eA:=le_abs_self M
    simp only [← xdv] at h
    change xbs P - Real.log (Real.log P) - M≤C/Real.log P at h
    linarith
  have ad:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  calc
    _≤Real.exp (2*z * ∑ p∈Nat.primesLE P,
        1/(p:ℝ)^(1 - 1/Real.log P)):=by
      simpa only [ad] using xoB
        (Nat.primesLE P) S hz an cj
    _≤Real.exp (∑ p∈Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P)):=by
      apply Real.exp_le_exp.mpr
      have hsum:0 ≤ ∑ p∈Nat.primesLE P,1/(p:ℝ)^(1 - 1/Real.log P):=
        sum_nonneg (fun p _ => by positivity)
      nlinarith
    _≤Real.exp (Real.exp 1*xbs P):=
      Real.exp_le_exp.mpr (xnY P ba)
    _≤Real.exp (Real.exp 1*(Real.log (Real.log P) + |M| + C)):=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left bN (Real.exp_pos _).le)
    _ = _:=by
      rw [show Real.exp 1*(Real.log (Real.log P) + |M| + C) =
        Real.exp 1*(|M| + C)+Real.log (Real.log P)*Real.exp 1 by ring,
        Real.exp_add,← Real.rpow_def_of_pos ba]
theorem xmh (k:ℕ) {v ε:ℝ} (hv:1≤v) (hε:0 < ε) :
    (Real.log v)^k≤((k.factorial:ℝ)/ε^k)*v^ε:=by
  have hv0:0 < v:=lt_of_lt_of_le zero_lt_one hv
  have dl:(0:ℝ) < k.factorial:=by exact_mod_cast k.factorial_pos
  have h:=(div_le_iff₀ dl).mp
    (Real.pow_div_factorial_le_exp (ε*Real.log v) (mul_nonneg hε.le (Real.log_nonneg hv)) k)
  have hexp:Real.exp (ε*Real.log v)=v^ε:=by
    rw [Real.rpow_def_of_pos hv0,mul_comm]
  rw [mul_pow,hexp] at h
  calc
    (Real.log v)^k≤(v^ε*(k.factorial:ℝ))/ε^k:=
      (le_div_iff₀ (pow_pos hε k)).mpr (by nlinarith [h])
    _ = _:=by ring
theorem xhA (E S:Finset ℕ) (k:ℕ)
    (z:ℝ) {ε:ℝ} (hε:0 < ε) :
    (∑ n∈S,|xbb E z n| / (n:ℝ)*(Real.log n)^k) ≤
      ((k.factorial:ℝ)/ε^k) *
        ∑ n∈S,|xbb E z n| / (n:ℝ)^(1 - ε):=by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  by_cases hn0:n=0
  · simp [hn0]
  have bJ:(0:ℝ) < n:=by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hn1:(1:ℝ)≤n:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  calc
    _≤(|xbb E z n| / (n:ℝ)) *
        (((k.factorial:ℝ)/ε^k)*(n:ℝ)^ε):=
      mul_le_mul_of_nonneg_left (xmh k hn1 hε) (by positivity)
    _ = _:=by
      rw [Real.rpow_sub bJ,Real.rpow_one]
      field_simp
theorem xoD
    (hM:PI.xae) :
    ∃ A:ℝ,0 < A∧∀ (P:ℕ) (S:Finset ℕ) (z:ℝ) (k:ℕ),
      2≤P→1≤Real.log P→0≤z→ z≤1/2→
      (∑ n∈S,|xbb (Nat.primesLE P) z n| / (n:ℝ) *
        (Real.log n)^k) ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,aa⟩ :=xoG hM
  refine ⟨A,hA,fun P S z k hP hlog hz an => ?_⟩
  have ba:0 < Real.log P:=by linarith
  calc
    _≤((k.factorial:ℝ)/(1/Real.log P)^k) *
        ∑ n∈S,|xbb (Nat.primesLE P) z n| /
          (n:ℝ)^(1 - 1/Real.log P):=
      xhA _ _ k z (by positivity)
    _≤((k.factorial:ℝ)/(1/Real.log P)^k) *
        (A*(Real.log P)^(Real.exp 1)):=
      mul_le_mul_of_nonneg_left (aa P S z hP hlog hz an) (by positivity)
    _ = _:=by
      rw [Real.rpow_add ba,Real.rpow_natCast]
      simp only [one_div,inv_pow,div_inv_eq_mul]
      ring
end
section
open Finset
noncomputable def xds (E:Finset ℕ) (z:ℝ) (k n:ℕ):ℝ:=
  xbb E z n/(n:ℝ)*(Real.log n)^k
noncomputable def xdK (E:Finset ℕ) (z:ℝ) (k:ℕ):ℝ:=
  ∑' n,xds E z k n
theorem xgw (E:Finset ℕ) (z:ℝ) (k n:ℕ) :
    ‖xds E z k n‖ =
      |xbb E z n| / (n:ℝ)*(Real.log n)^k:=by
  rw [xds,Real.norm_eq_abs,abs_mul,abs_div,
    abs_of_nonneg (Nat.cast_nonneg n:(0:ℝ)≤n),
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg n) k)]
theorem xkm (E:Finset ℕ) {z:ℝ}
    (hz:0≤z) (hz1:z < 1) (k:ℕ) :
    Summable (fun n => ‖xds E z k n‖):=by
  have aw:=(xhy E hz hz1 (by norm_num:(0:ℝ)≤1/2)).summable
  have hdom:Summable (fun n => ((k.factorial:ℝ)/(1/2:ℝ)^k) *
      (|xbb E z n| / (n:ℝ)^(1 - (1/2:ℝ)))):=by
    simpa only [show (1:ℝ) - 1/2=1/2 by norm_num] using
      aw.mul_left ((k.factorial:ℝ)/(1/2:ℝ)^k)
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hdom
  intro n
  rw [xgw]
  simpa using xhA E {n} k z (by norm_num:(0:ℝ) < 1/2)
theorem xkl (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xdK E z 0 =
      ∏ p∈E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simpa [xdK,xds] using
    (xoH E hz).tsum_eq
theorem xkk
    (hM:PI.xae) :
    ∃ A:ℝ,0 < A∧∀ (P:ℕ) (z:ℝ) (k:ℕ),
      2≤P→1≤Real.log P→0≤z→ z≤1/2→
      |xdK (Nat.primesLE P) z k| ≤
        A*(k.factorial:ℝ)*(Real.log P)^(Real.exp 1+k):=by
  obtain ⟨A,hA,aa⟩ :=xoD hM
  refine ⟨A,hA,fun P z k hP hlog hz an => ?_⟩
  have hsum:=xkm (Nat.primesLE P) hz (by linarith) k
  have aF:=hsum.tsum_le_of_sum_le (fun S => by
    simpa only [xgw] using aa P S z k hP hlog hz an)
  calc
    _ = ‖∑' n,xds (Nat.primesLE P) z k n‖:=by
      rw [Real.norm_eq_abs,xdK]
    _ ≤ ∑' n,‖xds (Nat.primesLE P) z k n‖:=norm_tsum_le_tsum_norm hsum
    _ ≤ _:=aF
end
section
open Finset Set
noncomputable def xdW (a:ℝ) (k:ℕ):ℝ:=
  (k.factorial:ℝ)⁻¹ *
    iteratedDerivWithin k (fun t:ℝ => (1 - t)^a) (Icc 0 (1/2)) 0
@[simp] theorem shiftCoeffZero (a:ℝ):xdW a 0=1:=by simp [xdW]
end
section
open Finset
noncomputable def xdx (c:ℕ→ℝ) (E:Finset ℕ) (z:ℝ) (ν:ℕ):ℝ:=
  ∑ j∈range (ν+1),c j*xdW (z - 1 - j) (ν - j) *
    xdK E z (ν - j)
theorem xnF (c:ℕ→ℝ) (E:Finset ℕ) {z:ℝ} (hz : |z| < 1) :
    xdx c E z 0=c 0 *
      ∏ p∈E with p.Prime,(1+z/(p:ℝ))⁻¹:=by
  simp [xdx,xkl E hz]
theorem xnE
    (hM:PI.xae) (c:ℕ→ℝ)
    {z:ℝ} (hz:0≤z) (an:z≤1/2) (ν:ℕ) :
    ∃ C:ℝ,0≤C∧∀ P:ℕ,2≤P→1≤Real.log P→
      |xdx c (Nat.primesLE P) z ν| ≤
        C*(Real.log P)^(Real.exp 1+ν):=by
  obtain ⟨A,hA,hmom⟩ :=xkk hM
  let C:=∑ j∈range (ν+1),
    |c j*xdW (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)
  have hC:0≤C:=sum_nonneg (fun _ _ => by positivity)
  refine ⟨C,hC,fun P hP hlog => ?_⟩
  unfold xdx
  calc
    _ ≤ ∑ j∈range (ν+1),
        |c j*xdW (z - 1 - j) (ν - j) *
          xdK (Nat.primesLE P) z (ν - j)|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈range (ν+1),
        (|c j*xdW (z - 1 - j) (ν - j)| * A*((ν - j).factorial:ℝ)) *
          (Real.log P)^(Real.exp 1+ν):=by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      have hpow:(Real.log P)^(Real.exp 1+(ν - j:ℕ)) ≤
          (Real.log P)^(Real.exp 1+ν):=by
        apply Real.rpow_le_rpow_of_exponent_le hlog
        have hsub:((ν - j:ℕ):ℝ) ≤ ν:=by exact_mod_cast Nat.sub_le ν j
        linarith
      calc
        _ ≤ |c j*xdW (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+(ν - j:ℕ))):=
          mul_le_mul_of_nonneg_left (hmom P z (ν - j) hP hlog hz an) (abs_nonneg _)
        _ ≤ |c j*xdW (z - 1 - j) (ν - j)| *
            (A*((ν - j).factorial:ℝ)*(Real.log P)^(Real.exp 1+ν)):=by
          gcongr
        _ = _:=by ring
    _ = _:=by rw [← sum_mul]
end
section
open Filter Finset
open scoped Topology
noncomputable def xeM (z:ℝ) (P:ℕ):ℝ:=
  xaN z * ∏ p∈Nat.primesLE P,(1+z/(p:ℝ))⁻¹
theorem xnH {z:ℝ} (hz:0≤z) (P:ℕ) :
    xeM z P*(Real.log P)^z =
      (xaN z / ∏ p∈Nat.primesLE P,xbK z p) *
        (Real.log P * ∏ p∈Nat.primesLE P,(1 - 1/(p:ℝ)))^z:=by
  let S:=Nat.primesLE P
  have ao (p:ℕ) (hp:p∈S):0 < 1 - 1/(p:ℝ):=by
    have ad:=(Nat.mem_primesLE.mp hp).2
    have hp0:(0:ℝ) < p:=by exact_mod_cast ad.pos
    have hp1:(1:ℝ) < p:=by exact_mod_cast ad.one_lt
    have hh:=(div_lt_one hp0).mpr hp1
    linarith
  have hU:0 < ∏ p∈S,(1 - 1/(p:ℝ)):=prod_pos ao
  have hA:0 < ∏ p∈S,(1+z/(p:ℝ)):=by
    apply prod_pos
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    have hh:=div_nonneg hz hp0.le
    linarith
  have hF:(∏ p∈S,xbK z p) =
      (∏ p∈S,(1+z/(p:ℝ)))*(∏ p∈S,(1 - 1/(p:ℝ)))^z:=by
    simp only [xbK,prod_mul_distrib]
    rw [Real.finsetProd_rpow S _ (fun p hp => (ao p hp).le)]
  change (xaN z * ∏ p∈S,(1+z/(p:ℝ))⁻¹) *
    (Real.log P)^z=(xaN z / ∏ p∈S,xbK z p) *
      (Real.log P * ∏ p∈S,(1 - 1/(p:ℝ)))^z
  rw [hF,Real.mul_rpow (Real.log_natCast_nonneg P) hU.le,prod_inv_distrib]
  have hUz:=(Real.rpow_pos_of_pos hU z).ne'
  field_simp [hA.ne',hUz]
theorem xnI
    (hM:PI.xaM) {z:ℝ}
    (hz:0 < z) (hz1:z≤1) :
    Tendsto (fun P => xeM z P*(Real.log P)^z) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)):=by
  let G:=∏' p : {p:ℕ // p.Prime},xbK z p
  have hG:0 < G:=by
    dsimp only [G]
    rw [← xhE]
    exact xoT hz.le hz1
  have ae:Tendsto (fun P:ℕ => Real.log P *
      ∏ p∈Nat.primesLE P,(1 - 1/(p:ℝ))) atTop
      (𝓝 (Real.exp (-Real.eulerMascheroniConstant))):=by
    simpa only [← xdv,Function.comp_def,Nat.floor_natCast] using
      hM.comp tendsto_natCast_atTop_atTop
  have h:=((tendsto_const_nhds:Tendsto (fun _:ℕ => xaN z) atTop
      (𝓝 (xaN z))).div
        (xoS hz.le hz1) hG.ne').mul
          (ae.rpow_const (Or.inr hz.le))
  have dc:xaN z/G *
      Real.exp (-Real.eulerMascheroniConstant)^z =
        Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z:=by
    change (G/Real.Gamma z)/G*_ = _
    rw [← Real.exp_mul]
    field_simp [hG.ne',(Real.Gamma_pos_of_pos hz).ne']
  rw [dc] at h
  exact h.congr' (Eventually.of_forall (fun P => (xnH hz.le P).symm))
end
section
open Filter Finset
open scoped Topology
noncomputable def xbm (c:ℕ→ℝ) (z:ℝ) (j B:ℕ):ℝ:=
  xaI (xaa B) z *
    xdx c (Nat.primesLE (xab B)) z j*(B:ℝ)^(z - j)
theorem xmN (E:Finset ℕ) (hE : ∀ p∈E,p.Prime)
    {z:ℝ} (hz:0≤z) (hz1:z≤1) :
    0≤xaI E z∧xaI E z≤1:=by
  have ao (p:ℕ) (hp:p∈E):0≤1 - z/(p:ℝ)∧1 - z/(p:ℝ)≤1:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hE p hp).pos
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hE p hp).one_le
    have hdiv:z/(p:ℝ)≤1:=(div_le_one hp0).mpr (hz1.trans hp1)
    constructor
    · linarith
    · linarith [div_nonneg hz hp0.le]
  exact ⟨prod_nonneg (fun p hp => (ao p hp).1),
    prod_le_one (fun p hp => (ao p hp).1) (fun p hp => (ao p hp).2)⟩
theorem xbA (B:ℕ) : ∀ p∈xaa B,p.Prime:=by
  intro p hp
  exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
theorem xnG (c:ℕ→ℝ) {z:ℝ}
    (hc:c 0=xaN z) (hz : |z| < 1) (P:ℕ) :
    xdx c (Nat.primesLE P) z 0=xeM z P:=by
  rw [xnF c _ hz,hc]
  have hp:(Nat.primesLE P).filter Nat.Prime=Nat.primesLE P:=
    filter_true_of_mem (fun p hp => (Nat.mem_primesLE.mp hp).2)
  simp only [xeM,hp]
theorem xdI {B:ℕ} (hB:1 < B) :
    xaB B*Real.log (xab B)=B:=by
  have aN:(1:ℝ) < B:=by exact_mod_cast hB
  have hlog:Real.log B ≠ 0:=(Real.log_pos aN).ne'
  simp only [xaB,xab,Nat.cast_pow,Real.log_pow]
  norm_num
  field_simp
theorem xhq
    (hM:PI.xae)
    (hMP:PI.xaM)
    (c:ℕ→ℝ) {z:ℝ} (hc:c 0=xaN z)
    (hz:0 < z) (hz1:z < 1) :
    Tendsto (fun B => xbm c z 0 B) atTop
      (𝓝 ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))):=by
  have dv:=(xnI hMP hz hz1.le).comp xbQ
  have h:=(xes hM hz.le hz1.le).mul dv
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hR:0≤xaB B:=(xdo hB).le
  have hlog:0≤Real.log (xab B):=Real.log_natCast_nonneg _
  have hpow:(xaB B)^z*(Real.log (xab B))^z=(B:ℝ)^z:=by
    rw [← Real.mul_rpow hR hlog,xdI hB]
  unfold xbm
  rw [Nat.cast_zero,sub_zero,
    xnG c hc (by rwa [abs_of_pos hz])]
  dsimp only [Function.comp_def]
  rw [mul_mul_mul_comm,hpow]
theorem xhp
    (hM:PI.xae)
    (c:ℕ→ℝ) {z:ℝ} (hz:0≤z) (an:z≤1/2) (j:ℕ) :
    Tendsto (fun B => xbm c z (j+1) B) atTop (𝓝 0):=by
  obtain ⟨C,hC,aa⟩ :=xnE hM c hz an (j+1)
  let a:ℝ:=(j+1:ℕ) - z
  let r:ℝ:=Real.exp 1+(j+1:ℕ)
  have ha:0 < a:=by dsimp [a]; push_cast; linarith [Nat.cast_nonneg j (α:=ℝ)]
  have cw:=((xgT r ha).const_mul
    (C*(1000:ℝ)^r)).comp tendsto_natCast_atTop_atTop
  simp only [mul_zero] at cw
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ cw
  have hP : ∀ᶠ B:ℕ in atTop,2≤xab B:=
    xbQ.eventually (eventually_ge_atTop 2)
  have bG : ∀ᶠ B:ℕ in atTop,1≤Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbQ)).eventually
      (eventually_ge_atTop 1)
  filter_upwards [hP,bG,eventually_gt_atTop 1] with B hp hlog hB
  have aN:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hQ:=xmN _ (xbA B) hz (by linarith:z≤1)
  have hb:=aa (xab B) hp hlog
  rw [Real.norm_eq_abs,xbm,abs_mul,abs_mul,
    abs_of_nonneg hQ.1,abs_of_pos (Real.rpow_pos_of_pos hB0 _)]
  calc
    _≤1*(C*(Real.log (xab B))^(Real.exp 1+(j+1:ℕ))) *
        (B:ℝ)^(z - (j+1:ℕ)):=by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hQ.2 hb (abs_nonneg _) (by norm_num)) (Real.rpow_nonneg hB0.le _)
    _=C*(1000:ℝ)^r*((Real.log B)^r/(B:ℝ)^a):=by
      have hcut:Real.log (xab B)=1000*Real.log B:=by
        simp only [xab,Nat.cast_pow,Real.log_pow]; norm_num
      rw [one_mul,hcut,Real.mul_rpow (by norm_num:(0:ℝ)≤1000) (Real.log_pos aN).le]
      have hexp:z - (j+1:ℕ) = -a:=by dsimp [a]; ring
      rw [hexp,Real.rpow_neg hB0.le]
      dsimp [r]
      ring
end
section
open Filter Finset
open scoped Topology
noncomputable def xfG (c:ℕ→ℝ) (E:Finset ℕ)
    (z:ℝ) (H:ℕ) (L:ℝ):ℝ:=
  ∑ j∈range (H+1),xdx c E z j *
    (L^(z - 1 - j)+(z - 1 - j)*L^(z - 2 - j))
noncomputable def xdz (c:ℕ→ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j∈range (H+1),xbm c z j B*s^(z - 1 - j)) +
    ∑ j∈range (H+1),
      (xbm c z j B/B*(z - 1 - j))*s^(z - 2 - j)
theorem xnS (c:ℕ→ℝ) (z:ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xdz c z H B s =
      B*xaI (xaa B) z *
        xfG c (Nat.primesLE (xab B)) z H (B*s):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  unfold xdz xfG
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro j _
  unfold xbm
  have aA:(B:ℝ)^(z - j)=B*(B:ℝ)^(z - 1 - j):=by
    rw [show z - (j:ℝ)=1+(z - 1 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  have aU:(B:ℝ)^(z - 1 - j)=B*(B:ℝ)^(z - 2 - j):=by
    rw [show z - 1 - (j:ℝ)=1+(z - 2 - j) by ring,Real.rpow_add hB0,Real.rpow_one]
  rw [Real.mul_rpow hB0.le hs.le,Real.mul_rpow hB0.le hs.le,aA]
  have hBn:(B:ℝ) ≠ 0:=hB0.ne'
  field_simp
  rw [aU]
  ring
theorem xnP {a δ c:ℝ} {u:ℕ→ℝ}
    (ha:a≤0) (hδ:0 < δ) (hu:Tendsto u atTop (𝓝 c)) :
    TendstoUniformlyOn (fun (B:ℕ) (s:ℝ) => u B*s^a)
      (fun s => c*s^a) atTop (Set.Ici δ):=by
  have aF:Tendsto (fun n:ℕ => |u n - c| * δ^a) atTop (𝓝 0):=by
    simpa using ((hu.sub_const c).abs.mul_const (δ^a))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ag:=aF.eventually (eventually_lt_nhds hε)
  filter_upwards [ag] with B hB
  intro s hs
  have hs0:0 < s:=hδ.trans_le hs
  have hp:=Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    dist (c*s^a) (u B*s^a) = |u B - c| * s^a:=by
      rw [Real.dist_eq,← sub_mul,abs_mul,abs_sub_comm,
        abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |u B - c| * δ^a:=mul_le_mul_of_nonneg_left hp (abs_nonneg _)
    _ < ε:=hB
theorem xez (S:Finset ℕ) (a c:ℕ→ℝ) (u:ℕ→ℕ→ℝ)
    {δ:ℝ} (hδ:0 < δ) (ha : ∀ j∈S,a j≤0)
    (hu : ∀ j∈S,Tendsto (fun B => u B j) atTop (𝓝 (c j))) :
    TendstoUniformlyOn (fun B s => ∑ j∈S,u B j*s^a j)
      (fun s => ∑ j∈S,c j*s^a j) atTop (Set.Ici δ):=by
  induction S using Finset.induction_on with
  | empty =>
      simpa using (tendsto_const_nhds:Tendsto (fun _:ℕ => (0:ℝ)) atTop (𝓝 0)).tendstoUniformlyOn_const (Set.Ici δ)
  | @insert i S hi ih =>
      have aA:=xnP (ha i (mem_insert_self i S)) hδ (hu i (mem_insert_self i S))
      have bK:=ih (fun j hj => ha j (mem_insert_of_mem hj))
        (fun j hj => hu j (mem_insert_of_mem hj))
      convert! aA.add bK using 1 <;> ext <;> simp [sum_insert hi]
theorem xnT
    (hM:PI.xae)
    (hMP:PI.xaM)
    (c:ℕ→ℝ) {z δ:ℝ} (hc:c 0=xaN z)
    (hz:0 < z) (an:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xdz c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z))*s^(z - 1))
      atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ→ℝ:=fun j => if j=0 then k else 0
  have aq (j:ℕ):Tendsto (fun B => xbm c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xhq hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xhp hM c hz.le an j
  have aA:=xez (range (H+1)) (fun j => z - 1 - j) b
    (fun B j => xbm c z j B) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => aq j)
  have aU:=xez (range (H+1)) (fun j => z - 2 - j) (fun _ => 0)
    (fun B j => xbm c z j B/B*(z - 1 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using ((aq j).div_atTop tendsto_natCast_atTop_atTop).mul_const (z - 1 - j))
  convert! aA.add aU using 1
  · funext s
    simp [b,k]
end
section
open Filter Finset
open scoped Topology
noncomputable def xfH (c:ℕ→ℝ) (z:ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  (∑ j∈range (H+1),(xbm c z j B*(z - 1 - j))*s^(z - 2 - j)) +
    ∑ j∈range (H+1),
      (xbm c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)
theorem xlP (c:ℕ→ℝ) (z:ℝ) (H B:ℕ)
    {s:ℝ} (hs:0 < s) :
    HasDerivAt (xdz c z H B) (xfH c z H B s) s:=by
  have aA : ∀ j∈range (H+1),
      HasDerivAt (fun t => xbm c z j B*t^(z - 1 - j))
        ((xbm c z j B*(z - 1 - j))*s^(z - 2 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 1 - j) (Or.inl hs.ne')).const_mul
      (xbm c z j B) using 1
    rw [show z - 1 - (j:ℝ) - 1=z - 2 - j by ring]
    ring
  have aU : ∀ j∈range (H+1),
      HasDerivAt (fun t => (xbm c z j B/B*(z - 1 - j))*t^(z - 2 - j))
        ((xbm c z j B/B*(z - 1 - j)*(z - 2 - j))*s^(z - 3 - j)) s:=by
    intro j _
    convert! (Real.hasDerivAt_rpow_const (p:=z - 2 - j) (Or.inl hs.ne')).const_mul
      (xbm c z j B/B*(z - 1 - j)) using 1
    rw [show z - 2 - (j:ℝ) - 1=z - 3 - j by ring]
    ring
  exact (HasDerivAt.fun_sum aA).add (HasDerivAt.fun_sum aU)
theorem xnQ
    (hM:PI.xae)
    (hMP:PI.xaM)
    (c:ℕ→ℝ) {z δ:ℝ} (hc:c 0=xaN z)
    (hz:0 < z) (an:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    TendstoUniformlyOn (fun B s => xfH c z H B s)
      (fun s => ((4:ℝ)^(-z) *
        (Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)) *
          (z - 1)*s^(z - 2)) atTop (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let b:ℕ→ℝ:=fun j => if j=0 then k else 0
  have aq (j:ℕ):Tendsto (fun B => xbm c z j B) atTop (𝓝 (b j)):=by
    cases j with
    | zero => exact xhq hM hMP c hc hz (by linarith)
    | succ j => simpa [b] using xhp hM c hz.le an j
  have aA:=xez (range (H+1)) (fun j => z - 2 - j)
    (fun j => b j*(z - 1 - j)) (fun B j => xbm c z j B*(z - 1 - j))
    hδ (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)])
    (fun j _ => (aq j).mul_const _)
  have aU:=xez (range (H+1)) (fun j => z - 3 - j) (fun _ => 0)
    (fun B j => xbm c z j B/B*(z - 1 - j)*(z - 2 - j)) hδ
    (fun j _ => by linarith [Nat.cast_nonneg j (α:=ℝ)]) (fun j _ => by
      simpa using (((aq j).div_atTop tendsto_natCast_atTop_atTop).mul_const
        (z - 1 - j)).mul_const (z - 2 - j))
  convert! aA.add aU using 1
  · funext s
    simp [b,k]
end
section
open scoped BigOperators
noncomputable def xcP (hit retained:Bool):ℝ:=
  if hit then xbw (1/2) retained else if retained then 0 else 1
theorem xlh (hit retained:Bool) :
    0≤xcP hit retained:=by
  cases hit <;> cases retained <;> norm_num [xcP,xbw]
theorem xli (hit:Bool) : ∑ retained,xcP hit retained=1:=by
  cases hit <;> norm_num [xcP,xbw,Fintype.sum_bool]
theorem xlg (q:ℝ) (b:Bool) :
    (∑ hit,xbw q hit*xcP hit b)=xbw (q/2) b:=by
  cases b <;> simp [xcP,xbw] <;> ring
noncomputable def xdp {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (x:ι→ Bool):ℝ:=xbC (fun i => xbw (q i)) x
noncomputable def xaZ {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι→ Bool):ℝ:=xbC (fun i => xcP (x i)) y
theorem xgA {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x y:ι→ Bool):0≤xaZ x y:=
  xfm _ (fun i => xlh (x i)) y
theorem xlk {ι:Type*} [Fintype ι] [DecidableEq ι]
    (x:ι→ Bool) : ∑ y,xaZ x y=1:=
  xfn _ (fun i => xli (x i))
theorem xiI {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) : ∑ x,xdp q x=1:=
  xfn _ (fun i => xiG (q i))
theorem xiH {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (hq : ∀ i,0≤q i∧q i≤1) (x:ι→ Bool) :
    0≤xdp q x:=
  xfm _ (fun i => xiF (hq i)) x
theorem xlj {ι:Type*} [Fintype ι] [DecidableEq ι]
    (q:ι→ℝ) (y:ι→ Bool) :
    (∑ x,xdp q x*xaZ x y) =
      xdp (fun i => q i/2) y:=by
  classical
  simp only [xdp,xaZ,xbC,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i hit => xbw (q i) hit *
    xcP hit (y i))]
  simp_rw [xlg]
noncomputable def xbE (Q:Finset ℕ) (y:Q→ Bool):ℕ:=
  ∏ p,if y p then p.val else 1
end
section
open scoped BigOperators
section
variable {C E A:Type*} [Fintype C] [Fintype E] [Fintype A] [DecidableEq A]
noncomputable def xeH (v:E→ℝ) (cell:E→ Option A) (a:A):ℝ:=
  ∑ e,if cell e=some a then v e else 0
omit [Fintype A] in
theorem xmu (v:E→ℝ) (cell:E→ Option A)
    (hv : ∀ e,0≤v e) (a:A):0≤xeH v cell a:=by
  apply Finset.sum_nonneg
  intro e _
  split_ifs <;> [exact hv e; exact le_rfl]
theorem xmv (v:E→ℝ) (cell:E→ Option A)
    (hv : ∀ e,0≤v e):(∑ a,xeH v cell a) ≤ ∑ e,v e:=by
  unfold xeH
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro e _
  cases h:cell e with
  | none => simpa [h] using hv e
  | some a => simp
end
end
section
open scoped BigOperators
noncomputable def xag (Q:Finset ℕ):(Q→ Bool)→ℝ:=
  xdp (fun p:Q => 1/(p.val:ℝ))
theorem xlA (Q:Finset ℕ) (hQ : ∀ p∈Q,p.Prime) (x:Q→ Bool) :
    0≤xag Q x:=by
  apply xiH
  intro p
  have hp:=hQ p.val p.property
  have cf:(0:ℝ) < p.val:=by exact_mod_cast hp.pos
  have dS:(1:ℝ)≤p.val:=by exact_mod_cast hp.one_le
  exact ⟨by positivity,(div_le_one cf).mpr dS⟩
end
section
open Finset
noncomputable def xcw (Q:Finset ℕ) (x:Q→ Bool):Finset ℕ:=
  Q.filter (fun p => if hp:p∈Q then x ⟨p,hp⟩= true else False)
@[simp] theorem xnU (Q:Finset ℕ) (x:Q→ Bool) (p:Q) :
    p.val∈xcw Q x↔x p=true:=by
  simp [xcw,p.property]
theorem xnV (Q:Finset ℕ) (x:Q→ Bool) :
    xcw Q x ⊆ Q:=filter_subset _ _
theorem xnA (Q:Finset ℕ) (x:Q→ Bool) :
    xbE Q x = ∏ p∈xcw Q x,p:=by
  have bo:Q.filter (fun p => p∈xcw Q x)=xcw Q x:=by
    ext p
    simp only [mem_filter,and_iff_right_iff_imp]
    exact fun h => xnV Q x h
  calc
    _ = ∏ p:Q,if p.val∈xcw Q x then p.val else 1:=by
      apply prod_congr rfl
      intro p _
      simp only [xnU]
    _ = ∏ p∈Q,if p∈xcw Q x then p else 1:=
      prod_coe_sort Q (fun p:ℕ => if p∈xcw Q x then p else 1)
    _ = _:=by rw [prod_ite,bo]; simp
end
section
open Finset
noncomputable def xoO {q:ℕ}
    (χ:DirichletCharacter ℂ q) (z Y:ℝ):ℂ:=
  ∑ n∈ Ioc 0 ⌊Y⌋₊,(xcj z n:ℂ)*χ (n:ZMod q)
namespace PI
def xqc:Prop:=
  ∀ z:ℝ,z=1/4∨z=1/2→
    ∀ C D:ℝ,0 < C→0≤D→∃ K:ℝ,0≤K∧
      ∀ Y:ℝ,3≤Y→∀ q:ℕ,∀ [NeZero q],
        (q:ℝ)≤(Real.log Y)^C→
        ∀ χ:DirichletCharacter ℂ q,χ ≠ 1→
          ‖xoO χ z Y‖ ≤ K*Y*(Real.log Y)^(-D)
end PI
end
section
open Finset
open Classical in
noncomputable def xmf {D:Type*} (B q:ℕ) (lower upper:D→ℝ)
    (n:ℕ):Option (D × (ZMod q)ˣ):=
  if hn:n.Coprime q then
    if hi : ∃ d,Real.log n/B∈Set.Ioc (lower d) (upper d) then
      some (hi.choose,ZMod.unitOfCoprime n hn)
    else none
  else none
end
section
open MeasureTheory
open scoped NNReal
noncomputable def xdZ (a b x:ℝ):ℝ:=
  (min b (max a x) - a)/(b - a)
theorem xiB {a b:ℝ} (hab:a < b) (x:ℝ) :
    0≤xdZ a b x∧xdZ a b x≤1:=by
  have hlo:a ≤ min b (max a x):=le_min hab.le (le_max_left _ _)
  have hhi:min b (max a x)≤b:=min_le_left _ _
  unfold xdZ
  constructor
  · exact div_nonneg (sub_nonneg.mpr hlo) (sub_pos.mpr hab).le
  · apply (div_le_one (sub_pos.mpr hab)).mpr
    linarith
end
section
open Finset
theorem xiK (P Q:Finset ℕ) (q:ℕ→ℝ) (s:ℝ) :
    (∑ S∈P.powerset,xac P q S*Real.exp (s*(S∩Q).card)) =
      ∏ p∈P∩Q,(1 - q p+q p*Real.exp s):=by
  classical
  have hv (S:Finset ℕ):(∏ p∈S,if p∈Q then Real.exp s else 1) =
      Real.exp (s*(S∩Q).card):=by
    rw [← prod_filter,prod_const,← Real.exp_nat_mul]
    have hf:S.filter (fun p => p∈Q)=S∩Q:=by ext p; simp
    rw [hf]
    congr 1
    ring
  have h:=xeb P q (fun p => if p∈Q then Real.exp s else 1)
  simp_rw [hv] at h
  rw [h]
  have heq (p:ℕ):1 - q p+q p*(if p∈Q then Real.exp s else 1) =
      if p∈Q then 1 - q p+q p*Real.exp s else 1:=by
    by_cases hp:p∈Q <;> simp [hp]
  simp_rw [heq]
  rw [← prod_filter]
  congr 1
theorem xiL (P Q:Finset ℕ)
    (q:ℕ→ℝ) (s:ℝ) (hq : ∀ p∈P,0≤q p∧q p≤1) :
    (∑ S∈P.powerset,xac P q S*Real.exp (s*(S∩Q).card)) ≤
      Real.exp ((Real.exp s - 1) * ∑ p∈P∩Q,q p):=by
  rw [xiK]
  calc
    _ ≤ ∏ p∈P∩Q,Real.exp ((Real.exp s - 1)*q p):=by
      apply Finset.prod_le_prod
      · intro p hp
        have hpP:=(mem_inter.mp hp).1
        exact add_nonneg (sub_nonneg.mpr (hq p hpP).2)
          (mul_nonneg (hq p hpP).1 (Real.exp_pos _).le)
      · intro p _
        have h:=Real.add_one_le_exp ((Real.exp s - 1)*q p)
        nlinarith
    _ = _:=by rw [← Real.exp_sum,← mul_sum]
theorem xiM (P Q:Finset ℕ)
    (q:ℕ→ℝ) (s r:ℝ) (hq : ∀ p∈P,0≤q p∧q p≤1) :
    (∑ S∈P.powerset,if s*r≤ s*(S∩Q).card then xac P q S else 0) ≤
      Real.exp (-s*r+(Real.exp s - 1) * ∑ p∈P∩Q,q p):=by
  classical
  have dE:Real.exp (s*r) *
      (∑ S∈P.powerset,if s*r≤ s*(S∩Q).card then xac P q S else 0) ≤
        ∑ S∈P.powerset,xac P q S*Real.exp (s*(S∩Q).card):=by
    rw [mul_sum]
    apply sum_le_sum
    intro S hS
    have ah:=xbj (mem_powerset.mp hS) hq
    split_ifs with h
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) ah
    · simpa only [mul_zero] using mul_nonneg ah (Real.exp_pos _).le
  have h:=mul_le_mul_of_nonneg_left
    (dE.trans (xiL P Q q s hq)) (Real.exp_pos (-s*r)).le
  have he:Real.exp (-s*r)*Real.exp (s*r)=1:=by
    rw [← Real.exp_add]
    rw [show -s*r+s*r=0 by ring,Real.exp_zero]
  simpa only [← mul_assoc,he,one_mul,← Real.exp_add] using h
end
section
open Filter Finset
open scoped Topology
noncomputable def xaq (B:ℕ):ℝ:=
  Real.log (xab B)*xaB B^(1/2:ℝ)
noncomputable def xaD (B n:ℕ):ℝ:=
  xaq B*xbl (Nat.primesLE (xab B)) (1/2) n
noncomputable def xcd (c:ℕ→ℝ) (H B:ℕ) (s:ℝ):ℝ:=
  xaq B*xfG c (Nat.primesLE (xab B)) (1/2) H (B*s)
theorem xbe (B:ℕ):0≤xaq B:=by
  unfold xaq
  exact mul_nonneg (Real.log_natCast_nonneg _) (Real.rpow_nonneg
    (div_nonneg (Nat.cast_nonneg B) (mul_nonneg (by norm_num) (Real.log_natCast_nonneg B))) _)
theorem xbB (B n:ℕ):0≤xaD B n:=by
  have hs:=xbe B
  unfold xaD xbl xcj
  simp only [ArithmeticFunction.coe_mk]
  split_ifs <;> positivity
theorem xgs : ∀ᶠ B:ℕ in atTop,xaq B≤B:=by
  filter_upwards [xgd.eventually_ge_atTop 1,eventually_gt_atTop 1] with B hR hB
  have hp:xaB B^(1/2:ℝ)≤xaB B:=by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hR (by norm_num:(1/2:ℝ)≤1))
  calc
    xaq B≤Real.log (xab B)*xaB B:=
      mul_le_mul_of_nonneg_left hp (Real.log_natCast_nonneg _)
    _=B:=by rw [mul_comm,xdI hB]
end
section
open Filter Finset
open scoped Topology
def xba (Z:ℕ):Finset ℕ:=(Nat.primesLE Z).filter (fun p => 6≤p)
noncomputable def xdy (P p:ℕ):ℝ:=if p≤P then 0 else 1/2
noncomputable def xbp (P p:ℕ):ℝ:=(1 - xdy P p)/p
theorem xnO (P p:ℕ) :
    0≤xdy P p∧xdy P p≤1:=by
  unfold xdy
  split_ifs <;> norm_num
theorem xdV (P p:ℕ) (hp:p.Prime) :
    0≤xbp P p∧xbp P p≤1/(p:ℝ)∧
      xbp P p≤1:=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast hp.one_le
  have hp0:(0:ℝ) < p:=by linarith
  have hθ:=xnO P p
  have hle:xbp P p≤1/(p:ℝ):=by
    unfold xbp
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  exact ⟨div_nonneg (by linarith) hp0.le,hle,
    hle.trans ((div_le_one hp0).mpr hp1)⟩
theorem xnN {P Z:ℕ} (hPZ:P≤Z) :
    (∑ p∈Nat.primesLE Z,xbp P p)=(1/2:ℝ) *
      ((∑ p∈Nat.primesLE Z,1/(p:ℝ))+(∑ p∈Nat.primesLE P,1/(p:ℝ))):=by
  classical
  have bo:(Nat.primesLE Z).filter (fun p => p≤P)=Nat.primesLE P:=by
    ext p
    simp only [mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨_,hp⟩,hle⟩
      exact ⟨hle,hp⟩
    · rintro ⟨hle,hp⟩
      exact ⟨⟨hle.trans hPZ,hp⟩,hle⟩
  have heq (p:ℕ):xbp P p=(1/2:ℝ)*(1/(p:ℝ)) +
      (1/2:ℝ)*(if p≤P then 1/(p:ℝ) else 0):=by
    unfold xbp xdy
    split_ifs <;> ring
  simp_rw [heq]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_filter,bo]
  ring
theorem xnM (P Z:ℕ) :
    (∑ p∈Nat.primesLE Z,xbp P p) ≤
      (∑ p∈xba Z,xbp P p)+6:=by
  classical
  let S:=(Nat.primesLE Z).filter (fun p => ¬6≤p)
  have ai:S.card≤6:=by
    apply le_trans (card_le_card (show S ⊆ range 6 from fun p hp =>
      mem_range.mpr (Nat.lt_of_not_ge (mem_filter.mp hp).2)))
    simp
  have hsum:(∑ p∈S,xbp P p)≤6:=by
    calc
      _ ≤ ∑ _p∈S,(1:ℝ):=sum_le_sum (fun p hp =>
        (xdV P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
      _=S.card:=by simp
      _≤6:=by exact_mod_cast ai
  have heq:=sum_filter_add_sum_filter_not (Nat.primesLE Z) (fun p => 6≤p)
    (xbp P)
  change (∑ p∈xba Z,xbp P p)+(∑ p∈S,xbp P p) = _ at heq
  linarith
noncomputable def xcX (P Z:ℕ):ℝ:=
  ∏ p∈xba Z,(1 - xbp P p)
theorem xnL
    (hM:PI.xae) :
    ∃ C:ℝ,0 < C∧∀ P Z:ℕ,2≤P→ P≤Z→
      xcX P Z^2*Real.log P*Real.log Z≤C:=by
  obtain ⟨M,A,hA,bN⟩ :=hM
  let K:=M - A/Real.log 2
  have hlow (N:ℕ) (hN:2≤N) :
      Real.log (Real.log N)+K ≤ ∑ p∈Nat.primesLE N,1/(p:ℝ):=by
    have hN2:(2:ℝ)≤N:=by exact_mod_cast hN
    have h:=(abs_le.mp (bN N hN2)).1
    rw [Nat.floor_natCast,← xdv] at h
    have hdiv:=div_le_div_of_nonneg_left hA (Real.log_pos (by norm_num:(1:ℝ) < 2))
      (Real.log_le_log (by norm_num) hN2)
    dsimp [K]
    linarith
  refine ⟨Real.exp (12 - 2*K),Real.exp_pos _,?_⟩
  intro P Z hP hPZ
  have hZ:2≤Z:=hP.trans hPZ
  have hlP:0 < Real.log P:=Real.log_pos (by exact_mod_cast (by omega:1 < P))
  have hlZ:0 < Real.log Z:=Real.log_pos (by exact_mod_cast (by omega:1 < Z))
  let S:=∑ p∈xba Z,xbp P p
  have hS:(1/2:ℝ)*(Real.log (Real.log P)+Real.log (Real.log Z))+K - 6≤S:=by
    have hrem:=xnM P Z
    rw [xnN hPZ] at hrem
    dsimp [S]
    linarith [hlow P hP,hlow Z hZ]
  have hd0:0≤xcX P Z:=prod_nonneg (fun p hp =>
    sub_nonneg.mpr (xdV P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
  have hd:xcX P Z≤Real.exp (-S):=by
    calc
      _ ≤ ∏ p∈xba Z,Real.exp (-xbp P p):=Finset.prod_le_prod
        (fun p hp => sub_nonneg.mpr
          (xdV P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
        (fun p _ => Real.one_sub_le_exp_neg _)
      _=Real.exp (-S):=by rw [← Real.exp_sum,sum_neg_distrib]
  calc
    _≤Real.exp (-S)^2*Real.log P*Real.log Z:=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hd0 hd 2) hlP.le) hlZ.le
    _=Real.exp (-2*S+Real.log (Real.log P)+Real.log (Real.log Z)):=by
      rw [Real.exp_add,Real.exp_add,Real.exp_log hlP,Real.exp_log hlZ]
      have he:Real.exp (-S)^2=Real.exp (-2*S):=by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
    _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
end
section
open Filter Finset
open scoped Topology
theorem xjV {B:ℕ} (hB:1 < B) :
    xaq B^2=(B:ℝ)*Real.log (xab B):=by
  have hR:=xdo hB
  have hpow:(xaB B^(1/2:ℝ))^2=xaB B:=by
    rw [← Real.rpow_natCast,← Real.rpow_mul hR.le]
    norm_num
  rw [xaq,mul_pow,hpow]
  have hmul:=xdI hB
  nlinarith
theorem xho (P Z:ℕ):0≤xcX P Z:=
  prod_nonneg (fun p hp => sub_nonneg.mpr
    (xdV P p (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2).2.2)
theorem xkf
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B Z:ℕ,1 < B→ xab B≤Z→
      δ*B≤Real.log Z→
      xaq B*xcX (xab B) Z≤C:=by
  obtain ⟨K,hK,aa⟩ :=xnL hM
  refine ⟨Real.sqrt (K/δ),Real.sqrt_pos.mpr (div_pos hK hδ),?_⟩
  intro B Z hB hPZ hlog
  have hP:2≤xab B:=by
    exact one_lt_pow₀ hB (by decide:(1000:ℕ) ≠ 0)
  have hb:=aa (xab B) Z hP hPZ
  have eT:=mul_le_mul_of_nonneg_left hlog
    (mul_nonneg (sq_nonneg (xcX (xab B) Z))
      (Real.log_natCast_nonneg (xab B)))
  have hsq:(xaq B*xcX (xab B) Z)^2≤K/δ:=by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_pow,xjV hB]
    nlinarith
  apply (sq_le_sq₀ (mul_nonneg (xbe B) (xho _ _))
    (Real.sqrt_nonneg _)).mp
  rwa [Real.sq_sqrt (div_pos hK hδ).le]
noncomputable def xap (c:ℝ) (B:ℕ):ℕ:=⌊Real.exp (c*B)⌋₊
theorem xeo {c:ℝ} (hc:0 < c) :
    ∀ᶠ B:ℕ in atTop,2≤xap c B∧xab B≤xap c B∧
      (c/2)*B≤Real.log (xap c B)∧
      (xap c B:ℝ)≤Real.exp (c*B):=by
  have bV : ∀ᶠ B:ℕ in atTop,2≤Real.exp ((c/2)*B):=
    (Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith:0 < c/2))).eventually_ge_atTop 2
  have bs : ∀ᶠ B:ℕ in atTop,(B:ℝ)^1000≤Real.exp ((c/2)*B):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 1000 (by linarith:0 < c/2)).def
      (by norm_num:(0:ℝ) < 1)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with B hB
    simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg B:(0:ℝ)≤B) 1000),
      abs_of_pos (Real.exp_pos _),one_mul] using hB
  filter_upwards [bV,bs] with B du aG
  have bp:Real.exp ((c/2)*B)≤(xap c B:ℝ):=by
    have heq:Real.exp (c*B)=Real.exp ((c/2)*B)^2:=by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    have h:=Nat.lt_floor_add_one (Real.exp (c*B))
    change Real.exp (c*B) < (xap c B:ℝ)+1 at h
    rw [heq] at h
    nlinarith
  refine ⟨?_,?_,?_,Nat.floor_le (Real.exp_pos _).le⟩
  · exact_mod_cast du.trans bp
  · have h:=aG.trans bp
    exact_mod_cast h
  · have h:=Real.log_le_log (Real.exp_pos ((c/2)*B)) bp
    simpa only [Real.log_exp] using h
end
section
open Filter
open scoped Topology BigOperators
private def xny (q:ℕ) [NeZero q] : Fin q ≃ ZMod q where
  toFun i:=(i.val:ZMod q)
  invFun a:=⟨a.val,ZMod.val_lt a⟩
  left_inv i:=by ext; exact ZMod.val_natCast_of_lt i.isLt
  right_inv a:=ZMod.natCast_zmod_val a
theorem xfF {q:ℕ} [NeZero q] (f:ZMod q→ℂ) :
    (∑ a:ZMod q,f a) = ∑ n∈Finset.range q,f (n:ZMod q):=by
  rw [← Fin.sum_univ_eq_sum_range]
  symm
  exact Fintype.sum_equiv (xny q) _ _ (fun _ => rfl)
theorem xmA {q:ℕ} (f:ZMod q→ℂ) (k r:ℕ) :
    (∑ n∈Finset.range (k*q+r),f (n:ZMod q)) =
      (k:ℂ)*(∑ n∈Finset.range q,f (n:ZMod q)) +
        ∑ n∈Finset.range r,f (n:ZMod q):=by
  have cj (k n:ℕ):f ((k*q+n:ℕ):ZMod q)=f (n:ZMod q):=by
    simp
  have cO : ∀ k:ℕ,(∑ n∈Finset.range (k*q),f (n:ZMod q)) =
      (k:ℂ)*(∑ n∈Finset.range q,f (n:ZMod q)):=by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih]
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,
        Nat.cast_one]
      ring
  rw [Finset.sum_range_add,cO]
  simp only [cj]
theorem xmB {q:ℕ} (f:ZMod q→ℂ) (N:ℕ) :
    (∑ n∈Finset.range N,f (n:ZMod q)) =
      (N/q:ℕ)*(∑ n∈Finset.range q,f (n:ZMod q)) +
        ∑ n∈Finset.range (N % q),f (n:ZMod q):=by
  have eg:N/q*q+N % q=N:=by
    simpa only [Nat.mul_comm] using Nat.div_add_mod N q
  simpa only [eg] using xmA f (N/q) (N % q)
end
section
open Finset
private theorem xnj {q:ℕ} (f:ZMod q→ℝ) (N:ℕ) :
    (∑ n∈range N,f n) =
      (N/q:ℕ)*(∑ n∈range q,f n) + ∑ n∈range (N % q),f n:=by
  have h:=xmB (fun a => (f a:ℂ)) N
  exact_mod_cast h
theorem xgV {q:ℕ} (hq:0 < q)
    (f:ZMod q→ℝ) (hf : ∀ a,0≤f a) (N:ℕ) :
    |(∑ n∈range N,f n) - (N:ℝ)/q * ∑ n∈range q,f n| ≤
      ∑ n∈range q,f n:=by
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hr:N % q < q:=Nat.mod_lt N hq
  have hrR:((N % q:ℕ):ℝ)≤q:=by exact_mod_cast hr.le
  have ct:0 ≤ ∑ n∈range q,f n:=sum_nonneg (fun n _ => hf n)
  have cA:0 ≤ ∑ n∈range (N % q),f n:=sum_nonneg (fun n _ => hf n)
  have hle:(∑ n∈range (N % q),f n) ≤ ∑ n∈range q,f n:=
    sum_le_sum_of_subset_of_nonneg (range_mono hr.le) (fun n _ _ => hf n)
  have aq:0≤((N % q:ℕ):ℝ)/q:=by positivity
  have eE:((N % q:ℕ):ℝ)/q≤1:=(div_le_one hqR).mpr hrR
  have de:(N:ℝ)=(N/q:ℕ)*(q:ℝ)+(N % q:ℕ):=by
    exact_mod_cast (by simpa only [Nat.mul_comm] using (Nat.div_add_mod N q).symm:N=N/q*q+N % q)
  rw [xnj]
  have hid:(N/q:ℕ)*(∑ n∈range q,f n) + ∑ n∈range (N % q),f n -
      (N:ℝ)/q * ∑ n∈range q,f n =
      (∑ n∈range (N % q),f n) -
        ((N % q:ℕ):ℝ)/q * ∑ n∈range q,f n:=by
    rw [de]
    field_simp
    ring
  rw [hid,abs_le]
  constructor <;> nlinarith
theorem xgU {q:ℕ} (hq:0 < q)
    (f:ZMod q→ℝ) (hf : ∀ a,0≤f a) {a b:ℕ} (hab:a≤b) :
    |(∑ n∈Ico a b,f n) - ((b:ℝ) - a)/q * ∑ n∈range q,f n| ≤
      2 * ∑ n∈range q,f n:=by
  have ha:=xgV hq f hf a
  have hb:=xgV hq f hf b
  rw [sum_Ico_eq_sub (fun n:ℕ => f (n:ZMod q)) hab]
  calc
    _ = |((∑ n∈range b,f n) - (b:ℝ)/q * ∑ n∈range q,f n) -
        ((∑ n∈range a,f n) - (a:ℝ)/q * ∑ n∈range q,f n)|:=by
      congr 1
      ring
    _ ≤ _:=abs_sub _ _
    _ ≤ _:=by linarith
end
section
open Finset
theorem xgx {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι→ℕ) [∀ i,NeZero (m i)] (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (f : ∀ i,ZMod (m i)→ℝ) :
    (∑ n∈range (∏ i,m i),∏ i,f i (n:ZMod (m i))) =
      ∏ i,∑ a:ZMod (m i),f i a:=by
  classical
  let:NeZero (∏ i,m i):=⟨prod_ne_zero_iff.mpr (fun i _ => (hm i).ne')⟩
  let e:=ZMod.prodEquivPi m hcop
  have hsum:(∑ a:ZMod (∏ i,m i),∏ i,f i (e a i)) =
      ∏ i,∑ b:ZMod (m i),f i b:=by
    rw [Fintype.sum_equiv e.toEquiv (fun a => ∏ i,f i (e a i))
      (fun b => ∏ i,f i (b i)) (fun _ => rfl)]
    exact (Fintype.prod_sum f).symm
  have dL:(∑ a:ZMod (∏ i,m i),∏ i,f i (e a i)) =
      ∑ n∈range (∏ i,m i),∏ i,f i (n:ZMod (m i)):=by
    have h:=xfF (fun a:ZMod (∏ i,m i) =>
      ((∏ i,f i (e a i):ℝ):ℂ))
    have dj (n:ℕ):e (n:ZMod (∏ i,m i))=(n : ∀ i,ZMod (m i)):=
      map_natCast e n
    simp only [dj,Pi.natCast_apply] at h
    exact_mod_cast h
  exact dL.symm.trans hsum
end
section
open Finset
theorem xmr {q:ℕ} (hq:0 < q)
    (F:ZMod q→ ZMod q→ℝ) (hF : ∀ r s,0≤F r s)
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d) :
    |(∑ m∈Ico a b,∑ n∈Ico c d,F m n) -
        (((b:ℝ) - a)*((d:ℝ) - c)/(q:ℝ)^2) *
          ∑ r∈range q,∑ s∈range q,F r s| ≤
      2*((((b:ℝ) - a)+((d:ℝ) - c))/q+2) *
        ∑ r∈range q,∑ s∈range q,F r s:=by
  let G:=fun r:ZMod q => ∑ s∈range q,F r s
  let M:=∑ r∈range q,G r
  let L₁:ℝ:=(b:ℝ) - a
  let L₂:ℝ:=(d:ℝ) - c
  have ez:0≤L₁:=sub_nonneg.mpr (by exact_mod_cast hab)
  have co:0≤L₂:=sub_nonneg.mpr (by exact_mod_cast hcd)
  have hq0:(0:ℝ) < q:=by exact_mod_cast hq
  have hG (r:ZMod q):0≤G r:=sum_nonneg (fun s _ => hF r s)
  have ah:0≤M:=sum_nonneg (fun r _ => hG r)
  have hrow (m:ℕ):=xgU hq (F m) (hF m) hcd
  have cd:=xgU hq G hG hab
  change |(∑ m∈Ico a b,G m) - L₁/q*M| ≤ 2*M at cd
  have eQ:(∑ m∈Ico a b,G m)≤(L₁/q+2)*M:=by
    linarith [(abs_le.mp cd).2]
  have ei : |(∑ m∈Ico a b,∑ n∈Ico c d,F m n) -
      L₂/q * ∑ m∈Ico a b,G m| ≤ 2 * ∑ m∈Ico a b,G m:=by
    rw [mul_sum,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ m∈Ico a b,2*G m:=by
        apply sum_le_sum
        intro m _
        exact hrow m
      _ = _:=(mul_sum _ _ _).symm
  have dZ : |L₂/q*((∑ m∈Ico a b,G m) - L₁/q*M)| ≤
      L₂/q*(2*M):=by
    rw [abs_mul,abs_of_nonneg (div_nonneg co hq0.le)]
    exact mul_le_mul_of_nonneg_left cd (div_nonneg co hq0.le)
  change |(∑ m∈Ico a b,∑ n∈Ico c d,F m n) -
    (L₁*L₂/(q:ℝ)^2)*M| ≤ 2*((L₁+L₂)/q+2)*M
  calc
    _ = |((∑ m∈Ico a b,∑ n∈Ico c d,F m n) -
        L₂/q * ∑ m∈Ico a b,G m) +
        L₂/q*((∑ m∈Ico a b,G m) - L₁/q*M)|:=by
      congr 1
      field_simp
      ring
    _ ≤ |(∑ m∈Ico a b,∑ n∈Ico c d,F m n) -
        L₂/q * ∑ m∈Ico a b,G m| +
        |L₂/q*((∑ m∈Ico a b,G m) - L₁/q*M)|:=abs_add_le _ _
    _≤2*(∑ m∈Ico a b,G m)+L₂/q*(2*M):=
      add_le_add ei dZ
    _≤2*((L₁/q+2)*M)+L₂/q*(2*M):=by linarith
    _ = _:=by ring
end
section
open Finset
theorem xkH {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι→ℕ) [∀ i,NeZero (m i)] (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (F : ∀ i,ZMod (m i)→ ZMod (m i)→ℝ) :
    (∑ r∈range (∏ i,m i),∑ s∈range (∏ i,m i),
      ∏ i,F i (r:ZMod (m i)) (s:ZMod (m i))) =
      ∏ i,∑ r:ZMod (m i),∑ s:ZMod (m i),F i r s:=by
  calc
    _ = ∑ r∈range (∏ i,m i),∏ i,∑ s:ZMod (m i),F i (r:ZMod (m i)) s:=by
      apply sum_congr rfl
      intro r _
      exact xgx m hm hcop (fun i s => F i (r:ZMod (m i)) s)
    _ = _:=xgx m hm hcop (fun i r => ∑ s:ZMod (m i),F i r s)
theorem xkF {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι→ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i) × ZMod (m i))) :
    (∑ r∈range (∏ i,m i),∑ s∈range (∏ i,m i),
      if ∀ i,((r:ZMod (m i)),(s:ZMod (m i)))∈A i then (1:ℝ) else 0) =
      ∏ i,((A i).card:ℝ):=by
  classical
  let : ∀ i,NeZero (m i):=fun i =>⟨(hm i).ne'⟩
  have hind (r s:ℕ) :
      (∏ i,if ((r:ZMod (m i)),(s:ZMod (m i)))∈A i then (1:ℝ) else 0) =
        if ∀ i,((r:ZMod (m i)),(s:ZMod (m i)))∈A i then 1 else 0:=by
    split_ifs with h
    · exact prod_eq_one (fun i _ => if_pos (h i))
    · push Not at h
      obtain ⟨i,hi⟩ :=h
      exact prod_eq_zero (mem_univ i) (if_neg hi)
  simp_rw [← hind]
  rw [xkH m hm hcop (fun i r s => if (r,s)∈A i then (1:ℝ) else 0)]
  apply prod_congr rfl
  intro i _
  rw [← Fintype.sum_prod_type (fun rs:ZMod (m i) × ZMod (m i) =>
    if rs∈A i then (1:ℝ) else 0)]
  simp
theorem xkG {ι:Type*} [Fintype ι] [DecidableEq ι]
    (m:ι→ℕ) (hm : ∀ i,0 < m i)
    (hcop:Pairwise (fun i j => (m i).Coprime (m j)))
    (A : ∀ i,Finset (ZMod (m i) × ZMod (m i)))
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d) :
    |(∑ r∈Ico a b,∑ s∈Ico c d,
        if ∀ i,((r:ZMod (m i)),(s:ZMod (m i)))∈A i then (1:ℝ) else 0) -
      (((b:ℝ) - a)*((d:ℝ) - c)/(∏ i,(m i:ℝ))^2) *
        ∏ i,((A i).card:ℝ)| ≤
      2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ i,(m i:ℝ))+2) *
        ∏ i,((A i).card:ℝ):=by
  classical
  let : ∀ i,NeZero (m i):=fun i =>⟨(hm i).ne'⟩
  have hM:0 < ∏ i,m i:=prod_pos (fun i _ => hm i)
  let:NeZero (∏ i,m i):=⟨hM.ne'⟩
  let e:=ZMod.prodEquivPi m hcop
  let F:=fun r s:ZMod (∏ i,m i) => if ∀ i,(e r i,e s i)∈A i then (1:ℝ) else 0
  have hF (r s:ℕ):F r s =
      if ∀ i,((r:ZMod (m i)),(s:ZMod (m i)))∈A i then 1 else 0:=by
    have hr:e (r:ZMod (∏ i,m i))=(r : ∀ i,ZMod (m i)):=map_natCast e r
    have hs:e (s:ZMod (∏ i,m i))=(s : ∀ i,ZMod (m i)):=map_natCast e s
    simp [F,hr,hs]
  have ah:(∑ r∈range (∏ i,m i),∑ s∈range (∏ i,m i),F r s) =
      ∏ i,((A i).card:ℝ):=by
    simp_rw [hF]
    exact xkF m hm hcop A
  have h:=xmr hM F
    (fun r s => by dsimp [F]; split_ifs <;> norm_num) hab hcd
  rw [ah] at h
  simpa only [hF,Nat.cast_prod] using h
theorem xnc (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p))
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d) :
    |(∑ r∈Ico a b,∑ s∈Ico c d,
        if ∀ p∈P,((r:ZMod p),(s:ZMod p))∈A p then (1:ℝ) else 0) -
      ((b:ℝ) - a)*((d:ℝ) - c) *
        ∏ p∈P,((A p).card:ℝ)/(p:ℝ)^2| ≤
      2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p∈P,(p:ℝ))+2) *
        ∏ p∈P,((A p).card:ℝ):=by
  have hcop:Pairwise (fun p q:P => (p:ℕ).Coprime (q:ℕ)):=by
    intro p q hpq
    exact (Nat.coprime_primes (hP p p.property) (hP q q.property)).mpr
      (fun h => hpq (Subtype.ext h))
  have h:=xkG (fun p:P => (p:ℕ))
    (fun p => (hP p p.property).pos) hcop (fun p => A p) hab hcd
  simp only [P.prod_coe_sort (fun p:ℕ => ((A p).card:ℝ)),
    P.prod_coe_sort (fun p:ℕ => (p:ℝ)),Subtype.forall] at h
  convert! h using 1
  congr 2
  rw [prod_div_distrib,← prod_pow]
  ring
end
section
open Finset
noncomputable def xbo {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
private theorem xiD {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):xbo S E = ∏ i∈S,if i∈E then (0:ℝ) else 1:=by
  classical
  by_cases h:Disjoint S E
  · rw [xbo,if_pos h]
    symm
    apply prod_eq_one
    intro i hi
    have hn:i ∉ E:=fun he => Finset.disjoint_left.mp h hi he
    simp [hn]
  · rw [xbo,if_neg h]
    symm
    obtain ⟨i,hi,he⟩ :=Finset.not_disjoint_iff.mp h
    exact prod_eq_zero hi (by simp [he])
theorem xge {ι:Type*} [DecidableEq ι]
    (P E:Finset ι) (hE:E ⊆ P) (θ:ι→ℝ) :
    (∑ S∈P.powerset,xac P (fun i => 1 - θ i) S*xbo S E) =
      ∏ i∈E,θ i:=by
  simp_rw [xiD]
  rw [xeb]
  calc
    (∏ i∈P,(1 - (1 - θ i)+(1 - θ i)*if i∈E then (0:ℝ) else 1)) =
        ∏ i∈P,if i∈E then θ i else 1:=by
      apply prod_congr rfl
      intro i _
      split_ifs <;> ring
    _ = ∏ i∈E,θ i:=by
      rw [← prod_subset hE]
      · apply prod_congr rfl
        intro i hi
        simp [hi]
      · intro i _ hi
        simp [hi]
theorem xni {ι X:Type*} [DecidableEq ι] [Fintype X]
    (P:Finset ι) (E:X→ Finset ι) (hE : ∀ x,E x ⊆ P)
    (w:X→ℝ) (θ:ι→ℝ) :
    (∑ S∈P.powerset,xac P (fun i => 1 - θ i) S *
      ∑ x,w x*xbo S (E x)) = ∑ x,w x * ∏ i∈E x,θ i:=by
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  calc
    (∑ S∈P.powerset,xac P (fun i => 1 - θ i) S *
        (w x*xbo S (E x))) =
      w x * ∑ S∈P.powerset,xac P (fun i => 1 - θ i) S *
        xbo S (E x):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      ring
    _ = _:=by rw [xge P (E x) (hE x)]
end
section
open Finset
noncomputable def xeN {X:Type*} [Fintype X]
    (E:X→ Finset ℕ) (w:X→ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def xbX {X:Type*} [Fintype X]
    (E:X→ Finset ℕ) (w:X→ℝ) (M:ℝ) (g:ℕ→ℝ)
    (D:Finset ℕ):ℝ:=xeN E w D - M * ∏ p∈D,g p
def xcm (P:Finset ℕ) (g:ℕ→ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2≤y→ y≤v→ v≤z→
    (∏ p∈P.filter (fun p:ℕ => y≤(p:ℝ)∧(p:ℝ)≤v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PI
def xaP:Prop:=
  ∀ κ A:ℝ,0 < κ→0≤A→∃ C:ℝ,0 < C∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X→ Finset ℕ)
      (w:X→ℝ) (M z:ℝ) (g:ℕ→ℝ),
      2≤z→0≤M→(∀ x,0≤w x)→
      (∀ p∈P,p.Prime∧(p:ℝ)≤z)→
      (∀ p∈P,0≤g p∧g p < 1)→
      xcm P g κ A z→
      (∑ x,w x*xbo P (E x)) ≤
        C*M*(∏ p∈P,(1 - g p)) +
          ∑ D∈P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤z),
            |xbX E w M g D|
end PI
theorem xcm.subset {P S:Finset ℕ} {g:ℕ→ℝ} {κ A z:ℝ}
    (hd:xcm P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p∈P,0≤g p∧g p < 1) :
    xcm S g κ A z:=by
  intro y v hy hyv hvz
  apply le_trans _ (hd y v hy hyv hvz)
  apply prod_le_prod_of_subset_of_one_le
  · intro p hp
    exact mem_filter.mpr ⟨hS (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  · intro p hp
    exact inv_nonneg.mpr (by linarith [(hg p (hS (mem_filter.mp hp).1)).2])
  · intro p hp _
    exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hp).1).2])).mpr
      (by linarith [(hg p (mem_filter.mp hp).1).1])
end
section
open Finset
theorem xjQ
    (hM:PI.xae) :
    ∃ K:ℝ,0≤K∧∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p∈P,p.Prime)→2≤y→ y≤v→
      (∑ p∈P.filter (fun p:ℕ => y≤(p:ℝ)∧(p:ℝ)≤v),
        1/(p:ℝ))≤Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,aa⟩ :=xfB hM
  refine ⟨2*C+1,by positivity,?_⟩
  intro P y v hP hy hyv
  have hy0:0≤y:=by linarith
  have hly:0 < Real.log y:=Real.log_pos (by linarith)
  have hlv:0 < Real.log v:=Real.log_pos (by linarith)
  have dB:Real.log y≤Real.log v:=Real.log_le_log (by linarith) hyv
  have hnle:(⌊y⌋₊ : ℝ)≤y:=Nat.floor_le hy0
  have hln:Real.log y≤(⌊y⌋₊ : ℝ):=by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith),Nat.lt_floor_add_one y]
  have bJ:(0:ℝ) < ⌊y⌋₊:=hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ xaE v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y≤(p:ℝ)∧(p:ℝ)≤v) ⊆
      insert ⌊y⌋₊ (xaE v y):=by
    intro p hp
    obtain ⟨hpP,hpy,hpv⟩ :=mem_filter.mp hp
    by_cases hlt:y < (p:ℝ)
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpv,hP p hpP⟩,hlt⟩
    · have heq:(p:ℝ)=y:=le_antisymm (le_of_not_gt hlt) hpy
      apply mem_insert.mpr
      left
      rw [← heq,Nat.floor_natCast]
  calc
    _ ≤ ∑ p∈insert ⌊y⌋₊ (xaE v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _=1/(⌊y⌋₊ : ℝ) + ∑ p∈xaE v y,1/(p:ℝ):=sum_insert hnot
    _≤1/Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C/Real.log v+C/Real.log y)):=by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (aa y v hy hyv)).2]
    _≤Real.log (Real.log v/Real.log y)+(2*C+1)/Real.log y:=by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd:=div_le_div_of_nonneg_left hC hly dB
      simp only [add_div,mul_div_assoc]
      linarith
theorem xoa
    (hM:PI.xae) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0≤A∧∀ (P:Finset ℕ) (g:ℕ→ℝ) (z:ℝ),
      (∀ p∈P,p.Prime)→
      (∀ p∈P,0≤g p∧g p≤1/2∧g p≤k/(p:ℝ))→
      xcm P g (2*k) A z:=by
  obtain ⟨K,hK,aa⟩ :=xjQ hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y≤(p:ℝ)∧(p:ℝ)≤v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p∈S,g p)≤k * ∑ p∈S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _≤Real.exp (2 * ∑ p∈S,g p):=
      xfu S g (fun p hp =>⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
    _≤Real.exp (2*k *
        (Real.log (Real.log v/Real.log y)+K/Real.log y)):=by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (aa P y v hP hy hyv) hk.le]
    _=(Real.log v/Real.log y)^(2*k) *
        Real.exp ((2*k*K)/Real.log y):=by
      have hp:0 < Real.log v/Real.log y:=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      rw [Real.rpow_def_of_pos hp,← Real.exp_add]
      congr 1
      ring
end
section
open Finset
theorem xlx (ac:PI.xaP)
    {κ A:ℝ} (hκ:0 < κ) (hA:0≤A) :
    ∃ C:ℝ,0 < C∧∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X→ Finset ℕ) (w:X→ℝ) (M z:ℝ)
      (g θ:ℕ→ℝ),2≤z→0≤M→(∀ x,0≤w x)→
      (∀ p∈P,p.Prime∧(p:ℝ)≤z)→(∀ x,E x ⊆ P)→
      (∀ p∈P,0≤g p∧g p < 1)→
      (∀ p∈P,0 ≤ θ p∧θ p≤1)→ xcm P g κ A z→
      (∑ x,w x * ∏ p∈E x,θ p) ≤
        C*M*(∏ p∈P,(1 - g p+g p*θ p)) +
          ∑ D∈P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤z),
            |xbX E w M g D|:=by
  classical
  obtain ⟨C,hC,aa⟩ :=ac κ A hκ hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ hd
  let R:=∑ D∈P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤z),
    |xbX E w M g D|
  have hq : ∀ p∈P,0≤1 - θ p∧1 - θ p≤1:=by
    intro p hp
    constructor <;> linarith [(hθ p hp).1,(hθ p hp).2]
  have aI (S:Finset ℕ) (hS:S ⊆ P) :
      (∑ x,w x*xbo S (E x)) ≤
        C*M*(∏ p∈S,(1 - g p))+R:=by
    apply (aa X S E w M z g hz hM hw (fun p hp => hP p (hS hp))
      (fun p hp => hg p (hS hp)) (hd.subset hS hg)).trans
    apply add_le_add le_rfl
    apply sum_le_sum_of_subset_of_nonneg
    · intro D hD
      obtain ⟨hDS,hDz⟩ :=mem_filter.mp hD
      exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hDS).trans hS),hDz⟩
    · intro D _ _
      exact abs_nonneg _
  calc
    _ = ∑ S∈P.powerset,xac P (fun p => 1 - θ p) S *
        ∑ x,w x*xbo S (E x):=
      (xni P E hE w θ).symm
    _ ≤ ∑ S∈P.powerset,xac P (fun p => 1 - θ p) S *
        (C*M*(∏ p∈S,(1 - g p))+R):=by
      apply sum_le_sum
      intro S hS
      exact mul_le_mul_of_nonneg_left (aI S (mem_powerset.mp hS))
        (xbj (mem_powerset.mp hS) hq)
    _=C*M*(∑ S∈P.powerset,
          xac P (fun p => 1 - θ p) S * ∏ p∈S,(1 - g p)) +
        R*(∑ S∈P.powerset,xac P (fun p => 1 - θ p) S):=by
      simp_rw [mul_add,sum_add_distrib,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro S _ <;> ring
    _=C*M*(∏ p∈P,(1 - g p+g p*θ p))+R:=by
      rw [xeb,xea,mul_one]
      congr 2
      apply prod_congr rfl
      intro p _
      ring
theorem xqb
    (ac:PI.xaP)
    (hM:PI.xae)
    {k:ℝ} (hk:0 < k) :
    ∃ C:ℝ,0 < C∧∀ (X:Type) [Fintype X]
      (P:Finset ℕ) (E:X→ Finset ℕ) (w:X→ℝ) (M z:ℝ)
      (g θ:ℕ→ℝ),2≤z→0≤M→(∀ x,0≤w x)→
      (∀ p∈P,p.Prime∧(p:ℝ)≤z)→(∀ x,E x ⊆ P)→
      (∀ p∈P,0≤g p∧g p≤1/2∧g p≤k/(p:ℝ))→
      (∀ p∈P,0 ≤ θ p∧θ p≤1)→
      (∑ x,w x * ∏ p∈E x,θ p) ≤
        C*M*(∏ p∈P,(1 - g p+g p*θ p)) +
          ∑ D∈P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤z),
            |xbX E w M g D|:=by
  obtain ⟨A,hA,hdim⟩ :=xoa hM hk
  obtain ⟨C,hC,aa⟩ :=xlx ac
    (show 0 < 2*k by positivity) hA
  refine ⟨C,hC,?_⟩
  intro X _ P E w M z g θ hz hM hw hP hE hg hθ
  exact aa X P E w M z g θ hz hM hw hP hE
    (fun p hp =>⟨(hg p hp).1,by linarith [(hg p hp).2.1]⟩) hθ
    (hdim P g z (fun p hp => (hP p hp).1) hg)
end
section
open Finset
theorem xna (D:Finset ℕ)
    (hD : ∀ p∈D,p.Prime) (k:ℕ) :
    k^D.card≤(∏ p∈D,p)^k:=by
  calc
    _ = ∏ _p∈D,k:=by simp
    _ ≤ ∏ p∈D,p^k:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp =>
      k.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (hD p hp).two_le k))
    _ = _:=prod_pow D k id
theorem xob (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (k N:ℕ) :
    (∑ D∈P.powerset.filter (fun D => (∏ p∈D,p)≤N),k^D.card) ≤
      (N+1)*N^k:=by
  classical
  let S:=P.powerset.filter (fun D => (∏ p∈D,p)≤N)
  have hinj:Set.InjOn (fun D:Finset ℕ => ∏ p∈D,p) (↑S:Set (Finset ℕ)):=by
    intro D hD E hE heq
    exact xeL hP
      (mem_powerset.mp (mem_filter.mp hD).1)
      (mem_powerset.mp (mem_filter.mp hE).1) heq
  have hsub:S.image (fun D => ∏ p∈D,p) ⊆ range (N+1):=by
    intro d hd
    obtain ⟨D,hD,rfl⟩ :=mem_image.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  calc
    _ ≤ ∑ D∈S,(∏ p∈D,p)^k:=by
      apply sum_le_sum
      intro D hD
      exact xna D
        (fun p hp => hP p (mem_powerset.mp (mem_filter.mp hD).1 hp)) k
    _ = ∑ d∈S.image (fun D => ∏ p∈D,p),d^k:=(sum_image (f:=fun d:ℕ => d^k) hinj).symm
    _ ≤ ∑ d∈range (N+1),d^k:=sum_le_sum_of_subset hsub
    _ ≤ ∑ _d∈range (N+1),N^k:=by
      apply sum_le_sum
      intro d hd
      exact Nat.pow_le_pow_left (Nat.le_of_lt_succ (mem_range.mp hd)) k
    _ = _:=by simp
end
section
open Finset
noncomputable def xcQ (P:Finset ℕ)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (r s:ℕ):Finset ℕ:=
  P.filter (fun p => ((r:ZMod p),(s:ZMod p))∈A p)
theorem xmw (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p))
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |xbX
      (fun n:(Ico a b) × (Ico c d) => xcQ P A n.1 n.2)
      (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c))
      (fun p => ((A p).card:ℝ)/(p:ℝ)^2) D| ≤
        2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p∈D,(p:ℝ))+2) *
          ∏ p∈D,((A p).card:ℝ):=by
  classical
  have db (r s:ℕ):D ⊆ xcQ P A r s↔
      ∀ p∈D,((r:ZMod p),(s:ZMod p))∈A p:=by
    constructor
    · intro h p hp
      exact (mem_filter.mp (h hp)).2
    · intro h p hp
      exact mem_filter.mpr ⟨hD hp,h p hp⟩
  unfold xbX xeN
  simp_rw [db]
  rw [Fintype.sum_prod_type]
  have hout:(∑ r:Ico a b,∑ s:Ico c d,
      if ∀ p∈D,((r.val:ZMod p),(s.val:ZMod p))∈A p then (1:ℝ) else 0) =
      ∑ r∈Ico a b,∑ s∈Ico c d,
        if ∀ p∈D,((r:ZMod p),(s:ZMod p))∈A p then (1:ℝ) else 0:=by
    apply Eq.trans _ ((Ico a b).sum_coe_sort (fun r:ℕ =>
      ∑ s∈Ico c d,if ∀ p∈D,((r:ZMod p),(s:ZMod p))∈A p then (1:ℝ) else 0))
    apply sum_congr rfl
    intro r _
    exact (Ico c d).sum_coe_sort (fun s:ℕ =>
      if ∀ p∈D,((r.val:ZMod p),(s:ZMod p))∈A p then (1:ℝ) else 0)
  rw [hout]
  exact xnc D (fun p hp => hP p (hD hp)) A hab hcd
theorem xmx (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (k:ℕ)
    (hA : ∀ p∈P,(A p).card≤k*p)
    {a b c d:ℕ} (hab:a≤b) (hcd:c≤d)
    {D:Finset ℕ} (hD:D ⊆ P) :
    |xbX
      (fun n:(Ico a b) × (Ico c d) => xcQ P A n.1 n.2)
      (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c))
      (fun p => ((A p).card:ℝ)/(p:ℝ)^2) D| ≤
        2*(((b:ℝ) - a)+((d:ℝ) - c)+2 * ∏ p∈D,(p:ℝ)) *
          (k:ℝ)^D.card:=by
  have ae:0 < ∏ p∈D,(p:ℝ):=prod_pos (fun p hp => by
    exact_mod_cast (hP p (hD hp)).pos)
  have hL:0≤((b:ℝ) - a)+((d:ℝ) - c):=add_nonneg
    (sub_nonneg.mpr (by exact_mod_cast hab)) (sub_nonneg.mpr (by exact_mod_cast hcd))
  have aD:(∏ p∈D,((A p).card:ℝ)) ≤
      (k:ℝ)^D.card * ∏ p∈D,(p:ℝ):=by
    calc
      _ ≤ ∏ p∈D,(k:ℝ)*p:=Finset.prod_le_prod (by intros; positivity)
        (fun p hp => by exact_mod_cast hA p (hD hp))
      _ = _:=by rw [prod_mul_distrib]; simp
  apply (xmw P hP A hab hcd hD).trans
  calc
    _≤2*((((b:ℝ) - a)+((d:ℝ) - c))/(∏ p∈D,(p:ℝ))+2) *
        ((k:ℝ)^D.card * ∏ p∈D,(p:ℝ)):=
      mul_le_mul_of_nonneg_left aD (by positivity)
    _ = _:=by field_simp
private theorem xpf (a b c d:ℕ) (F:ℕ→ℕ→ℝ) :
    (∑ x:(Ico a b) × (Ico c d),F x.1 x.2) =
      ∑ r∈Ico a b,∑ s∈Ico c d,F r s:=by
  rw [Fintype.sum_prod_type]
  have hin (r:Ico a b):(∑ s:Ico c d,F r s) = ∑ s∈Ico c d,F r s:=
    (Ico c d).sum_coe_sort (fun s => F r s)
  simp_rw [hin]
  exact (Ico a b).sum_coe_sort (fun r => ∑ s∈Ico c d,F r s)
theorem xpX
    (ac:PI.xaP)
    (hM:PI.xae) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C∧∀ (P:Finset ℕ)
      (A : ∀ p:ℕ,Finset (ZMod p × ZMod p)) (θ:ℕ→ℝ)
      (a b c d Z:ℕ),a≤b→ c≤d→2≤Z→
      (∀ p∈P,p.Prime∧p≤Z∧2*k≤p)→
      (∀ p∈P,(A p).card≤k*p)→
      (∀ p∈P,0 ≤ θ p∧θ p≤1)→
      (∑ r∈Ico a b,∑ s∈Ico c d,∏ p∈xcQ P A r s,θ p) ≤
        C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p∈P,(1 - ((A p).card:ℝ)/(p:ℝ)^2 +
            ((A p).card:ℝ)/(p:ℝ)^2*θ p)) +
        2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,aa⟩ :=xqb ac hM
    (show (0:ℝ) < k by exact_mod_cast hk)
  refine ⟨C,hC,?_⟩
  intro P A θ a b c d Z hab hcd hZ hP hA hθ
  let E:=fun x:(Ico a b) × (Ico c d) => xcQ P A x.1 x.2
  let g:=fun p => ((A p).card:ℝ)/(p:ℝ)^2
  let L:=((b:ℝ) - a)+((d:ℝ) - c)
  have hL:0≤L:=add_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))
    (sub_nonneg.mpr (by exact_mod_cast hcd))
  have hg : ∀ p∈P,0≤g p∧g p≤1/2∧g p≤(k:ℝ)/p:=by
    intro p hp
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).1.pos
    have ai:((A p).card:ℝ)≤(k:ℝ)*p:=by exact_mod_cast hA p hp
    have hkp:2*(k:ℝ)≤p:=by exact_mod_cast (hP p hp).2.2
    have ag:g p≤(k:ℝ)/p:=by
      calc
        _≤((k:ℝ)*p)/(p:ℝ)^2:=
          div_le_div_of_nonneg_right ai (sq_nonneg _)
        _ = _:=by field_simp
    refine ⟨by dsimp [g]; positivity,?_,ag⟩
    exact ag.trans ((div_le_iff₀ hp0).mpr (by linarith))
  have h:=aa ((Ico a b) × (Ico c d)) P E (fun _ => 1)
    (((b:ℝ) - a)*((d:ℝ) - c)) Z g θ (by exact_mod_cast hZ)
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))
      (sub_nonneg.mpr (by exact_mod_cast hcd))) (by intros; norm_num)
    (fun p hp =>⟨(hP p hp).1,by exact_mod_cast (hP p hp).2.1⟩)
    (fun x => filter_subset _ _) hg hθ
  simp only [one_mul] at h
  have bX:(∑ x:(Ico a b) × (Ico c d),∏ p∈E x,θ p) =
      ∑ r∈Ico a b,∑ s∈Ico c d,∏ p∈xcQ P A r s,θ p:=
    xpf a b c d (fun r s => ∏ p∈xcQ P A r s,θ p)
  rw [bX] at h
  have heq:P.powerset.filter (fun D => ((∏ p∈D,p:ℕ):ℝ)≤(Z:ℝ)) =
      P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤Z):=by
    ext D
    simp only [mem_filter,Nat.cast_le]
  rw [heq] at h
  have hrem:(∑ D∈P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤Z),
      |xbX E (fun _ => 1) (((b:ℝ) - a)*((d:ℝ) - c)) g D|) ≤
      2*(L+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
    calc
      _ ≤ ∑ D∈P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤Z),
          2*(L+2*Z)*(k:ℝ)^D.card:=by
        apply sum_le_sum
        intro D hD
        have hDP:=mem_powerset.mp (mem_filter.mp hD).1
        have hdZ:(∏ p∈D,(p:ℝ))≤Z:=by
          rw [← Nat.cast_prod]
          exact_mod_cast (mem_filter.mp hD).2
        apply (xmx P (fun p hp => (hP p hp).1) A k hA hab hcd hDP).trans
        dsimp only [L]
        nlinarith [pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) D.card]
      _=2*(L+2*Z) * ∑ D∈P.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤Z),
          (k:ℝ)^D.card:=(mul_sum _ _ _).symm
      _≤2*(L+2*Z)*((Z+1:ℝ)*(Z:ℝ)^k):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast xob P (fun p hp => (hP p hp).1) k Z
      _ = _:=by ring
  apply h.trans
  dsimp only [g,L] at hrem ⊢
  simpa only [mul_assoc] using add_le_add le_rfl hrem
end
section
open Finset
theorem xgH {ι:Type*} [Fintype ι] [DecidableEq ι]
    {Ω:ι→ Type*} [∀ i,Fintype (Ω i)] (μ F : ∀ i,Ω i→ℝ) :
    (∑ ω,xbC μ ω * ∏ i,F i (ω i)) =
      ∏ i,∑ x,μ i x*F i x:=by
  simp_rw [xbC,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x*F i x)).symm
end
section
open Finset
theorem xnh
    (ac:PI.xaP)
    (hM:PI.xae) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C∧∀ (P:Finset ℕ) (Ω:P→ Type) [∀ p,Fintype (Ω p)]
      (μ : ∀ p,Ω p→ℝ) (A : ∀ p:P,Ω p→ Finset (ZMod p.val × ZMod p.val))
      (a b c d Z:ℕ),a≤b→ c≤d→2≤Z→
      (∀ p∈P,p.Prime∧p≤Z∧2*k≤p)→
      (∀ p x,0 ≤ μ p x)→(∀ p,∑ x,μ p x=1)→
      (∀ p x,(A p x).card≤k*p.val)→
      (∑ r∈Ico a b,∑ s∈Ico c d,∏ p:P,∑ x,μ p x *
        (if ((r:ZMod p.val),(s:ZMod p.val))∈A p x then 0 else 1)) ≤
      C*((b:ℝ) - a)*((d:ℝ) - c)*(∏ p:P,∑ x,μ p x *
        (1 - ((A p x).card:ℝ)/(p.val:ℝ)^2)) +
      2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,aa⟩ :=xpX ac hM hk
  refine ⟨C,hC,?_⟩
  intro P Ω _ μ A a b c d Z hab hcd hZ hP hμ hμ1 hA
  let R:=2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k
  let roots (ω : ∀ p,Ω p) (q:ℕ):Finset (ZMod q × ZMod q):=
    if hq:q∈P then A ⟨q,hq⟩ (ω ⟨q,hq⟩) else ∅
  have bb (ω : ∀ p,Ω p) (p:P):roots ω p.val=A p (ω p):=by
    simp [roots,p.property]
  have ae (ω : ∀ p,Ω p) (r s:ℕ) :
      (∏ p∈xcQ P (roots ω) r s,(0:ℝ)) =
        ∏ p:P,if ((r:ZMod p.val),(s:ZMod p.val))∈A p (ω p) then 0 else 1:=by
    calc
      _ = ∏ p∈P,if ((r:ZMod p),(s:ZMod p))∈roots ω p then (0:ℝ) else 1:=by
        simp only [xcQ,prod_filter]
      _ = ∏ p:P,if ((r:ZMod p.val),(s:ZMod p.val))∈roots ω p.val then (0:ℝ) else 1:=
        (P.prod_coe_sort (fun p:ℕ =>
          if ((r:ZMod p),(s:ZMod p))∈roots ω p then (0:ℝ) else 1)).symm
      _ = _:=by simp_rw [bb]
  have ax (ω : ∀ p,Ω p) :
      (∑ r∈Ico a b,∑ s∈Ico c d,∏ p:P,
        if ((r:ZMod p.val),(s:ZMod p.val))∈A p (ω p) then (0:ℝ) else 1) ≤
        C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))+R:=by
    have h:=aa P (roots ω) (fun _ => 0) a b c d Z hab hcd hZ hP
      (fun p hp => by simpa [roots,hp] using hA ⟨p,hp⟩ (ω ⟨p,hp⟩))
      (by intros; norm_num)
    simp_rw [ae] at h
    simpa only [mul_zero,add_zero,
      ← P.prod_coe_sort (fun p:ℕ => 1 - ((roots ω p).card:ℝ)/(p:ℝ)^2),bb] using h
  calc
    _ = ∑ ω,xbC μ ω *
        (∑ r∈Ico a b,∑ s∈Ico c d,∏ p:P,
          if ((r:ZMod p.val),(s:ZMod p.val))∈A p (ω p) then (0:ℝ) else 1):=by
      symm
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro r _
      rw [sum_comm]
      apply sum_congr rfl
      intro s _
      exact (xgH μ
        (fun p x => if ((r:ZMod p.val),(s:ZMod p.val))∈A p x then 0 else 1))
    _ ≤ ∑ ω,xbC μ ω *
        (C*((b:ℝ) - a)*((d:ℝ) - c) *
          (∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))+R):=by
      apply sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (ax ω) (xfm μ hμ ω)
    _ = _:=by
      simp_rw [mul_add,sum_add_distrib]
      have aA:(∑ ω,xbC μ ω *
          (C*((b:ℝ) - a)*((d:ℝ) - c) *
            ∏ p:P,(1 - ((A p (ω p)).card:ℝ)/(p.val:ℝ)^2))) =
          C*((b:ℝ) - a)*((d:ℝ) - c) * ∏ p:P,∑ x,μ p x *
            (1 - ((A p x).card:ℝ)/(p.val:ℝ)^2):=by
        rw [← xgH,mul_sum]
        apply sum_congr rfl
        intro ω _
        ring
      rw [aA,← sum_mul,xfn μ hμ1,one_mul]
      dsimp [R]
      ring
end
section
open Finset
theorem xnD {α:Type*} [Fintype α] [DecidableEq α]
    (hα:0 < Fintype.card α) (T:Finset α) :
    (∑ x:α,(if x∈T then (0:ℝ) else 1))/Fintype.card α =
      1 - (T.card:ℝ)/Fintype.card α:=by
  have hx (x:α):(if x∈T then (0:ℝ) else 1) =
      1 - (if x∈T then (1:ℝ) else 0):=by split_ifs <;> norm_num
  simp_rw [hx]
  rw [sum_sub_distrib]
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,
    sum_ite_mem,sum_const]
  have ai:(Fintype.card α:ℝ) ≠ 0:=by exact_mod_cast hα.ne'
  simp [sub_div,ai]
end
section
open Finset
theorem xgj {ι α:Type*} [DecidableEq ι] [DecidableEq α]
    (I:Finset ι) (F:ι→ Finset α) (θ:ι→ℝ) (x:α) :
    (∑ S∈I.powerset,xac I (fun i => 1 - θ i) S *
      (if x∈S.biUnion F then 0 else 1)) =
      ∏ i∈I.filter (fun i => x∈F i),θ i:=by
  classical
  let E:=I.filter (fun i => x∈F i)
  have hid (S:Finset ι) (hS:S ⊆ I) :
      xbo S E=if x∈S.biUnion F then 0 else 1:=by
    have hiff:Disjoint S E↔x ∉ S.biUnion F:=by
      constructor
      · intro h hx
        obtain ⟨i,hiS,hi⟩ :=mem_biUnion.mp hx
        exact disjoint_left.mp h hiS (mem_filter.mpr ⟨hS hiS,hi⟩)
      · intro h
        apply disjoint_left.mpr
        intro i hiS hiE
        exact h (mem_biUnion.mpr ⟨i,hiS,(mem_filter.mp hiE).2⟩)
    unfold xbo
    by_cases hx:x∈S.biUnion F
    · have hn : ¬ Disjoint S E:=fun h => (hiff.mp h) hx
      simp [hn,hx]
    · simp [hiff.mpr hx,hx]
  have h:=xge I E (filter_subset _ _) θ
  apply Eq.trans _ h
  apply sum_congr rfl
  intro S hS
  rw [hid S (mem_powerset.mp hS)]
theorem xiU {ι α:Type*} [DecidableEq ι]
    [Fintype α] [DecidableEq α] (hα:0 < Fintype.card α)
    (I:Finset ι) (F:ι→ Finset α) (θ:ι→ℝ) :
    (∑ S∈I.powerset,xac I (fun i => 1 - θ i) S *
      (1 - ((S.biUnion F).card:ℝ)/Fintype.card α)) =
      (∑ x:α,∏ i∈I.filter (fun i => x∈F i),θ i)/Fintype.card α:=by
  simp_rw [← xnD hα,← mul_div_assoc]
  rw [← sum_div]
  congr 1
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  exact xgj I F θ x
end
section
open Finset
noncomputable def xcY {p:ℕ} [NeZero p] (a b c:ZMod p) :
    Finset (ZMod p × ZMod p):=univ.filter (fun x => a*x.1+b*x.2=c)
theorem xhV {p:ℕ} (hp:p.Prime)
    (a b c:ZMod p) (bu:a ≠ 0∨b ≠ 0) :
    letI:NeZero p:=⟨hp.ne_zero⟩
    (xcY a b c).card≤p:=by
  let:Fact p.Prime:=⟨hp⟩
  let:NeZero p:=⟨hp.ne_zero⟩
  change (xcY a b c).card≤p
  rcases bu with ha | hb
  · have hinj:Set.InjOn Prod.snd (↑(xcY a b c):Set (ZMod p × ZMod p)):=by
      intro x hx y hy hxy
      apply Prod.ext _ hxy
      have hx':=(mem_filter.mp hx).2
      have hy':=(mem_filter.mp hy).2
      rw [hxy] at hx'
      have heq:a*x.1=a*y.1:=by linear_combination hx' - hy'
      exact mul_left_cancel₀ ha heq
    calc
      _=((xcY a b c).image Prod.snd).card:=(card_image_iff.mpr hinj).symm
      _≤(univ:Finset (ZMod p)).card:=card_le_card (subset_univ _)
      _=p:=by simp
  · have hinj:Set.InjOn Prod.fst (↑(xcY a b c):Set (ZMod p × ZMod p)):=by
      intro x hx y hy hxy
      apply Prod.ext hxy
      have hx':=(mem_filter.mp hx).2
      have hy':=(mem_filter.mp hy).2
      rw [hxy] at hx'
      have heq:b*x.2=b*y.2:=by linear_combination hx' - hy'
      exact mul_left_cancel₀ hb heq
    calc
      _=((xcY a b c).image Prod.fst).card:=(card_image_iff.mpr hinj).symm
      _≤(univ:Finset (ZMod p)).card:=card_le_card (subset_univ _)
      _=p:=by simp
end
section
open Finset
noncomputable def xdN {k:ℕ} {α:Type*} [DecidableEq α]
    (F:Fin k→ Finset α) (θ:Fin k→ℝ) (x:α):ℝ:=
  ∏ i∈univ.filter (fun i => x∈F i),θ i
theorem xly
    (ac:PI.xaP)
    (hM:PI.xae) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C∧∀ (P:Finset ℕ)
      (F : ∀ p:P,Fin k→ Finset (ZMod p.val × ZMod p.val))
      (θ:P→ Fin k→ℝ) (a b c d Z:ℕ),a≤b→ c≤d→2≤Z→
      (∀ p∈P,p.Prime∧p≤Z∧2*k≤p)→
      (∀ p i,(F p i).card≤p.val)→(∀ p i,0 ≤ θ p i∧θ p i≤1)→
      (∑ r∈Ico a b,∑ s∈Ico c d,∏ p:P,
        xdN (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val))) ≤
      C*((b:ℝ) - a)*((d:ℝ) - c) *
        (∏ p:P,(∑ r∈range p.val,∑ s∈range p.val,
          xdN (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)))/(p.val:ℝ)^2) +
      2*(((b:ℝ) - a)+((d:ℝ) - c)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  classical
  obtain ⟨C,hC,aa⟩ :=xnh ac hM hk
  refine ⟨C,hC,?_⟩
  intro P F θ a b c d Z hab hcd hZ hP hF hθ
  let I:Finset (Fin k):=univ
  let Ω:={S:Finset (Fin k) // S∈I.powerset}
  let μ (p:P) (S:Ω):=xac I (fun i => 1 - θ p i) S.val
  let A (p:P) (S:Ω):=S.val.biUnion (F p)
  have hμ (p:P) (S:Ω):0 ≤ μ p S:=
    xbj (mem_powerset.mp S.property) (by
      intro i _
      constructor <;> linarith [(hθ p i).1,(hθ p i).2])
  have hμ1 (p:P) : ∑ S:Ω,μ p S=1:=by
    rw [I.powerset.sum_coe_sort (fun S => xac I (fun i => 1 - θ p i) S)]
    exact xea I _
  have hA (p:P) (S:Ω):(A p S).card≤k*p.val:=by
    calc
      _ ≤ ∑ i∈S.val,(F p i).card:=card_biUnion_le
      _ ≤ ∑ _i∈S.val,p.val:=sum_le_sum (fun i _ => hF p i)
      _=S.val.card*p.val:=by simp
      _≤I.card*p.val:=Nat.mul_le_mul_right _ (card_le_card (mem_powerset.mp S.property))
      _ = _:=by simp [I]
  have ax (p:P) (r s:ℕ) :
      (∑ S:Ω,μ p S*(if ((r:ZMod p.val),(s:ZMod p.val))∈A p S then 0 else 1)) =
        xdN (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)):=by
    change (∑ S:Ω,xac I (fun i => 1 - θ p i) S.val *
      (if ((r:ZMod p.val),(s:ZMod p.val))∈S.val.biUnion (F p) then 0 else 1)) = _
    rw [I.powerset.sum_coe_sort (fun S => xac I (fun i => 1 - θ p i) S *
      (if ((r:ZMod p.val),(s:ZMod p.val))∈S.biUnion (F p) then 0 else 1))]
    exact xgj I (F p) (θ p) _
  have df (p:P) :
      (∑ S:Ω,μ p S*(1 - ((A p S).card:ℝ)/(p.val:ℝ)^2)) =
        (∑ r∈range p.val,∑ s∈range p.val,
          xdN (F p) (θ p) ((r:ZMod p.val),(s:ZMod p.val)))/(p.val:ℝ)^2:=by
    let:NeZero p.val:=⟨(hP p.val p.property).1.ne_zero⟩
    have h:=xiU
      (show 0 < Fintype.card (ZMod p.val × ZMod p.val) by
        simp only [Fintype.card_prod,ZMod.card]
        exact Nat.mul_pos (hP p.val p.property).1.pos (hP p.val p.property).1.pos) I (F p) (θ p)
    simp only [Fintype.card_prod,ZMod.card,← pow_two,Nat.cast_pow] at h
    change (∑ S:Ω,xac I (fun i => 1 - θ p i) S.val *
      (1 - ((S.val.biUnion (F p)).card:ℝ)/(p.val:ℝ)^2)) = _
    rw [I.powerset.sum_coe_sort (fun S => xac I (fun i => 1 - θ p i) S *
      (1 - ((S.biUnion (F p)).card:ℝ)/(p.val:ℝ)^2)),h]
    congr 1
    have hres (f:ZMod p.val→ℝ):(∑ x,f x) = ∑ n∈range p.val,f n:=by
      exact_mod_cast xfF (fun x => (f x:ℂ))
    rw [Fintype.sum_prod_type]
    simp_rw [hres]
    rfl
  have h:=aa P (fun _ => Ω) μ A a b c d Z hab hcd hZ hP hμ hμ1 hA
  simpa only [ax,df] using h
end
section
open Finset
noncomputable def xdF {k p:ℕ} (a b c:Fin k→ ZMod p)
    (θ:Fin k→ℝ) (r s:ZMod p):ℝ:=
  ∏ i,if a i*r+b i*s=c i then θ i else 1
theorem xhW
    (ac:PI.xaP)
    (hM:PI.xae) {k:ℕ} (hk:0 < k) :
    ∃ C:ℝ,0 < C∧∀ (P:Finset ℕ)
      (a b c : ∀ p:P,Fin k→ ZMod p.val) (θ:P→ Fin k→ℝ)
      (u v w x Z:ℕ),u≤v→ w≤x→2≤Z→
      (∀ p∈P,p.Prime∧p≤Z∧2*k≤p)→
      (∀ p i,a p i ≠ 0∨b p i ≠ 0)→
      (∀ p i,0 ≤ θ p i∧θ p i≤1)→
      (∑ r∈Ico u v,∑ s∈Ico w x,∏ p:P,
        xdF (a p) (b p) (c p) (θ p) (r:ZMod p.val) (s:ZMod p.val)) ≤
      C*((v:ℝ) - u)*((x:ℝ) - w) *
        (∏ p:P,(∑ r∈range p.val,∑ s∈range p.val,
          xdF (a p) (b p) (c p) (θ p)
            (r:ZMod p.val) (s:ZMod p.val))/(p.val:ℝ)^2) +
      2*(((v:ℝ) - u)+((x:ℝ) - w)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^k:=by
  obtain ⟨C,hC,aa⟩ :=xly ac hM hk
  refine ⟨C,hC,?_⟩
  intro P a b c θ u v w x Z huv hwx hZ hP bu hθ
  classical
  let : ∀ p:P,NeZero p.val:=fun p =>⟨(hP p.val p.property).1.ne_zero⟩
  let F:=fun (p:P) (i:Fin k) => xcY (a p i) (b p i) (c p i)
  have hF (p:P) (i:Fin k):(F p i).card≤p.val:=
    xhV (hP p.val p.property).1 _ _ _ (bu p i)
  have heq (p:P) (r s:ZMod p.val) :
      xdN (F p) (θ p) (r,s)=xdF (a p) (b p) (c p) (θ p) r s:=by
    simp [xdN,F,xcY,prod_filter,xdF]
  simpa only [heq] using aa P F θ u v w x Z huv hwx hZ hP hF hθ
end
section
open Finset
open Classical in
noncomputable def xar {α:Type*} (t:ℝ) (a x:α):ℝ:=
  if x=a then t else 1
open Classical in
theorem xpg {α:Type*} [Fintype α] (t:ℝ) (a:α) :
    ∑ x:α,xar t a x=(Fintype.card α:ℝ) - 1+t:=by
  have heq (x:α):xar t a x=1+(if x=a then t - 1 else 0):=by
    by_cases h:x=a <;> simp [xar,h]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
open Classical in
theorem xph {α:Type*} [Fintype α] (t u:ℝ) (a b:α)
    (hab:a ≠ b) :
    ∑ x:α,xar t a x*xar u b x =
      (Fintype.card α:ℝ) - 2+t+u:=by
  have heq (x:α):xar t a x*xar u b x =
      1+(if x=a then t - 1 else 0)+(if x=b then u - 1 else 0):=by
    by_cases ha:x=a <;> by_cases hb:x=b
    · exact False.elim (hab (ha.symm.trans hb))
    all_goals simp [xar,ha,hb,hab,Ne.symm hab]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
end
section
open Finset
theorem xcW {α:Type*} (a x:α) {t:ℝ} (ht:0≤t) :
    0≤xar t a x:=by
  classical
  unfold xar
  split_ifs <;> positivity
theorem xfE {α:Type*} (a x:α) {t:ℝ} (ht:t≤1) :
    xar t a x≤1:=by
  classical
  unfold xar
  split_ifs <;> linarith
theorem xmt {x d:ℝ} (hx:0≤x) (cD:x≤1/2)
    (hd:0≤d) (hd1:d≤1) :
    1≤(1 - d*x)^3*(1+24*x):=by
  have hdx:0≤d*x:=mul_nonneg hd hx
  have eF:d*x≤x:=mul_le_of_le_one_left hx hd1
  have dd:(1/8:ℝ)≤(1 - d*x)^3:=by
    have h:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2)
      (show (1/2:ℝ)≤1 - d*x by linarith) 3
    norm_num at h
    exact h
  have eD:1 - 3*x≤(1 - d*x)^3:=by
    have ae:=mul_nonneg (sq_nonneg (d*x)) (show 0≤3 - d*x by linarith)
    nlinarith
  have eH:=mul_le_mul_of_nonneg_left dd (show 0≤24*x by positivity)
  nlinarith
end
section
open Finset
theorem primeProduct_dvd_iff (D:Finset ℕ) (hD : ∀ p∈D,p.Prime) (n:ℕ) :
    (∏ p∈D,p)∣n↔∀ p∈D,p∣n:=by
  refine ⟨fun h p hp => (dvd_prod_of_mem id hp).trans h,?_⟩
  intro h
  by_cases hn:n=0
  · simp [hn]
  have hsub:D ⊆ n.primeFactors:=fun p hp => (hD p hp).mem_primeFactors (h p hp) hn
  exact (prod_dvd_prod_of_subset _ _ id hsub).trans (Nat.prod_primeFactors_dvd n)
open Classical in
theorem xkR (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b:ℕ→ℝ) (n:ℕ) :
    (∏ p∈P,if p∣n then 1+b p else 1) =
      ∑ D∈P.powerset,if (∏ p∈D,p)∣n then ∏ p∈D,b p else 0:=by
  have heq (p:ℕ):(if p∣n then 1+b p else 1) =
      1+(if p∣n then b p else 0):=by split_ifs <;> simp
  simp_rw [heq]
  rw [prod_one_add]
  apply sum_congr rfl
  intro D hD
  rw [prod_ite_zero]
  simp only [primeProduct_dvd_iff D (fun p hp => hP p (mem_powerset.mp hD hp))]
open Classical in
theorem xkS (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (b:ℕ→ℝ) (hb : ∀ p∈P,0≤b p) (U:ℕ) :
    (∑ n∈ Ioc 0 U,∏ p∈P,if p∣n then 1+b p else 1) ≤
      (U:ℝ) * ∏ p∈P,(1+b p/p):=by
  simp_rw [xkR P hP b]
  rw [sum_comm]
  calc
    _ = ∑ D∈P.powerset,
        ((U/(∏ p∈D,p):ℕ):ℝ) * ∏ p∈D,b p:=by
      apply sum_congr rfl
      intro D _
      rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ D∈P.powerset,((U:ℝ)/(∏ p∈D,p)) * ∏ p∈D,b p:=by
      apply sum_le_sum
      intro D hD
      apply mul_le_mul_of_nonneg_right Nat.cast_div_le
      exact prod_nonneg (fun p hp => hb p (mem_powerset.mp hD hp))
    _=(U:ℝ) * ∑ D∈P.powerset,∏ p∈D,(b p/p):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro D _
      rw [prod_div_distrib,Nat.cast_prod]
      ring
    _ = _:=by rw [← prod_one_add]
end
section
open Finset
noncomputable def xas (C:ℝ) (j:ℕ):ℝ:=
  ∏ p∈j.primeFactors,(1+C/p)
theorem xdl {C:ℝ} (hC:0≤C) (j:ℕ) :
    1≤xas C j:=by
  exact Finset.one_le_prod (fun p _ => le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p)))
theorem xgQ {C:ℝ} (hC:0≤C) (r:ℕ)
    {p:ℕ} (hp:1≤p) :
    0≤(1+C/p)^r - 1∧
      (1+C/p)^r - 1≤((r:ℝ)*C*(1+C)^(r - 1))/p:=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast hp
  have hx:1≤1+C/p:=le_add_of_nonneg_right (div_nonneg hC (Nat.cast_nonneg p))
  have aI:1+C/p≤1+C:=by
    linarith [div_le_self hC hp1]
  have hn:0≤(1+C/p)^r - 1:=by
    exact sub_nonneg.mpr (one_le_pow₀ hx)
  refine ⟨hn,?_⟩
  have h:=abs_pow_sub_pow_le (1+C/(p:ℝ)) 1 r
  simp only [one_pow,abs_of_nonneg hn,abs_of_nonneg (by positivity:0≤1+C/(p:ℝ)),
    abs_one,max_eq_left hx,add_sub_cancel_left,abs_of_nonneg (by positivity:0≤C/(p:ℝ))] at h
  calc
    _≤C/(p:ℝ)*r*(1+C/p)^(r - 1):=h
    _≤C/(p:ℝ)*r*(1+C)^(r - 1):=by gcongr
    _ = _:=by ring
open Classical in
theorem xhw {C:ℝ} (hC:0≤C) (r U:ℕ) :
    (∑ j∈ Ioc 0 U,xas C j^r) ≤
      Real.exp ((r:ℝ)*C*(1+C)^(r - 1))*U:=by
  let P:=Nat.primesLE U
  let b:=fun p:ℕ => (1+C/(p:ℝ))^r - 1
  let K:=(r:ℝ)*C*(1+C)^(r - 1)
  have hK:0≤K:=by dsimp [K]; positivity
  have hP (p:ℕ) (hp:p∈P):p.Prime:=(Nat.mem_primesLE.mp hp).2
  have hb (p:ℕ) (hp:p∈P):0≤b p:=
    (xgQ hC r (hP p hp).one_le).1
  have cM (p:ℕ) (hp:p∈P):b p/p≤K/(p:ℝ)^2:=by
    have h:=div_le_div_of_nonneg_right
      (xgQ hC r (hP p hp).one_le).2 (Nat.cast_nonneg p)
    simpa [b,K,div_div,pow_two] using h
  have hsum:(∑ p∈P,b p/p)≤K:=by
    calc
      _ ≤ ∑ p∈P,K/(p:ℝ)^2:=sum_le_sum cM
      _=K * ∑ p∈P,1/(p:ℝ)^2:=by simp_rw [div_eq_mul_inv]; rw [mul_sum]; simp
      _≤K*1:=mul_le_mul_of_nonneg_left
        (by
          simpa using xeq P (by norm_num:(1:ℕ) ≠ 0)
            (fun p hp => (hP p hp).one_lt)) hK
      _=K:=mul_one _
  have ae:(∏ p∈P,(1+b p/p))≤Real.exp K:=by
    calc
      _ ≤ ∏ p∈P,Real.exp (b p/p):=Finset.prod_le_prod
        (fun p hp => by have:=hb p hp; positivity)
        (fun p _ => by simpa [add_comm] using Real.add_one_le_exp (b p/p))
      _=Real.exp (∑ p∈P,b p/p):=(Real.exp_sum _ _).symm
      _ ≤ _:=Real.exp_le_exp.mpr hsum
  have heq (j:ℕ) (hj:j∈ Ioc 0 U):xas C j^r =
      ∏ p∈P,if p∣j then 1+b p else 1:=by
    have hj0:j ≠ 0:=Nat.ne_of_gt (mem_Ioc.mp hj).1
    have hfac:j.primeFactors=P.filter (fun p => p∣j):=by
      ext p
      simp only [P,mem_filter,Nat.mem_primesLE,Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp,hd,_⟩
        exact ⟨⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hj0) hd).trans (mem_Ioc.mp hj).2,hp⟩,hd⟩
      · rintro ⟨⟨_,hp⟩,hd⟩
        exact ⟨hp,hd,hj0⟩
    rw [xas,hfac,← prod_pow,prod_filter]
    apply prod_congr rfl
    intro p _
    simp [b]
  calc
    _ = ∑ j∈ Ioc 0 U,∏ p∈P,if p∣j then 1+b p else 1:=sum_congr rfl heq
    _≤(U:ℝ) * ∏ p∈P,(1+b p/p):=xkS P hP b hb U
    _≤(U:ℝ)*Real.exp K:=mul_le_mul_of_nonneg_left ae (Nat.cast_nonneg U)
    _ = _:=by ring
end
section
open Finset
theorem xhj {p:ℕ} [NeZero p] (f:ZMod p→ℝ) :
    (∑ r:ZMod p,f r) = ∑ n∈range p,f n:=by
  have h:=xfF (fun r => (f r:ℂ))
  exact_mod_cast h
theorem xnk {p:ℕ} [NeZero p]
    (f:ZMod p→ ZMod p→ℝ) :
    (∑ r:ZMod p,∑ s:ZMod p,f r s) =
      ∑ m∈range p,∑ n∈range p,f m n:=by
  rw [xhj]
  apply sum_congr rfl
  intro m _
  exact xhj _
end
section
open Filter Finset
open scoped Topology
noncomputable def xam (B:ℕ):ℝ:=Real.log (xaB B)
noncomputable def primePrefix (B:ℕ) (g:ℝ) (S:Finset ℕ):Finset ℕ:=
  if g < 1 then S.filter (fun p:ℕ => Real.log p≤(B:ℝ)^g) else S
noncomputable def xan (B i:ℕ):ℝ:=
  (2:ℝ)^i*Real.log (xab B)
def xaf (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Prop:=
  (∀ i∈ Icc 1 L,(((i:ℝ)/L)/2 - τ)*xam B ≤
      (primePrefix B ((i:ℝ)/L) S).card∧
    ((primePrefix B ((i:ℝ)/L) S).card:ℝ) ≤
      (((i:ℝ)/L)/2+τ)*xam B)∧
  (∀ i:ℕ,(2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C ≤
    ((S.filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ))
noncomputable def xav (B n:ℕ):Finset ℕ:=
  (xaa B).filter (fun p => p∣n)
noncomputable def xbW (B:ℕ) (S:Finset ℕ):ℝ:=
  xaB B^(1/2:ℝ)*(1/2:ℝ)^S.card
open Classical in
noncomputable def xaO (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):ℝ:=
  if xaf B L τ C S then xbW B S else 0
open Classical in
noncomputable def xaT (B L:ℕ) (τ C:ℝ) (n:ℕ):ℝ:=
  if xaf B L τ C (xav B n) then xaD B n else 0
theorem xnq (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    0≤xaO B L τ C S:=by
  unfold xaO xbW
  split_ifs
  · exact mul_nonneg (Real.rpow_nonneg (by unfold xaB; positivity) _) (by positivity)
  · rfl
theorem xex {B n:ℕ} (hn:n ≠ 0) :
    xav B n=n.primeFactors∩xaa B:=by
  classical
  ext p
  simp only [xav,mem_filter,mem_inter]
  constructor
  · rintro ⟨hp,hpn⟩
    exact ⟨(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.mem_primeFactors hpn hn,hp⟩
  · rintro ⟨hp,hP⟩
    exact ⟨hP,(Nat.mem_primeFactors.mp hp).2.1⟩
theorem xhc (B:ℕ) (g:ℝ) (S T:Finset ℕ) :
    primePrefix B g (S∩T)=S∩primePrefix B g T:=by
  classical
  unfold primePrefix
  split_ifs
  · ext p
    simp only [mem_filter,mem_inter]
    tauto
  · rfl
end
section
open Finset
open Classical in
theorem xpt {p:ℕ} [Fact p.Prime]
    (j:ZMod p) (hj:j ≠ 0) (t u v:ℝ) :
    (∑ b:ZMod p,∑ c:ZMod p,
      xar t 0 b*xar u 0 c*xar v 0 (b+j*c)) =
      u*((p:ℝ) - 1+t*v)+((p:ℝ) - 1)*((p:ℝ) - 2+t+v):=by
  rw [sum_comm]
  have hinner (c:ZMod p):(∑ b:ZMod p,
      xar t 0 b*xar u 0 c*xar v 0 (b+j*c)) =
      if c=0 then u*((p:ℝ) - 1+t*v) else (p:ℝ) - 2+t+v:=by
    by_cases hc:c=0
    · subst c
      simp only [mul_zero,add_zero,xar,ite_true]
      calc
        _=u * ∑ b:ZMod p,xar (t*v) 0 b:=by
          rw [mul_sum]
          apply sum_congr rfl
          intro b _
          by_cases hb:b=0 <;> simp [xar,hb]
          ring
        _ = _:=by rw [xpg,ZMod.card]
    · have bb:(0:ZMod p) ≠ -(j*c):=by
        intro h
        exact mul_ne_zero hj hc (neg_eq_zero.mp h.symm)
      have heq (b:ZMod p):xar v 0 (b+j*c)=xar v (-(j*c)) b:=by
        simp [xar,add_eq_zero_iff_eq_neg]
      simp only [hc,xar,ite_false,mul_one]
      change (∑ b:ZMod p,xar t 0 b*xar v 0 (b+j*c)) = _
      simp_rw [heq]
      simpa only [ZMod.card] using xph t v (0:ZMod p) (-(j*c)) bb
  simp_rw [hinner]
  have heq (c:ZMod p) :
      (if c=0 then u*((p:ℝ) - 1+t*v) else (p:ℝ) - 2+t+v) =
      ((p:ℝ) - 2+t+v) +
        (if c=0 then u*((p:ℝ) - 1+t*v) - ((p:ℝ) - 2+t+v) else 0):=by
    by_cases hc:c=0 <;> simp [hc]
  simp_rw [heq]
  simp only [sum_add_distrib,sum_const,card_univ,ZMod.card,nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
  ring
noncomputable def xdu {p:ℕ} [NeZero p]
    (j:ZMod p) (t u v:ℝ):ℝ:=
  (∑ b:ZMod p,∑ c:ZMod p,
    xar t 0 b*xar u 0 c*xar v 0 (b+j*c))/(p:ℝ)^2
theorem xmn {p:ℕ} [NeZero p]
    (j:ZMod p) {t u v:ℝ} (_ht:0≤t) (ht1:t≤1)
    (hu:0≤u) (hu1:u≤1) (hv:0≤v) (hv1:v≤1) :
    xdu j t u v≤1:=by
  have hp0:(0:ℝ) < p:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  apply (div_le_one (sq_pos_of_pos hp0)).mpr
  calc
    _ ≤ ∑ _b:ZMod p,∑ _c:ZMod p,(1:ℝ):=by
      apply sum_le_sum
      intro b _
      apply sum_le_sum
      intro c _
      have htu:xar t 0 b*xar u 0 c≤1:=by
        simpa only [mul_one] using mul_le_mul (xfE _ _ ht1)
          (xfE _ _ hu1) (xcW _ _ hu) zero_le_one
      simpa only [mul_one] using mul_le_mul htu (xfE _ _ hv1)
        (xcW _ _ hv) zero_le_one
    _ = _:=by simp [pow_two]
theorem xmo {p:ℕ} [Fact p.Prime]
    (j:ZMod p) (hj:j ≠ 0) {t u v:ℝ} (ht:t≤1) (hu:u≤1) (hv:v≤1) :
    xdu j t u v ≤
      (1 - (1 - t)/p)*(1 - (1 - u)/p)*(1 - (1 - v)/p):=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).one_le
  have hp0:(0:ℝ) < p:=by linarith
  have heq:xdu j t u v =
      (1 - (1 - t)/p)*(1 - (1 - u)/p)*(1 - (1 - v)/p) -
        (1 - t)*(1 - u)*(1 - v)*((p:ℝ) - 1)/(p:ℝ)^3:=by
    unfold xdu
    rw [xpt j hj]
    field_simp
    ring
  rw [heq]
  exact sub_le_self _ (by positivity)
theorem xmm {p:ℕ} [Fact p.Prime]
    (j:ZMod p) {t u v:ℝ} (ht:0≤t) (ht1:t≤1)
    (hu:0≤u) (hu1:u≤1) (hv:0≤v) (hv1:v≤1) :
    xdu j t u v ≤
      (1 - (1 - t)/p)*(1 - (1 - u)/p)*(1 - (1 - v)/p) *
        (if j=0 then 1+24/(p:ℝ) else 1):=by
  by_cases hj:j=0
  · rw [if_pos hj]
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (Fact.out:p.Prime).two_le
    have hp0:(0:ℝ) < p:=by linarith
    have hx:1/(p:ℝ)≤1/2:=one_div_le_one_div_of_le (by norm_num) hp2
    have hc:1≤(1 - 1/(p:ℝ))^3*(1+24/(p:ℝ)):=by
      simpa only [one_mul,div_eq_mul_inv] using
        xmt (by positivity:(0:ℝ)≤1/p) hx (by norm_num:(0:ℝ)≤1) le_rfl
    have hmin:(1 - 1/(p:ℝ))^3 ≤
        (1 - (1 - t)/p)*(1 - (1 - u)/p)*(1 - (1 - v)/p):=by
      have aw:0≤1 - 1/(p:ℝ):=by linarith
      have ht' : 1 - 1/(p:ℝ)≤1 - (1 - t)/p:=by
        have:=div_nonneg ht hp0.le
        linarith [sub_div 1 t (p:ℝ)]
      have hu' : 1 - 1/(p:ℝ)≤1 - (1 - u)/p:=by
        have:=div_nonneg hu hp0.le
        linarith [sub_div 1 u (p:ℝ)]
      have hv' : 1 - 1/(p:ℝ)≤1 - (1 - v)/p:=by
        have:=div_nonneg hv hp0.le
        linarith [sub_div 1 v (p:ℝ)]
      calc
        _=(1 - 1/(p:ℝ))*(1 - 1/(p:ℝ))*(1 - 1/(p:ℝ)):=by ring
        _ ≤ _:=mul_le_mul (mul_le_mul ht' hu' aw (aw.trans ht')) hv' aw
          (mul_nonneg (aw.trans ht') (aw.trans hu'))
    exact (xmn j ht ht1 hu hu1 hv hv1).trans
      (hc.trans (mul_le_mul_of_nonneg_right hmin (by positivity)))
  · rw [if_neg hj,mul_one]
    exact xmo j hj ht1 hu1 hv1
end
section
open Finset
noncomputable def xdh (p j:ℕ) (t u v:ℝ):ℝ:=
  (∑ b∈range p,∑ c∈range p,
    xar t 0 (b:ZMod p)*xar u 0 (c:ZMod p) *
      xar v 0 ((b:ZMod p)+j*c))/(p:ℝ)^2
theorem xmk {p:ℕ} [NeZero p] (j:ℕ) (t u v:ℝ) :
    xdh p j t u v=xdu (j:ZMod p) t u v:=by
  unfold xdh xdu
  rw [xnk]
theorem xml (p j:ℕ) {t u v:ℝ}
    (ht:0≤t) (hu:0≤u) (hv:0≤v) :
    0≤xdh p j t u v:=by
  unfold xdh
  exact div_nonneg (sum_nonneg (fun _b _ => sum_nonneg (fun _c _ =>
    mul_nonneg (mul_nonneg (xcW _ _ ht) (xcW _ _ hu))
      (xcW _ _ hv)))) (sq_nonneg _)
open Classical in
theorem xmp (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (t u v:ℕ→ℝ) (ht : ∀ p∈P,0≤t p∧t p≤1)
    (hu : ∀ p∈P,0≤u p∧u p≤1) (hv : ∀ p∈P,0≤v p∧v p≤1)
    {j:ℕ} (hj:j ≠ 0) :
    (∏ p∈P,xdh p j (t p) (u p) (v p)) ≤
      (∏ p∈P,(1 - (1 - t p)/p))*(∏ p∈P,(1 - (1 - u p)/p)) *
        (∏ p∈P,(1 - (1 - v p)/p))*xas 24 j:=by
  have ao (p:ℕ) (hp:p∈P):xdh p j (t p) (u p) (v p) ≤
      (1 - (1 - t p)/p)*(1 - (1 - u p)/p)*(1 - (1 - v p)/p) *
        (if p∣j then 1+24/(p:ℝ) else 1):=by
    let:Fact p.Prime:=⟨hP p hp⟩
    rw [xmk]
    simpa only [ZMod.natCast_eq_zero_iff] using xmm (j:ZMod p)
      (ht p hp).1 (ht p hp).2 (hu p hp).1 (hu p hp).2 (hv p hp).1 (hv p hp).2
  have hs (f:ℕ→ℝ) (hf : ∀ p∈P,0≤f p) (p:ℕ) (hp:p∈P) :
      0≤1 - (1 - f p)/p:=by
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hP p hp).one_le
    have hp0:(0:ℝ) < p:=by linarith
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    linarith [hf p hp]
  have dk:(∏ p∈P,if p∣j then 1+24/(p:ℝ) else 1)≤xas 24 j:=by
    rw [← prod_filter]
    apply prod_le_prod_of_subset_of_one_le
    · intro p hp
      exact (hP p (mem_filter.mp hp).1).mem_primeFactors (mem_filter.mp hp).2 hj
    · intros; positivity
    · intro p _ _
      exact le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ∏ p∈P,(1 - (1 - t p)/p)*(1 - (1 - u p)/p)*(1 - (1 - v p)/p) *
        (if p∣j then 1+24/(p:ℝ) else 1):=Finset.prod_le_prod
      (fun p hp => xml p j (ht p hp).1 (hu p hp).1 (hv p hp).1) ao
    _=(∏ p∈P,(1 - (1 - t p)/p))*(∏ p∈P,(1 - (1 - u p)/p)) *
        (∏ p∈P,(1 - (1 - v p)/p)) * ∏ p∈P,if p∣j then 1+24/(p:ℝ) else 1:=by
      simp only [prod_mul_distrib]
    _ ≤ _:=mul_le_mul_of_nonneg_left dk
      (mul_nonneg (mul_nonneg (prod_nonneg (hs t (fun p hp => (ht p hp).1)))
        (prod_nonneg (hs u (fun p hp => (hu p hp).1))))
          (prod_nonneg (hs v (fun p hp => (hv p hp).1))))
noncomputable def xdQ (P:Finset ℕ) (t u v:ℕ→ℝ) (j b c:ℕ):ℝ:=
  ∏ p∈P,xar (t p) 0 (b:ZMod p)*xar (u p) 0 (c:ZMod p) *
    xar (v p) 0 ((b:ZMod p)+j*c)
theorem xmq
    (ac:PI.xaP)
    (hM:PI.xae) :
    ∃ C:ℝ,0 < C∧∀ (P:Finset ℕ) (t u v:ℕ→ℝ)
      (j l₁ r₁ l₂ r₂ Z:ℕ),j ≠ 0→ l₁≤r₁→ l₂≤r₂→2≤Z→
      (∀ p∈P,p.Prime∧p≤Z∧6≤p)→
      (∀ p∈P,0≤t p∧t p≤1)→
      (∀ p∈P,0≤u p∧u p≤1)→
      (∀ p∈P,0≤v p∧v p≤1)→
      (∑ b∈Ico l₁ r₁,∑ c∈Ico l₂ r₂,xdQ P t u v j b c) ≤
        C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂) *
          ((∏ p∈P,(1 - (1 - t p)/p))*(∏ p∈P,(1 - (1 - u p)/p)) *
            (∏ p∈P,(1 - (1 - v p)/p)))*xas 24 j +
          2*(((r₁:ℝ) - l₁)+((r₂:ℝ) - l₂)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3:=by
  obtain ⟨C,hC,aa⟩ :=xhW ac hM (by norm_num:0 < (3:ℕ))
  refine ⟨C,hC,?_⟩
  intro P t u v j l₁ r₁ l₂ r₂ Z hj hI hJ hZ hP ht hu hv
  classical
  let a:(p:P)→ Fin 3→ ZMod p.val:=fun _ => ![1,0,1]
  let b:(p:P)→ Fin 3→ ZMod p.val:=fun _ => ![0,1,j]
  let c:(p:P)→ Fin 3→ ZMod p.val:=fun _ => ![0,0,0]
  let θ:P→ Fin 3→ℝ:=fun p => ![t p.val,u p.val,v p.val]
  have bu (p:P) (i:Fin 3):a p i ≠ 0∨b p i ≠ 0:=by
    let:Fact p.val.Prime:=⟨(hP p.val p.property).1⟩
    fin_cases i <;> simp [a,b]
  have hθ (p:P) (i:Fin 3):0 ≤ θ p i∧θ p i≤1:=by
    fin_cases i
    · exact ht p.val p.property
    · exact hu p.val p.property
    · exact hv p.val p.property
  have heq (p:P) (r s:ZMod p.val) :
      xdF (a p) (b p) (c p) (θ p) r s =
        xar (t p.val) 0 r*xar (u p.val) 0 s *
          xar (v p.val) 0 (r+j*s):=by
    simp [xdF,a,b,c,θ,Fin.prod_univ_succ,xar,mul_assoc]
    split_ifs <;> rfl
  have hh:=aa P a b c θ l₁ r₁ l₂ r₂ Z hI hJ hZ hP bu hθ
  simp_rw [heq] at hh
  have bM (r s:ℕ):(∏ p:P,xar (t p.val) 0 (r:ZMod p.val) *
      xar (u p.val) 0 (s:ZMod p.val) *
        xar (v p.val) 0 ((r:ZMod p.val)+j*s))=xdQ P t u v j r s:=
    P.prod_coe_sort (fun p:ℕ => xar (t p) 0 (r:ZMod p) *
      xar (u p) 0 (s:ZMod p)*xar (v p) 0 ((r:ZMod p)+j*s))
  simp_rw [bM] at hh
  change _≤C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂) *
    (∏ p:P,xdh p.val j (t p.val) (u p.val) (v p.val))+_ at hh
  rw [P.prod_coe_sort (fun p:ℕ => xdh p j (t p) (u p) (v p))] at hh
  refine hh.trans (add_le_add ?_ le_rfl)
  have ae:=xmp P (fun p hp => (hP p hp).1) t u v ht hu hv hj
  have cJ:0≤C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂):=
    mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast hI)))
      (sub_nonneg.mpr (by exact_mod_cast hJ))
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ae cJ
end
section
open Finset
noncomputable def xdj (Q:Finset ℕ) (n:ℕ):ℕ:=
  (n.primeFactors∩Q).card
noncomputable def xcx (Q:Finset ℕ) (s:ℝ) (p:ℕ):ℝ:=
  if p∈Q then (1/2:ℝ)*Real.exp s else 1/2
noncomputable def xbZ (B:ℕ) (Q:Finset ℕ) (s:ℝ) (n:ℕ):ℝ:=
  xaD B n*Real.exp (s*xdj Q n)
noncomputable def xbc (P:ℕ) (Q:Finset ℕ) (s:ℝ) (p:ℕ):ℝ:=
  if p≤P then 0 else xcx Q s p
theorem xgv {B n:ℕ} (hn:n ≠ 0) (g:ℝ) :
    (primePrefix B g (xav B n)).card =
      xdj (primePrefix B g (xaa B)) n:=by
  rw [xex hn,xhc]
  rfl
theorem xkg {B n:ℕ} (hn:n ≠ 0) (Y:ℝ) :
    ((xav B n).filter (fun p:ℕ => Y < Real.log p)).card =
      xdj ((xaa B).filter (fun p:ℕ => Y < Real.log p)) n:=by
  classical
  rw [xex hn]
  congr 1
  ext p
  simp only [mem_filter,mem_inter]
  tauto
theorem xfU (Q:Finset ℕ) {s:ℝ} (hs:Real.exp s≤2) (p:ℕ) :
    0≤xcx Q s p∧xcx Q s p≤1:=by
  unfold xcx
  split_ifs <;> constructor <;> nlinarith [Real.exp_pos s]
theorem xcJ (P:ℕ) (Q:Finset ℕ) {s:ℝ} (hs:Real.exp s≤2) (p:ℕ) :
    0≤xbc P Q s p∧xbc P Q s p≤1:=by
  unfold xbc
  split_ifs
  · norm_num
  · exact xfU Q hs p
theorem xpz (S Q:Finset ℕ) (s:ℝ) :
    (∏ p∈S,xcx Q s p) =
      (1/2:ℝ)^S.card*Real.exp (s*(S∩Q).card):=by
  classical
  have heq (p:ℕ):xcx Q s p =
      (1/2:ℝ)*(if p∈Q then Real.exp s else 1):=by
    by_cases hp:p∈Q <;> simp [xcx,hp]
  have bo:S.filter (fun p => p∈Q)=S∩Q:=by ext p; simp
  simp_rw [heq]
  rw [prod_mul_distrib,prod_const,← prod_filter,bo,prod_const,← Real.exp_nat_mul]
  congr 2; ring
theorem xhO (B:ℕ) (Q:Finset ℕ) (s:ℝ) (n:ℕ) :
    0≤xbZ B Q s n:=
  mul_nonneg (xbB _ _) (Real.exp_pos _).le
theorem xfT (B Z:ℕ) (Q:Finset ℕ) {s:ℝ}
    (hs:Real.exp s≤2) (n:ℕ) :
    xbZ B Q s n≤xaq B *
      ∏ p∈xba Z,xar (xbc (xab B) Q s p) 0 (n:ZMod p):=by
  classical
  have cc:0≤xaq B *
      ∏ p∈xba Z,xar (xbc (xab B) Q s p) 0 (n:ZMod p):=
    mul_nonneg (xbe _) (prod_nonneg (fun p _ =>
      xcW _ _ (xcJ _ Q hs p).1))
  by_cases hd:Disjoint n.primeFactors (Nat.primesLE (xab B))
  · by_cases hsq:Squarefree n
    · have ai:ArithmeticFunction.cardFactors n=n.primeFactors.card:=by
        calc
          _=ArithmeticFunction.cardFactors (∏ p∈n.primeFactors,p):=
            congrArg ArithmeticFunction.cardFactors (Nat.prod_primeFactors_of_squarefree hsq).symm
          _ = _:=xfA _ (fun p hp => Nat.prime_of_mem_primeFactors hp)
      have heq (p:ℕ) (hp:p∈xba Z) :
          xar (xbc (xab B) Q s p) 0 (n:ZMod p) =
            if p∣n then xcx Q s p else 1:=by
        have aL:=(Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
        by_cases hpn:p∣n
        · have hpP : ¬p≤xab B:=by
            intro h
            exact disjoint_left.mp hd (aL.mem_primeFactors hpn hsq.ne_zero)
              (Nat.mem_primesLE.mpr ⟨h,aL⟩)
          simp [xar,ZMod.natCast_eq_zero_iff,hpn,xbc,hpP]
        · simp [xar,ZMod.natCast_eq_zero_iff,hpn]
      have hsub:(xba Z).filter (fun p => p∣n) ⊆ n.primeFactors:=by
        intro p hp
        have hmem:=mem_filter.mp hp
        exact (Nat.mem_primesLE.mp (mem_filter.mp hmem.1).1).2.mem_primeFactors hmem.2 hsq.ne_zero
      have ae:(∏ p∈n.primeFactors,xcx Q s p) ≤
          ∏ p∈(xba Z).filter (fun p => p∣n),xcx Q s p:=
        prod_le_prod_of_subset_of_le_one hsub
          (fun p _ => (xfU Q hs p).1)
          (fun p _ _ => (xfU Q hs p).2)
      have es:=xpz n.primeFactors Q s
      rw [es] at ae
      have aa:=mul_le_mul_of_nonneg_left ae (xbe B)
      simpa only [xbZ,xaD,xbl,
        ArithmeticFunction.coe_mk,if_pos hd,xcj,if_pos hsq,
        ai,xdj,mul_assoc,prod_congr rfl heq,← prod_filter] using aa
    · simpa [xbZ,xaD,xbl,xcj,hd,hsq] using cc
  · simpa [xbZ,xaD,xbl,hd] using cc
end
section
open Finset
noncomputable def xaL (P Z:ℕ) (Q:Finset ℕ):ℝ:=
  ∑ p∈(xba Z).filter (fun p => P < p∧p∈Q),1/(p:ℝ)
noncomputable def xcI (P Z:ℕ) (Q:Finset ℕ) (s:ℝ):ℝ:=
  ∏ p∈xba Z,(1 - (1 - xbc P Q s p)/p)
theorem xfV (P Z:ℕ) (Q:Finset ℕ) {s:ℝ}
    (hs:Real.exp s≤2) :
    xcI P Z Q s≤xcX P Z *
      Real.exp (((Real.exp s - 1)/2)*xaL P Z Q+4):=by
  classical
  let S:=xba Z
  let x:=fun p => (1 - xbc P Q s p)/(p:ℝ)
  let y:=xbp P
  have hp (p:ℕ) (h:p∈S):p.Prime:=(Nat.mem_primesLE.mp (mem_filter.mp h).1).2
  have hx (p:ℕ) (h:p∈S):0≤x p∧x p≤1/2:=by
    have eR:=xcJ P Q hs p
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hp p h).two_le
    have hp0:(0:ℝ) < p:=by linarith
    dsimp [x]
    constructor
    · exact div_nonneg (by linarith) hp0.le
    · apply (div_le_iff₀ hp0).mpr
      linarith
  have hy (p:ℕ) (h:p∈S):0≤y p∧y p≤1/2:=by
    have hb:=xdV P p (hp p h)
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hp p h).two_le
    exact ⟨hb.1,hb.2.1.trans (one_div_le_one_div_of_le (by norm_num) hp2)⟩
  have cB (f:ℕ→ℝ) (hf : ∀ p∈S,0≤f p∧f p≤1/(p:ℝ)) :
      ∑ p∈S,f p^2≤1:=by
    calc
      _ ≤ ∑ p∈S,1/(p:ℝ)^2:=by
        apply sum_le_sum
        intro p h
        simpa only [one_div_pow] using pow_le_pow_left₀ (hf p h).1 (hf p h).2 2
      _≤1:=by
        simpa using xeq S (by norm_num:(1:ℕ) ≠ 0)
          (fun p h => (hp p h).one_lt)
  have hxq:=cB x (fun p h =>⟨(hx p h).1,by
    dsimp [x]
    exact div_le_div_of_nonneg_right (by linarith [(xcJ P Q hs p).1]) (Nat.cast_nonneg p)⟩)
  have hyq:=cB y (fun p h =>⟨(hy p h).1,(xdV P p (hp p h)).2.1⟩)
  have hxe:=xfo S x hx
  have hye:=xfo S y hy
  have hlin:(∑ p∈S,y p) - (∑ p∈S,x p) =
      ((Real.exp s - 1)/2)*xaL P Z Q:=by
    rw [← sum_sub_distrib]
    unfold xaL
    rw [sum_filter,mul_sum]
    apply sum_congr rfl
    intro p h
    by_cases hP:p≤P
    · have hn : ¬P < p:=by omega
      simp [x,y,xbp,xdy,xbc,hP,hn]
    · have hP' : P < p:=by omega
      by_cases hQ:p∈Q <;>
        simp [x,y,xbp,xdy,xbc,xcx,hP,hP',hQ]
      ring
  have hlog:Real.log (∏ p∈S,(1 - x p)) ≤
      Real.log (∏ p∈S,(1 - y p)) +
        ((Real.exp s - 1)/2)*xaL P Z Q+4:=by
    have hxe':=(abs_le.mp hxe).2
    have hye':=(abs_le.mp hye).1
    linarith
  have ev:0 < ∏ p∈S,(1 - x p):=
    prod_pos (fun p h => by linarith [(hx p h).2])
  have ew:0 < ∏ p∈S,(1 - y p):=
    prod_pos (fun p h => by linarith [(hy p h).2])
  calc
    _=Real.exp (Real.log (∏ p∈S,(1 - x p))):=(Real.exp_log ev).symm
    _≤Real.exp (Real.log (∏ p∈S,(1 - y p)) +
        ((Real.exp s - 1)/2)*xaL P Z Q+4):=Real.exp_le_exp.mpr hlog
    _ = _:=by rw [add_assoc,Real.exp_add,Real.exp_log ew]; rfl
end
section
open Filter
open scoped Topology
theorem xdH:Tendsto xam atTop atTop:=
  Real.tendsto_log_atTop.comp xgd
theorem xeF (B:ℕ) :
    Real.log (xab B)=1000*Real.log B:=by
  simp [xab,Nat.cast_pow,Real.log_pow]
theorem xiu {B:ℕ} (hB:1 < B) :
    xam B=Real.log B - Real.log 1000 - Real.log (Real.log B):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hlog:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xam,xaB,Real.log_div hB0.ne' (mul_pos (by norm_num) hlog).ne',
    Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hlog.ne']
  ring
theorem xgR :
    Tendsto (fun B:ℕ => Real.log (Real.log (xab B))/Real.log B) atTop (𝓝 0):=by
  have hlog:=Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop:Tendsto (fun B:ℕ => (B:ℝ)) atTop atTop)
  have ag:=Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have bT:Tendsto (fun B:ℕ => Real.log 1000/Real.log B) atTop (𝓝 0):=tendsto_const_nhds.div_atTop hlog
  have h:=bT.add ag
  norm_num only [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xeF,Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hl.ne',add_div]
  rfl
theorem xit :
    Tendsto (fun B:ℕ => xam B/Real.log B) atTop (𝓝 1):=by
  have h:=(tendsto_const_nhds:Tendsto (fun _:ℕ => (1:ℝ)) atTop (𝓝 1)).sub xgR
  norm_num only [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:0 < Real.log B:=Real.log_pos (by exact_mod_cast hB)
  rw [xiu hB,xeF,
    Real.log_mul (by norm_num:(1000:ℝ) ≠ 0) hl.ne']
  field_simp
  ring
theorem xgS :
    Tendsto (fun B:ℕ => Real.log B/xam B) atTop (𝓝 1):=by
  have h:=xit.inv₀ (by norm_num:(1:ℝ) ≠ 0)
  simpa only [inv_div,inv_one] using h
theorem xme :
    Tendsto (fun B:ℕ => Real.log (Real.log (xab B))/xam B) atTop (𝓝 0):=by
  have h:=xgR.mul xgS
  norm_num only [zero_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 1] with B hB
  have hl:Real.log B ≠ 0:=(Real.log_pos (by exact_mod_cast hB)).ne'
  field_simp
end
section
open Filter Finset
open scoped Topology
theorem xiq {c g:ℝ} (hc:0 < c) (hg:0 < g) :
    ∀ᶠ B:ℕ in atTop,(xab B:ℝ)≤Real.exp (c*(B:ℝ)^g):=by
  have hlim:Tendsto (fun B:ℕ => (1000/c)*(Real.log B/(B:ℝ)^g)) atTop (𝓝 0):=by
    simpa only [mul_zero,Function.comp_def] using
      ((isLittleO_log_rpow_atTop hg).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul (1000/c)
  filter_upwards [hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B ag hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hpow:0 < (B:ℝ)^g:=Real.rpow_pos_of_pos hB0 g
  have ed : 1000*Real.log B≤c*(B:ℝ)^g:=by
    have hh:(1000*Real.log B)/(c*(B:ℝ)^g)≤1:=by
      convert! ag using 1; field_simp
    exact (div_le_one (mul_pos hc hpow)).mp hh
  have hP:(0:ℝ) < xab B:=by
    exact_mod_cast pow_pos (by omega:0 < B) 1000
  calc
    _=Real.exp (Real.log (xab B)):=(Real.exp_log hP).symm
    _ ≤ _:=Real.exp_le_exp.mpr (by simpa only [xeF] using ed)
theorem xhn
    (hM:PI.xae) {c g:ℝ}
    (hc:0 < c) (hg:0 < g) :
    Tendsto (fun B:ℕ =>
      (∑ p∈xaE (Real.exp (c*(B:ℝ)^g)) (xab B),1/(p:ℝ)) /
        xam B) atTop (𝓝 g):=by
  obtain ⟨M,hrem⟩ :=xmV hM
  have hpow:Tendsto (fun B:ℕ => c*(B:ℝ)^g) atTop atTop:=
    ((tendsto_rpow_atTop hg).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc
  have aI:=Real.tendsto_exp_atTop.comp hpow
  have hcut:Tendsto (fun B:ℕ => (xab B:ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp xbQ
  have herr:Tendsto (fun B:ℕ =>
      ((xbs (Real.exp (c*(B:ℝ)^g)) - Real.log (Real.log (Real.exp (c*(B:ℝ)^g)))) -
        (xbs (xab B) - Real.log (Real.log (xab B)))) /
          xam B) atTop (𝓝 0):=
    ((hrem.comp aI).sub (hrem.comp hcut)).div_atTop xdH
  have bT:Tendsto (fun B:ℕ => Real.log c/xam B) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop xdH
  have br:=(bT.add (xgS.const_mul g)).sub
    xme
  have h:=herr.add br
  norm_num only [zero_add,mul_one,sub_zero] at h
  apply h.congr'
  filter_upwards [xiq hc hg,eventually_gt_atTop 1] with B hPY hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  rw [xgO (Nat.cast_nonneg _) hPY,Real.log_exp,
    Real.log_mul hc.ne' (Real.rpow_pos_of_pos hB0 g).ne',Real.log_rpow hB0]
  ring
end
section
open Finset
theorem xns
    (hM:PI.xae) {c:ℝ} (hc:0 < c) :
    ∃ K:ℝ,0≤K∧∀ B X Y:ℝ,0 < B→2≤X→ c*B≤Real.log X→1≤Y→
      Real.log (B/Y) - K ≤ ∑ p∈xaE X (Real.exp Y),1/(p:ℝ):=by
  obtain ⟨C,hC,hm⟩ :=xfB hM
  refine ⟨2*C + |Real.log c|,by positivity,?_⟩
  intro B X Y hB hX hlog hY
  have hX0:0 < X:=by linarith
  have hY0:0 < Y:=by linarith
  have hEY:2≤Real.exp Y:=by
    calc
      (2:ℝ)≤Real.exp 1:=by linarith [Real.add_one_le_exp (1:ℝ)]
      _ ≤ _:=Real.exp_le_exp.mpr hY
  have cx:Real.log (c*B)=Real.log c+Real.log B:=
    Real.log_mul hc.ne' hB.ne'
  by_cases hYX:Real.exp Y≤X
  · have bZ:Y≤Real.log X:=by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos Y) hYX
    have dz:1≤Real.log X:=hY.trans bZ
    have herr:=hm (Real.exp Y) X hEY hYX
    rw [Real.log_exp] at herr
    have hCY:C/Y≤C:=div_le_self hC hY
    have hCX:C/Real.log X≤C:=div_le_self hC dz
    have aj:Real.log c+Real.log B≤Real.log (Real.log X):=by
      rw [← cx]
      exact Real.log_le_log (mul_pos hc hB) hlog
    rw [Real.log_div hB.ne' hY0.ne']
    have hlo:=(abs_le.mp herr).1
    have habs:=neg_abs_le (Real.log c)
    linarith
  · have hXY:X < Real.exp Y:=lt_of_not_ge hYX
    have bZ:Real.log X < Y:=by
      simpa only [Real.log_exp] using Real.log_lt_log hX0 hXY
    have aj:Real.log c+Real.log B≤Real.log Y:=by
      rw [← cx]
      exact Real.log_le_log (mul_pos hc hB) (hlog.trans bZ.le)
    have hsum:0 ≤ ∑ p∈xaE X (Real.exp Y),1/(p:ℝ):=
      sum_nonneg (fun _ _ => by positivity)
    rw [Real.log_div hB.ne' hY0.ne']
    have habs:=neg_abs_le (Real.log c)
    linarith
end
section
open Filter Finset
open scoped Topology
theorem xlJ (P Z:ℕ) {U:ℝ} (hP:6≤P)
    (hU:0≤U) (hUZ:U≤Z) :
    (xba Z).filter (fun p => P < p∧p∈xaE U P)=xaE U P:=by
  classical
  ext p
  constructor
  · intro hp
    exact (mem_filter.mp hp).2.2
  · intro hp
    obtain ⟨hpU,hpP⟩ :=mem_filter.mp hp
    obtain ⟨hpU,ad⟩ :=Nat.mem_primesLE.mp hpU
    have hpZ:p≤Z:=by
      have hpr:(p:ℝ)≤U:=(Nat.le_floor_iff hU).mp hpU
      exact_mod_cast hpr.trans hUZ
    have hPp:P < p:=by exact_mod_cast hpP
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ,ad⟩,by omega⟩,⟨hPp,hp⟩⟩
theorem xlD (P Z:ℕ) {U:ℝ} (hP:6≤P) (hZU:(Z:ℝ)≤U) :
    (xba Z).filter (fun p => P < p∧p∈xaE U P)=xaE Z P:=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨hpS,hpP,_⟩ :=mem_filter.mp hp
    obtain ⟨hpZ,_⟩ :=mem_filter.mp hpS
    apply mem_filter.mpr
    refine ⟨?_,?_⟩
    · simpa only [Nat.floor_natCast] using hpZ
    · exact_mod_cast hpP
  · intro hp
    obtain ⟨hpZ,hpP⟩ :=mem_filter.mp hp
    rw [Nat.floor_natCast] at hpZ
    obtain ⟨hpZ,ad⟩ :=Nat.mem_primesLE.mp hpZ
    have hPp:P < p:=by exact_mod_cast hpP
    have hpU:p ≤ ⌊U⌋₊:=Nat.le_floor ((by exact_mod_cast hpZ:(p:ℝ)≤Z).trans hZU)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ,ad⟩,by omega⟩,
⟨hPp,mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpU,ad⟩,hpP⟩⟩⟩
theorem xmR {B:ℕ} (hB:1≤B) {g:ℝ} (hg:g < 1) :
    primePrefix B g (xaa B) =
      xaE (Real.exp ((B:ℝ)^g)) (xab B):=by
  classical
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have dO:(B:ℝ)^g≤4*B:=by
    have h:=Real.rpow_le_rpow_of_exponent_le hB1 hg.le
    rw [Real.rpow_one] at h
    linarith
  have aI:Real.exp ((B:ℝ)^g)≤xbn B:=Real.exp_le_exp.mpr dO
  rw [primePrefix,if_pos hg]
  ext p
  constructor
  · intro hp
    obtain ⟨hpP,dM⟩ :=mem_filter.mp hp
    obtain ⟨hpU,ce⟩ :=mem_filter.mp hpP
    obtain ⟨_,ad⟩ :=Nat.mem_primesLE.mp hpU
    have hp0:(0:ℝ) < p:=by exact_mod_cast ad.pos
    have hpX:(p:ℝ)≤Real.exp ((B:ℝ)^g):=by
      simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr dM
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpX,ad⟩,ce⟩
  · intro hp
    obtain ⟨hpU,ce⟩ :=mem_filter.mp hp
    obtain ⟨hpU,ad⟩ :=Nat.mem_primesLE.mp hpU
    have hp0:(0:ℝ) < p:=by exact_mod_cast ad.pos
    have hpX:(p:ℝ)≤Real.exp ((B:ℝ)^g):=
      (Nat.le_floor_iff (Real.exp_pos _).le).mp hpU
    have dK:p ≤ ⌊xbn B⌋₊:=Nat.le_floor (hpX.trans aI)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨dK,ad⟩,ce⟩,?_⟩
    simpa only [Real.log_exp] using Real.log_le_log hp0 hpX
theorem xmG {c g:ℝ} (hc:0 < c) (hg:g < 1) :
    ∀ᶠ B:ℕ in atTop,Real.exp ((B:ℝ)^g)≤xap c B:=by
  have hlim:Tendsto (fun B:ℕ => (B:ℝ)^g/B) atTop (𝓝 0):=by
    simpa only [Real.rpow_one,Function.comp_def] using
      (xgX hg).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_le_nhds (by linarith:(0:ℝ) < c/2)),
    xeo hc,eventually_gt_atTop 0] with B ag hcut hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hpow:(B:ℝ)^g≤Real.log (xap c B):=by
    have h:=(div_le_iff₀ hB0).mp ag
    exact h.trans hcut.2.2.1
  have hZ:(0:ℝ) < xap c B:=by exact_mod_cast (by omega:0 < xap c B)
  simpa only [Real.exp_log hZ] using Real.exp_le_exp.mpr hpow
theorem xpu
    (hM:PI.xae) {c g:ℝ}
    (hc:0 < c) (hc4:c≤4) (hg:0 < g) (hg1:g≤1) :
    Tendsto (fun B:ℕ =>
      xaL (xab B) (xap c B)
        (primePrefix B g (xaa B))/xam B) atTop (𝓝 g):=by
  by_cases hglt:g < 1
  · have h:=xhn hM (by norm_num:(0:ℝ) < 1) hg
    apply h.congr'
    filter_upwards [xmG hc hglt,
      xbQ.eventually_ge_atTop 6,eventually_ge_atTop 1] with B hX hP hB
    rw [one_mul,xmR hB hglt]
    unfold xaL
    rw [xlJ _ _ hP (Real.exp_pos _).le hX]
  · have eJ:g=1:=le_antisymm hg1 (le_of_not_gt hglt)
    subst g
    have h:=xhn hM hc (by norm_num:(0:ℝ) < 1)
    apply h.congr'
    filter_upwards [xeo hc,xbQ.eventually_ge_atTop 6] with B hcut hP
    have hZU:(xap c B:ℝ)≤xbn B:=by
      refine hcut.2.2.2.trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_right hc4 (Nat.cast_nonneg B)
    simp only [Real.rpow_one,primePrefix,lt_self_iff_false,ite_false]
    unfold xaL xaa
    rw [xlD _ _ hP hZU]
    simp only [xaE,Nat.floor_natCast,xap]
open Classical in
theorem xpo (B Z:ℕ) {Y:ℝ} (hP:6≤xab B)
    (hZU:(Z:ℝ)≤xbn B) (hY:Real.log (xab B)≤Y) :
    (xba Z).filter (fun p => xab B < p∧
      p∈(xaa B).filter (fun p:ℕ => Y < Real.log p)) =
        xaE Z (Real.exp Y):=by
  have hP0:(0:ℝ) < xab B:=by exact_mod_cast (by omega:0 < xab B)
  have hPY:(xab B:ℝ)≤Real.exp Y:=by
    simpa only [Real.exp_log hP0] using Real.exp_le_exp.mpr hY
  ext p
  constructor
  · intro hp
    obtain ⟨hpS,_hpP,hpQ⟩ :=mem_filter.mp hp
    obtain ⟨hpZ,_⟩ :=mem_filter.mp hpS
    obtain ⟨hpZ,ad⟩ :=Nat.mem_primesLE.mp hpZ
    have hp0:(0:ℝ) < p:=by exact_mod_cast ad.pos
    have hYp:=(mem_filter.mp hpQ).2
    have hxp:Real.exp Y < (p:ℝ):=by
      simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hYp
    exact mem_filter.mpr ⟨by simpa only [Nat.floor_natCast] using Nat.mem_primesLE.mpr ⟨hpZ,ad⟩,hxp⟩
  · intro hp
    obtain ⟨hpZ,hxp⟩ :=mem_filter.mp hp
    rw [Nat.floor_natCast] at hpZ
    obtain ⟨hpZ,ad⟩ :=Nat.mem_primesLE.mp hpZ
    have hp0:(0:ℝ) < p:=by exact_mod_cast ad.pos
    have hpP:xab B < p:=by exact_mod_cast (hPY.trans_lt hxp)
    have hpU:p ≤ ⌊xbn B⌋₊:=Nat.le_floor ((by exact_mod_cast hpZ:(p:ℝ)≤Z).trans hZU)
    have hlog:Y < Real.log p:=by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos Y) hxp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpZ,ad⟩,by omega⟩,
      hpP,mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpU,ad⟩,by exact_mod_cast hpP⟩,hlog⟩⟩
theorem xpv
    (hM:PI.xae) {c:ℝ} (hc:0 < c) (hc4:c≤4) :
    ∃ K:ℝ,0≤K∧∀ᶠ B:ℕ in atTop,∀ Y:ℝ,Real.log (xab B)≤Y→
      Real.log ((B:ℝ)/Y) - K≤xaL (xab B) (xap c B)
        ((xaa B).filter (fun p:ℕ => Y < Real.log p)):=by
  classical
  obtain ⟨K,hK,aa⟩ :=xns hM (by linarith:0 < c/2)
  refine ⟨K,hK,?_⟩
  have aE : ∀ᶠ B:ℕ in atTop,1≤Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbQ)).eventually_ge_atTop 1
  filter_upwards [xeo hc,xbQ.eventually_ge_atTop 6,
    aE,eventually_gt_atTop 0] with B hcut hP hlog hB
  intro Y hY
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hZU:(xap c B:ℝ)≤xbn B:=
    hcut.2.2.2.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc4 hB0.le))
  unfold xaL
  rw [xpo B _ hP hZU hY]
  exact aa B (xap c B) Y hB0 (by exact_mod_cast hcut.1) hcut.2.2.1 (hlog.trans hY)
end
section
open Filter Finset
open scoped Topology
theorem xlc {τ:ℝ} (hτ:0 < τ) :
    ∃ s:ℝ,0 < s∧s ≤ τ∧s≤1/10∧Real.exp s≤2∧Real.exp (-s)≤2∧
      ∀ g:ℝ,0≤g→ g≤1→
        -s*τ+(g/2)*(Real.exp s - 1 - s) ≤ -s*τ/2∧
        -s*τ+(g/2)*(Real.exp (-s) - 1+s) ≤ -s*τ/2:=by
  let s:=min τ (1/10:ℝ)
  have hs:0 < s:=lt_min hτ (by norm_num)
  have hsτ:s ≤ τ:=min_le_left _ _
  have hs1:s≤1/10:=min_le_right _ _
  have hp:=Real.abs_exp_sub_one_sub_id_le (show |s| ≤ 1 by rw [abs_of_pos hs]; linarith)
  have hn:=Real.abs_exp_sub_one_sub_id_le (show |-s| ≤ 1 by rw [abs_neg,abs_of_pos hs]; linarith)
  have hp0:0≤Real.exp s - 1 - s:=by linarith [Real.add_one_le_exp s]
  have hn0:0≤Real.exp (-s) - 1+s:=by linarith [Real.add_one_le_exp (-s)]
  have hp2:=(abs_le.mp hp).2
  have hn2:=(abs_le.mp hn).2
  refine ⟨s,hs,hsτ,hs1,?_,?_,?_⟩
  · nlinarith [sq_nonneg (s - 1/10)]
  · calc
      Real.exp (-s)≤Real.exp 0:=Real.exp_le_exp.mpr (by linarith)
      _≤2:=by norm_num
  · intro g hg hg1
    have hst:=mul_nonneg hs.le (sub_nonneg.mpr hsτ)
    constructor
    · have hmul:=mul_nonneg (sub_nonneg.mpr hg1) hp0
      nlinarith
    · have hmul:=mul_nonneg (sub_nonneg.mpr hg1) hn0
      nlinarith
theorem xpp :
    0 < (1/2:ℝ)*(1 - Real.exp (-(1/10:ℝ))) - (2/5:ℝ)*(1/10):=by
  have h:=(abs_le.mp (Real.abs_exp_sub_one_sub_id_le
    (show |-(1/10:ℝ)| ≤ 1 by norm_num))).2
  norm_num at h ⊢
  linarith
end
section
open Finset
theorem xlI (S:Finset ℕ) {r w:ℝ}
    (hr:1 < r) (hw:0≤w) (hcap : ∀ i∈S,w*r^i≤1) :
    (∑ i∈S,w*r^i)≤r/(r - 1):=by
  classical
  by_cases hS:S.Nonempty
  · let m:=S.max' hS
    have hm:m∈S:=S.max'_mem hS
    have hsub:S ⊆ range (m+1):=by
      intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (S.le_max' i hi))
    have hsum:(∑ i∈range (m+1),w*r^i)*(r - 1)=w*(r^(m+1) - 1):=by
      rw [← mul_sum,mul_assoc,geom_sum_mul]
    have bW:=hcap m hm
    calc
      _ ≤ ∑ i∈range (m+1),w*r^i:=sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _≤r/(r - 1):=by
        apply (le_div_iff₀ (sub_pos.mpr hr)).mpr
        rw [hsum,pow_succ]
        have h:=mul_le_mul_of_nonneg_right bW (by linarith:0≤r)
        nlinarith
  · have he:S = ∅:=not_nonempty_iff_eq_empty.mp hS
    simp only [he,sum_empty]
    positivity
theorem xkX (S:Finset ℕ) {B Y a:ℝ}
    (hB:0 < B) (hY:0≤Y) (ha:0 < a)
    (hcap : ∀ i∈S,(2:ℝ)^i*Y≤B) :
    (∑ i∈S,(((2:ℝ)^i*Y)/B)^a) ≤
      (2:ℝ)^a/((2:ℝ)^a - 1):=by
  have heq (i:ℕ):(((2:ℝ)^i*Y)/B)^a =
      (Y/B)^a*((2:ℝ)^a)^i:=by
    rw [mul_div_assoc,Real.mul_rpow (by positivity) (div_nonneg hY hB.le),
      ← Real.rpow_pow_comm (by norm_num:(0:ℝ)≤2)]
    ring
  simp_rw [heq]
  apply xlI S (Real.one_lt_rpow (by norm_num) ha) (Real.rpow_nonneg (div_nonneg hY hB.le) _)
  intro i hi
  rw [← heq]
  have hle:((2:ℝ)^i*Y)/B≤1:=(div_le_one hB).mpr (hcap i hi)
  have h:=Real.rpow_le_rpow (by positivity:0≤((2:ℝ)^i*Y)/B) hle ha.le
  simpa only [Real.one_rpow] using h
noncomputable def tailSaving:ℝ:=(1/2:ℝ)*(1 - Real.exp (-(1/10:ℝ))) - (2/5:ℝ)*(1/10)
theorem xhI:0 < tailSaving:=xpp
theorem xpk {B Y M K C:ℝ}
    (hB:0 < B) (hY:0 < Y) (hM:Real.log (B/Y) - K≤M) :
    Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log (B/Y) - C) +
      ((Real.exp (-(1/10:ℝ)) - 1)/2)*M) ≤
    Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
      Real.exp (-(1/10:ℝ)*C)*(Y/B)^tailSaving:=by
  have hexp:Real.exp (-(1/10:ℝ))≤1:=by
    calc
      _≤Real.exp 0:=Real.exp_le_exp.mpr (by norm_num)
      _=1:=Real.exp_zero
  have hm:=mul_le_mul_of_nonpos_left hM (show (Real.exp (-(1/10:ℝ)) - 1)/2≤0 by linarith)
  have hlog:Real.log (Y/B) = -Real.log (B/Y):=by
    rw [Real.log_div hY.ne' hB.ne',Real.log_div hB.ne' hY.ne']
    ring
  rw [Real.rpow_def_of_pos (div_pos hY hB),← Real.exp_add,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  rw [hlog]
  unfold tailSaving
  nlinarith
theorem xkY (S:Finset ℕ) {B Y K C:ℝ}
    (hB:0 < B) (hY:0 < Y) (M:ℕ→ℝ)
    (hM : ∀ i∈S,Real.log (B/((2:ℝ)^i*Y)) - K≤M i)
    (hcap : ∀ i∈S,(2:ℝ)^i*Y≤B) :
    (∑ i∈S,Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log (B/((2:ℝ)^i*Y)) - C) +
      ((Real.exp (-(1/10:ℝ)) - 1)/2)*M i)) ≤
      (Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
        ((2:ℝ)^tailSaving/((2:ℝ)^tailSaving - 1)))*Real.exp (-(1/10:ℝ)*C):=by
  calc
    _ ≤ ∑ i∈S,Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
        Real.exp (-(1/10:ℝ)*C)*(((2:ℝ)^i*Y)/B)^tailSaving:=
      sum_le_sum (fun i hi => xpk hB (by positivity) (hM i hi))
    _=(Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2))*Real.exp (-(1/10:ℝ)*C)) *
        ∑ i∈S,(((2:ℝ)^i*Y)/B)^tailSaving:=by rw [mul_sum]
    _ ≤ _:=by
      have h:(Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2))*Real.exp (-(1/10:ℝ)*C)) *
          (∑ i∈S,(((2:ℝ)^i*Y)/B)^tailSaving) ≤
          (Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2))*Real.exp (-(1/10:ℝ)*C)) *
          ((2:ℝ)^tailSaving/((2:ℝ)^tailSaving - 1)):=
        mul_le_mul_of_nonneg_left (xkX S hB hY.le xhI hcap) (by positivity)
      convert! h using 1; ring
end
section
open Filter Finset
open scoped Topology
noncomputable def xcS (B:ℕ) (c g τ s:ℝ):ℝ:=
  Real.exp (-s*(g/2+τ)*xam B+((Real.exp s - 1)/2) *
    xaL (xab B) (xap c B) (primePrefix B g (xaa B)))
noncomputable def xcR (B:ℕ) (c g τ s:ℝ):ℝ:=
  Real.exp (s*(g/2 - τ)*xam B+((Real.exp (-s) - 1)/2) *
    xaL (xab B) (xap c B) (primePrefix B g (xaa B)))
theorem xhT
    (hM:PI.xae) {τ:ℝ} (hτ:0 < τ) :
    ∃ s:ℝ,0 < s∧s≤1/10∧Real.exp s≤2∧Real.exp (-s)≤2∧
      ∀ c g:ℝ,0 < c→ c≤4→0 < g→ g≤1→
        Tendsto (fun B => xcS B c g τ s) atTop (𝓝 0)∧
        Tendsto (fun B => xcR B c g τ s) atTop (𝓝 0):=by
  obtain ⟨s,hs,_hsτ,hs1,he,hen,cz⟩ :=xlc hτ
  refine ⟨s,hs,hs1,he,hen,?_⟩
  intro c g hc hc4 hg hg1
  let m:=fun B => xaL (xab B) (xap c B) (primePrefix B g (xaa B))
  have hm:Tendsto (fun B => m B/xam B) atTop (𝓝 g):=
    xpu hM hc hc4 hg hg1
  have hpos : -s*(g/2+τ)+((Real.exp s - 1)/2)*g < 0:=by
    have h:=(cz g hg.le hg1).1
    nlinarith [mul_pos hs hτ]
  have hneg:s*(g/2 - τ)+((Real.exp (-s) - 1)/2)*g < 0:=by
    have h:=(cz g hg.le hg1).2
    nlinarith [mul_pos hs hτ]
  have hℓ : ∀ᶠ B:ℕ in atTop,xam B ≠ 0:=
    (xdH.eventually_gt_atTop 0).mono (fun _ h => ne_of_gt h)
  constructor
  · have hlim:=(hm.const_mul ((Real.exp s - 1)/2)).const_add (-s*(g/2+τ))
    have ae:=hlim.neg_mul_atTop hpos xdH
    apply Real.tendsto_exp_atBot.comp (ae.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [xcS,m]
    field_simp
  · have hlim:=(hm.const_mul ((Real.exp (-s) - 1)/2)).const_add (s*(g/2 - τ))
    have ae:=hlim.neg_mul_atTop hneg xdH
    apply Real.tendsto_exp_atBot.comp (ae.congr' ?_)
    filter_upwards [hℓ] with B hB
    dsimp [xcR,m]
    field_simp
noncomputable def xcH (B i:ℕ) (c C:ℝ):ℝ:=
  Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C) +
    ((Real.exp (-(1/10:ℝ)) - 1)/2) *
      xaL (xab B) (xap c B)
        ((xaa B).filter (fun p:ℕ => xan B i < Real.log p)))
theorem xfX
    (hM:PI.xae) {c:ℝ} (hc:0 < c) (hc4:c≤4) :
    ∃ D:ℝ,0 < D∧∀ᶠ B:ℕ in atTop,∀ (S:Finset ℕ) (C:ℝ),
      (∀ i∈S,xan B i≤B)→
      (∑ i∈S,xcH B i c C)≤D*Real.exp (-(1/10:ℝ)*C):=by
  classical
  obtain ⟨K,_hK,aa⟩ :=xpv hM hc hc4
  let D:=Real.exp (K*((1 - Real.exp (-(1/10:ℝ)))/2)) *
    ((2:ℝ)^tailSaving/((2:ℝ)^tailSaving - 1))
  have hr:1 < (2:ℝ)^tailSaving:=Real.one_lt_rpow (by norm_num) xhI
  refine ⟨D,mul_pos (Real.exp_pos _) (div_pos (by positivity) (by linarith)),?_⟩
  have aE : ∀ᶠ B:ℕ in atTop,1≤Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbQ)).eventually_ge_atTop 1
  filter_upwards [aa,aE,eventually_gt_atTop 0] with B hB hlog am
  intro S C hS
  have hB0:(0:ℝ) < B:=by exact_mod_cast am
  have hY0:0 < Real.log (xab B):=by linarith
  have hY (i:ℕ):Real.log (xab B)≤xan B i:=by
    have hp:(1:ℝ)≤(2:ℝ)^i:=one_le_pow₀ (by norm_num)
    exact le_mul_of_one_le_left hY0.le hp
  exact xkY S hB0 hY0
    (fun i => xaL (xab B) (xap c B)
      ((xaa B).filter (fun p:ℕ => xan B i < Real.log p)))
    (fun i _ => hB (xan B i) (hY i)) hS
theorem xpl {B i:ℕ} (hlog:1≤Real.log (xab B))
    (hi:xan B i < B):i < B:=by
  have hp:(i:ℝ) < (2:ℝ)^i:=by exact_mod_cast (show i < 2^i from Nat.lt_two_pow_self)
  have hm:(2:ℝ)^i≤xan B i:=
    le_mul_of_one_le_right (by positivity) hlog
  exact_mod_cast hp.trans (hm.trans_lt hi)
end
section
open Finset
theorem xnz (P Q:Finset ℕ) (q:ℕ→ℝ) {D:ℝ}
    (hD:(∑ p∈P,|q p - (1/2:ℝ)/p|)≤D) :
    |(∑ p∈P∩Q,q p) - (1/2:ℝ)*(∑ p∈P∩Q,1/(p:ℝ))| ≤ D:=by
  calc
    _ = |∑ p∈P∩Q,(q p - (1/2:ℝ)/p)|:=by
      congr 1
      rw [sum_sub_distrib,mul_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ p∈P∩Q,|q p - (1/2:ℝ)/p|:=abs_sum_le_sum_abs _ _
    _ ≤ ∑ p∈P,|q p - (1/2:ℝ)/p|:=
      sum_le_sum_of_subset_of_nonneg inter_subset_left (fun _ _ _ => abs_nonneg _)
    _≤D:=hD
theorem xld {m M s r D:ℝ} (_hD:0≤D)
    (bI : |m - M/2| ≤ D) (hs:Real.exp s≤2) :
    Real.exp (-s*r+(Real.exp s - 1)*m) ≤
      Real.exp D*Real.exp (-s*r+((Real.exp s - 1)/2)*M):=by
  have habs : |Real.exp s - 1| ≤ 1:=abs_le.mpr ⟨by linarith [Real.exp_pos s],by linarith⟩
  have ae : |(Real.exp s - 1)*(m - M/2)| ≤ D:=by
    rw [abs_mul]
    exact (mul_le_mul habs bI (abs_nonneg _) (by norm_num)).trans_eq (one_mul D)
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hu:=(abs_le.mp ae).2
  nlinarith only [hu]
theorem xlC (B:ℕ) (Q:Finset ℕ)
    (hP:6≤xab B) :
    xaL (xab B) (xap 4 B) Q =
      ∑ p∈xaa B∩Q,1/(p:ℝ):=by
  classical
  have hset:(xba (xap 4 B)).filter
      (fun p => xab B < p∧p∈Q)=xaa B∩Q:=by
    ext p
    simp only [mem_filter,mem_inter,xba,xaa,xbn,
      xap,xaE,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨⟨hpZ,hp⟩,_hp6⟩,hpP,hpQ⟩
      exact ⟨⟨⟨hpZ,hp⟩,by exact_mod_cast hpP⟩,hpQ⟩
    · rintro ⟨⟨⟨hpZ,hp⟩,hpP⟩,hpQ⟩
      have hPp:xab B < p:=by exact_mod_cast hpP
      exact ⟨⟨⟨hpZ,hp⟩,by omega⟩,hPp,hpQ⟩
  unfold xaL
  rw [hset]
theorem xgh (B:ℕ) (Q:Finset ℕ) (q:ℕ→ℝ)
    (s r:ℝ) {D:ℝ} (hP:6≤xab B) (hD:0≤D)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D)
    (hs:Real.exp s≤2) :
    (∑ S∈(xaa B).powerset,
      if s*r≤ s*(S∩Q).card then xac (xaa B) q S else 0) ≤
      Real.exp D*Real.exp (-s*r+((Real.exp s - 1)/2) *
        xaL (xab B) (xap 4 B) Q):=by
  have bI:=xnz (xaa B) Q q herr
  rw [← xlC B Q hP] at bI
  have dF : |(∑ p∈xaa B∩Q,q p) -
      xaL (xab B) (xap 4 B) Q/2| ≤ D:=by
    convert! bI using 1
    congr 1
    ring
  exact (xiM _ Q q s r hq).trans
    (xld hD dF hs)
end
section
open Filter Finset
open scoped Topology
theorem xpx (B Z j b c:ℕ)
    (Q₁ Q₂ Q₃:Finset ℕ) {s₁ s₂ s₃:ℝ}
    (h₁:Real.exp s₁≤2) (h₂:Real.exp s₂≤2) (h₃:Real.exp s₃≤2) :
    xbZ B Q₁ s₁ b*xbZ B Q₂ s₂ c *
      xbZ B Q₃ s₃ (b+j*c) ≤
    xaq B^3*xdQ (xba Z)
      (xbc (xab B) Q₁ s₁)
      (xbc (xab B) Q₂ s₂)
      (xbc (xab B) Q₃ s₃) j b c:=by
  have h:=mul_le_mul
    (mul_le_mul (xfT B Z Q₁ h₁ b)
      (xfT B Z Q₂ h₂ c)
      (xhO B Q₂ s₂ c)
      (mul_nonneg (xbe B) (prod_nonneg (fun p _ =>
        xcW _ _ (xcJ _ Q₁ h₁ p).1))))
    (xfT B Z Q₃ h₃ (b+j*c))
    (xhO B Q₃ s₃ (b+j*c))
    (mul_nonneg
      (mul_nonneg (xbe B) (prod_nonneg (fun p _ =>
        xcW _ _ (xcJ _ Q₁ h₁ p).1)))
      (mul_nonneg (xbe B) (prod_nonneg (fun p _ =>
        xcW _ _ (xcJ _ Q₂ h₂ p).1))))
  apply h.trans_eq
  simp only [xdQ,Nat.cast_add,Nat.cast_mul,prod_mul_distrib]
  ring
theorem xpy
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ M:ℝ,0 < M∧∀ B Z:ℕ,1 < B→ xab B≤Z→δ*B≤Real.log Z→
      ∀ (Q₁ Q₂ Q₃:Finset ℕ) (s₁ s₂ s₃:ℝ),
      Real.exp s₁≤2→ Real.exp s₂≤2→ Real.exp s₃≤2→
      xaq B^3*(xcI (xab B) Z Q₁ s₁ *
        xcI (xab B) Z Q₂ s₂*xcI (xab B) Z Q₃ s₃) ≤
      M*Real.exp (((Real.exp s₁ - 1)/2)*xaL (xab B) Z Q₁ +
        ((Real.exp s₂ - 1)/2)*xaL (xab B) Z Q₂ +
        ((Real.exp s₃ - 1)/2)*xaL (xab B) Z Q₃):=by
  obtain ⟨M,hM0,aF⟩ :=xkf hM hδ
  refine ⟨M^3*Real.exp 12,by positivity,?_⟩
  intro B Z hB hPZ hlog Q₁ Q₂ Q₃ s₁ s₂ s₃ h₁ h₂ h₃
  let ρ:=xcX (xab B) Z
  let l₁:=((Real.exp s₁ - 1)/2)*xaL (xab B) Z Q₁
  let l₂:=((Real.exp s₂ - 1)/2)*xaL (xab B) Z Q₂
  let l₃:=((Real.exp s₃ - 1)/2)*xaL (xab B) Z Q₃
  have hd (Q:Finset ℕ) {s:ℝ} (hs:Real.exp s≤2):0≤xcI (xab B) Z Q s:=by
    unfold xcI
    apply prod_nonneg
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
    have hp0:(0:ℝ) < p:=by linarith
    apply sub_nonneg.mpr
    apply (div_le_one hp0).mpr
    linarith [(xcJ (xab B) Q hs p).1]
  have hρ:=xho (xab B) Z
  have cS:=xfV (xab B) Z Q₁ h₁
  have cT:=xfV (xab B) Z Q₂ h₂
  have cU:=xfV (xab B) Z Q₃ h₃
  have ae:xcI (xab B) Z Q₁ s₁ *
      xcI (xab B) Z Q₂ s₂*xcI (xab B) Z Q₃ s₃ ≤
      (ρ*Real.exp (l₁+4))*(ρ*Real.exp (l₂+4))*(ρ*Real.exp (l₃+4)):=
    mul_le_mul (mul_le_mul cS cT (hd Q₂ h₂) (mul_nonneg hρ (Real.exp_pos _).le)) cU
      (hd Q₃ h₃) (mul_nonneg (mul_nonneg hρ (Real.exp_pos _).le) (mul_nonneg hρ (Real.exp_pos _).le))
  have hn:=pow_le_pow_left₀ (mul_nonneg (xbe B) hρ) (aF B Z hB hPZ hlog) 3
  calc
    _≤xaq B^3*((ρ*Real.exp (l₁+4))*(ρ*Real.exp (l₂+4))*(ρ*Real.exp (l₃+4))):=
      mul_le_mul_of_nonneg_left ae (pow_nonneg (xbe B) _)
    _=(xaq B*ρ)^3*Real.exp (l₁+l₂+l₃+12):=by
      have h12:Real.exp (12:ℝ)=Real.exp (4:ℝ)^3:=by
        rw [← Real.exp_nat_mul]
        norm_num
      simp only [Real.exp_add,h12]
      ring
    _≤M^3*Real.exp (l₁+l₂+l₃+12):=
      mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le
    _ = _:=by rw [Real.exp_add]; ring
theorem xpw
    (ac:PI.xaP)
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B Z j l₁ r₁ l₂ r₂:ℕ,
      1 < B→2≤Z→ xab B≤Z→δ*B≤Real.log Z→
      j ≠ 0→ l₁≤r₁→ l₂≤r₂→
      ∀ (Q₁ Q₂ Q₃:Finset ℕ) (s₁ s₂ s₃:ℝ),
      Real.exp s₁≤2→ Real.exp s₂≤2→ Real.exp s₃≤2→
      (∑ b∈Ico l₁ r₁,∑ c∈Ico l₂ r₂,
        xbZ B Q₁ s₁ b*xbZ B Q₂ s₂ c *
          xbZ B Q₃ s₃ (b+j*c)) ≤
      C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j *
        Real.exp (((Real.exp s₁ - 1)/2)*xaL (xab B) Z Q₁ +
          ((Real.exp s₂ - 1)/2)*xaL (xab B) Z Q₂ +
          ((Real.exp s₃ - 1)/2)*xaL (xab B) Z Q₃) +
        xaq B^3 *
          (2*(((r₁:ℝ) - l₁)+((r₂:ℝ) - l₂)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3):=by
  obtain ⟨C,hC,eb⟩ :=xmq ac hM
  obtain ⟨M,hM0,aF⟩ :=xpy hM hδ
  refine ⟨C*M,by positivity,?_⟩
  intro B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ Q₁ Q₂ Q₃ s₁ s₂ s₃ h₁ h₂ h₃
  have hP (p:ℕ) (hp:p∈xba Z):p.Prime∧p≤Z∧6≤p:=by
    obtain ⟨hpZ,hp6⟩ :=mem_filter.mp hp
    obtain ⟨hpZ,hpp⟩ :=Nat.mem_primesLE.mp hpZ
    exact ⟨hpp,hpZ,hp6⟩
  have hs:=eb (xba Z) (xbc (xab B) Q₁ s₁)
    (xbc (xab B) Q₂ s₂) (xbc (xab B) Q₃ s₃)
    j l₁ r₁ l₂ r₂ Z hj hI hJ hZ hP (fun p _ => xcJ _ Q₁ h₁ p)
      (fun p _ => xcJ _ Q₂ h₂ p) (fun p _ => xcJ _ Q₃ h₃ p)
  have hn:=aF B Z hB hPZ hlog Q₁ Q₂ Q₃ s₁ s₂ s₃ h₁ h₂ h₃
  have ha:0≤C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j:=
    mul_nonneg (mul_nonneg (mul_nonneg hC.le (sub_nonneg.mpr (by exact_mod_cast hI)))
      (sub_nonneg.mpr (by exact_mod_cast hJ)))
      (zero_le_one.trans (xdl (by norm_num) j))
  calc
    _ ≤ ∑ b∈Ico l₁ r₁,∑ c∈Ico l₂ r₂,xaq B^3 *
        xdQ (xba Z) (xbc (xab B) Q₁ s₁)
          (xbc (xab B) Q₂ s₂) (xbc (xab B) Q₃ s₃) j b c:=
      sum_le_sum (fun b _ => sum_le_sum (fun c _ => xpx B Z j b c Q₁ Q₂ Q₃ h₁ h₂ h₃))
    _=xaq B^3*(∑ b∈Ico l₁ r₁,∑ c∈Ico l₂ r₂,
        xdQ (xba Z) (xbc (xab B) Q₁ s₁)
          (xbc (xab B) Q₂ s₂) (xbc (xab B) Q₃ s₃) j b c):=by
      simp_rw [mul_sum]
    _≤xaq B^3*_:=mul_le_mul_of_nonneg_left hs (pow_nonneg (xbe B) _)
    _ ≤ _:=by
      rw [mul_add]
      apply add_le_add (b:=C*M*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j*_) ?_ le_rfl
      have h:=mul_le_mul_of_nonneg_left hn ha
      convert! h using 1 <;> unfold xcI at * <;> ring
end
section
open Finset
theorem xpV {α:Type*} (S:Finset α) (w N:α→ℝ) (s r:ℝ)
    (hw : ∀ x∈S,0≤w x) :
    (∑ x∈S,if s*r≤ s*N x then w x else 0) ≤
      Real.exp (-s*r) * ∑ x∈S,w x*Real.exp (s*N x):=by
  classical
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  have hwx:=hw x hx
  by_cases h:s*r≤ s*N x
  · rw [if_pos h]
    have he:1≤Real.exp (-s*r)*Real.exp (s*N x):=by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      linarith
    have hh:=mul_le_mul_of_nonneg_left he (hw x hx)
    nlinarith
  · rw [if_neg h]
    positivity
noncomputable def xaH (B j b c:ℕ):ℝ:=
  xaD B b*xaD B c*xaD B (b+j*c)
noncomputable def xck (k:Fin 3) (Q:Finset ℕ) (j b c:ℕ):ℝ:=
  xdj Q (![b,c,b+j*c] k)
open Filter
open scoped Topology
theorem xka
    (ac:PI.xaP)
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B Z j l₁ r₁ l₂ r₂:ℕ,
      1 < B→2≤Z→ xab B≤Z→δ*B≤Real.log Z→
      j ≠ 0→ l₁≤r₁→ l₂≤r₂→
      ∀ (k:Fin 3) (Q:Finset ℕ) (s:ℝ),Real.exp s≤2→
      (∑ b∈Ico l₁ r₁,∑ c∈Ico l₂ r₂,
        xaH B j b c*Real.exp (s*xck k Q j b c)) ≤
      C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j *
        Real.exp (((Real.exp s - 1)/2)*xaL (xab B) Z Q) +
        xaq B^3 *
          (2*(((r₁:ℝ) - l₁)+((r₂:ℝ) - l₂)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3):=by
  obtain ⟨C,hC,hb⟩ :=xpw ac hM hδ
  refine ⟨C,hC,?_⟩
  intro B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k Q s hs
  have aC:Real.exp (0:ℝ)≤2:=by norm_num
  fin_cases k
  · have h:=hb B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ Q Q Q s 0 0 hs aC aC
    simpa [xbZ,xaH,xck,
      mul_assoc,mul_left_comm,mul_comm] using h
  · have h:=hb B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ Q Q Q 0 s 0 aC hs aC
    simpa [xbZ,xaH,xck,
      mul_assoc,mul_left_comm,mul_comm] using h
  · have h:=hb B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ Q Q Q 0 0 s aC aC hs
    simpa [xbZ,xaH,xck,
      mul_assoc,mul_left_comm,mul_comm] using h
theorem xgu
    (ac:PI.xaP)
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B Z j l₁ r₁ l₂ r₂:ℕ,
      1 < B→2≤Z→ xab B≤Z→δ*B≤Real.log Z→
      j ≠ 0→ l₁≤r₁→ l₂≤r₂→
      ∀ (k:Fin 3) (Q:Finset ℕ) (s r:ℝ),Real.exp s≤2→
      (∑ b∈Ico l₁ r₁,∑ c∈Ico l₂ r₂,
        if s*r≤ s*xck k Q j b c then xaH B j b c else 0) ≤
      C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j *
        Real.exp (-s*r+((Real.exp s - 1)/2)*xaL (xab B) Z Q) +
        Real.exp (-s*r)*xaq B^3 *
          (2*(((r₁:ℝ) - l₁)+((r₂:ℝ) - l₂)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3):=by
  classical
  obtain ⟨C,hC,hb⟩ :=xka ac hM hδ
  refine ⟨C,hC,?_⟩
  intro B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k Q s r hs
  have hm:=xpV ((Ico l₁ r₁) ×ˢ (Ico l₂ r₂))
    (fun bc => xaH B j bc.1 bc.2)
    (fun bc => xck k Q j bc.1 bc.2) s r
    (fun bc _ => mul_nonneg (mul_nonneg (xbB _ _) (xbB _ _))
      (xbB _ _))
  rw [sum_product,sum_product] at hm
  have hh:=hm.trans (mul_le_mul_of_nonneg_left
    (hb B Z j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k Q s hs) (Real.exp_pos _).le)
  apply hh.trans_eq
  rw [Real.exp_add]
  ring
end
section
open Filter
open scoped Topology
theorem xnl {L H E F Z:ℝ} (hE:0 < E)
    (hEL:E≤L) (hEH:E≤H) (hZ1:1≤Z) (hZF:Z≤F) (hFE:F≤E) :
    2*(L+H+2*Z)*(Z+1)*Z^3≤16*L*H*F^4/E:=by
  have hL:0≤L:=hE.le.trans hEL
  have hH:0≤H:=hE.le.trans hEH
  have hZ:0≤Z:=by linarith
  have hF:0≤F:=hZ.trans hZF
  have hELH:E*L≤L*H:=by nlinarith [mul_le_mul_of_nonneg_left hEH hL]
  have hEHL:E*H≤L*H:=mul_le_mul_of_nonneg_right hEL hH
  have hEZ:E*Z≤L*H:=mul_le_mul hEL ((hZF.trans hFE).trans hEH) hZ hL
  have eL:L+H+2*Z≤4*L*H/E:=by
    apply (le_div_iff₀ hE).mpr
    nlinarith
  have hZF2:Z+1≤2*F:=by linarith
  calc
    _≤2*(4*L*H/E)*(2*F)*F^3:=by gcongr
    _ = _:=by ring
end
section
open Filter
open scoped Topology
theorem xkd {δ:ℝ} (hδ:0 < δ) :
    ∀ᶠ B:ℕ in atTop,∀ L H:ℝ,
      Real.exp (δ*B)≤L→ Real.exp (δ*B)≤H→
      xaq B^3 *
        (2*(L+H+2*xap (δ/8) B) *
          (xap (δ/8) B+1:ℝ)*(xap (δ/8) B:ℝ)^3)≤(L*H)/(B:ℝ)^10:=by
  have hlim:Tendsto (fun B:ℕ => 16*((B:ℝ)^13 /
      Real.exp ((δ/2)*B))) atTop (𝓝 0):=by
    have h:=(isLittleO_pow_exp_pos_mul_atTop 13 (by linarith:0 < δ/2)).tendsto_div_nhds_zero
    simpa only [Function.comp_def,mul_zero] using
      (h.comp tendsto_natCast_atTop_atTop).const_mul 16
  have ag:=hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1))
  filter_upwards [ag,xgs,
    xeo (by linarith:0 < δ/8),eventually_gt_atTop 0]
    with B ee af hcut am
  intro L H hL hH
  have hB0:(0:ℝ)≤B:=Nat.cast_nonneg B
  have hF:Real.exp ((δ/8)*B)≤Real.exp (δ*B):=by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hz1:(1:ℝ)≤xap (δ/8) B:=by exact_mod_cast (by omega:1≤xap (δ/8) B)
  have aa:=xnl (Real.exp_pos _) hL hH hz1 hcut.2.2.2 hF
  have heq:Real.exp ((δ/8)*B)^4/Real.exp (δ*B) =
      (Real.exp ((δ/2)*B))⁻¹:=by
    rw [← Real.exp_nat_mul,← Real.exp_sub,← Real.exp_neg]
    congr 1
    ring
  have hLH:0≤L*H:=mul_nonneg ((Real.exp_pos _).le.trans hL)
    ((Real.exp_pos _).le.trans hH)
  have hL0:0≤L:=(Real.exp_pos _).le.trans hL
  have hH0:0≤H:=(Real.exp_pos _).le.trans hH
  calc
    _≤(B:ℝ)^3*(16*L*H*Real.exp ((δ/8)*B)^4/Real.exp (δ*B)):=
      mul_le_mul (pow_le_pow_left₀ (xbe B) af 3) aa
        (by positivity) (pow_nonneg hB0 _)
    _=(16*((B:ℝ)^3/Real.exp ((δ/2)*B)))*(L*H):=by
      calc
        _=16*(B:ℝ)^3*(Real.exp ((δ/8)*B)^4/Real.exp (δ*B))*(L*H):=by ring
        _ = _:=by rw [heq]; ring
    _≤(1/(B:ℝ)^10)*(L*H):=by
      apply mul_le_mul_of_nonneg_right ?_ hLH
      have hBp:(0:ℝ) < B:=by exact_mod_cast am
      apply (le_div_iff₀ (pow_pos hBp 10)).mpr
      convert! ee using 1; ring
    _ = _:=by ring
end
section
open Filter
open scoped Topology
theorem xis :
    ∀ᶠ B:ℕ in atTop,0≤xam B∧xam B≤Real.log B:=by
  have aE : ∀ᶠ B:ℕ in atTop,1≤Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbQ)).eventually_ge_atTop 1
  filter_upwards [xdH.eventually_ge_atTop 0,
    aE,eventually_gt_atTop 1] with B hℓ hlog hB
  refine ⟨hℓ,?_⟩
  have hr:xaB B=(B:ℝ)/Real.log (xab B):=by
    rw [xeF]
    rfl
  have hRB:xaB B≤B:=by
    rw [hr]
    exact div_le_self (Nat.cast_nonneg _) hlog
  exact Real.log_le_log (xdo hB) hRB
theorem xmI {B:ℕ} {g τ s:ℝ}
    (hB:1≤B) (hg:0≤g) (hg1:g≤1) (hτ:0 ≤ τ)
    (hs:0≤ s) (hs1:s≤1)
    (hℓ:0≤xam B) (cF:xam B≤Real.log B) :
    Real.exp (-s*((g/2+τ)*xam B))≤B∧
    Real.exp (s*((g/2 - τ)*xam B))≤B:=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast (by omega:0 < B)
  have hlog:0≤Real.log B:=Real.log_nonneg (by exact_mod_cast hB)
  have hexp:Real.exp (Real.log B)=B:=Real.exp_log hB0
  constructor
  · have bn : -s*((g/2+τ)*xam B)≤Real.log B:=by
      have hm:=mul_nonneg hs (mul_nonneg (by linarith:0≤g/2+τ) hℓ)
      nlinarith
    exact (Real.exp_le_exp.mpr bn).trans_eq hexp
  · have ea:s*(g/2 - τ)≤1:=by
      have h:=mul_le_mul_of_nonneg_left (show g/2 - τ≤1 by linarith) hs
      nlinarith
    have h:=mul_le_mul_of_nonneg_right ea hℓ
    have bn:s*((g/2 - τ)*xam B)≤Real.log B:=by nlinarith
    exact (Real.exp_le_exp.mpr bn).trans_eq hexp
theorem xpn {B Y C:ℝ} (hB:1≤B) (hY:1≤Y) (hC:0≤C) :
    Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log (B/Y) - C))≤B:=by
  have hB0:0 < B:=by linarith
  have hY0:0 < Y:=by linarith
  have hlog:0≤Real.log B:=Real.log_nonneg hB
  have hdiv:B/Y≤B:=div_le_self hB0.le hY
  have eN:=Real.log_le_log (div_pos hB0 hY0) hdiv
  have bn:(1/10:ℝ)*((2/5:ℝ)*Real.log (B/Y) - C)≤Real.log B:=by linarith
  exact (Real.exp_le_exp.mpr bn).trans_eq (Real.exp_log hB0)
end
section
open Finset
open Classical in
noncomputable def xcu (B L:ℕ) (τ:ℝ) (S:Finset ℕ) (w:ℝ):ℝ:=
  ∑ i∈ Icc 1 L,
    ((if ((primePrefix B ((i:ℝ)/L) S).card:ℝ) <
        (((i:ℝ)/L)/2 - τ)*xam B then w else 0) +
    (if (((i:ℝ)/L)/2+τ)*xam B <
        ((primePrefix B ((i:ℝ)/L) S).card:ℝ) then w else 0))
open Classical in
noncomputable def xcg (B:ℕ) (C:ℝ) (S:Finset ℕ) (w:ℝ):ℝ:=
  ∑ i∈range B,
    if ((S.filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
      (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C then w else 0
theorem xfz (B L:ℕ) (τ:ℝ) (S:Finset ℕ) {w:ℝ} (hw:0≤w) :
    0≤xcu B L τ S w:=by
  classical
  apply sum_nonneg
  intro i _
  split_ifs <;> linarith
theorem xfO (B:ℕ) (C:ℝ) (S:Finset ℕ) {w:ℝ} (hw:0≤w) :
    0≤xcg B C S w:=by
  classical
  apply sum_nonneg
  intro i _
  split_ifs <;> linarith
theorem xhm {B L:ℕ} {τ C w:ℝ} (S:Finset ℕ)
    (hC:0≤C) (hlog:1≤Real.log (xab B)) (hw:0≤w)
    (hbad : ¬xaf B L τ C S) :
    w≤xcu B L τ S w+xcg B C S w:=by
  classical
  have eO:=xfz B L τ S hw
  have eS:=xfO B C S hw
  unfold xaf at hbad
  rcases not_and_or.mp hbad with bt | bx
  · obtain ⟨i,hi⟩ :=not_forall.mp bt
    obtain ⟨hi,cN⟩ :=_root_.not_imp.mp hi
    have aM :
        (if ((primePrefix B ((i:ℝ)/L) S).card:ℝ) <
            (((i:ℝ)/L)/2 - τ)*xam B then w else 0) +
        (if (((i:ℝ)/L)/2+τ)*xam B <
            ((primePrefix B ((i:ℝ)/L) S).card:ℝ) then w else 0)≤xcu B L τ S w:=by
      apply single_le_sum (fun j _ => ?_) hi
      split_ifs <;> linarith
    rcases not_and_or.mp cN with hlo | hhi
    · rw [if_pos (lt_of_not_ge hlo)] at aM
      split_ifs at aM <;> linarith
    · rw [if_pos (lt_of_not_ge hhi)] at aM
      split_ifs at aM <;> linarith
  · obtain ⟨i,hi⟩ :=not_forall.mp bx
    have dm:=lt_of_not_ge hi
    have hY:0 < xan B i:=by
      unfold xan
      positivity
    have aD:(0:ℝ)≤(S.filter (fun p:ℕ => xan B i < Real.log p)).card:=
      Nat.cast_nonneg _
    have hYi:xan B i < B:=by
      by_contra h
      have hBY:(B:ℝ)≤xan B i:=le_of_not_gt h
      have hdiv:(B:ℝ)/xan B i≤1:=(div_le_one hY).mpr hBY
      have dy:=Real.log_nonpos (div_nonneg (Nat.cast_nonneg B) hY.le) hdiv
      linarith
    have hiB:i∈range B:=mem_range.mpr (xpl hlog hYi)
    have aM :
        (if ((S.filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
            (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C then w else 0) ≤
          xcg B C S w:=by
      apply single_le_sum (fun j _ => ?_) hiB
      split_ifs <;> linarith
    rw [if_pos dm] at aM
    linarith
end
section
open Finset
def xaC (k:Fin 3) (j b c:ℕ):ℕ:=![b,c,b+j*c] k
theorem xer (B j b c:ℕ):0≤xaH B j b c:=
  mul_nonneg (mul_nonneg (xbB _ _) (xbB _ _)) (xbB _ _)
theorem xfW {k:Fin 3} {B j b c:ℕ}
    (h:xaC k j b c=0):xaH B j b c=0:=by
  have hz : xaD B 0 = 0 := by simp [xaD]
  fin_cases k <;> simp [xaC] at h <;> simp [xaH,h,hz]
open Classical in
theorem xmJ {B j b c:ℕ} (k:Fin 3) (g τ s:ℝ) (hs:0 < s) :
    (if (g/2+τ)*xam B <
      ((primePrefix B g (xav B (xaC k j b c))).card:ℝ)
      then xaH B j b c else 0) ≤
    (if s*((g/2+τ)*xam B) ≤
      s*xck k (primePrefix B g (xaa B)) j b c
      then xaH B j b c else 0):=by
  by_cases hn:xaC k j b c=0
  · simp only [xfW hn,ite_self,le_refl]
  · have aD:=xgv (B:=B) hn g
    by_cases hbad:(g/2+τ)*xam B <
        ((primePrefix B g (xav B (xaC k j b c))).card:ℝ)
    · have hm:s*((g/2+τ)*xam B) ≤
          s*xck k (primePrefix B g (xaa B)) j b c:=by
        change _≤ s*(xdj (primePrefix B g (xaa B)) (xaC k j b c):ℝ)
        rw [← aD]
        exact mul_le_mul_of_nonneg_left hbad.le hs.le
      simp only [if_pos hbad,if_pos hm,le_refl]
    · rw [if_neg hbad]
      split_ifs
      · exact xer _ _ _ _
      · rfl
open Classical in
theorem xmH {B j b c:ℕ} (k:Fin 3) (g τ s:ℝ) (hs:0 < s) :
    (if ((primePrefix B g (xav B (xaC k j b c))).card:ℝ) <
      (g/2 - τ)*xam B then xaH B j b c else 0) ≤
    (if (-s)*((g/2 - τ)*xam B) ≤
      (-s)*xck k (primePrefix B g (xaa B)) j b c
      then xaH B j b c else 0):=by
  by_cases hn:xaC k j b c=0
  · simp only [xfW hn,ite_self,le_refl]
  · have aD:=xgv (B:=B) hn g
    by_cases hbad:((primePrefix B g (xav B (xaC k j b c))).card:ℝ) <
        (g/2 - τ)*xam B
    · have hm:(-s)*((g/2 - τ)*xam B) ≤
          (-s)*xck k (primePrefix B g (xaa B)) j b c:=by
        change _≤(-s)*(xdj (primePrefix B g (xaa B)) (xaC k j b c):ℝ)
        rw [← aD]
        exact mul_le_mul_of_nonpos_left hbad.le (by linarith)
      simp only [if_pos hbad,if_pos hm,le_refl]
    · rw [if_neg hbad]
      split_ifs
      · exact xer _ _ _ _
      · rfl
open Classical in
theorem xpm {B j b c i:ℕ} (k:Fin 3) (C:ℝ) :
    (if (((xav B (xaC k j b c)).filter
        (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
      (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C
      then xaH B j b c else 0) ≤
    (if (-(1/10:ℝ))*((2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C) ≤
      (-(1/10:ℝ))*xck k
        ((xaa B).filter (fun p:ℕ => xan B i < Real.log p)) j b c
      then xaH B j b c else 0):=by
  by_cases hn:xaC k j b c=0
  · simp only [xfW hn,ite_self,le_refl]
  · have aD:=xkg (B:=B) hn (xan B i)
    by_cases hbad:(((xav B (xaC k j b c)).filter
        (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C
    · have hm:(-(1/10:ℝ))*((2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C) ≤
          (-(1/10:ℝ))*xck k
            ((xaa B).filter (fun p:ℕ => xan B i < Real.log p)) j b c:=by
        change _≤(-(1/10:ℝ))*(xdj
          ((xaa B).filter (fun p:ℕ => xan B i < Real.log p)) (xaC k j b c):ℝ)
        rw [← aD]
        exact mul_le_mul_of_nonpos_left hbad.le (by norm_num)
      simp only [if_pos hbad,if_pos hm,le_refl]
    · rw [if_neg hbad]
      split_ifs
      · exact xer _ _ _ _
      · rfl
end
section
open Filter Finset
open scoped Topology
noncomputable def xcL (B Z l₁ r₁ l₂ r₂:ℕ):ℝ:=
  xaq B^3 *
    (2*(((r₁:ℝ) - l₁)+((r₂:ℝ) - l₂)+2*Z)*(Z+1:ℝ)*(Z:ℝ)^3)
theorem xgr (B Z l₁ r₁ l₂ r₂:ℕ)
    (hI:l₁≤r₁) (hJ:l₂≤r₂):0≤xcL B Z l₁ r₁ l₂ r₂:=by
  have hI' : (0:ℝ)≤(r₁:ℝ) - l₁:=sub_nonneg.mpr (by exact_mod_cast hI)
  have hJ' : (0:ℝ)≤(r₂:ℝ) - l₂:=sub_nonneg.mpr (by exact_mod_cast hJ)
  unfold xcL
  have hs:=xbe B
  positivity
theorem xkb
    (ac:PI.xaP)
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B j l₁ r₁ l₂ r₂:ℕ,
      1 < B→2≤xap (δ/8) B→ xab B≤xap (δ/8) B→
      (δ/16)*B≤Real.log (xap (δ/8) B)→ j ≠ 0→ l₁≤r₁→ l₂≤r₂→
      ∀ (k:Fin 3) (g τ s:ℝ),0 < s→ Real.exp s≤2→ Real.exp (-s)≤2→
      (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,
        ((if ((primePrefix B g (xav B (xaC k j b d))).card:ℝ) <
          (g/2 - τ)*xam B then xaH B j b d else 0) +
        (if (g/2+τ)*xam B <
          ((primePrefix B g (xav B (xaC k j b d))).card:ℝ)
          then xaH B j b d else 0))) ≤
      C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j *
        (xcR B (δ/8) g τ s+xcS B (δ/8) g τ s) +
      (Real.exp (s*((g/2 - τ)*xam B)) +
        Real.exp (-s*((g/2+τ)*xam B))) *
          xcL B (xap (δ/8) B) l₁ r₁ l₂ r₂:=by
  classical
  obtain ⟨C,hC,hb⟩ :=xgu ac hM (by linarith:0 < δ/16)
  refine ⟨C,hC,?_⟩
  intro B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k g τ s hs he hen
  have hlo:=hb B (xap (δ/8) B) j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k
    (primePrefix B g (xaa B)) (-s) ((g/2 - τ)*xam B) hen
  have hup:=hb B (xap (δ/8) B) j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k
    (primePrefix B g (xaa B)) s ((g/2+τ)*xam B) he
  have hlow:=(sum_le_sum (fun b _ => sum_le_sum (fun d _ => xmH (B:=B) (j:=j) (b:=b) (c:=d) k g τ s hs))).trans hlo
  have hupp:=(sum_le_sum (fun b _ => sum_le_sum (fun d _ => xmJ (B:=B) (j:=j) (b:=b) (c:=d) k g τ s hs))).trans hup
  simp only [neg_neg,mul_assoc] at hlow hupp
  simp only [sum_add_distrib]
  have h:=add_le_add hlow hupp
  convert! h using 1
  simp only [xcR,xcS,xcL,mul_assoc]
  ring
theorem xki
    (ac:PI.xaP)
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B j l₁ r₁ l₂ r₂:ℕ,
      1 < B→2≤xap (δ/8) B→ xab B≤xap (δ/8) B→
      (δ/16)*B≤Real.log (xap (δ/8) B)→ j ≠ 0→ l₁≤r₁→ l₂≤r₂→
      ∀ (k:Fin 3) (i:ℕ) (C₀:ℝ),
      (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,
        if (((xav B (xaC k j b d)).filter
          (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
            (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C₀
          then xaH B j b d else 0) ≤
      C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j*xcH B i (δ/8) C₀ +
      Real.exp ((1/10:ℝ)*((2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C₀)) *
        xcL B (xap (δ/8) B) l₁ r₁ l₂ r₂:=by
  classical
  obtain ⟨C,hC,hb⟩ :=xgu ac hM (by linarith:0 < δ/16)
  refine ⟨C,hC,?_⟩
  intro B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k i C₀
  have hen:Real.exp (-(1/10:ℝ))≤2:=by
    calc
      _≤Real.exp 0:=Real.exp_le_exp.mpr (by norm_num)
      _≤2:=by norm_num
  have h:=hb B (xap (δ/8) B) j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k
    ((xaa B).filter (fun p:ℕ => xan B i < Real.log p)) (-(1/10:ℝ))
    ((2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C₀) hen
  have hh:=(sum_le_sum (fun b _ => sum_le_sum (fun d _ => xpm (B:=B) (j:=j) (b:=b) (c:=d) k C₀))).trans h
  simpa only [xcH,xcL,neg_neg,mul_assoc] using hh
end
section
open Filter Finset
open scoped Topology
noncomputable def xbH (B L:ℕ) (c τ s:ℝ):ℝ:=
  ∑ i∈ Icc 1 L,
    (xcR B c ((i:ℝ)/L) τ s +
      xcS B c ((i:ℝ)/L) τ s)
theorem xeK (B L:ℕ) (c τ s:ℝ) :
    0≤xbH B L c τ s:=by
  apply sum_nonneg
  intro i _
  exact add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
theorem xgY
    (hM:PI.xae)
    {τ:ℝ} (hτ:0 < τ) :
    ∃ s:ℝ,0 < s∧s≤1/10∧Real.exp s≤2∧Real.exp (-s)≤2∧
      ∀ (L:ℕ) (c:ℝ),0 < L→0 < c→ c≤4→
        Tendsto (fun B => xbH B L c τ s) atTop (𝓝 0):=by
  obtain ⟨s,hs,hs1,he,hen,hdec⟩ :=xhT hM hτ
  refine ⟨s,hs,hs1,he,hen,?_⟩
  intro L c hL hc hc4
  have hL' : (0:ℝ) < L:=by exact_mod_cast hL
  have hlim:=tendsto_finsetSum (Icc 1 L) (f:=fun (i:ℕ) B =>
    xcR B c ((i:ℝ)/L) τ s +
      xcS B c ((i:ℝ)/L) τ s) (a:=fun _ => (0:ℝ)) (fun i hi => by
        have hi':=mem_Icc.mp hi
        have hip:(0:ℝ) < i:=by exact_mod_cast (by omega:0 < i)
        have hil:(i:ℝ)≤L:=by exact_mod_cast hi'.2
        have hh:=hdec c ((i:ℝ)/L) hc hc4 (div_pos hip hL')
          ((div_le_one hL').mpr hil)
        simpa using hh.2.add hh.1)
  simpa only [xbH,sum_const_zero] using hlim
theorem xhG {ι:Type*} (S:Finset ι)
    (f t r:ι→ℝ) {A E R:ℝ} (hE:0≤E)
    (hf : ∀ i∈S,f i≤A*t i+r i*E)
    (hr : ∀ i∈S,r i≤R) :
    (∑ i∈S,f i)≤A*(∑ i∈S,t i)+(S.card:ℝ)*R*E:=by
  calc
    _ ≤ ∑ i∈S,(A*t i+R*E):=sum_le_sum (fun i hi =>
      (hf i hi).trans (add_le_add_right (mul_le_mul_of_nonneg_right (hr i hi) hE) _))
    _ = _:=by simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]; ring
theorem xkc
    (ac:PI.xaP)
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B j l₁ r₁ l₂ r₂:ℕ,
      1 < B→2≤xap (δ/8) B→ xab B≤xap (δ/8) B→
      (δ/16)*B≤Real.log (xap (δ/8) B)→ j ≠ 0→ l₁≤r₁→ l₂≤r₂→
      ∀ (k:Fin 3) (L:ℕ) (τ s:ℝ),0 < L→0 ≤ τ→0 < s→ s≤1→
      Real.exp s≤2→ Real.exp (-s)≤2→
      0≤xam B→ xam B≤Real.log B→
      (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,
        xcu B L τ (xav B (xaC k j b d))
          (xaH B j b d)) ≤
      C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j *
        xbH B L (δ/8) τ s +
      2*L*B*xcL B (xap (δ/8) B) l₁ r₁ l₂ r₂:=by
  classical
  obtain ⟨C,hC,aa⟩ :=xkb ac hM hδ
  refine ⟨C,hC,?_⟩
  intro B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k L τ s hL hτ hs hs1 he hen hℓ cF
  let f:=fun i b d =>
    ((if ((primePrefix B ((i:ℝ)/L) (xav B (xaC k j b d))).card:ℝ) <
      (((i:ℝ)/L)/2 - τ)*xam B then xaH B j b d else 0) +
    (if (((i:ℝ)/L)/2+τ)*xam B <
      ((primePrefix B ((i:ℝ)/L) (xav B (xaC k j b d))).card:ℝ)
      then xaH B j b d else 0))
  have ej:(∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,∑ i∈ Icc 1 L,f i b d) =
      ∑ i∈ Icc 1 L,∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,f i b d:=by
    calc
      _ = ∑ b∈Ico l₁ r₁,∑ i∈ Icc 1 L,∑ d∈Ico l₂ r₂,f i b d:=
        sum_congr rfl (fun _ _ => sum_comm)
      _ = _:=sum_comm
  change (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,∑ i∈ Icc 1 L,f i b d) ≤ _
  rw [ej]
  have hE:=xgr B (xap (δ/8) B) l₁ r₁ l₂ r₂ hI hJ
  have hsum:=xhG (Icc 1 L)
    (fun i => ∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,f i b d)
    (fun i => xcR B (δ/8) ((i:ℝ)/L) τ s +
      xcS B (δ/8) ((i:ℝ)/L) τ s)
    (fun i => Real.exp (s*((((i:ℝ)/L)/2 - τ)*xam B)) +
      Real.exp (-s*((((i:ℝ)/L)/2+τ)*xam B)))
    (R:=2*B) hE
    (fun i _ => aa B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k ((i:ℝ)/L) τ s hs he hen)
    (fun i hi => by
      have hi':=mem_Icc.mp hi
      have hL' : (0:ℝ) < L:=by exact_mod_cast hL
      have hg:0≤(i:ℝ)/L:=div_nonneg (Nat.cast_nonneg _) hL'.le
      have hg1:(i:ℝ)/L≤1:=(div_le_one hL').mpr (by exact_mod_cast hi'.2)
      have hh:=xmI (by omega:1≤B) hg hg1 hτ hs.le hs1 hℓ cF
      linarith)
  convert! hsum using 1
  simp only [xbH,Nat.card_Icc,Nat.add_sub_cancel]
  ring
end
section
open Filter Finset
open scoped Topology
noncomputable def xbM (B:ℕ):Finset ℕ:=
  (range B).filter (fun i => xan B i < B)
theorem xhJ {B:ℕ} {C:ℝ} (S:Finset ℕ) (w:ℝ)
    (hC:0≤C) (hlog:1≤Real.log (xab B)) :
    xcg B C S w = ∑ i∈xbM B,
      if ((S.filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C then w else 0:=by
  classical
  unfold xcg xbM
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi:xan B i < B
  · simp only [hi,ite_true]
  · have hY:0 < xan B i:=by unfold xan; positivity
    have hdiv:(B:ℝ)/xan B i≤1:=(div_le_one hY).mpr (le_of_not_gt hi)
    have dy:=Real.log_nonpos (div_nonneg (Nat.cast_nonneg B) hY.le) hdiv
    have aD:(0:ℝ)≤(S.filter (fun p:ℕ => xan B i < Real.log p)).card:=
      Nat.cast_nonneg _
    have hnot : ¬((S.filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C:=by linarith
    simp only [hi,hnot,ite_false]
theorem xkh
    (ac:PI.xaP)
    (hM:PI.xae) {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0 < C∧∀ B j l₁ r₁ l₂ r₂:ℕ,
      1 < B→2≤xap (δ/8) B→ xab B≤xap (δ/8) B→
      (δ/16)*B≤Real.log (xap (δ/8) B)→ j ≠ 0→ l₁≤r₁→ l₂≤r₂→
      1≤Real.log (xab B)→∀ (k:Fin 3) (C₀:ℝ),0≤C₀→
      (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,
        xcg B C₀ (xav B (xaC k j b d))
          (xaH B j b d)) ≤
      C*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j *
        (∑ i∈xbM B,xcH B i (δ/8) C₀) +
      (B:ℝ)^2*xcL B (xap (δ/8) B) l₁ r₁ l₂ r₂:=by
  classical
  obtain ⟨C,hC,aa⟩ :=xki ac hM hδ
  refine ⟨C,hC,?_⟩
  intro B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ bG k C₀ ak
  let f:=fun i b d =>
    if (((xav B (xaC k j b d)).filter
      (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
      (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C₀
      then xaH B j b d else 0
  have heq:(∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,
      xcg B C₀ (xav B (xaC k j b d))
        (xaH B j b d)) =
      ∑ i∈xbM B,∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,f i b d:=by
    simp_rw [xhJ _ _ ak bG]
    change (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,∑ i∈xbM B,f i b d) = _
    calc
      _ = ∑ b∈Ico l₁ r₁,∑ i∈xbM B,∑ d∈Ico l₂ r₂,f i b d:=
        sum_congr rfl (fun _ _ => sum_comm)
      _ = _:=sum_comm
  rw [heq]
  have hE:=xgr B (xap (δ/8) B) l₁ r₁ l₂ r₂ hI hJ
  have hsum:=xhG (xbM B)
    (fun i => ∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,f i b d)
    (fun i => xcH B i (δ/8) C₀)
    (fun i => Real.exp ((1/10:ℝ)*((2/5:ℝ) *
      Real.log ((B:ℝ)/xan B i) - C₀)))
    (R:=B) hE
    (fun i _ => aa B j l₁ r₁ l₂ r₂ hB hZ hPZ hlog hj hI hJ k i C₀)
    (fun i _ => by
      apply xpn (by exact_mod_cast (by omega:1≤B)) _ ak
      have hp:(1:ℝ)≤(2:ℝ)^i:=one_le_pow₀ (by norm_num)
      exact one_le_mul_of_one_le_of_one_le hp bG)
  apply hsum.trans
  apply add_le_add_right
  have ai:((xbM B).card:ℝ)≤B:=by
    exact_mod_cast (calc (xbM B).card≤(range B).card:=card_filter_le _ _
                        _=B:=card_range B)
  have hh:=mul_le_mul_of_nonneg_right ai (Nat.cast_nonneg B)
  have hh':=mul_le_mul_of_nonneg_right hh hE
  nlinarith
end
section
open Finset
private theorem xhd {S P:Finset ℕ} (hS:S ⊆ P) (B:ℕ) (g:ℝ) :
    primePrefix B g S=S∩primePrefix B g P:=by
  simpa only [inter_eq_left.mpr hS] using xhc B g S P
private theorem xmZ {S P:Finset ℕ} (hS:S ⊆ P) (Y:ℝ) :
    S.filter (fun p:ℕ => Y < Real.log p)=S∩P.filter (fun p:ℕ => Y < Real.log p):=by
  ext p
  simp only [mem_filter,mem_inter]
  exact ⟨fun h =>⟨h.1,hS h.1,h.2⟩,fun h =>⟨h.1,h.2.2⟩⟩
theorem xgi (B:ℕ) (Q:Finset ℕ) (q:ℕ→ℝ)
    (s r:ℝ) {D:ℝ} (hP:6≤xab B) (hD:0≤D)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D)
    (hs:0 < s) (he:Real.exp (-s)≤2) :
    (∑ S∈(xaa B).powerset,
      if ((S∩Q).card:ℝ) < r then xac (xaa B) q S else 0) ≤
      Real.exp D*Real.exp (s*r+((Real.exp (-s) - 1)/2) *
        xaL (xab B) (xap 4 B) Q):=by
  classical
  have hb:=xgh B Q q (-s) r hP hD hq herr he
  have hc:(∑ S∈(xaa B).powerset,
      if ((S∩Q).card:ℝ) < r then xac (xaa B) q S else 0) ≤
      ∑ S∈(xaa B).powerset,
        if -s*r ≤ -s*(S∩Q).card then xac (xaa B) q S else 0:=by
    apply sum_le_sum
    intro S hS
    have hw:=xbj (mem_powerset.mp hS) hq
    split_ifs with h h' h'
    · exact le_rfl
    · exfalso
      exact h' (by nlinarith only [h,hs])
    · exact hw
    · exact le_rfl
  simpa only [neg_neg] using hc.trans hb
theorem xiR (B:ℕ) (Q:Finset ℕ) (q:ℕ→ℝ)
    (s r:ℝ) {D:ℝ} (hP:6≤xab B) (hD:0≤D)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D)
    (hs:0 < s) (he:Real.exp s≤2) :
    (∑ S∈(xaa B).powerset,
      if r < ((S∩Q).card:ℝ) then xac (xaa B) q S else 0) ≤
      Real.exp D*Real.exp (-s*r+((Real.exp s - 1)/2) *
        xaL (xab B) (xap 4 B) Q):=by
  classical
  apply LE.le.trans _ (xgh B Q q s r hP hD hq herr he)
  apply sum_le_sum
  intro S hS
  have hw:=xbj (mem_powerset.mp hS) hq
  split_ifs with h h' h'
  · exact le_rfl
  · exfalso
    exact h' (by nlinarith only [h,hs])
  · exact hw
  · exact le_rfl
theorem xiN (B:ℕ) (q:ℕ→ℝ) (g τ s:ℝ) {D:ℝ}
    (hP:6≤xab B) (hD:0≤D)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D)
    (hs:0 < s) (he:Real.exp (-s)≤2) :
    (∑ S∈(xaa B).powerset,
      if ((primePrefix B g S).card:ℝ) < (g/2 - τ)*xam B
      then xac (xaa B) q S else 0) ≤
      Real.exp D*xcR B 4 g τ s:=by
  classical
  have hb:=xgi B (primePrefix B g (xaa B)) q
    s ((g/2 - τ)*xam B) hP hD hq herr hs he
  have heq:(∑ S∈(xaa B).powerset,
      if ((primePrefix B g S).card:ℝ) < (g/2 - τ)*xam B
      then xac (xaa B) q S else 0) =
      ∑ S∈(xaa B).powerset,
      if ((S∩primePrefix B g (xaa B)).card:ℝ) < (g/2 - τ)*xam B
      then xac (xaa B) q S else 0:=by
    apply sum_congr rfl
    intro S hS
    rw [xhd (mem_powerset.mp hS)]
  rw [heq]
  simpa only [xcR,mul_assoc] using hb
theorem xiO (B:ℕ) (q:ℕ→ℝ) (g τ s:ℝ) {D:ℝ}
    (hP:6≤xab B) (hD:0≤D)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D)
    (hs:0 < s) (he:Real.exp s≤2) :
    (∑ S∈(xaa B).powerset,
      if (g/2+τ)*xam B < ((primePrefix B g S).card:ℝ)
      then xac (xaa B) q S else 0) ≤
      Real.exp D*xcS B 4 g τ s:=by
  classical
  have hb:=xiR B (primePrefix B g (xaa B)) q
    s ((g/2+τ)*xam B) hP hD hq herr hs he
  have heq:(∑ S∈(xaa B).powerset,
      if (g/2+τ)*xam B < ((primePrefix B g S).card:ℝ)
      then xac (xaa B) q S else 0) =
      ∑ S∈(xaa B).powerset,
      if (g/2+τ)*xam B < ((S∩primePrefix B g (xaa B)).card:ℝ)
      then xac (xaa B) q S else 0:=by
    apply sum_congr rfl
    intro S hS
    rw [xhd (mem_powerset.mp hS)]
  rw [heq]
  simpa only [xcS,mul_assoc] using hb
theorem xiS (B i:ℕ) (q:ℕ→ℝ) (C:ℝ) {D:ℝ}
    (hP:6≤xab B) (hD:0≤D)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D) :
    (∑ S∈(xaa B).powerset,
      if ((S.filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C
      then xac (xaa B) q S else 0) ≤
      Real.exp D*xcH B i 4 C:=by
  classical
  have he:Real.exp (-(1/10:ℝ))≤2:=
    (Real.exp_le_exp.mpr (by norm_num : -(1/10:ℝ)≤0)).trans (by norm_num)
  have hb:=xgi B
    ((xaa B).filter (fun p:ℕ => xan B i < Real.log p)) q
    (1/10) ((2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C)
    hP hD hq herr (by norm_num) he
  have heq:(∑ S∈(xaa B).powerset,
      if ((S.filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C
      then xac (xaa B) q S else 0) =
      ∑ S∈(xaa B).powerset,
      if ((S∩(xaa B).filter (fun p:ℕ => xan B i < Real.log p)).card:ℝ) <
        (2/5:ℝ)*Real.log ((B:ℝ)/xan B i) - C
      then xac (xaa B) q S else 0:=by
    apply sum_congr rfl
    intro S hS
    rw [xmZ (mem_powerset.mp hS)]
  rw [heq]
  exact hb
end
section
open Filter Finset
open scoped Topology
theorem xiP (B L:ℕ) (q:ℕ→ℝ) (τ s:ℝ) {D:ℝ}
    (hP:6≤xab B) (hD:0≤D)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D)
    (hs:0 < s) (he:Real.exp s≤2) (hen:Real.exp (-s)≤2) :
    (∑ S∈(xaa B).powerset,
      xcu B L τ S (xac (xaa B) q S)) ≤
        Real.exp D*xbH B L 4 τ s:=by
  classical
  unfold xcu
  rw [sum_comm]
  unfold xbH
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  simp only [sum_add_distrib,mul_add]
  exact add_le_add (xiN B q ((i:ℝ)/L) τ s hP hD hq herr hs hen)
    (xiO B q ((i:ℝ)/L) τ s hP hD hq herr hs he)
theorem xiT (B:ℕ) (q:ℕ→ℝ) (C:ℝ) {D:ℝ}
    (hP:6≤xab B) (hD:0≤D)
    (hlog:1≤Real.log (xab B)) (hC:0≤C)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D) :
    (∑ S∈(xaa B).powerset,
      xcg B C S (xac (xaa B) q S)) ≤
        Real.exp D*(∑ i∈xbM B,xcH B i 4 C):=by
  classical
  simp_rw [xhJ _ _ hC hlog]
  rw [sum_comm,mul_sum]
  exact sum_le_sum (fun i _ => xiS B i q C hP hD hq herr)
open Classical in
noncomputable def xdS (B L:ℕ) (τ C:ℝ) (q:ℕ→ℝ):ℝ:=
  ∑ S∈(xaa B).powerset,
    if xaf B L τ C S then 0 else xac (xaa B) q S
theorem xiQ (B L:ℕ) (q:ℕ→ℝ) (τ s C:ℝ) {D:ℝ}
    (hP:6≤xab B) (hD:0≤D)
    (hlog:1≤Real.log (xab B)) (hC:0≤C)
    (hq : ∀ p∈xaa B,0≤q p∧q p≤1)
    (herr:(∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D)
    (hs:0 < s) (he:Real.exp s≤2) (hen:Real.exp (-s)≤2) :
    xdS B L τ C q ≤
      Real.exp D*(xbH B L 4 τ s +
        ∑ i∈xbM B,xcH B i 4 C):=by
  classical
  have ax:xdS B L τ C q ≤
      (∑ S∈(xaa B).powerset,
        xcu B L τ S (xac (xaa B) q S)) +
      (∑ S∈(xaa B).powerset,
        xcg B C S (xac (xaa B) q S)):=by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro S hS
    have hw:=xbj (mem_powerset.mp hS) hq
    split_ifs with hreg
    · exact add_nonneg (xfz B L τ S hw) (xfO B C S hw)
    · exact xhm S hC hlog hw hreg
  have hp:=xiP B L q τ s hP hD hq herr hs he hen
  have ht:=xiT B q C hP hD hlog hC hq herr
  simpa only [mul_add] using ax.trans (add_le_add hp ht)
theorem xlV
    (hM:PI.xae) {D:ℝ} (hD:0≤D) :
    ∃ K:ℝ,0 < K∧∀ (L:ℕ) (τ:ℝ),0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (q:ℕ→ℝ) (C:ℝ),0≤C→
          (∀ p∈xaa B,0≤q p∧q p≤1)→
          (∑ p∈xaa B,|q p - (1/2:ℝ)/p|)≤D→
          xdS B L τ C q ≤
            K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨Dt,hDt,bx⟩ :=xfX hM (by norm_num:(0:ℝ) < 4) (by norm_num)
  let K:=Real.exp D*(Dt+1)
  refine ⟨K,mul_pos (Real.exp_pos _) (by linarith only [hDt]),?_⟩
  intro L τ hL hτ
  obtain ⟨s,hs,_hs1,he,hen,bt⟩ :=xgY hM hτ
  refine ⟨fun B => xbH B L 4 τ s,fun B => xeK ..,
    bt L 4 hL (by norm_num) (by norm_num),?_⟩
  have aE : ∀ᶠ B:ℕ in atTop,1≤Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbQ)).eventually_ge_atTop 1
  filter_upwards [bx,aE,xbQ.eventually_ge_atTop 6] with B ht hlog hP
  intro q C hC hq herr
  have hb:=xiQ B L q τ s C hP hD hlog hC hq herr hs he hen
  have ht':=ht (xbM B) C (fun i hi => (mem_filter.mp hi).2.le)
  have aw:=xeK B L 4 τ s
  have hexp:=(Real.exp_pos (-(1/10:ℝ)*C)).le
  calc
    _≤Real.exp D*(xbH B L 4 τ s+Dt*Real.exp (-(1/10:ℝ)*C)):=
      hb.trans (mul_le_mul_of_nonneg_left (add_le_add_right ht' _) (Real.exp_pos _).le)
    _≤K*(xbH B L 4 τ s+Real.exp (-(1/10:ℝ)*C)):=by
      dsimp only [K]
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos D).le
      nlinarith only [mul_nonneg hDt.le aw,hexp]
end
section
open Finset
theorem xhr (S:Finset ℕ) (hS : ∀ p∈S,p.Prime) :
    (S.card:ℝ)*Real.log 2≤Real.log (∏ p∈S,p:ℕ):=by
  rw [Nat.cast_prod,Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]
  calc
    _ = ∑ _p∈S,Real.log 2:=by simp
    _ ≤ _:=sum_le_sum (fun p hp => Real.log_le_log (by norm_num)
      (by exact_mod_cast (hS p hp).two_le))
theorem xlZ {P z:ℝ} (hP:0 < P)
    (hz:0≤z) (hz1:z≤1) (S:Finset ℕ)
    (hS : ∀ p∈S,p.Prime) (hcut : ∀ p∈S,P≤p) :
    (∏ p∈S,(1 - z/(p:ℝ))⁻¹)≤Real.exp (2*(S.card:ℝ)/P):=by
  have hx (p:ℕ) (hp:p∈S):0≤z/(p:ℝ)∧z/(p:ℝ)≤1/2:=by
    have hp0:(0:ℝ) < p:=by exact_mod_cast (hS p hp).pos
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hS p hp).two_le
    exact ⟨div_nonneg hz hp0.le,(div_le_iff₀ hp0).mpr (by linarith)⟩
  have hsum:(∑ p∈S,z/(p:ℝ))≤(S.card:ℝ)/P:=by
    calc
      _ ≤ ∑ _p∈S,1/P:=sum_le_sum (fun p hp => by
        have hp0:(0:ℝ) < p:=hP.trans_le (hcut p hp)
        exact (div_le_div_of_nonneg_right hz1 hp0.le).trans
          (one_div_le_one_div_of_le hP (hcut p hp)))
      _ = _:=by simp [div_eq_mul_inv]
  exact (xfu S (fun p => z/(p:ℝ)) hx).trans
    (Real.exp_le_exp.mpr (by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hsum (by norm_num:(0:ℝ)≤2)))
theorem xiJ {P S:Finset ℕ} (q:ℕ→ℝ)
    (hS:S ⊆ P) (hq : ∀ p∈S,1 - q p ≠ 0) :
    xac P q S =
      xcl P q S * ∏ p∈S,(1 - q p)⁻¹:=by
  rw [xpH q hS,prod_inv_distrib,mul_assoc,
    mul_inv_cancel₀ (prod_ne_zero_iff.mpr hq),mul_one]
end
section
open Filter Finset
open scoped Topology
theorem xjU {B:ℕ} (hB:1 < B) :
    xaq B*xaB B^(1/2:ℝ)=B:=by
  unfold xaq
  rw [mul_assoc,← Real.rpow_add (xdo hB)]
  norm_num only [show (1/2:ℝ)+1/2=1 by norm_num,Real.rpow_one]
  rw [mul_comm,xdI hB]
theorem xmO
    (hM:PI.xae) :
    ∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,
      xaI (xaa B) (1/2)≤C*xaq B/B:=by
  let C:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  have hC:0 < C:=by unfold C; positivity
  refine ⟨C,hC,?_⟩
  have ht:=xes hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < C by
      dsimp [C]; linarith)),eventually_gt_atTop 1] with B hQ hB
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  apply (le_div_iff₀ hB0).mpr
  calc
    _=(xaI (xaa B) (1/2)*xaB B^(1/2:ℝ)) *
        xaq B:=by rw [mul_right_comm,mul_assoc,xjU hB]
    _≤C*xaq B:=
      mul_le_mul_of_nonneg_right hQ.le (xbe B)
theorem xiz :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xaa B→
      (∏ p∈S,p:ℕ)≤Real.exp ((16/5:ℝ)*B)→
      (∏ p∈S,(1 - (1/2:ℝ)/p)⁻¹)≤Real.exp 1:=by
  have ht:Tendsto (fun B:ℕ => (32/(5*Real.log 2)) *
      ((B:ℝ)/(xab B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xgW (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (32/(5*Real.log 2))
    simpa only [Function.comp_def,xab,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B ag hB
  intro S hS hn
  have hP:(0:ℝ) < xab B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have ad : ∀ p∈S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have hcut : ∀ p∈S,(xab B:ℝ)≤p:=by
    intro p hp
    exact (mem_filter.mp (hS hp)).2.le
  have aS:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ai:(S.card:ℝ)≤(16/5:ℝ)*B/Real.log 2:=by
    apply (le_div_iff₀ aS).mpr
    refine (xhr S ad).trans ?_
    have hn0:(0:ℝ) < (∏ p∈S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (ad p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  apply (xlZ hP (by norm_num) (by norm_num) S ad hcut).trans
  apply Real.exp_le_exp.mpr
  calc
    2*(S.card:ℝ)/xab B ≤
        2*((16/5:ℝ)*B/Real.log 2)/xab B:=by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ai (by norm_num)) hP.le
    _=(32/(5*Real.log 2))*((B:ℝ)/(xab B:ℝ)):=by ring
    _≤1:=ag.le
end
section
open Filter Finset
open scoped Topology
noncomputable def xbz (S:Finset ℕ) (p:ℕ):ℝ:=
  if p∈S then 0 else 1/(2*(p:ℝ) - 1)
theorem xnv (S:Finset ℕ) {p:ℕ} (hp:2≤p) :
    0≤xbz S p∧xbz S p≤1:=by
  have hp' : (2:ℝ)≤p:=by exact_mod_cast hp
  unfold xbz
  split_ifs
  · exact ⟨le_rfl,zero_le_one⟩
  · refine ⟨div_nonneg (by norm_num) (by linarith),?_⟩
    exact (div_le_one (by linarith:0 < 2*(p:ℝ) - 1)).mpr (by linarith)
theorem xpI {p:ℕ} (hp:2≤p) :
    |1/(2*(p:ℝ) - 1) - (1/2:ℝ)/p| ≤ 1/(p:ℝ)^2:=by
  have hp' : (2:ℝ)≤p:=by exact_mod_cast hp
  have hp0:(0:ℝ) < p:=by linarith
  have hd:0 < 2*(p:ℝ) - 1:=by linarith
  have heq:1/(2*(p:ℝ) - 1) - (1/2:ℝ)/p =
      1/(2*(p:ℝ)*(2*p - 1)):=by
    field_simp
    ring
  rw [heq,abs_of_nonneg (by positivity)]
  apply one_div_le_one_div_of_le (by positivity:(0:ℝ) < (p:ℝ)^2)
  nlinarith only [hp']
theorem xnw {P S:Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hS:S ⊆ P) :
    (∑ p∈P,|xbz S p - (1/2:ℝ)/p|) ≤
      1 + ∑ p∈S,1/(p:ℝ):=by
  classical
  have ax (p:ℕ) (hp:p∈P) :
      |xbz S p - (1/2:ℝ)/p| ≤
        1/(p:ℝ)^2+if p∈S then 1/(p:ℝ) else 0:=by
    by_cases hs:p∈S
    · have hp0:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
      simp only [xbz,hs,ite_true,zero_sub,abs_neg,
        abs_of_nonneg (by positivity:(0:ℝ)≤(1/2:ℝ)/p)]
      have hh:(1/2:ℝ)/p≤1/(p:ℝ):=
        div_le_div_of_nonneg_right (by norm_num) hp0.le
      linarith [show (0:ℝ)≤1/(p:ℝ)^2 by positivity]
    · simpa only [xbz,hs,ite_false,add_zero] using
        xpI (hP p hp).two_le
  have hsum:=sum_le_sum ax
  have heq:P.filter (fun p => p∈S)=S:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h =>⟨hS h,h⟩⟩
  have hsq:(∑ p∈P,1/(p:ℝ)^2)≤1:=by
    simpa using xeq P (by norm_num:(1:ℕ) ≠ 0) (fun p hp => (hP p hp).one_lt)
  rw [sum_add_distrib,← sum_filter,heq] at hsum
  exact hsum.trans (add_le_add_left hsq _)
theorem xiA {κ:ℝ} (_hκ:0 < κ) :
    ∀ᶠ B:ℕ in atTop,∀ S:Finset ℕ,S ⊆ xaa B→
      (∏ p∈S,p:ℕ)≤Real.exp (κ*B)→(∑ p∈S,1/(p:ℝ))≤1:=by
  have ht:Tendsto (fun B:ℕ => (κ/Real.log 2) *
      ((B:ℝ)/(xab B:ℝ))) atTop (𝓝 0):=by
    have hp:=((xgW (k:=1) (by norm_num)).comp
      tendsto_natCast_atTop_atTop).const_mul (κ/Real.log 2)
    simpa only [Function.comp_def,xab,Nat.cast_pow,pow_one,mul_zero] using hp
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_gt_atTop 1] with B ag hB
  intro S hS hn
  have hP0:(0:ℝ) < xab B:=by
    exact_mod_cast (pow_pos (Nat.zero_lt_of_lt hB) 1000)
  have ad : ∀ p∈S,p.Prime:=by
    intro p hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp (hS hp)).1).2
  have aS:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ai:(S.card:ℝ) ≤ κ*B/Real.log 2:=by
    apply (le_div_iff₀ aS).mpr
    refine (xhr S ad).trans ?_
    have hn0:(0:ℝ) < (∏ p∈S,p:ℕ):=by
      exact_mod_cast prod_pos (fun p hp => (ad p hp).pos)
    simpa only [Real.log_exp] using Real.log_le_log hn0 hn
  calc
    _ ≤ ∑ _p∈S,1/(xab B:ℝ):=sum_le_sum (fun p hp =>
      one_div_le_one_div_of_le hP0 (mem_filter.mp (hS hp)).2.le)
    _=(S.card:ℝ)/xab B:=by simp [div_eq_mul_inv]
    _≤(κ*B/Real.log 2)/xab B:=div_le_div_of_nonneg_right ai hP0.le
    _=(κ/Real.log 2)*((B:ℝ)/(xab B:ℝ)):=by ring
    _≤1:=ag.le
theorem xnx
    (hM:PI.xae) {κ:ℝ} (hκ:0 < κ) :
    ∃ K:ℝ,0 < K∧∀ (L:ℕ) (τ:ℝ),0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (S:Finset ℕ) (C:ℝ),0≤C→ S ⊆ xaa B→
          (∏ p∈S,p:ℕ)≤Real.exp (κ*B)→
          xdS B L τ C (xbz S) ≤
            K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,aa⟩ :=xlV hM (by norm_num:(0:ℝ)≤2)
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε,hlim,aR⟩ :=aa L τ hL hτ
  refine ⟨ε,hε,hlim,?_⟩
  filter_upwards [aR,xiA hκ] with B hB ag
  intro S C hC hS hn
  have ad : ∀ p∈xaa B,p.Prime:=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  apply hB (xbz S) C hC
  · exact fun p hp => xnv S (ad p hp).two_le
  · exact (xnw ad hS).trans (by linarith only [ag S hS hn])
end
section
open Finset
private theorem xhF {P S:Finset ℕ} (hS:S ⊆ P) (q:ℕ→ℝ) :
    xac P q S = ∏ p∈P,if p∈S then q p else 1 - q p:=by
  classical
  rw [prod_ite]
  have hyes:P.filter (fun p => p∈S)=S:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h =>⟨hS h,h⟩⟩
  have hno:P.filter (fun p => p ∉ S)=P \ S:=by ext p; simp
  rw [hyes,hno]
  rfl
private theorem xpa {P S:Finset ℕ} (hS:S ⊆ P) (q v:ℕ→ℝ) :
    xac P q S*(∏ p∈S,v p) =
      ∏ p∈P,if p∈S then q p*v p else 1 - q p:=by
  classical
  rw [prod_ite]
  have hyes:P.filter (fun p => p∈S)=S:=by
    ext p
    simp only [mem_filter]
    exact ⟨fun h => h.2,fun h =>⟨hS h,h⟩⟩
  have hno:P.filter (fun p => p ∉ S)=P \ S:=by ext p; simp
  rw [hyes,hno,prod_mul_distrib]
  unfold xac
  ring
open Classical in
noncomputable def xaW (P A R:Finset ℕ):ℝ:=
  if Disjoint A R then
    xac P (fun p => 1/(p:ℝ)) (A∪R)*(1/2:ℝ)^(A∪R).card
  else 0
theorem xgC {P A R:Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hA:A ⊆ P) (hR:R ⊆ P) :
    xaW P A R =
      xac P (fun p => (1/2:ℝ)/p) A *
      xac P (xbz A) R:=by
  classical
  by_cases hd:Disjoint A R
  · rw [xaW,if_pos hd,
      show (1/2:ℝ)^(A∪R).card = ∏ _p∈A∪R,(1/2:ℝ) by simp,
      xpa (union_subset hA hR),xhF hA,
      xhF hR,← prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hp0:(p:ℝ) ≠ 0:=by exact_mod_cast (hP p hp).ne_zero
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
    have hden:2*(p:ℝ) - 1 ≠ 0:=by linarith only [hp2]
    have aK : -1+(p:ℝ)*2 ≠ 0:=by linarith only [hp2]
    by_cases ha:p∈A <;> by_cases hr:p∈R
    · exact False.elim ((disjoint_left.mp hd) ha hr)
    · simp only [mem_union,ha,hr,true_or,ite_true,ite_false,xbz]
      ring
    · simp only [mem_union,ha,hr,false_or,ite_true,ite_false,xbz]
      field_simp [hp0,hden,aK]
      linear_combination - (mul_inv_cancel₀ aK)
    · simp only [mem_union,ha,hr,false_or,ite_false,xbz]
      field_simp [hp0,hden,aK]
      linear_combination mul_inv_cancel₀ aK
  · rw [xaW,if_neg hd]
    obtain ⟨p,hpA,hpR⟩ :=not_disjoint_iff.mp hd
    have aC:xac P (xbz A) R=0:=by
      unfold xac
      have hz:(∏ p∈R,xbz A p)=0:=by
        apply prod_eq_zero hpR
        simp only [xbz,hpA,ite_true]
      rw [hz,zero_mul]
    rw [aC,mul_zero]
open Classical in
theorem xll (B L:ℕ) (τ C:ℝ) {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    (∑ R∈(xaa B).powerset,
      if xaf B L τ C R then 0 else xaW (xaa B) A R) =
      xac (xaa B) (fun p => (1/2:ℝ)/p) A *
        xdS B L τ C (xbz A):=by
  classical
  unfold xdS
  rw [mul_sum]
  apply sum_congr rfl
  intro R hR
  have hP : ∀ p∈xaa B,p.Prime:=
    fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  rw [xgC hP hA (mem_powerset.mp hR)]
  split_ifs <;> simp only [mul_zero]
end
section
open Finset
open Classical in
noncomputable def xaj {α:Type*} [DecidableEq α]
    (S T:Finset α):ℝ:=if T ⊆ S then (1/2:ℝ)^S.card else 0
theorem xgB {α:Type*} [DecidableEq α]
    (P:Finset α) (S T:P.powerset) :
    xaZ (xaX P S) (xaX P T) =
      xaj S.val T.val:=by
  classical
  have heq:xaZ (xaX P S) (xaX P T) =
      ∏ p∈P,if p∈S.val then (1/2:ℝ) else if p∈T.val then 0 else 1:=by
    unfold xaZ xbC
    calc
      _ = ∏ p:P,if p.val∈S.val then (1/2:ℝ) else if p.val∈T.val then 0 else 1:=by
        apply prod_congr rfl
        intro p _
        by_cases hs:p.val∈S.val <;> by_cases ht:p.val∈T.val <;>
          norm_num [xaX,xcP,xbw,hs,ht]
      _ = _:=prod_coe_sort P (fun p => if p∈S.val then (1/2:ℝ) else if p∈T.val then 0 else 1)
  rw [heq]
  by_cases ht:T.val ⊆ S.val
  · rw [xaj,if_pos ht]
    have hp (p:α):(if p∈S.val then (1/2:ℝ) else if p∈T.val then 0 else 1) =
        if p∈S.val then (1/2:ℝ) else 1:=by
      by_cases hs:p∈S.val
      · simp [hs]
      · have hn:p ∉ T.val:=fun h => hs (ht h)
        simp [hs,hn]
    simp_rw [hp]
    rw [← prod_filter]
    have hf:P.filter (fun p => p∈S.val)=S.val:=by
      ext p
      simp only [mem_filter]
      exact and_iff_right_of_imp (fun hp => (mem_powerset.mp S.property) hp)
    rw [hf,prod_const]
  · rw [xaj,if_neg ht]
    obtain ⟨p,hpT,hpS⟩ :=not_subset.mp ht
    apply prod_eq_zero (mem_powerset.mp T.property hpT)
    simp only [hpT,hpS,ite_false,ite_true]
theorem xpc {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) {T:Finset α} (hT:T ⊆ P) :
    (∑ S∈P.powerset,xac P q S*xaj S T) =
      xac P (fun p => q p/2) T:=by
  classical
  let t:P.powerset:=⟨T,mem_powerset.mpr hT⟩
  have h:=xlj (fun p:P => q p.val) (xaX P t)
  rw [← (xaX P).sum_comp] at h
  change (∑ s:P.powerset,
    xbC (fun p:P => xbw (q p.val)) (xaX P s) *
      xaZ (xaX P s) (xaX P t)) =
    xbC (fun p:P => xbw (q p.val/2)) (xaX P t) at h
  simp_rw [xeY,xgB] at h
  rw [xeY P (fun p => q p/2) t] at h
  exact (sum_coe_sort P.powerset (fun S => xac P q S*xaj S T)).symm.trans h
theorem xpb {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α→ℝ) (F:Finset α→ℝ) :
    (∑ S∈P.powerset,xac P q S *
      ∑ T∈P.powerset,xaj S T*F T) =
      ∑ T∈P.powerset,xac P (fun p => q p/2) T*F T:=by
  classical
  simp_rw [mul_sum,← mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← sum_mul,xpc P q (mem_powerset.mp hT)]
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xlo
    (hM:PI.xae) {κ:ℝ} (hκ:0 < κ) :
    ∃ K:ℝ,0 < K∧∀ (L:ℕ) (τ:ℝ),0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (A:Finset ℕ) (C:ℝ),0≤C→ A ⊆ xaa B→
          (∏ p∈A,p:ℕ)≤Real.exp (κ*B)→
          (∑ R∈(xaa B).powerset,
            if xaf B L τ C R then 0 else xaW (xaa B) A R) ≤
            xac (xaa B) (fun p => (1/2:ℝ)/p) A *
              K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,aa⟩ :=xnx hM hκ
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε,hlim,aR⟩ :=aa L τ hL hτ
  refine ⟨ε,hε,hlim,?_⟩
  filter_upwards [aR] with B hB
  intro A C hC hA ae
  rw [xll B L τ C hA,mul_assoc]
  apply mul_le_mul_of_nonneg_left (hB A C hC hA ae)
  apply xbj hA
  intro p hp
  have hp2:(2:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
  refine ⟨by positivity,?_⟩
  exact (div_le_one (by linarith only [hp2] : (0:ℝ) < p)).mpr (by linarith only [hp2])
end
section
open Filter Finset
open scoped Topology
theorem xgD {P A R:Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hA:A ⊆ P) (hR:R ⊆ P) :
    0≤xaW P A R:=by
  unfold xaW
  split_ifs
  · apply mul_nonneg _ (by positivity)
    apply xbj (union_subset hA hR)
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  · exact le_rfl
theorem xgE {P A:Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hA:A ⊆ P) :
    (∑ R∈P.powerset,xaW P A R) =
      xac P (fun p => (1/2:ℝ)/p) A:=by
  calc
    _ = ∑ R∈P.powerset,
        xac P (fun p => (1/2:ℝ)/p) A *
          xac P (xbz A) R:=by
      apply sum_congr rfl
      intro R hR
      exact xgC hP hA (mem_powerset.mp hR)
    _ = _:=by rw [← mul_sum,xea,mul_one]
open Classical in
noncomputable def xcs (B L:ℕ) (τ C:ℝ) (A D:Finset ℕ):ℝ:=
  ∑ R∈(xaa B).powerset,∑ Q∈(xaa B).powerset,
    if xaf B L τ C R∧xaf B L τ C Q then 0 else
      xaW (xaa B) A R *
        xaW (xaa B) D Q
open Classical in
theorem xlf (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xcs B L τ C A D ≤
      (∑ R∈(xaa B).powerset,
        if xaf B L τ C R then 0 else xaW (xaa B) A R) *
          xac (xaa B) (fun p => (1/2:ℝ)/p) D +
      xac (xaa B) (fun p => (1/2:ℝ)/p) A *
        (∑ Q∈(xaa B).powerset,
          if xaf B L τ C Q then 0 else xaW (xaa B) D Q):=by
  classical
  have hP : ∀ p∈xaa B,p.Prime:=xbA B
  rw [← xgE hP hD,← xgE hP hA,
    sum_mul_sum,sum_mul_sum,← sum_add_distrib]
  unfold xcs
  apply sum_le_sum
  intro R hR
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro Q hQ
  have hx:=xgD hP hA (mem_powerset.mp hR)
  have hy:=xgD hP hD (mem_powerset.mp hQ)
  by_cases hr:xaf B L τ C R <;> by_cases hq:xaf B L τ C Q
  all_goals simp only [hr,hq,and_self,and_true,and_false,ite_true,ite_false,
    zero_mul,mul_zero,zero_add,add_zero]
  all_goals nlinarith only [mul_nonneg hx hy]
theorem xln
    (hM:PI.xae) {κ:ℝ} (hκ:0 < κ) :
    ∃ K:ℝ,0 < K∧∀ (L:ℕ) (τ:ℝ),0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (A D:Finset ℕ) (C:ℝ),0≤C→
          A ⊆ xaa B→ D ⊆ xaa B→
          (∏ p∈A,p:ℕ)≤Real.exp (κ*B)→
          (∏ p∈D,p:ℕ)≤Real.exp (κ*B)→
          xcs B L τ C A D ≤
            (xac (xaa B) (fun p => (1/2:ℝ)/p) A *
              xac (xaa B) (fun p => (1/2:ℝ)/p) D) *
                K*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,aa⟩ :=xlo hM hκ
  refine ⟨2*K,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,aR⟩ :=aa L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [aR] with B hb
  intro A D C hC hA hD ha hd
  have hq : ∀ p∈xaa B,0≤(1/2:ℝ)/p∧(1/2:ℝ)/p≤1:=by
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (xbA B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have hA0:=xbj hA hq
  have hD0:=xbj hD hq
  have ha':=mul_le_mul_of_nonneg_right (hb A C hC hA ha) hD0
  have hd':=mul_le_mul_of_nonneg_left (hb D C hC hD hd) hA0
  have hu:=xlf B L τ C hA hD
  nlinarith only [hu,ha',hd']
end
section
open Filter Finset
open scoped Topology
noncomputable def xcV (B L:ℕ):ℝ:=
  (2*(L:ℝ)*B+(B:ℝ)^2)/(B:ℝ)^10
theorem xhl (B L:ℕ):0≤xcV B L:=by
  unfold xcV
  positivity
theorem xnr (L:ℕ) :
    Tendsto (fun B => xcV B L) atTop (𝓝 0):=by
  have h₉:Tendsto (fun B:ℕ => (2*(L:ℝ))/(B:ℝ)^9) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num:(9:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have h₈:Tendsto (fun B:ℕ => (1:ℝ)/(B:ℝ)^8) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by norm_num:(8:ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlim:Tendsto (fun B:ℕ => (2*(L:ℝ))/(B:ℝ)^9+(1:ℝ)/(B:ℝ)^8) atTop (𝓝 0):=by
    simpa using h₉.add h₈
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with B hB
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (ne_of_gt hB)
  unfold xcV
  field_simp [hB0]
open Classical in
noncomputable def xdg (B L j b d:ℕ) (τ C:ℝ):ℝ:=
  if ∀ k:Fin 3,xaf B L τ C (xav B (xaC k j b d))
  then 0 else xaH B j b d
theorem xkL (B L j b d:ℕ) (τ C:ℝ)
    (hC:0≤C) (hlog:1≤Real.log (xab B)) :
    xdg B L j b d τ C ≤ ∑ k:Fin 3,
      (xcu B L τ (xav B (xaC k j b d))
          (xaH B j b d) +
        xcg B C (xav B (xaC k j b d))
          (xaH B j b d)):=by
  classical
  have hw:=xer B j b d
  have hn (k:Fin 3):=add_nonneg
    (xfz B L τ (xav B (xaC k j b d)) hw)
    (xfO B C (xav B (xaC k j b d)) hw)
  unfold xdg
  split_ifs with h
  · exact sum_nonneg (fun k _ => hn k)
  · obtain ⟨k,hk⟩ :=not_forall.mp h
    exact (xhm _ hC hlog hw hk).trans
      (single_le_sum (fun i _ => hn i) (mem_univ k))
theorem xke
    (ac:PI.xaP)
    (hM:PI.xae)
    {δ:ℝ} (hδ:0 < δ) (cE:δ≤32) :
    ∃ K:ℝ,0 < K∧∀ (L:ℕ) (τ:ℝ),0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (j l₁ r₁ l₂ r₂:ℕ),
          0≤C→ j ≠ 0→ l₁≤r₁→ l₂≤r₂→
          Real.exp (δ*B)≤(r₁:ℝ) - l₁→ Real.exp (δ*B)≤(r₂:ℝ) - l₂→
          (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,xdg B L j b d τ C) ≤
            K*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j *
              (ε B+Real.exp (-(1/10:ℝ)*C)):=by
  classical
  obtain ⟨Cp,hCp,hp⟩ :=xkc ac hM hδ
  obtain ⟨Ct,hCt,ht⟩ :=xkh ac hM hδ
  obtain ⟨D,hD,bx⟩ :=xfX hM (by linarith:0 < δ/8)
    (by linarith:δ/8≤4)
  let K₀:=Cp+Ct*D+1
  have cn:0 < K₀:=by dsimp [K₀]; positivity
  refine ⟨3*K₀,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨s,hs,hs1,he,hen,bt⟩ :=xgY hM hτ
  let ε:=fun B => xbH B L (δ/8) τ s+xcV B L
  have hε:Tendsto ε atTop (𝓝 0):=by
    simpa [ε] using (bt L (δ/8) hL (by linarith) (by linarith)).add
      (xnr L)
  refine ⟨ε,fun B => add_nonneg (xeK ..) (xhl ..),hε,?_⟩
  have aE : ∀ᶠ B:ℕ in atTop,1≤Real.log (xab B):=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp xbQ)).eventually_ge_atTop 1
  filter_upwards [xeo (by linarith:0 < δ/8),bx,
    xis,xkd hδ,
    aE,eventually_gt_atTop 1] with B hcut eo hℓ hrem hlog hB
  intro C j l₁ r₁ l₂ r₂ hC hj hI hJ bE bF
  let A:=((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j
  let E:=xcL B (xap (δ/8) B) l₁ r₁ l₂ r₂
  have cu:0≤(r₁:ℝ) - l₁:=(Real.exp_pos _).le.trans bE
  have cv:0≤(r₂:ℝ) - l₂:=(Real.exp_pos _).le.trans bF
  have hsig:=xdl (by norm_num:(0:ℝ)≤24) j
  have hA:0≤A:=mul_nonneg (mul_nonneg cu cv) (by linarith)
  have hCpA:0≤Cp*A:=mul_nonneg hCp.le hA
  have hCtA:0≤Ct*A:=mul_nonneg hCt.le hA
  have dV:(2*(L:ℝ)*B+(B:ℝ)^2)*E≤A*xcV B L:=by
    have hE:E≤(((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂))/(B:ℝ)^10:=hrem _ _ bE bF
    have ae:((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)≤A:=
      le_mul_of_one_le_right (mul_nonneg cu cv) hsig
    have hdiv:=div_le_div_of_nonneg_right ae (by positivity:(0:ℝ)≤(B:ℝ)^10)
    have hh:=mul_le_mul_of_nonneg_left (hE.trans hdiv)
      (by positivity:(0:ℝ)≤2*(L:ℝ)*B+(B:ℝ)^2)
    simpa only [xcV,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hh
  have en:=eo (xbM B) C (fun i hi => (mem_filter.mp hi).2.le)
  have aM (k:Fin 3) :
      (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,
        (xcu B L τ (xav B (xaC k j b d))
          (xaH B j b d) +
        xcg B C (xav B (xaC k j b d))
          (xaH B j b d))) ≤
      K₀*A*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
    have hpb:=hp B j l₁ r₁ l₂ r₂ hB hcut.1 hcut.2.1
      (by linarith only [hcut.2.2.1]) hj hI hJ k L τ s hL hτ.le hs
        (by linarith only [hs1]) he hen hℓ.1 hℓ.2
    have htb:=ht B j l₁ r₁ l₂ r₂ hB hcut.1 hcut.2.1
      (by linarith only [hcut.2.2.1]) hj hI hJ hlog k C hC
    have hsum:=add_le_add hpb htb
    simp_rw [← sum_add_distrib] at hsum
    have htb':=mul_le_mul_of_nonneg_left en hCtA
    have br :
        Cp*A*xbH B L (δ/8) τ s +
        Ct*A*(∑ i∈xbM B,xcH B i (δ/8) C) +
        (2*(L:ℝ)*B+(B:ℝ)^2)*E ≤
        Cp*A*xbH B L (δ/8) τ s +
        (Ct*D)*A*Real.exp (-(1/10:ℝ)*C)+A*xcV B L:=by
      nlinarith only [htb',dV]
    have hCpK:Cp≤K₀:=by dsimp [K₀]; linarith only [mul_pos hCt hD]
    have hCtK:Ct*D≤K₀:=by dsimp [K₀]; linarith only [hCp]
    have h1K:1≤K₀:=by dsimp [K₀]; linarith only [hCp,mul_pos hCt hD]
    have h₁:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCpK hA)
      (xeK B L (δ/8) τ s)
    have h₂:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCtK hA)
      (Real.exp_pos (-(1/10:ℝ)*C)).le
    have h₃:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1K hA)
      (xhl B L)
    have dp:=add_le_add (add_le_add h₁ h₂) h₃
    calc
      _≤Cp*A*xbH B L (δ/8) τ s +
          Ct*A*(∑ i∈xbM B,xcH B i (δ/8) C) +
          (2*(L:ℝ)*B+(B:ℝ)^2)*E:=by
        convert! hsum using 1
        dsimp [A,E]
        ring
      _ ≤ _:=br
      _≤K₀*A*xbH B L (δ/8) τ s +
          K₀*A*Real.exp (-(1/10:ℝ)*C)+K₀*A*xcV B L:=by
        simpa only [one_mul] using dp
      _=K₀*A*(ε B+Real.exp (-(1/10:ℝ)*C)):=by dsimp only [ε]; ring
  calc
    _ ≤ ∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,∑ k:Fin 3,
        (xcu B L τ (xav B (xaC k j b d))
          (xaH B j b d) +
        xcg B C (xav B (xaC k j b d))
          (xaH B j b d)):=
      sum_le_sum (fun b _ => sum_le_sum (fun d _ => xkL B L j b d τ C hC hlog))
    _ = ∑ k:Fin 3,∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,
        (xcu B L τ (xav B (xaC k j b d))
          (xaH B j b d) +
        xcg B C (xav B (xaC k j b d))
          (xaH B j b d)):=by
      rw [show (∑ b∈Ico l₁ r₁,∑ d∈Ico l₂ r₂,∑ k:Fin 3,_) =
        ∑ b∈Ico l₁ r₁,∑ k:Fin 3,∑ d∈Ico l₂ r₂,_ from
          sum_congr rfl (fun _ _ => sum_comm)]
      exact sum_comm
    _ ≤ ∑ _k:Fin 3,K₀*A*(ε B+Real.exp (-(1/10:ℝ)*C)):=
      sum_le_sum (fun k _ => aM k)
    _ = _:=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; dsimp [A]; ring
end
section
open Filter Finset
open scoped Topology
open Classical in
theorem xmS
    (hM:PI.xae) :
    ∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in atTop,∀ n:ℕ,0 < n→
      (n:ℝ)≤Real.exp ((16/5:ℝ)*B)→
      xbI (xaa B) (1/2) n ≤
        C*xaD B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,hQ⟩ :=xmO hM
  refine ⟨Real.exp 1*C,mul_pos (Real.exp_pos _) hC,?_⟩
  filter_upwards [hQ,xiz,eventually_gt_atTop 1] with B hQB dI hB
  intro n hn au
  have hB0:(0:ℝ) < B:=by exact_mod_cast (Nat.zero_lt_of_lt hB)
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hr:0≤xbl (Nat.primesLE (xab B)) (1/2) n:=by
    unfold xbl xcj
    simp only [ArithmeticFunction.coe_mk]
    split_ifs <;> positivity
  by_cases hs:n∈(xaa B).powerset.image (fun S => ∏ p∈S,p)
  · obtain ⟨S,hSP,hSn⟩ :=mem_image.mp hs
    have hS:S ⊆ xaa B:=mem_powerset.mp hSP
    have ad : ∀ p∈xaa B,p.Prime:=by
      intro p hp
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have dH : ∀ p∈S,1 - (1/2:ℝ)/p ≠ 0:=by
      intro p hp
      have hp2:(2:ℝ)≤p:=by exact_mod_cast (ad p (hS hp)).two_le
      have hp0:(0:ℝ) < p:=by linarith
      have hf:(1/2:ℝ)/p < 1:=(div_lt_one hp0).mpr (by linarith)
      linarith
    have ah:xbI (xaa B) (1/2) n =
        xcl (xaa B) (fun p => (1/2:ℝ)/p) S *
          ∏ p∈S,(1 - (1/2:ℝ)/p)⁻¹:=by
      rw [← hSn,xhe (1/2) ad hS,
        xiJ _ hS dH]
    have hnU:(n:ℝ)≤xbn B:=by
      refine au.trans (Real.exp_le_exp.mpr ?_)
      nlinarith
    have hunc:xcl (xaa B) (fun p => (1/2:ℝ)/p) S =
        xaI (xaa B) (1/2) *
          xbl (Nat.primesLE (xab B)) (1/2) n/n:=by
      rw [← xhQ (1/2) ad hS,hSn]
      exact xpF hnU (1/2)
    have et:0≤xcl (xaa B) (fun p => (1/2:ℝ)/p) S:=by
      unfold xcl
      apply mul_nonneg
      · apply prod_nonneg
        intro p hp
        have hp2:(2:ℝ)≤p:=by exact_mod_cast (ad p hp).two_le
        have hf:(1/2:ℝ)/p≤1:=(div_le_one (by linarith:(0:ℝ) < p)).mpr (by linarith)
        linarith
      · exact prod_nonneg (fun p _ => div_nonneg (by norm_num) (Nat.cast_nonneg p))
    rw [ah]
    calc
      _≤xcl (xaa B) (fun p => (1/2:ℝ)/p) S*Real.exp 1:=
        mul_le_mul_of_nonneg_left (dI S hS (by simpa only [hSn] using au)) et
      _=Real.exp 1*xaI (xaa B) (1/2) *
          xbl (Nat.primesLE (xab B)) (1/2) n/n:=by rw [hunc]; ring
      _≤Real.exp 1*(C*xaq B/B) *
          xbl (Nat.primesLE (xab B)) (1/2) n/n:=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQB (Real.exp_pos _).le) hr) hn0.le
      _ = _:=by unfold xaD; ring
  · rw [xmT (1/2) n hs]
    exact div_nonneg (mul_nonneg (mul_pos (Real.exp_pos _) hC).le (xbB B n))
      (mul_nonneg hB0.le hn0.le)
end
section
open Filter
open scoped Topology NNReal
theorem xhR {u:ℕ→ℝ→ℝ} {k a δ:ℝ}
    (hδ:0 < δ) (ha:a≤0)
    (hu:TendstoUniformlyOn u (fun s => k*s^a) atTop (Set.Ici δ)) :
    ∀ᶠ B:ℕ in atTop,∀ s∈Set.Ici δ,|u B s| ≤ |k| * δ^a+1:=by
  have h:=(Metric.tendstoUniformlyOn_iff.mp hu) 1 (by norm_num)
  filter_upwards [h] with B hB
  intro s hs
  have hs0:0 < s:=hδ.trans_le hs
  have dh:=hB s hs
  rw [Real.dist_eq] at dh
  have hpow:=Real.rpow_le_rpow_of_nonpos hδ hs ha
  calc
    |u B s| = |(u B s - k*s^a)+k*s^a|:=by congr 1; ring
    _ ≤ |u B s - k*s^a| + |k*s^a|:=abs_add_le _ _
    _ = |k*s^a - u B s| + |k| * s^a:=by
      rw [abs_sub_comm,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    _ ≤ |k| * δ^a+1:=by nlinarith [mul_le_mul_of_nonneg_left hpow (abs_nonneg k)]
theorem xnR
    (hM:PI.xae)
    (hMP:PI.xaM)
    (c:ℕ→ℝ) {z δ:ℝ} (hc:c 0=xaN z)
    (hz:0 < z) (an:z≤1/2) (hδ:0 < δ) (H:ℕ) :
    ∃ M:ℝ,0≤M∧∃ L:ℝ≥0,∀ᶠ B:ℕ in atTop,
      (∀ s∈Set.Ici δ,|xdz c z H B s| ≤ M)∧
      LipschitzOnWith L (xdz c z H B) (Set.Ici δ):=by
  let k:=(4:ℝ)^(-z)*(Real.exp (-Real.eulerMascheroniConstant*z)/Real.Gamma z)
  let M:=|k| * δ^(z - 1)+1
  let L:ℝ≥0:=⟨|k*(z - 1)| * δ^(z - 2)+1,by positivity⟩
  have hfun:=xhR hδ (by linarith:z - 1≤0)
    (xnT hM hMP c hc hz an hδ H)
  have hder:=xhR hδ (by linarith:z - 2≤0)
    (xnQ hM hMP c hc hz an hδ H)
  refine ⟨M,by dsimp [M]; positivity,L,?_⟩
  filter_upwards [hfun,hder] with B hf hd
  refine ⟨hf,?_⟩
  apply (convex_Ici δ).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun s hs => (xlP c z H B (hδ.trans_le hs)).hasDerivWithinAt)
  intro s hs
  change ‖xfH c z H B s‖₊ ≤ L
  exact_mod_cast hd s hs
end
section
open Finset
theorem xiv {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):Disjoint A (Nat.primesLE (xab B)):=by
  apply disjoint_left.mpr
  intro p hp ag
  have hp0:xab B < p:=by exact_mod_cast (mem_filter.mp (hA hp)).2
  exact (not_lt_of_ge (Nat.mem_primesLE.mp ag).1) hp0
theorem xeh {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B):xav B (∏ p∈A,p)=A:=by
  have hp : ∀ p∈A,p.Prime:=fun p hp => xbA B p (hA hp)
  have hn:(∏ p∈A,p) ≠ 0:=prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  rw [xex hn,Nat.primeFactors_prod hp,inter_eq_left.mpr hA]
theorem xjY {B:ℕ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xaD B (∏ p∈A,p)=Real.log (xab B)*xbW B A:=by
  have hp : ∀ p∈A,p.Prime:=fun p hp => xbA B p (hA hp)
  simp only [xaD,xaq,xbW,
    xbl,ArithmeticFunction.coe_mk,Nat.primeFactors_prod hp,
    xiv hA,ite_true,xcj,
    xhh A hp,xfA A hp]
  ring
open Classical in
theorem xno {B L:ℕ} {τ C:ℝ} {A:Finset ℕ}
    (hA:A ⊆ xaa B) :
    xaT B L τ C (∏ p∈A,p) =
      Real.log (xab B)*xaO B L τ C A:=by
  rw [xaT,xeh hA]
  by_cases hr:xaf B L τ C A <;>
    simp only [xaO,hr,ite_true,ite_false,mul_zero]
  exact xjY hA
open Classical in
theorem xhk {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ}
    (hB:1 < B) (hS:S ⊆ xaa B) (hA:A ⊆ S) :
    xaT B L τ C (∏ p∈A,p)*xaO B L τ C (S \ A) =
      (B:ℝ)*xaj S A *
        (if xaf B L τ C A∧xaf B L τ C (S \ A) then 1 else 0):=by
  rw [xno (hA.trans hS)]
  have he:=xlm hA (Real.log (xab B)) (xaB B)
    (xdo hB).le
  have he' : (Real.log (xab B)*xbW B A) *
      xbW B (S \ A)=(B:ℝ)*xaj S A:=by
    unfold xbW xaj
    rw [if_pos hA,← Real.sqrt_eq_rpow]
    calc
      _=Real.log (xab B)*xaB B*(1/2:ℝ)^S.card:=by
        convert! he using 1; ring
      _ = _:=by rw [mul_comm (Real.log _) _,xdI hB]
  by_cases ha:xaf B L τ C A <;>
    by_cases hr:xaf B L τ C (S \ A)
  all_goals simp only [xaO,ha,hr,and_self,and_false,false_and,
    ite_true,ite_false,mul_zero,zero_mul,mul_one]
  exact he'
end
section
open Finset
noncomputable def xai:ContDiffBump (11/8:ℝ) where
  rIn:=1/8
  rOut:=1/4
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem xcZ (x:ℝ):0≤xai x∧xai x≤1:=
⟨xai.nonneg,xai.le_one⟩
theorem xga {x:ℝ} (hx:x≤1∨2≤x):xai x=0:=by
  apply xai.zero_of_le_dist
  change (1/4:ℝ)≤dist x (11/8:ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
theorem xdG {x:ℝ} (hx:xai x ≠ 0):1 < x∧x < 2:=by
  constructor
  · by_contra h
    exact hx (xga (Or.inl (le_of_not_gt h)))
  · by_contra h
    exact hx (xga (Or.inr (le_of_not_gt h)))
theorem xib:ContDiff ℝ (⊤ : ℕ∞) (fun x => xai x):=
  xai.contDiff
theorem xia:HasCompactSupport (fun x => xai x):=
  xai.hasCompactSupport
end
section
open Filter
open scoped Topology
noncomputable def xca (B:ℕ):ℕ:=⌊(B:ℝ)^(8/25:ℝ)⌋₊
theorem xie : ∀ᶠ B:ℕ in atTop,
    0 < xca B∧
      (B:ℝ)^(8/25:ℝ)/2≤xca B∧
      (xca B:ℝ)≤(B:ℝ)^(8/25:ℝ):=by
  have hp:=(tendsto_rpow_atTop (by norm_num:(0:ℝ) < 8/25)).comp
    tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_ge_atTop 2] with B hB
  change 2≤(B:ℝ)^(8/25:ℝ) at hB
  have hl:=Nat.lt_floor_add_one ((B:ℝ)^(8/25:ℝ))
  have hpos:0 < xca B:=by
    apply Nat.floor_pos.mpr
    linarith
  exact ⟨hpos,by dsimp [xca]; linarith,
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)⟩
end
section
open Finset Filter
open scoped Topology
noncomputable def xco (B c:ℕ):ℝ:=
  xai (Real.log c/B)
noncomputable def xcn (T a c:ℕ):ℝ:=
  xai ((a:ℝ)/((T:ℝ)*c))
end
section
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xbF (B L:ℕ) (τ C:ℝ) (S:Finset ℕ):Finset (Finset ℕ):=
  S.powerset.filter (fun A => xaf B L τ C A∧xaf B L τ C (S \ A))
theorem xdP {B L:ℕ} {τ C:ℝ} {S A:Finset ℕ} :
    A∈xbF B L τ C S↔
      A ⊆ S∧xaf B L τ C A∧xaf B L τ C (S \ A):=by
  classical
  simp [xbF]
abbrev xax (M:ℕ):=(Fin M × Fin M) × (Finset ℕ × Finset ℕ)
noncomputable def xbd {M:ℕ} (e:xax M):ℕ:=∏ p∈e.2.1,p
noncomputable def xbk {M:ℕ} (e:xax M):ℕ:=∏ p∈e.2.2,p
def xcz {M:ℕ} (e:xax M):ℕ:=e.1.2.val-e.1.1.val
noncomputable def xaJ {M:ℕ} (e:xax M):ℕ:=
  (xbk e-xbd e)/xcz e
open Classical in
noncomputable def xeZ (B L M:ℕ) (τ C:ℝ) (S:Fin M→ Finset ℕ) :
    Finset (xax M):=
  (univ:Finset (Fin M × Fin M)).biUnion (fun ik =>
    ((xbF B L τ C (S ik.1)).product (xbF B L τ C (S ik.2))).image
      (fun ab => (ik,ab)))
def xbt {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (e:xax M):Prop:=
  e.1.1 < e.1.2∧H < xcz e∧xcz e < T∧
  0 < xaJ e∧
  xbk e=xbd e+xcz e*xaJ e∧
  (xbd e).Coprime (xbk e)∧
  (xbd e).Coprime (xaJ e)∧
  (xbk e).Coprime (xaJ e)∧
  xaJ e = ∏ p∈xav B (xaJ e),p∧
  xaf B L τ C (xav B (xaJ e))∧
  (B:ℝ)≤Real.log (xaJ e)∧
  Real.log (xaJ e)≤2*B∧
  T*xaJ e≤xbd e∧xbd e≤2*T*xaJ e∧
  T*xaJ e≤xbk e∧xbk e≤2*T*xaJ e
open Classical in
noncomputable def xdb (B L T H M:ℕ) (τ C:ℝ) (S:Fin M→ Finset ℕ) :
    Finset (xax M):=
  (xeZ B L M τ C S).filter (xbt B L T H τ C)
end
section
open Finset
open Classical in
theorem xmj {B L M:ℕ} {τ C:ℝ} {S:Fin M→ Finset ℕ}
    {e:xax M} :
    e∈xeZ B L M τ C S↔
      e.2.1∈xbF B L τ C (S e.1.1)∧
      e.2.2∈xbF B L τ C (S e.1.2):=by
  unfold xeZ
  constructor
  · intro h
    obtain ⟨ik,_,h⟩ :=mem_biUnion.mp h
    obtain ⟨ab,hab,he⟩ :=mem_image.mp h
    subst e
    simpa only [Finset.product_eq_sprod,mem_product] using hab
  · rintro ⟨hlo,hhi⟩
    apply mem_biUnion.mpr
    refine ⟨e.1,mem_univ _,mem_image.mpr ⟨e.2,?_,by cases e; rfl⟩⟩
    simpa only [Finset.product_eq_sprod,mem_product] using And.intro hlo hhi
open Classical in
theorem xeG {B L T H M:ℕ} {τ C:ℝ} {S:Fin M→ Finset ℕ}
    {e:xax M} :
    e∈xdb B L T H M τ C S↔
      (e.2.1∈xbF B L τ C (S e.1.1)∧
        e.2.2∈xbF B L τ C (S e.1.2))∧
      xbt B L T H τ C e:=by
  simp only [xdb,mem_filter,xmj]
end
end OAI.JD

namespace OAI
open Finset
open scoped BigOperators
namespace JD
section
section Extension
variable {ι A:Type*} [Fintype ι] [DecidableEq A]
end Extension
section FiniteProbability
variable {Ω:Type*} [Fintype Ω]
noncomputable def xak (w:Ω→ℝ) (f:Ω→ℝ):ℝ:=
  ∑ x,w x*f x
noncomputable def xbG (w:Ω→ℝ) (E:Ω→ Prop):ℝ:=
  by classical exact ∑ x,if E x then w x else 0
theorem xlu (w:Ω→ℝ) (hw : ∀ x,0≤w x)
    {E F:Ω→ Prop} (hEF : ∀ x,E x→ F x) :
    xbG w E≤xbG w F:=by
  classical
  apply sum_le_sum
  intro x _
  by_cases hE:E x
  · simp [hE,hEF x hE]
  · by_cases hF:F x <;> simp [hE,hF,hw x]
theorem xlv {J:Type*} [Fintype J]
    (w:Ω→ℝ) (hw : ∀ x,0≤w x) (E:J→Ω→ Prop) :
    xbG w (fun x => ∃ j,E j x) ≤ ∑ j,xbG w (E j):=by
  classical
  unfold xbG
  rw [sum_comm]
  apply sum_le_sum
  intro x _
  by_cases h : ∃ j,E j x
  · obtain ⟨j,hj⟩ :=h
    simp only [show (∃ j,E j x) from ⟨j,hj⟩,ite_true]
    have ht:(if E j x then w x else 0) ≤ ∑ k,if E k x then w x else 0:=
      single_le_sum (f:=fun k => if E k x then w x else 0)
        (fun k _ => by by_cases hk:E k x <;> simp [hk,hw x]) (mem_univ j)
    simpa [hj] using ht
  · simp only [h,ite_false]
    exact sum_nonneg (fun j _ => by by_cases hj:E j x <;> simp [hj,hw x])
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end FiniteProbability
namespace PI
noncomputable def xcf {ι A:Type*} [Fintype ι]
    (p:ι→ A→ℝ) (x:ι→ A):ℝ:=∏ i,p i (x i)
end PI
section TailBound
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
end TailBound
section SparseKernel
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
variable {A:Type*} [DecidableEq A]
end SparseKernel
end
end OAI.JD

namespace OAI
open Finset
open scoped BigOperators
open JD.PI
namespace JD
section
section Expectation
variable {Ω:Type*} [Fintype Ω]
theorem xgG {J:Type*} [Fintype J] (w:Ω→ℝ) (f:J→Ω→ℝ) :
    xak w (fun x => ∑ j,f j x) = ∑ j,xak w (f j):=by
  simp only [xak,mul_sum]
  exact sum_comm
theorem xlq (w:Ω→ℝ) (hw : ∀ x,0≤w x)
    {f g:Ω→ℝ} (hfg : ∀ x,f x≤g x):xak w f≤xak w g:=by
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hfg x) (hw x)
end Expectation
section IndependentSites
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
theorem xow (p f:ι→ A→ℝ) :
    xak (xcf p) (fun x => ∏ i,f i (x i)) =
      ∏ i,xak (p i) (f i):=by
  simp only [xak,xcf,← prod_mul_distrib]
  simpa using (prod_univ_sum (fun _:ι => (univ:Finset A))
    (fun i a => p i a*f i a)).symm
theorem xov (p:ι→ A→ℝ)
    (aH : ∀ i,∑ a,p i a=1) (i:ι) (f:A→ℝ) :
    xak (xcf p) (fun x => f (x i))=xak (p i) f:=by
  classical
  let g:ι→ A→ℝ:=fun j a => if j=i then f a else 1
  have hl (x:ι→ A):(∏ j,g j (x j))=f (x i):=by simp [g]
  have hr:(∏ j,xak (p j) (g j))=xak (p i) f:=by
    rw [prod_eq_single i]
    · simp [g]
    · intro j _ hji
      simp [g,hji,xak,aH]
    · simp
  simpa only [hl,hr] using xow p g
end IndependentSites
section ConditionalSite
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
def insertSite (k:ι) (a:A) (x : {i:ι // i ≠ k}→ A) (i:ι):A:=
  if h:i=k then a else x ⟨i,h⟩
omit [Fintype ι] [Fintype A] in
@[simp] theorem xqf (k:ι) (a:A) (x : {i:ι // i ≠ k}→ A) :
    insertSite k a x k=a:=by simp [insertSite]
omit [Fintype ι] [Fintype A] in
@[simp] theorem xqe (k:ι) (a:A) (x : {i:ι // i ≠ k}→ A)
    (i : {i:ι // i ≠ k}):insertSite k a x i=x i:=by simp [insertSite,i.property]
omit [Fintype ι] [Fintype A] in
theorem xlX (k:ι) (x:ι→ A) :
    insertSite k (x k) (fun i => x i)=x:=by
  funext i
  by_cases hi:i=k <;> simp [insertSite,hi]
omit [Fintype A] in
theorem xot (p:ι→ A→ℝ) (k:ι) (a:A)
    (x : {i:ι // i ≠ k}→ A) :
    xcf p (insertSite k a x) =
      p k a*xcf (fun i : {i:ι // i ≠ k} => p i) x:=by
  unfold xcf
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ k]
  simp
theorem xou (p:ι→ A→ℝ) (k:ι) (F:(ι→ A)→ℝ) :
    xak (xcf p) F =
      xak (p k) (fun a =>
        xak (xcf (fun i : {i:ι // i ≠ k} => p i))
          (fun x => F (insertSite k a x))):=by
  classical
  unfold xak
  calc
    _ = ∑ z:A × ({i:ι // i ≠ k}→ A),
        xcf p (insertSite k z.1 z.2)*F (insertSite k z.1 z.2):=by
      refine Fintype.sum_equiv (Equiv.funSplitAt k A) _ _ ?_
      intro x
      change xcf p x*F x =
        xcf p (insertSite k (x k) (fun i => x i)) *
          F (insertSite k (x k) (fun i => x i))
      rw [xlX]
    _ = _:=by
      rw [Fintype.sum_prod_type]
      simp only [xot,mul_sum,mul_assoc]
theorem xox (p:ι→ A→ℝ)
    (aH : ∀ i,∑ a,p i a=1) {k j:ι} (hkj:k ≠ j) (F:A→ A→ℝ) :
    xak (xcf p) (fun x => F (x k) (x j)) =
      xak (p k) (fun a => xak (p j) (F a)):=by
  rw [xou p k]
  congr 1
  funext a
  have hj:j ≠ k:=hkj.symm
  have hh:=xov
    (fun i : {i:ι // i ≠ k} => p i) (fun i => aH i) ⟨j,hj⟩ (F a)
  simpa [insertSite,hj] using hh
end ConditionalSite
end
section
open Finset PI
open Classical in
theorem xlt {Ω ι:Type*} [Fintype Ω] [DecidableEq ι]
    (w:Ω→ℝ) (hw : ∀ x,0≤w x) (I:Finset ι) (E:ι→Ω→ Prop) :
    xbG w (fun x => ∃ i∈I,E i x) ≤ ∑ i∈I,xbG w (E i):=by
  have he:(fun x => ∃ i∈I,E i x)=(fun x => ∃ i:I,E i.val x):=by
    funext x
    apply propext
    constructor
    · rintro ⟨i,hi,hE⟩
      exact ⟨⟨i,hi⟩,hE⟩
    · rintro ⟨i,hE⟩
      exact ⟨i.val,i.property,hE⟩
  rw [he]
  exact (xlv w hw (fun i:I => E i.val)).trans_eq
    (sum_coe_sort I (fun i => xbG w (E i)))
end
section
open Finset
open Classical in
theorem xgf {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α→ℝ) (hA:A ⊆ P) :
    (∑ S∈P.powerset,if A ⊆ S then xac P q S else 0) =
      ∏ p∈A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      xac P q S =
        (∏ p∈A,q p)*xac (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A)=P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold xac
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S∈P.powerset.filter (fun S => A ⊆ S),xac P q S:=by
      rw [sum_filter]
    _ = ∑ T∈(P \ A).powerset,(∏ p∈A,q p)*xac (P \ A) q T:=by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        apply mem_powerset.mpr
        intro p hp
        exact Finset.mem_sdiff.mpr ⟨(mem_powerset.mp (mem_filter.mp hS).1)
          (Finset.mem_sdiff.mp hp).1,(Finset.mem_sdiff.mp hp).2⟩
      · intro S hS T hT he
        have hAS:=(mem_filter.mp hS).2
        have hAT:=(mem_filter.mp hT).2
        have hs:=sdiff_union_of_subset hAS
        have ht:=sdiff_union_of_subset hAT
        rw [he] at hs
        exact hs.symm.trans ht
      · intro T hT
        have ht:=mem_powerset.mp hT
        refine ⟨A∪T,mem_filter.mpr ⟨mem_powerset.mpr (union_subset hA (ht.trans sdiff_subset)),
          subset_union_left⟩,?_⟩
        ext p
        have hp:p∈T→ p ∉ A:=fun h => (Finset.mem_sdiff.mp (ht h)).2
        simp only [Finset.mem_sdiff,mem_union]
        tauto
      · intro S hS
        exact hm (mem_powerset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
    _ = _:=by rw [← mul_sum,xea,mul_one]
end
end OAI.JD

namespace OAI
open Finset
open scoped BigOperators
open JD.PI
namespace JD
section
section ProbabilityTransfer
variable {Ω:Type*} [Fintype Ω]
theorem xlr (w f:Ω→ℝ) (hw : ∀ x,0≤w x)
    (hf : ∀ x,0≤f x):0≤xak w f:=
  sum_nonneg fun x _ => mul_nonneg (hw x) (hf x)
end ProbabilityTransfer
section CutFamily
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
end CutFamily
section RandomMatrix
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end RandomMatrix
section KernelMoments
variable {Ω ι:Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Nonempty ι]
end KernelMoments
section SiteKernel
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype A]
end SiteKernel
end
section
open Finset
noncomputable def xev {ι κ:Type*} [Fintype ι] [DecidableEq κ]
    (row col:ι→κ) (v:ι→ℝ) (i k:κ):ℝ:=
  ∑ e,((if i=row e then if k=col e then v e else 0 else 0)+
    (if i=col e then if k=row e then v e else 0 else 0))
end
section
open Finset Filter
open PI
open scoped Topology
noncomputable def xgp {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ)
    (e:xax M) (R:Finset ℕ):ℝ:=
  (xaT B L τ C (xbd e) *
    xaO B L τ C (S e.1.1 \ e.2.1) *
    (xaT B L τ C (xbk e) *
      xaO B L τ C (S e.1.2 \ e.2.2)) *
    (xaT B L τ C (xaJ e) *
      xaO B L τ C R))/(B:ℝ)*χ e
noncomputable def xaS (B:ℕ) (R:(xaa B).powerset):ℝ:=
  xac (xaa B) (fun p => 1/(p:ℝ)) R.val
theorem xgM (B:ℕ) (R:(xaa B).powerset) :
    0≤xaS B R:=by
  apply xbj (mem_powerset.mp R.property)
  intro p hp
  have hp1:(1:ℝ)≤p:=by exact_mod_cast (xbA B p hp).one_le
  exact ⟨by positivity,(div_le_one (by linarith:(0:ℝ) < p)).mpr hp1⟩
theorem xlT (B:ℕ):(∑ R,xaS B R)=1:=by
  exact (sum_coe_sort _ _).trans (xea _ _)
noncomputable def xcc {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ)
    (e:xax M):ℝ:=
  xak (xaS B)
    (fun R => xgp B L τ C S χ e R.val)
noncomputable def xbU (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ):Fin M→ Fin M→ℝ:=
  xev (fun e:xdb B L T H M τ C S => e.val.1.1)
    (fun e => e.val.1.2) (fun e => xcc B L τ C S χ e.val)
end
section
open Finset Classical
noncomputable def xcp {M:ℕ} (w:ℕ→ℝ) (v:ℕ→ℕ→ℝ)
    (e:xax M):ℝ:=
  w (xaJ e)*v (xbk e) (xaJ e)*
    v (xbd e) (xaJ e)
end
section
open Finset Filter
open PI
open scoped Topology
noncomputable def xbr (B L:ℕ) (τ C:ℝ):ℝ:=
  xak (xaS B)
    (fun R => xaO B L τ C R.val)
theorem xnp (B L:ℕ) (τ C:ℝ) (S:Finset ℕ) :
    xaO B L τ C S≤xbW B S:=by
  unfold xaO
  split_ifs
  · exact le_rfl
  · unfold xbW
    exact mul_nonneg (Real.rpow_nonneg (by unfold xaB; positivity) _) (by positivity)
theorem xlW (B:ℕ) :
    xak (xaS B) (fun R => xbW B R.val) =
      xaB B^(1/2:ℝ)*xaI (xaa B) (1/2):=by
  have he:=xeb (xaa B)
    (fun p => 1/(p:ℝ)) (fun _ => (1/2:ℝ))
  simp only [prod_const] at he
  have ao (p:ℕ):1-1/(p:ℝ)+1/(p:ℝ)*(1/2)=1-(1/2)/(p:ℝ):=by ring
  simp_rw [ao] at he
  unfold xak xaS
  change (∑ x:(xaa B).powerset,
    (fun R:Finset ℕ => xac (xaa B) (fun p => 1/(p:ℝ)) R *
      xbW B R) x.val) = _
  calc
    _ = ∑ R∈(xaa B).powerset,
        xac (xaa B) (fun p => 1/(p:ℝ)) R*xbW B R:=
      Finset.sum_coe_sort _ _
    _=xaB B^(1/2:ℝ)*
        ∑ R∈(xaa B).powerset,
          xac (xaa B) (fun p => 1/(p:ℝ)) R*(1/2:ℝ)^R.card:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro R _
      unfold xbW
      ring
    _ = _:=by rw [he]; rfl
theorem xeD (B L:ℕ) (τ C:ℝ) :
    0≤xbr B L τ C:=
  xlr _ _ (xgM B)
    (fun R => xnq B L τ C R.val)
theorem xlU (hM:xae) :
    ∃ K:ℝ,0 < K∧∀ᶠ B:ℕ in atTop,∀ (L:ℕ) (τ C:ℝ),
      xbr B L τ C≤K:=by
  let K:ℝ:=(4:ℝ)^(-(1/2:ℝ))+1
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  have ht:=xes hM (z:=1/2) (by norm_num) (by norm_num)
  filter_upwards [ht.eventually (Iio_mem_nhds (show (4:ℝ)^(-(1/2:ℝ)) < K by
    dsimp [K]; linarith))] with B hB
  intro L τ C
  calc
    _≤xak (xaS B) (fun R => xbW B R.val):=
      xlq _ (xgM B)
        (fun R => xnp B L τ C R.val)
    _=xaB B^(1/2:ℝ)*xaI (xaa B) (1/2):=
      xlW B
    _≤K:=by simpa only [mul_comm] using hB.le
theorem xgo {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ)
    (e:xax M) :
    xcc B L τ C S χ e =
      (xaT B L τ C (xbd e)*
        xaO B L τ C (S e.1.1 \ e.2.1)*
        (xaT B L τ C (xbk e)*
          xaO B L τ C (S e.1.2 \ e.2.2))*
        xaT B L τ C (xaJ e))/(B:ℝ)*χ e*
          xbr B L τ C:=by
  unfold xcc xbr xak xgp
  rw [mul_sum]
  apply sum_congr rfl
  intro R _
  ring
end
section
open Finset
open Classical in
theorem xjM {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (w:xax M→ℝ) (i k:Fin M) :
    (∑ e∈xdb B L T H M τ C S,
      if e.1=(i,k) then w e else 0) =
      ∑ A∈xbF B L τ C (S i),
        ∑ D∈xbF B L τ C (S k),
          if xbt B L T H τ C ((i,k),(A,D))
          then w ((i,k),(A,D)) else 0:=by
  rw [← sum_filter]
  let J:=((xbF B L τ C (S i)).product
    (xbF B L τ C (S k))).filter
      (fun ab => xbt B L T H τ C ((i,k),ab))
  have heq:(∑ e∈(xdb B L T H M τ C S).filter (fun e => e.1=(i,k)),w e) =
      ∑ ab∈J,w ((i,k),ab):=by
    apply sum_bij (fun e _ => e.2)
    · intro e he
      obtain ⟨he,al⟩ :=mem_filter.mp he
      obtain ⟨hs,ha⟩ :=xeG.mp he
      apply mem_filter.mpr
      constructor
      · simp only [Finset.product_eq_sprod,mem_product]
        simpa only [al] using hs
      · have heq:e=((i,k),e.2):=Prod.ext al rfl
        exact heq ▸ ha
    · intro e he f hf hef
      have di:=(mem_filter.mp he).2
      have dr:=(mem_filter.mp hf).2
      exact Prod.ext (di.trans dr.symm) hef
    · intro ab hab
      obtain ⟨hs,ha⟩ :=mem_filter.mp hab
      refine ⟨((i,k),ab),?_,rfl⟩
      apply mem_filter.mpr
      refine ⟨xeG.mpr ⟨?_,ha⟩,rfl⟩
      simpa only [Finset.product_eq_sprod,mem_product] using hs
    · intro e he
      exact congrArg w (Prod.ext (mem_filter.mp he).2 rfl)
  rw [heq]
  dsimp [J]
  rw [sum_filter,sum_product]
open Classical in
theorem xeE {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ) (i k:Fin M) (hik:i < k) :
    xbU B L T H M τ C S χ i k =
      ∑ A∈xbF B L τ C (S i),
        ∑ D∈xbF B L τ C (S k),
          if xbt B L T H τ C ((i,k),(A,D))
          then xcc B L τ C S χ ((i,k),(A,D)) else 0:=by
  classical
  rw [← xjM B L T H τ C S (xcc B L τ C S χ) i k]
  unfold xbU xev
  change (∑ e:xdb B L T H M τ C S,
    (fun e:xax M =>
      (if i=e.1.1 then if k=e.1.2 then xcc B L τ C S χ e else 0 else 0)+
      (if i=e.1.2 then if k=e.1.1 then xcc B L τ C S χ e else 0 else 0)) e.val) = _
  trans ∑ e∈xdb B L T H M τ C S,
    ((if i=e.1.1 then if k=e.1.2 then xcc B L τ C S χ e else 0 else 0)+
      (if i=e.1.2 then if k=e.1.1 then xcc B L τ C S χ e else 0 else 0))
  · exact sum_coe_sort (xdb B L T H M τ C S)
      (fun (e:xax M) =>
        (if i=e.1.1 then if k=e.1.2 then xcc B L τ C S χ e else 0 else 0)+
        (if i=e.1.2 then if k=e.1.1 then xcc B L τ C S χ e else 0 else 0))
  · apply sum_congr rfl
    intro e he
    have cs:=(xeG.mp he).2.1
    have eC : ¬(i=e.1.2∧k=e.1.1):=by
      rintro ⟨hi,hk⟩
      rw [← hi,← hk] at cs
      exact (not_lt_of_ge hik.le) cs
    have al:e.1=(i,k)↔i=e.1.1∧k=e.1.2:=by
      simp only [Prod.ext_iff]
      exact and_congr eq_comm eq_comm
    by_cases hi:i=e.1.1 <;> by_cases hk:k=e.1.2 <;>
      by_cases hi' : i=e.1.2 <;> by_cases hk' : k=e.1.1 <;>
      simp_all only [ite_true,ite_false,add_zero,not_true_eq_false,and_self,
        and_false,false_and,not_false_eq_true]
end
section
open Finset
open Classical in
theorem xlz {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i < k∧k.val-i.val < T then xas 24 (k.val-i.val) else 0) ≤
      Real.exp 24*(T:ℝ):=by
  let I:Finset (Fin M):=univ.filter (fun k => i < k∧k.val-i.val < T)
  have hinj:Set.InjOn (fun k:Fin M => k.val-i.val) I:=by
    intro k hk l hl he
    have hk' : i.val < k.val:=(mem_filter.mp hk).2.1
    have hl' : i.val < l.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub:I.image (fun k => k.val-i.val) ⊆ Ioc 0 T:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩ :=mem_image.mp hj
    have hk:=(mem_filter.mp hk).2
    have hik:i.val < k.val:=hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k∈I,xas 24 (k.val-i.val):=(sum_filter _ _).symm
    _ = ∑ j∈I.image (fun k => k.val-i.val),xas 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j∈ Ioc 0 T,xas 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xdl (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xhw (by norm_num:(0:ℝ)≤24) 1 T
end
section
open Finset Filter PI
open scoped Topology
theorem xgP {B L T H M:ℕ} {τ C:ℝ}
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ) (i k:Fin M)
    (hik:i < k) (hlag:T≤k.val-i.val) :
    xbU B L T H M τ C S χ i k=0:=by
  classical
  rw [xeE B L T H τ C S χ i k hik]
  apply sum_eq_zero
  intro A _
  apply sum_eq_zero
  intro D _
  have hn : ¬ xbt B L T H τ C ((i,k),(A,D)):=by
    intro he
    have ht:=he.2.2.1
    change k.val-i.val < T at ht
    omega
  exact if_neg hn
end
section
open Finset
noncomputable def xaV (δ s x:ℝ):ℝ:=xdZ s (s+δ) x
theorem xfj {δ:ℝ} (hδ:0 < δ) (s x:ℝ) :
    0≤xaV δ s x∧xaV δ s x≤1:=
  xiB (by linarith) x
theorem xkt {δ:ℝ} (_hδ:0 < δ) :
    Continuous (fun q:ℝ × ℝ => xaV δ q.1 q.2):=by
  have he (s x:ℝ):xaV δ s x=(min (s+δ) (max s x)-s)/δ:=by
    unfold xaV xdZ
    congr 1
    ring
  simp_rw [he]
  exact (((continuous_fst.add continuous_const).min (continuous_fst.max continuous_snd)).sub
    continuous_fst).div_const δ
end
section
open Finset
open Classical in
noncomputable def xdC (P S:Finset ℕ) (n:ℕ):ℝ:=
  ∑ A∈P.powerset,xaj S A*(if (∏ p∈A,p)=n then 1 else 0)
noncomputable def xah (P:Finset ℕ) (g:Finset ℕ→ℝ) (n:ℕ):ℝ:=
  ∑ S∈P.powerset,xac P (fun p => 1/(p:ℝ)) S*g S *
    xdC P S n
theorem xhD (P S:Finset ℕ) (n:ℕ) :
    0≤xdC P S n:=by
  classical
  apply sum_nonneg
  intro A _
  unfold xaj
  split_ifs <;> positivity
theorem xfI (P:Finset ℕ) (n:ℕ) :
    xah P (fun _ => 1) n=xbI P (1/2) n:=by
  classical
  unfold xah xdC
  simp only [mul_one]
  rw [xpb]
  unfold xbI
  apply sum_congr rfl
  intro A _
  have hq:(fun p:ℕ => (1/(p:ℝ))/2)=(fun p:ℕ => (1/2:ℝ)/(p:ℝ)):=by
    funext p
    ring
  rw [hq]
  split_ifs <;> simp
theorem xeO {P:Finset ℕ} (hP : ∀ p∈P,p.Prime)
    {g:Finset ℕ→ℝ} (hg : ∀ S ⊆ P,|g S| ≤ 1) (n:ℕ) :
    |xah P g n| ≤ xbI P (1/2) n:=by
  classical
  rw [← xfI]
  unfold xah
  calc
    _ ≤ ∑ S∈P.powerset,
        |xac P (fun p => 1/(p:ℝ)) S*g S*xdC P S n|:=
      abs_sum_le_sum_abs _ _
    _ ≤ _:=by
      apply sum_le_sum
      intro S hS
      have ah:0≤xac P (fun p => 1/(p:ℝ)) S:=by
        apply xbj (mem_powerset.mp hS)
        intro p hp
        have hp1:(1:ℝ)≤p:=by exact_mod_cast (hP p hp).one_le
        exact ⟨by positivity,(div_le_one (by linarith)).mpr hp1⟩
      rw [abs_mul,abs_mul,abs_of_nonneg ah,abs_of_nonneg (xhD _ _ _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hg S (mem_powerset.mp hS)) ah)
        (xhD _ _ _)
theorem xoh
    (hM:PI.xae) :
    ∃ C:ℝ,0 < C∧∀ᶠ B:ℕ in Filter.atTop,
      ∀ (g:Finset ℕ→ℝ),(∀ S ⊆ xaa B,|g S| ≤ 1)→
      ∀ n:ℕ,0 < n→(n:ℝ)≤Real.exp ((16/5:ℝ)*B)→
      |xah (xaa B) g n| ≤
        C*xaD B n/((B:ℝ)*n):=by
  obtain ⟨C,hC,aa⟩ :=xmS hM
  refine ⟨C,hC,?_⟩
  filter_upwards [aa] with B bD
  intro g hg n hn au
  exact (xeO (xbA B) hg n).trans
    (bD n hn au)
end
section
open Filter Finset
open scoped Topology
noncomputable def xdU (B:ℕ) (z:ℝ):ℝ:=
  Real.log (xab B)*xaB B^(1 - z)
theorem xnK {B:ℕ} (hB:1 < B) (z:ℝ) :
    xdU B z/(B:ℝ)=1/xaB B^z:=by
  have hR:=xdo hB
  have hmul:=xdI hB
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (Nat.ne_zero_of_lt hB)
  have dY:xaB B^(1 - z)*xaB B^z=xaB B:=by
    rw [← Real.rpow_add hR]
    simp
  unfold xdU
  apply (div_eq_div_iff hB0 (Real.rpow_pos_of_pos hR z).ne').mpr
  calc
    _=Real.log (xab B) *
        (xaB B^(1 - z)*xaB B^z):=by ring
    _=B:=by rw [dY,mul_comm,hmul]
    _ = _:=by ring
theorem xnJ
    (hM:PI.xae) {z:ℝ}
    (hz:0≤z) (hz1:z≤1) :
    Tendsto (fun B => xdU B z /
      (xaI (xaa B) z*B)) atTop (𝓝 ((4:ℝ)^z)):=by
  have hlim:=(xes hM hz hz1).inv₀
    (Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (-z)).ne'
  have heq:(fun B => (xaI (xaa B) z*xaB B^z)⁻¹) =ᶠ[atTop]
      (fun B => xdU B z/(xaI (xaa B) z*B)):=by
    filter_upwards [eventually_gt_atTop 1] with B hB
    conv_rhs => rw [mul_comm (xaI (xaa B) z)]
    rw [div_mul_eq_div_div,xnK hB]
    ring
  rw [Real.rpow_neg (by norm_num:(0:ℝ)≤4)] at hlim
  simpa only [inv_inv] using hlim.congr' heq
end
section
open Filter Finset
open scoped Topology
theorem xjT (B:ℕ) :
    xaq B=xdU B (1/2):=by
  norm_num [xaq,xdU]
end
section
open Filter Finset
open scoped Topology
theorem xix (B:ℕ) :
    0 < xaI (xaa B) (1/2):=by
  unfold xaI
  apply prod_pos
  intro p hp
  have hp2:(2:ℝ)≤p:=by exact_mod_cast (xbA B p hp).two_le
  exact sub_pos.mpr ((div_lt_one (by linarith:(0:ℝ) < p)).mpr (by norm_num; linarith))
theorem xfh (c:ℕ→ℝ) (H B:ℕ) {s:ℝ}
    (hB:0 < B) (hs:0 < s) :
    xcd c H B s =
      (xaq B/(xaI (xaa B) (1/2)*B))*
        xdz c (1/2) H B s:=by
  rw [xnS c (1/2) H B hB hs]
  unfold xcd
  have hQ:=(xix B).ne'
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast hB.ne'
  field_simp
end
section
open Filter
open scoped Topology
theorem xfg
    (hM:PI.xae)
    (hMP:PI.xaM)
    (c:ℕ→ℝ) (hc:c 0=xaN (1/2))
    {δ:ℝ} (hδ:0 < δ) (H:ℕ) :
    ∃ M L:ℝ,0≤M∧0≤L∧∀ᶠ B:ℕ in atTop,
      (∀ s:ℝ,δ≤ s→|xcd c H B s| ≤ M)∧
      (∀ s t:ℝ,δ≤ s→δ≤t→
        |xcd c H B s-xcd c H B t| ≤ L*|s-t|):=by
  obtain ⟨M,hM0,L,aa⟩ :=xnR hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ)≤1/2) hδ H
  let J:ℝ:=(4:ℝ)^(1/2:ℝ)+1
  have hJ:0≤J:=by dsimp [J]; positivity
  have dT : ∀ᶠ B:ℕ in atTop,
      |xaq B/(xaI (xaa B) (1/2)*B)| ≤ J:=by
    have hh:=(xnJ hM
      (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)≤1)).abs
    have hpos:=Real.rpow_pos_of_pos (by norm_num:(0:ℝ) < 4) (1/2:ℝ)
    have he:=hh.eventually (eventually_le_nhds (lt_add_one |(4:ℝ)^(1/2:ℝ)|))
    simpa only [← xjT,abs_of_pos hpos] using he
  refine ⟨J*M,J*(L:ℝ),mul_nonneg hJ hM0,mul_nonneg hJ L.coe_nonneg,?_⟩
  filter_upwards [aa,dT,eventually_gt_atTop 0] with B bD cC hB
  constructor
  · intro s hs
    rw [xfh c H B hB (hδ.trans_le hs),abs_mul]
    exact mul_le_mul cC (bD.1 s hs) (abs_nonneg _) hJ
  · intro s t hs ht
    rw [xfh c H B hB (hδ.trans_le hs),
      xfh c H B hB (hδ.trans_le ht),← mul_sub,abs_mul]
    have hh:=bD.2.dist_le_mul s hs t ht
    rw [Real.dist_eq,Real.dist_eq] at hh
    calc
      _≤J*((L:ℝ)*|s-t|):=mul_le_mul cC hh (abs_nonneg _) hJ
      _ = _:=by ring
end
section
open scoped BigOperators
noncomputable def xeI {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ Option A) (x:Q→ Bool) (a:A):ℝ:=
  xeH (xaZ x) (fun y => cell (xbE Q y)) a
theorem xmy {A:Type*} [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ Option A) (x:Q→ Bool) (a:A) :
    0≤xeI Q cell x a:=
  xmu _ _ (xgA x) a
theorem xmz {A:Type*} [Fintype A] [DecidableEq A]
    (Q:Finset ℕ) (cell:ℕ→ Option A) (x:Q→ Bool) :
    (∑ a,xeI Q cell x a)≤1:=by
  have h:=xmv (xaZ x) (fun y => cell (xbE Q y))
    (xgA x)
  simpa only [xeI,xlk] using h
end
section
open Filter Finset
open scoped Topology
noncomputable def xaz (m₁ B:ℕ):ℕ:=
  m₁ * ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m₁⌉₊
noncomputable def xay (n:ℕ):ℝ:=(5/2:ℝ)/n
noncomputable def xaY (n:ℕ) (i:Fin n):ℝ:=
  1/2+(i.val:ℝ)*xay n
noncomputable def xdq (n:ℕ) (i:Fin n):ℝ:=
  1/2+((i.val:ℝ)+1)*xay n
theorem xef {m₁ B:ℕ} (hm:0 < m₁) (hB:0 < B) :
    0 < xaz m₁ B:=by
  apply Nat.mul_pos hm
  apply Nat.ceil_pos.mpr
  exact div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast hB) _))
    (by exact_mod_cast hm)
theorem xcr {n:ℕ} (hn:0 < n):0 < xay n:=
  div_pos (by norm_num) (by exact_mod_cast hn)
theorem xeg (n:ℕ) (i:Fin n):xdq n i - xaY n i=xay n:=by
  unfold xdq xaY
  ring
end
section
open Finset
noncomputable def xao (P:Finset ℕ):Finset ℕ:=
  P.powerset.image (fun A => ∏ p∈A,p)
noncomputable def xad (P:Finset ℕ) (g:(P→ Bool)→ℝ)
    (S:Finset ℕ):ℝ:=g (fun p => decide (p.val∈S))
theorem xnB (P:Finset ℕ) (S:P.powerset) :
    xbE P (xaX P S) = ∏ p∈S.val,p:=by
  rw [xnA]
  congr 1
  ext p
  by_cases hp:p∈P
  · simp [xcw,xaX,hp]
  · have hs:p ∉ S.val:=fun hs => hp (mem_powerset.mp S.property hs)
    simp [xcw,hp,hs]
theorem xgJ (P:Finset ℕ) (S:P.powerset) :
    xag P (xaX P S) =
      xac P (fun p => 1/(p:ℝ)) S.val:=
by
  simpa only [xag,xdp] using
    xeY P (fun p:ℕ => 1/(p:ℝ)) S
theorem xfJ (P:Finset ℕ) (g:Finset ℕ→ℝ) (F:ℕ→ℝ) :
    (∑ n∈xao P,xah P g n*F n) =
      ∑ S∈P.powerset,xac P (fun p => 1/(p:ℝ)) S*g S *
        ∑ A∈P.powerset,xaj S A*F (∏ p∈A,p):=by
  classical
  unfold xah xdC
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  simp_rw [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro A hA
  rw [sum_eq_single (∏ p∈A,p)]
  · simp
    ring
  · intro n _ hn
    simp [Ne.symm hn]
  · intro hn
    exact False.elim (hn (mem_image.mpr ⟨A,hA,rfl⟩))
theorem xoi (P:Finset ℕ)
    (g:(P→ Bool)→ℝ) (F:ℕ→ℝ) :
    (∑ n∈xao P,
      xah P (xad P g) n*F n) =
      ∑ x:P→ Bool,xag P x*g x *
        ∑ y:P→ Bool,xaZ x y*F (xbE P y):=by
  classical
  rw [xfJ]
  rw [← (xaX P).sum_comp]
  simp_rw [← (xaX P).sum_comp
    (fun y => xaZ _ y*F (xbE P y))]
  simp_rw [xgJ,xgB,xnB]
  rw [← sum_coe_sort P.powerset]
  apply sum_congr rfl
  intro S _
  rw [sum_coe_sort P.powerset
    (fun A => xaj S.val A*F (∏ p∈A,p))]
  rfl
end
section
open Filter Finset
open scoped Topology
noncomputable def xcq (m B:ℕ):ℕ:=
  ⌈((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m⌉₊
theorem xgq (m B:ℕ):xaz m B = m*xcq m B:=rfl
noncomputable def xlL (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xaY (m*k) (finProdFinEquiv a)
noncomputable def xlM (m k:ℕ) (a:Fin m × Fin k):ℝ:=
  xdq (m*k) (finProdFinEquiv a)
theorem xjO {m B:ℕ} (hm:0 < m) :
    (5/2:ℝ)*(B:ℝ)^(11/10:ℝ)≤xaz m B:=by
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm
  have h:=mul_le_mul_of_nonneg_left
    (Nat.le_ceil (((5/2:ℝ)*(B:ℝ)^(11/10:ℝ))/m)) hm0.le
  simpa only [xaz,Nat.cast_mul,mul_div_cancel₀ _ hm0.ne'] using h
end
section
open Filter Finset
open scoped Topology
theorem xhP (q:ℕ) :
    (q.totient:ℝ)=q*∏ p∈q.primeFactors,(1-1/(p:ℝ)):=by
  have h:=congrArg (fun x:ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors q)
  simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,
    Rat.cast_one,Rat.cast_inv,one_div] using h
theorem xpA (hMP:PI.xaM) :
    ∃ K:ℝ,0 < K∧∀ᶠ B:ℕ in atTop,∀ q:ℕ,
      0 < q→ q≤B^15→(q:ℝ)≤K*Real.log B*q.totient:=by
  let κ:=Real.exp (-Real.eulerMascheroniConstant)/2
  have hκ:0 < κ:=half_pos (Real.exp_pos _)
  have hlim:=hMP.comp ((tendsto_pow_atTop (by decide:(15:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop)
  have ag:=hlim.eventually (eventually_ge_nhds (show κ < Real.exp (-Real.eulerMascheroniConstant) by
    dsimp [κ]; linarith [Real.exp_pos (-Real.eulerMascheroniConstant)]))
  refine ⟨15/κ,by positivity,?_⟩
  filter_upwards [ag,eventually_ge_atTop 2] with B dR hB
  intro q hq hqB
  have hB1:(1:ℝ)≤B:=by exact_mod_cast (by omega:1≤B)
  have hlog:0≤Real.log ((B:ℝ)^15):=Real.log_nonneg (one_le_pow₀ hB1)
  have hset:q.primeFactors ⊆ Nat.primesLE (B^15):=by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans hqB,Nat.prime_of_mem_primeFactors hp⟩
  have ae:(∏ p∈Nat.primesLE (B^15),(1-1/(p:ℝ))) ≤
      ∏ p∈q.primeFactors,(1-1/(p:ℝ)):=by
    apply prod_le_prod_of_subset_of_le_one hset
    · intro p hp
      have hp1:(1:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp1)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  have dP : κ≤Real.log ((B:ℝ)^15)*
      ∏ p∈Nat.primesLE (B^15),(1-1/(p:ℝ)):=by
    simpa only [Function.comp_def,← Nat.cast_pow,Nat.floor_natCast,← xdv] using dR
  have hh:=dP.trans (mul_le_mul_of_nonneg_left ae hlog)
  have hh':=mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg q:(0:ℝ)≤q)
  have hh'' : (q:ℝ)*κ≤(15*Real.log B)*q.totient:=by
    refine hh'.trans_eq ?_
    rw [xhP,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    ring
  calc
    _≤((15*Real.log B)*q.totient)/κ:=(le_div_iff₀ hκ).mpr hh''
    _ = _:=by ring
end
section
open Filter Finset
open scoped Topology
theorem xff {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    (B:ℝ)*xay (xaz m B)≤(B:ℝ)^(-(1/10:ℝ)):=by
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have hn:=xef hm hB
  have hn0:(0:ℝ) < xaz m B:=by exact_mod_cast hn
  have hp:=Real.rpow_pos_of_pos hB0 (11/10:ℝ)
  have ay:xay (xaz m B)≤1/(B:ℝ)^(11/10:ℝ):=by
    unfold xay
    apply (div_le_div_iff₀ hn0 hp).mpr
    simpa only [one_mul] using xjO (B:=B) hm
  calc
    _≤(B:ℝ)*(1/(B:ℝ)^(11/10:ℝ)):=mul_le_mul_of_nonneg_left ay hB0.le
    _ = _:=by
      rw [mul_one_div]
      calc
        (B:ℝ)/(B:ℝ)^(11/10:ℝ)=(B:ℝ)^(1:ℝ)/(B:ℝ)^(11/10:ℝ):=by rw [Real.rpow_one]
        _ = _:=by rw [← Real.rpow_sub hB0]; norm_num
end
section
open Finset Filter
open scoped Topology
noncomputable def xdt (n:ℕ) (l u:ℝ):Finset (Fin n):=
  univ.filter (fun i => xaY n i≤u∧l≤xdq n i)
theorem xlQ {n:ℕ} (hn:0 < n) {l u:ℝ} (hlu:l≤u) :
    ((xdt n l u).card:ℝ)*xay n≤u-l+2*xay n:=by
  classical
  let J:=xdt n l u
  have hδ:=xcr hn
  by_cases hJ:J.Nonempty
  · let a:=J.min' hJ
    let b:=J.max' hJ
    have ha:a∈J:=min'_mem J hJ
    have hb:b∈J:=max'_mem J hJ
    have hab:a≤b:=min'_le J b hb
    have ai:J.card≤b.val+1-a.val:=by
      have eh:J.image Fin.val ⊆ Icc a.val b.val:=by
        intro k hk
        obtain ⟨i,hi,rfl⟩ :=mem_image.mp hk
        exact mem_Icc.mpr ⟨min'_le J i hi,le_max' J i hi⟩
      have hc:=card_le_card eh
      rwa [card_image_of_injective J Fin.val_injective,Nat.card_Icc] at hc
    have hcR:(J.card:ℝ)≤(b.val:ℝ)+1-a.val:=by
      calc
        (J.card:ℝ)≤((b.val+1-a.val:ℕ):ℝ):=by exact_mod_cast ai
        _ = _:=by rw [Nat.cast_sub (show a.val≤b.val+1 by omega),Nat.cast_add,Nat.cast_one]
    have ha' : l≤xdq n a:=(mem_filter.mp ha).2.2
    have hb' : xaY n b≤u:=(mem_filter.mp hb).2.1
    have hlen:=mul_le_mul_of_nonneg_right hcR hδ.le
    dsimp [xaY,xdq] at ha' hb'
    dsimp [J] at hlen
    nlinarith
  · have he:J = ∅:=not_nonempty_iff_eq_empty.mp hJ
    change (J.card:ℝ)*xay n ≤ _
    rw [he,card_empty,Nat.cast_zero,zero_mul]
    linarith
end
section
open Finset
theorem xlY (S:Finset ℤ) {a b:ℝ} (hab:a≤b)
    (hS : ∀ m∈S,a≤(m:ℝ)∧(m:ℝ)≤b) :
    (S.card:ℝ)≤b-a+1:=by
  classical
  by_cases hne:S.Nonempty
  · let lo:=S.min' hne
    let hi:=S.max' hne
    have hlo:lo∈S:=min'_mem S hne
    have hhi:hi∈S:=max'_mem S hne
    have hord:lo≤hi:=min'_le S hi hhi
    have hc:S.card≤(hi-lo+1).toNat:=by
      have hs:S ⊆ Icc lo hi:=fun m hm => mem_Icc.mpr ⟨min'_le S m hm,le_max' S m hm⟩
      have he:hi+1-lo=hi-lo+1:=by ring
      simpa only [Int.card_Icc,he] using card_le_card hs
    have hz:0≤hi-lo+1:=by omega
    have cV:(S.card:ℝ)≤(hi:ℝ)-(lo:ℝ)+1:=by
      have hh:(S.card:ℤ)≤hi-lo+1:=by
        have hh:=Int.ofNat_le.mpr hc
        simpa only [Int.toNat_of_nonneg hz] using hh
      exact_mod_cast hh
    exact cV.trans (by linarith [(hS lo hlo).1,(hS hi hhi).2])
  · have he:=not_nonempty_iff_eq_empty.mp hne
    simp only [he,card_empty,Nat.cast_zero]
    linarith
theorem xlR {B t L U:ℝ} (hB:0 < B) (ht:0 < t)
    (hLU:L≤U) {n:ℕ} (hn:0 < n) (S:Finset ℤ) (i:Fin n) :
    ((S.filter (fun (m:ℤ) => i∈xdt n
      (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))).card:ℝ) ≤
        (B*xay n+U-L)/t+1:=by
  classical
  let a:=(B*xaY n i-U)/t
  let b:=(B*xdq n i-L)/t
  have hab:a≤b:=by
    apply (div_le_div_iff_of_pos_right ht).mpr
    have bg:=xeg n i
    nlinarith [xcr hn]
  have hbnd:=xlY
    (S.filter (fun (m:ℤ) => i∈xdt n (((m:ℝ)*t+L)/B) (((m:ℝ)*t+U)/B))) hab
    (by
      intro m hm
      have hh:=(mem_filter.mp (mem_filter.mp hm).2).2
      have hu:=(le_div_iff₀ hB).mp hh.1
      have hl:=(div_le_iff₀ hB).mp hh.2
      constructor
      · apply (div_le_iff₀ ht).mpr
        nlinarith
      · apply (le_div_iff₀ ht).mpr
        nlinarith)
  refine hbnd.trans_eq ?_
  dsimp [a,b]
  have hw:=xeg n i
  field_simp
  nlinarith
end
section
open Finset
noncomputable def xbS (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D∈S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem xjp (S:Finset ℕ) (m:ℕ) :
    xbS S m = ∑ k∈range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [xbS,← hf]
  apply sum_congr rfl
  intro k hk
  have hkm:k ≤ m:=Nat.le_of_lt_succ (mem_range.mp hk)
  have he:(S.powerset.filter (fun D => D.card ≤ m)).filter (fun D => D.card=k) =
      S.powersetCard k:=by
    ext D
    simp only [mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨hDS,_⟩,hDk⟩
      exact ⟨hDS,hDk⟩
    · rintro ⟨hDS,hDk⟩
      exact ⟨⟨hDS,hDk.trans_le hkm⟩,hDk⟩
  rw [he]
  trans ∑ _D∈S.powersetCard k,(-1:ℝ)^k
  · apply sum_congr rfl
    intro D hD
    rw [(mem_powersetCard.mp hD).2]
  · simp [mul_comm]
theorem xfb (S:Finset ℕ) (r:ℕ) :
    xbS S (2*r)=if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [xjp]
  by_cases hS:S = ∅
  · subst S
    rw [if_pos rfl,sum_eq_single 0]
    · simp
    · intro k _ hk
      simp only [card_empty]
      rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      simp
    · simp
  · rw [if_neg hS]
    have hs:S.card=(S.card-1)+1:=by have:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS); omega
    have h:=Int.alternating_sum_range_choose_eq_choose (n:=S.card-1) (m:=2*r)
    have hr:(-1:ℤ)^(2*r)=1:=by simp [pow_mul]
    rw [← hs,hr,one_mul] at h
    exact_mod_cast h
theorem xgm (S:Finset ℕ) (r:ℕ):0≤xbS S (2*r):=by
  rw [xfb]
  split_ifs <;> positivity
end
section
open Finset
theorem xjq (S:Finset ℕ) (r:ℕ) :
    xbS S (2*r)≤(if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [xfb]
  by_cases hS:S = ∅
  · simp only [hS,ite_true,card_empty,pow_zero]
    have h:0≤(1:ℝ)/4^r:=by positivity
    linarith
  · simp only [hS,ite_false,zero_add]
    by_cases ai:S.card≤2*r
    · have hlt:S.card-1 < 2*r:=by
        have hp:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero]
      positivity
    · have hcr:2*r≤S.card:=by omega
      have cY:((S.card-1).choose (2*r):ℝ)≤(2:ℝ)^(S.card-1):=by
        exact_mod_cast Nat.choose_le_two_pow (S.card-1) (2*r)
      apply cY.trans
      apply (le_div_iff₀ (by positivity:(0:ℝ) < 4^r)).mpr
      calc
        (2:ℝ)^(S.card-1)*4^r=2^(S.card-1+2*r):=by
          rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add]
        _≤2^(2*S.card):=pow_le_pow_right₀ (by norm_num) (by omega)
        _=4^S.card:=by rw [show (4:ℝ)=2^2 by norm_num,pow_mul]
noncomputable def brunMean (P:Finset ℕ) (g:ℕ→ℝ) (r:ℕ):ℝ:=
  ∑ E∈P.powerset,xac P g E*xbS E (2*r)
theorem xjf (P:Finset ℕ) (g:ℕ→ℝ) (r:ℕ)
    (hg : ∀ p∈P,0≤g p∧g p≤1) {B:ℝ} (hB : ∑ p∈P,g p≤B) :
    brunMean P g r≤(∏ p∈P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E∈P.powerset,xac P g E*(if E = ∅ then 1 else 0)) =
      ∏ p∈P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [xac]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E∈P.powerset,xac P g E*(4:ℝ)^E.card) =
      ∏ p∈P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4=1+3*g p by intro p; ring] using
      xeb P g (fun _ => 4)
  have hp:(∏ p∈P,(1+3*g p))≤Real.exp (3*B):=by
    calc
      _ ≤ ∏ p∈P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _=Real.exp (3*∑ p∈P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E∈P.powerset,xac P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (xjq E r)
        (xbj (mem_powerset.mp hE) hg)
    _=(∏ p∈P,(1-g p))+(∏ p∈P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ)≤4) r))
end
section
open Finset
theorem xgl (P E:Finset ℕ) (m:ℕ) :
    xbS (P∩E) m = ∑ D∈P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [xbS,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem xje (P:Finset ℕ) (g:ℕ→ℝ) (r:ℕ) :
    brunMean P g r = ∑ D∈P.powerset.filter (fun D => D.card≤2*r),
      (-1:ℝ)^D.card * ∏ p∈D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E∈P.powerset):E=P∩E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E∈P.powerset):xbS E (2*r) =
      ∑ D∈P.powerset.filter (fun D => D.card≤2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => xbS T (2*r)) (he E hE)).trans (xgl P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => xac P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _=(-1:ℝ)^D.card * ∑ E∈P.powerset,
        if D ⊆ E then xac P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [xgf P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end
section
open Finset
noncomputable def xcb {ι:Type*} [Fintype ι]
    (P:ι→ Finset ℕ) (r:ι→ℕ):Finset (ι→ Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card≤2*r i))
noncomputable def xaU {ι:Type*} [Fintype ι] (D:ι→ Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def xcK {ι:Type*} [Fintype ι] (D:ι→ Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem xec {ι:Type*} [Fintype ι] (P:ι→ Finset ℕ) (r:ι→ℕ)
    (D:ι→ Finset ℕ):D∈xcb P r↔∀ i,D i ⊆ P i∧(D i).card≤2*r i:=by
  classical
  simp only [xcb,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem xiX {ι:Type*} [Fintype ι] (D:ι→ Finset ℕ) : |xcK D| = 1:=by
  simp [xcK,abs_prod,abs_pow]
theorem xgk {ι:Type*} [Fintype ι] (P D:ι→ Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    xaU D∩P i=D i:=by
  classical
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpi⟩
    obtain ⟨j,_,hpj⟩ :=mem_biUnion.mp hp
    by_cases hji:j=i
    · simpa [hji] using hpj
    · exact False.elim (disjoint_left.mp (hP hji) (hD j hpj) hpi)
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hD i hp⟩
theorem xiY {ι:Type*} [Fintype ι] (P:ι→ Finset ℕ) (r:ι→ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn xaU (xcb P r:Set (ι→ Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← xgk P D hP (fun i => (xec P r D).mp hD i |>.1),
    ← xgk P F hP (fun i => (xec P r F).mp hF i |>.1),he]
theorem xjd {ι:Type*} [Fintype ι] (P:ι→ Finset ℕ) (r:ι→ℕ)
    (E:Finset ℕ):xbo (xaU P) E ≤
      ∏ i,xbS (P i∩E) (2*r i):=by
  classical
  by_cases hd:Disjoint (xaU P) E
  · have he (i:ι):P i∩E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [xbo,hd,he,xfb]
  · simp only [xbo,hd,ite_false]
    exact prod_nonneg (fun i _ => xgm _ _)
theorem xiZ {ι:Type*} [Fintype ι] (P:ι→ Finset ℕ) (r:ι→ℕ)
    (E:Finset ℕ) :
    (∏ i,xbS (P i∩E) (2*r i)) =
      ∑ D∈xcb P r,if xaU D ⊆ E then xcK D else 0:=by
  classical
  simp_rw [xgl]
  rw [prod_univ_sum]
  unfold xcb
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E)↔xaU D ⊆ E:=by
    simp only [xaU,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,xcK]
theorem xja {ι:Type*} [Fintype ι] (P:ι→ Finset ℕ) (r:ι→ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ→ℝ) :
    (∑ D∈xcb P r,xcK D * ∏ p∈xaU D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [xje]
  rw [prod_univ_sum]
  unfold xcb
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((xec P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [xaU,prod_biUnion hd,xcK,← prod_mul_distrib]
end
section
open Finset
theorem xiC {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    xbo P E≤xbo Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [xbo,h,h.mono_left hQP]
  · simp only [xbo,h,ite_false]
    split_ifs <;> norm_num
theorem xjc {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι→ Finset ℕ) (r:ι→ℕ) (E:X→ Finset ℕ) (w:X→ℝ) :
    (∑ x,w x * ∏ i,xbS (P i∩E x) (2*r i)) =
      ∑ D∈xcb P r,xcK D*xeN E w (xaU D):=by
  classical
  simp_rw [xiZ,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [xeN,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem xjb {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι→ Finset ℕ) (r:ι→ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X→ Finset ℕ) (w:X→ℝ) (hw : ∀ x,0≤w x)
    (M z:ℝ) (g:ℕ→ℝ)
    (hcut : ∀ D∈xcb P r,(∏ p∈xaU D,p:ℕ)≤z) :
    (∑ x,w x*xbo Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D∈Q.powerset.filter (fun D => (∏ p∈D,p:ℕ)≤z),|xbX E w M g D|:=by
  classical
  have hUQ:xaU P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩ :=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,xbS (P i∩E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (xiC hUQ).trans (xjd P r (E x))
    _=M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D∈xcb P r,xcK D*xbX E w M g (xaU D):=by
      rw [xjc,← xja P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [xbX]
      ring
    _≤M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D∈xcb P r,|xbX E w M g (xaU D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |xcK D*xbX E w M g (xaU D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,xiX,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D∈(xcb P r).image xaU,
        |xbX E w M g D|) ?_ ?_
      · rw [Finset.sum_image (xiY P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩ :=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩ :=mem_biUnion.mp hp
        exact hPQ i (((xec P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end
section
open Finset
theorem xpe (P:Finset ℕ) (g:ℕ→ℝ)
    (hg : ∀ p∈P,0≤g p∧g p < 1) :
    (∑ p∈P,g p)≤Real.log (∏ p∈P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem xjg (P:Finset ℕ) (g:ℕ→ℝ) (r:ℕ)
    (hg : ∀ p∈P,0≤g p∧g p≤1):0≤brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (xbj (mem_powerset.mp hE) hg)
    (xgm E r)
theorem xjh (P:Finset ℕ) (g:ℕ→ℝ) (r:ℕ)
    (hg : ∀ p∈P,0≤g p∧g p < 1) {B:ℝ}
    (hB:(∏ p∈P,(1-g p)⁻¹)≤Real.exp B) :
    brunMean P g r≤(∏ p∈P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p∈P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p∈P,g p)≤B:=by
    apply (xpe P g hg).trans
    exact (Real.log_le_log (prod_pos (fun p hp => inv_pos.mpr (by linarith [(hg p hp).2]))) hB).trans_eq (Real.log_exp B)
  have hmul:1≤(∏ p∈P,(1-g p))*Real.exp B:=by
    rw [prod_inv_distrib] at hB
    have h:=mul_le_mul_of_nonneg_left hB hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at h
  have he:Real.exp (3*B)≤(∏ p∈P,(1-g p))*Real.exp (4*B):=by
    have h:=mul_le_mul_of_nonneg_right hmul (Real.exp_pos (3*B)).le
    rw [show 4*B=B+3*B by ring,Real.exp_add]
    nlinarith
  calc
    _≤(∏ p∈P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=
      xjf P g r (fun p hp =>⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _≤(∏ p∈P,(1-g p))+((∏ p∈P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end
section
open Finset
theorem xjx (N:ℕ) :
    (∑ j∈range N,((j:ℝ)+1)/(2:ℝ)^j)=4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem xjy (N:ℕ) :
    (∑ j∈range N,((j:ℝ)+1)/(2:ℝ)^j)≤4:=by
  rw [xjx]
  have:0≤2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem xju (N:ℕ) :
    (∑ j∈range N,1/(4:ℝ)^(j+1))=(1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem xjw (N:ℕ):(∑ j∈range N,1/(4:ℝ)^(j+1))≤1:=by
  rw [xju]
  have:0≤1/(4:ℝ)^N:=by positivity
  linarith
end
section
open Finset
theorem xjt {ι:Type*} [Fintype ι] (e:ι→ℝ)
    (he : ∀ i,0≤e i):(∏ i,(1+e i))≤Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem xjv (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1))≤1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact xjw N
theorem xjs (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1)))≤Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1))≤Real.exp (4*B):=by
    calc
      _=Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (xjv N)
  exact (xjt (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem xjr {ι:Type*} [Fintype ι]
    (P:ι→ Finset ℕ) (g:ℕ→ℝ) (hg : ∀ i p,p∈P i→ g p≤1) :
    0 ≤ ∏ i,∏ p∈P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem xiW {ι:Type*} [Fintype ι]
    (P:ι→ Finset ℕ) (g:ℕ→ℝ) (r:ι→ℕ) {B:ℝ}
    (hg : ∀ i p,p∈P i→0≤g p∧g p < 1)
    (hB : ∀ i,(∏ p∈P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p∈P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact xjg (P i) g (r i) (fun p hp =>⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact xjh (P i) g (r i) (hg i) (hB i)
theorem xiV (N:ℕ) (P:Fin N→ Finset ℕ) (g:ℕ→ℝ) {B:ℝ}
    (hg : ∀ i p,p∈P i→0≤g p∧g p < 1)
    (hB : ∀ i,(∏ p∈P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p∈P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (xiW P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (xjs N B)
      (xjr P g (fun i p hp => (hg i p hp).2.le)))
end
section
open Finset
theorem xht {P Q:Finset ℕ} {g:ℕ→ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p∈P,0≤g p∧g p < 1)
    (hp : ∀ p∈P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcm P g κ A z) (hQP:Q ⊆ P)
    (ha:Real.log 2≤a) (hab:a≤b) (hbz:b≤Real.log z) (hz:0 < z)
    (hQ : ∀ p∈Q,a≤Real.log p∧Real.log p≤b)
    (hR:0 < R) (hba:b≤R*a) :
    (∏ p∈Q,(1-g p)⁻¹)≤Real.exp (κ*Real.log R+A/Real.log 2):=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ha0:0 < a:=h2.trans_le ha
  have hsub:Q ⊆ P.filter (fun p:ℕ => Real.exp a≤(p:ℝ)∧(p:ℝ)≤Real.exp b):=by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p∈P.filter (fun p:ℕ => Real.exp a≤(p:ℝ)∧(p:ℝ)≤Real.exp b),(1-g p)⁻¹:=by
      apply prod_le_prod_of_subset_of_one_le hsub
      · intro p hq
        exact inv_nonneg.mpr (by linarith [(hg p (hQP hq)).2])
      · intro p hq _
        exact (one_le_inv₀ (by linarith [(hg p (mem_filter.mp hq).1).2])).mpr
          (by linarith [(hg p (mem_filter.mp hq).1).1])
    _≤(Real.log (Real.exp b)/Real.log (Real.exp a))^κ *
        Real.exp (A/Real.log (Real.exp a)):=by
      apply hd
      · calc (2:ℝ)=Real.exp (Real.log 2):=(Real.exp_log (by norm_num)).symm
             _ ≤ _:=Real.exp_le_exp.mpr ha
      · exact Real.exp_le_exp.mpr hab
      · exact (Real.exp_le_exp.mpr hbz).trans_eq (Real.exp_log hz)
    _≤R^κ*Real.exp (A/Real.log 2):=by
      simp only [Real.log_exp]
      apply mul_le_mul
      · exact Real.rpow_le_rpow (div_nonneg (ha0.le.trans hab) ha0.le)
          ((div_le_iff₀ ha0).mpr hba) hκ
      · exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hA h2 ha)
      · exact (Real.exp_pos _).le
      · exact Real.rpow_nonneg hR.le κ
    _ = _:=by rw [Real.rpow_def_of_pos hR,← Real.exp_add]; congr 1; ring
end
section
open Finset
noncomputable def xbR (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p∧Real.log p≤L/(2:ℝ)^j)
theorem xet (P:Finset ℕ) (L:ℝ) (j:ℕ):xbR P L j ⊆ P:=
  filter_subset _ _
theorem xed {L:ℝ} (hL:0≤L) {i j:ℕ} (hij:i≤j) :
    L/(2:ℝ)^j≤L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem xji (P:Finset ℕ) {L:ℝ} (hL:0≤L) :
    Pairwise (fun i j:ℕ => Disjoint (xbR P L i) (xbR P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (xed hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (xed hL hgt))) hj.1
theorem xfa (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (xbR P L i.val) (xbR P L j.val)):=by
  intro i j hij
  exact xji P hL (fun h => hij (Fin.ext h))
theorem xjn (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ)
    (hN : ∀ p∈P,L/(2:ℝ)^N < Real.log p) :
    xaU (fun j:Fin N => xbR P L j.val) =
      P.filter (fun p:ℕ => Real.log p≤L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩ :=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩ :=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using xed hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩ :=mem_filter.mp hp
    have hex : ∃ n:ℕ,L/(2:ℝ)^n < Real.log p:=⟨N,hN p hp⟩
    let n:=Nat.find hex
    have hn:L/(2:ℝ)^n < Real.log p:=Nat.find_spec hex
    have hnN:n≤N:=Nat.find_min' hex (hN p hp)
    have hn0:n ≠ 0:=by
      intro he
      simp only [he,pow_zero,div_one] at hn
      exact (not_lt_of_ge hpL) hn
    have hj:n-1 < N:=by omega
    have hjp:Real.log p≤L/(2:ℝ)^(n-1):=by
      exact le_of_not_gt (Nat.find_min hex (show n-1 < n by omega))
    apply mem_biUnion.mpr
    refine ⟨⟨n-1,hj⟩,mem_univ _,mem_filter.mpr ⟨hp,?_,hjp⟩⟩
    simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)] using hn
theorem xlb (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩ :=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end
section
open Finset
theorem xfC {p:ℕ} (hp:p.Prime):Real.log 2≤Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem xjj {P:Finset ℕ} {g:ℕ→ℝ} {κ A z L:ℝ}
    (hP : ∀ p∈P,p.Prime∧(p:ℝ)≤z)
    (hg : ∀ p∈P,0≤g p∧g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcm P g κ A z) (hz:2≤z) (hL:0≤L) (hLz:L≤Real.log z)
    (j:ℕ) :
    (∏ p∈xbR P L j,(1-g p)⁻¹)≤Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0≤a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b≤Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((xed hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b≤2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j=2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply xht hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (xet P L j) (le_max_left _ _)
    (max_le_max le_rfl (xed hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (xfC (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem xjo {P:Finset ℕ} {g:ℕ→ℝ} {κ A z:ℝ}
    (hP : ∀ p∈P,p.Prime∧(p:ℝ)≤z)
    (hg : ∀ p∈P,0≤g p∧g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcm P g κ A z) (hz:2≤z) :
    (∏ p∈P \ P.filter (fun p:ℕ => Real.log p≤Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0≤Real.log z:=Real.log_nonneg (by linarith)
  apply xht (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8≤Real.log p:=by
      have hn : ¬ Real.log p≤Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (xfC (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem xoc {P Q:Finset ℕ} {g:ℕ→ℝ} {C:ℝ}
    (hQP:Q ⊆ P) (hg : ∀ p∈P,0≤g p∧g p < 1)
    (hC:(∏ p∈P \ Q,(1-g p)⁻¹)≤C) :
    (∏ p∈Q,(1-g p))≤C*(∏ p∈P,(1-g p)):=by
  have hpos:0 < ∏ p∈P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hne:(∏ p∈P \ Q,(1-g p)) ≠ 0:=
    (prod_pos (fun p hp => by linarith [(hg p (Finset.mem_sdiff.mp hp).1).2])).ne'
  have heq:(∏ p∈P,(1-g p))*(∏ p∈P \ Q,(1-g p)⁻¹) = ∏ p∈Q,(1-g p):=by
    rw [prod_inv_distrib,← prod_sdiff hQP]
    field_simp
  calc
    _=(∏ p∈P,(1-g p))*(∏ p∈P \ Q,(1-g p)⁻¹):=heq.symm
    _≤(∏ p∈P,(1-g p))*C:=mul_le_mul_of_nonneg_left hC hpos.le
    _ = _:=mul_comm _ _
end
section
open Finset
theorem xjk (P:Finset ℕ) {L z:ℝ} (hL:0≤L)
    (af:8*L≤Real.log z) (hz:0 < z) (hp : ∀ p∈P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N→ Finset ℕ)
    (hD:D∈xcb (fun j:Fin N => xbR P L j.val) (fun j => j.val+1)) :
    (∏ p∈xaU D,p:ℕ)≤z:=by
  classical
  have bk:=(xec _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (xfa P hL N hij).mono (bk i).1 (bk j).1
  have hDP (p:ℕ) (hpu:p∈xaU D):p∈P:=by
    obtain ⟨i,_,hi⟩ :=mem_biUnion.mp hpu
    exact xet P L i.val ((bk i).1 hi)
  have hpos:0 < (∏ p∈xaU D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p∈xaU D,p:ℕ):ℝ) = ∏ p∈xaU D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p∈D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),xaU,sum_biUnion hd]
    _ ≤ ∑ i:Fin N,(2*((i.val:ℝ)+1))*(L/(2:ℝ)^i.val):=by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p∈D i,L/(2:ℝ)^i.val:=by
          apply sum_le_sum
          intro p hpi
          exact (mem_filter.mp ((bk i).1 hpi)).2.2
        _=(D i).card*(L/(2:ℝ)^i.val):=by simp
        _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast (bk i).2) (by positivity)
    _=2*L*(∑ j∈range N,((j:ℝ)+1)/(2:ℝ)^j):=by
      rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => (2*((i:ℝ)+1))*(L/(2:ℝ)^i)) N,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _≤2*L*4:=mul_le_mul_of_nonneg_left (xjy N) (by positivity)
    _≤Real.log z:=by linarith
end
section
open Finset
noncomputable def xeu (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem xjm {P:Finset ℕ} {g:ℕ→ℝ} {κ A z:ℝ}
    (hP : ∀ p∈P,p.Prime∧(p:ℝ)≤z)
    (hg : ∀ p∈P,0≤g p∧g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcm P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p∈P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p∈xbR P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p∈P,(1-g p)):=by
  have hL:0≤Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => xbR P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact xfa P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p∈xaU (fun i:Fin N => xbR P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [xjn P hL N hN]
  exact xoc (filter_subset _ _) hg (xjo hP hg hκ hA hd hz)
theorem xjl {P:Finset ℕ} {g:ℕ→ℝ} {κ A z:ℝ}
    (hP : ∀ p∈P,p.Prime∧(p:ℝ)≤z)
    (hg : ∀ p∈P,0≤g p∧g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:xcm P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p∈P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (xbR P (Real.log z/8) i.val) g (i.val+1)) ≤
      xeu κ A*(∏ p∈P,(1-g p)):=by
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  have hLz:Real.log z/8≤Real.log z:=by linarith
  calc
    _≤(∏ i:Fin N,∏ p∈xbR P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply xiV
      · intro i p hp
        exact hg p (xet _ _ _ hp)
      · intro i
        exact xjj hP hg hκ hA hd hz hL hLz i.val
    _≤(Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p∈P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (xjm hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [xeu,Real.exp_add]
      ring
theorem xlw:PI.xaP:=by
  intro κ A hκ hA
  refine ⟨xeu κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  obtain ⟨N,hN⟩ :=xlb (Real.log z/8)
  have hNP : ∀ p∈P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (xfC (hP p hp).1)
  have hpop:=xjb P (fun i:Fin N => xbR P (Real.log z/8) i.val)
    (fun i => i.val+1) (xfa P hL N)
    (fun i => xet _ _ _) E w hw M z g
    (fun D hD => xjk P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _≤M*(xeu κ A*(∏ p∈P,(1-g p))):=
      mul_le_mul_of_nonneg_left (xjl hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end
section
open scoped BigOperators
def xpD (A:Type*):A × (ZMod 1)ˣ ≃ A where
  toFun:=Prod.fst
  invFun a:=(a,1)
  left_inv a:=by cases a with | mk a r => exact Prod.ext rfl (Subsingleton.elim _ _)
  right_inv _:=rfl
noncomputable def xmi {A:Type*} [DecidableEq A]
    (B:ℕ) (lower upper:A→ℝ) (n:ℕ):Option A:=
  (xmf B 1 lower upper n).map (xpD A)
end
section
open Finset Filter
open scoped Topology
noncomputable def xbD (m B:ℕ) (t L U:ℝ) (k:ℤ) :
    Finset (Fin (xaz m B)):=
  xdt (xaz m B) (((k:ℝ)*t+L)/B) (((k:ℝ)*t+U)/B)
end
section
open Filter
open scoped Topology
theorem xpC
    (hMP:PI.xaM) {ε:ℝ} (hε:0 < ε) :
    ∀ᶠ q:ℕ in atTop,1/(q.totient:ℝ)≤(q:ℝ)^(-1+ε):=by
  obtain ⟨K,hK,aa⟩ :=xpA hMP
  have hlim:=((xgT 1 hε).const_mul K).comp
    tendsto_natCast_atTop_atTop
  simp only [mul_zero] at hlim
  filter_upwards [aa,hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ) < 1)),
    eventually_ge_atTop 1] with q cP ag hq
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hφ0:(0:ℝ) < q.totient:=by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < q by omega))
  have dD:K*Real.log q≤(q:ℝ)^ε:=by
    apply (div_le_one (Real.rpow_pos_of_pos hq0 ε)).mp
    simpa only [Function.comp_def,Real.rpow_one,mul_div_assoc] using ag
  have hφ:1/(q.totient:ℝ)≤K*Real.log q/q:=by
    apply (div_le_div_iff₀ hφ0 hq0).mpr
    simpa only [one_mul] using cP q (by omega)
      (Nat.le_self_pow (by norm_num:15 ≠ 0) q)
  calc
    _≤K*Real.log q/q:=hφ
    _≤(q:ℝ)^ε/(q:ℝ):=div_le_div_of_nonneg_right dD hq0.le
    _=(q:ℝ)^ε/(q:ℝ)^(1:ℝ):=by rw [Real.rpow_one]
    _ = _:=by rw [← Real.rpow_sub hq0]; congr 1; ring
theorem xpi
    (hMP:PI.xaM) :
    Summable (fun q:ℕ => 1/(q.totient:ℝ)^2):=by
  have aa:=xpC hMP (by norm_num:(0:ℝ) < 1/4)
  have hmaj:Summable (fun q:ℕ => (q:ℝ)^(-3/2:ℝ)):=
    Real.summable_nat_rpow.mpr (by norm_num)
  apply Summable.of_norm_bounded_eventually_nat hmaj
  filter_upwards [aa,eventually_ge_atTop 1] with q hq hq1
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤1/(q.totient:ℝ)^2)]
  calc
    _=(1/(q.totient:ℝ))^2:=by ring
    _≤((q:ℝ)^(-1+(1/4:ℝ)))^2:=pow_le_pow_left₀ (by positivity) hq 2
    _ = _:=by rw [← Real.rpow_mul_natCast hq0.le]; norm_num
end
section
open Finset Filter
open scoped Topology ArithmeticFunction.Moebius
noncomputable def xbf (j q:ℕ):ℝ:=
  if q.Coprime j then (μ q:ℝ)/(q.totient:ℝ)^2 else 0
noncomputable def singularSeries (j:ℕ):ℝ:=
  (j:ℝ)/j.totient * ∑' q,xbf j q
theorem xhx (j:ℕ):xbf j 1=1:=by
  simp [xbf]
theorem xom (j:ℕ) {a b:ℕ} (hab:a.Coprime b) :
    xbf j (a*b) =
      xbf j a*xbf j b:=by
  have hm:=ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hab
  simp only [xbf,Nat.coprime_mul_iff_left,Nat.totient_mul hab,hm,
    Int.cast_mul,Nat.cast_mul]
  split_ifs <;> simp_all [div_mul_div_comm,mul_pow]
theorem xon (j q:ℕ) :
    ‖xbf j q‖ ≤ 1/(q.totient:ℝ)^2:=by
  unfold xbf
  split_ifs
  · rw [norm_div,Real.norm_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=q))
  · simp only [norm_zero]
    positivity
theorem xop
    (hMP:PI.xaM) (j:ℕ) :
    Summable (fun q => ‖xbf j q‖):=by
  exact (xpi hMP).of_nonneg_of_le (fun _ => norm_nonneg _)
    (xon j)
theorem xoo (j:ℕ) {p e:ℕ}
    (hp:p.Prime) (he:2≤e):xbf j (p^e)=0:=by
  have hm:μ (p^e)=0:=by
    rw [ArithmeticFunction.moebius_apply_prime_pow hp (show e ≠ 0 by omega),
      if_neg (show e ≠ 1 by omega)]
  simp [xbf,hm]
theorem xos (j:ℕ) {p:ℕ} (hp:p.Prime) :
    (∑' e:ℕ,xbf j (p^e)) =
      if p∣j then 1 else 1-1/((p:ℝ)-1)^2:=by
  classical
  have hs:(∑' e:ℕ,xbf j (p^e)) =
      ∑ e∈({0,1} : Finset ℕ),xbf j (p^e):=by
    apply tsum_eq_sum
    intro e he
    apply xoo j hp
    simp only [mem_insert,mem_singleton,not_or] at he
    omega
  rw [hs]
  simp only [sum_insert,mem_singleton,zero_ne_one,not_false_eq_true,sum_singleton,pow_zero,
    xhx,pow_one]
  rw [xbf,ArithmeticFunction.moebius_apply_prime hp,Nat.totient_prime hp]
  have hp1:1≤p:=hp.one_le
  rw [Nat.cast_sub hp1]
  simp only [Nat.cast_one,Int.cast_neg,Int.cast_one,hp.coprime_iff_not_dvd]
  by_cases hd:p∣j <;> simp [hd,sub_eq_add_neg,neg_div]
theorem xoq (hMP:PI.xaM) (j:ℕ) :
    HasProd (fun p:Nat.Primes =>
      if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)
      (∑' q,xbf j q):=by
  have hz:xbf j 0=0:=by simp [xbf]
  have h:=EulerProduct.eulerProduct_hasProd (xhx j)
    (fun {_ _} hab => xom j hab)
    (xop hMP j) hz
  have he:(fun p:Nat.Primes => ∑' e,xbf j ((p:ℕ)^e)) =
      (fun p:Nat.Primes => if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2):=by
    funext p
    exact xos j p.property
  rwa [he] at h
theorem xfL (j:ℕ) (p:Nat.Primes) :
    0≤(if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)∧
    (if (p:ℕ)∣j then (1:ℝ) else 1-1/((p:ℝ)-1)^2)≤1:=by
  have hp:(2:ℝ)≤p:=by exact_mod_cast p.property.two_le
  split_ifs
  · exact ⟨zero_le_one,le_rfl⟩
  · have hs:1≤((p:ℝ)-1)^2:=by nlinarith
    have hd:1/((p:ℝ)-1)^2≤1:=(div_le_one (by positivity)).mpr hs
    constructor
    · linarith
    · exact sub_le_self _ (by positivity)
theorem xcF (hMP:PI.xaM) (j:ℕ) :
    0≤ singularSeries j∧singularSeries j≤(j:ℝ)/j.totient:=by
  have h:=xoq hMP j
  have hlo:0 ≤ ∑' q,xbf j q:=
    h.nonneg (fun p => (xfL j p).1)
  have hhi:(∑' q,xbf j q)≤1:=by
    apply le_of_tendsto' h
    intro s
    exact prod_le_one (fun p _ => (xfL j p).1)
      (fun p _ => (xfL j p).2)
  constructor
  · exact mul_nonneg (by positivity) hlo
  · simpa only [singularSeries,mul_one] using
      mul_le_mul_of_nonneg_left hhi (show 0≤(j:ℝ)/j.totient by positivity)
end
section
open Finset
theorem xgF {n:ℕ} (hn:0 < n)
    (K:Fin n→ Fin n→ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0≤C) (hM:0≤M)
    (ay:B*xay n≤1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (aB : ∀ i j,K i j ≠ 0→
      |xaY n i-xaY n j| ≤ C/B) (i:Fin n) :
    (∑ j,xay n*|K i j|)≤2*M*(C+1):=by
  classical
  let J:=xdt n (xaY n i-C/B) (xaY n i+C/B)
  have hr:0≤C/B:=div_nonneg hC hB.le
  have hlen:=xlQ hn (show xaY n i-C/B ≤
    xaY n i+C/B by linarith)
  have he:(∑ j,xay n*|K i j|) = ∑ j∈J,xay n*|K i j|:=by
    apply Eq.symm
    apply sum_subset (subset_univ J)
    intro j _ hj
    have hk:K i j=0:=by
      by_contra hk
      have hb:=abs_le.mp (aB i j hk)
      have hw:=xeg n j
      apply hj
      simp only [J,xdt,mem_filter,mem_univ,true_and]
      constructor <;> linarith [xcr hn]
    simp [hk]
  rw [he]
  calc
    _ ≤ ∑ _j∈J,xay n*(M*B):=
      sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hK i j) (xcr hn).le)
    _=((J.card:ℝ)*xay n)*(M*B):=by
      rw [sum_const,nsmul_eq_mul]
      ring
    _≤(2*(C/B)+2*xay n)*(M*B):=by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg hM hB.le)
      exact hlen.trans_eq (by ring)
    _=2*M*(C+B*xay n):=by field_simp
    _≤2*M*(C+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem xlp {n:ℕ} (hn:0 < n)
    (K:Fin n→ Fin n→ℝ) {B C M:ℝ}
    (hB:0 < B) (hC:0≤C) (hM:0≤M)
    (ay:B*xay n≤1)
    (hK : ∀ i j,|K i j| ≤ M*B)
    (aB : ∀ i j,K i j ≠ 0→
      |xaY n i-xaY n j| ≤ C/B) :
    (∀ i,(∑ j,xay n*|K i j|)≤2*M*(C+1))∧
    (∀ j,(∑ i,xay n*|K i j|)≤2*M*(C+1)):=by
  refine ⟨xgF hn K hB hC hM ay hK aB,?_⟩
  apply xgF hn (fun i j => K j i) hB hC hM ay (fun i j => hK j i)
  intro i j hij
  simpa only [abs_sub_comm] using aB j i hij
end
section
open Finset Filter
noncomputable def xdc (m B:ℕ) :
    Fin m × Fin (xcq m B) ≃ Fin (xaz m B):=finProdFinEquiv
end
section
open Finset Filter
noncomputable def xcC (m B:ℕ) (t L U:ℝ) (S:Finset ℤ)
    (V:ℤ→ Fin (xaz m B)→ Fin (xaz m B)→ℝ)
    (i j:Fin (xaz m B)):ℝ:=
  (B:ℝ)*∑ k∈S,if i∈xbD m B t L U k∧
    j∈xbD m B t L U k then V k i j else 0
theorem xlH {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U:ℝ} {k:ℤ} {i j:Fin (xaz m B)}
    (hi:i∈xbD m B t L U k)
    (hj:j∈xbD m B t L U k) :
    |xaY (xaz m B) i-xaY (xaz m B) j| ≤
      (U-L+1)/B:=by
  have am:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast am
  have ay:(B:ℝ)*xay (xaz m B)≤1:=
    (xff hm am).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0))
  have hi':=(mem_filter.mp hi).2
  have hj':=(mem_filter.mp hj).2
  have hwi:=xeg (xaz m B) i
  have hwj:=xeg (xaz m B) j
  have hilo:=(div_le_iff₀ hBr).mp hi'.2
  have hihi:=(le_div_iff₀ hBr).mp hi'.1
  have hjlo:=(div_le_iff₀ hBr).mp hj'.2
  have hjhi:=(le_div_iff₀ hBr).mp hj'.1
  apply abs_le.mpr
  constructor
  · have hh:xaY (xaz m B) j-
        xaY (xaz m B) i≤(U-L+1)/B:=by
      apply (le_div_iff₀ hBr).mpr
      nlinarith
    linarith
  · apply (le_div_iff₀ hBr).mpr
    nlinarith
theorem xlG {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t L U M:ℝ} (ht:0 < t) (hLU:L≤U) (hM:0≤M)
    (S:Finset ℤ)
    (V:ℤ→ Fin (xaz m B)→ Fin (xaz m B)→ℝ)
    (hV : ∀ k∈S,∀ i j,|V k i j| ≤ M) :
    (∀ i j,|xcC m B t L U S V i j| ≤ (((1+U-L)/t+1)*M)*B)∧
    (∀ i j,xcC m B t L U S V i j ≠ 0→
      |xaY (xaz m B) i-xaY (xaz m B) j| ≤
        (U-L+1)/B):=by
  classical
  have am:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast am
  have ay:(B:ℝ)*xay (xaz m B)≤1:=
    (xff hm am).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le
        (show (1:ℝ)≤B by exact_mod_cast hB) (by norm_num:(-(1/10:ℝ))≤0))
  constructor
  · intro i j
    let A:=S.filter (fun k => i∈xbD m B t L U k)
    have ai:(A.card:ℝ)≤(1+U-L)/t+1:=
      (xlR hBr ht hLU (xef hm am) S i).trans
        (by gcongr)
    have bf (k:ℤ) (hk:k∈S) :
        |(if i∈xbD m B t L U k∧
          j∈xbD m B t L U k then V k i j else 0)| ≤
          if i∈xbD m B t L U k then M else 0:=by
      by_cases hi:i∈xbD m B t L U k
      · by_cases hj:j∈xbD m B t L U k
        · simpa only [hi,hj,and_self,ite_true] using hV k hk i j
        · simpa [hi,hj] using hM
      · simp [hi]
    unfold xcC
    rw [abs_mul,abs_of_pos hBr]
    calc
      _≤(B:ℝ)*∑ k∈S,|(if i∈xbD m B t L U k∧
          j∈xbD m B t L U k then V k i j else 0)|:=
        mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hBr.le
      _≤(B:ℝ)*∑ k∈S,if i∈xbD m B t L U k then M else 0:=
        mul_le_mul_of_nonneg_left (sum_le_sum bf) hBr.le
      _=(B:ℝ)*((A.card:ℝ)*M):=by rw [← sum_filter,sum_const,nsmul_eq_mul]
      _≤(B:ℝ)*(((1+U-L)/t+1)*M):=by gcongr
      _ = _:=by ring
  · intro i j hne
    have hs:(∑ k∈S,if i∈xbD m B t L U k∧
        j∈xbD m B t L U k then V k i j else 0) ≠ 0:=by
      intro hs
      exact hne (by simp [xcC,hs])
    obtain ⟨k,_hk,hkv⟩ :=exists_ne_zero_of_sum_ne_zero hs
    have hij:i∈xbD m B t L U k∧
        j∈xbD m B t L U k:=by
      by_contra h
      exact hkv (if_neg h)
    exact xlH hm hB hij.1 hij.2
end
section
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xcO (m B:ℕ) (t β:ℝ) (d:ℤ→ℝ)
    (w₁ w₂ w:ℝ→ℝ) (k:ℤ) (i j:Fin (xaz m B)):ℝ:=
  let zi:=Real.exp ((B:ℝ)*xaY (xaz m B) i)/Real.exp ((k:ℝ)*t)
  let zj:=Real.exp ((B:ℝ)*xaY (xaz m B) j)/Real.exp ((k:ℝ)*t)
  d k*w₁ zi*w₂ zj*w (β*zi-β*zj)
theorem xla (m B:ℕ) (t β:ℝ) (S:Finset ℤ)
    (d:ℤ→ℝ) (w₁ w₂ w:ℝ→ℝ) {D M₁ M₂ M:ℝ}
    (hD:0≤D) (aJ:0≤M₁) (aO:0≤M₂)
    (hd : ∀ k∈S,|d k| ≤ D) (aW : ∀ x,|w₁ x| ≤ M₁)
    (aX : ∀ x,|w₂ x| ≤ M₂) (hw : ∀ x,|w x| ≤ M) :
    ∀ k∈S,∀ i j,|xcO m B t β d w₁ w₂ w k i j| ≤ D*M₁*M₂*M:=by
  intro k hk i j
  unfold xcO
  simp only [abs_mul]
  exact mul_le_mul (mul_le_mul (mul_le_mul (hd k hk) (aW _) (abs_nonneg _) hD)
    (aX _) (abs_nonneg _) (mul_nonneg hD aJ)) (hw _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg hD aJ) aO)
end
section
open Finset MeasureTheory
noncomputable def xdm (B j:ℕ) (a b l u T t:ℝ)
    (S:Finset ℤ) (r:ℤ→ℝ) (g h:(xaa B→ Bool)→ℝ) (w₁ w₂ w:ℝ→ℝ):ℝ:=
  B*∑ k∈S,r k*
    ∑ c∈ Ioc ⌊l*(Real.exp ((k:ℝ)*t)/T)⌋₊ ⌊u*(Real.exp ((k:ℝ)*t)/T)⌋₊,
    ∑ n₂∈ Ioc ⌊a*Real.exp ((k:ℝ)*t)⌋₊ ⌊b*Real.exp ((k:ℝ)*t)⌋₊,
    ∑ n₁∈ Ioc ⌊a*Real.exp ((k:ℝ)*t)⌋₊ ⌊b*Real.exp ((k:ℝ)*t)⌋₊,
      if n₁=n₂+j*c then
        (xah (xaa B) (xad (xaa B) g) n₁*
          w₁ (n₁/Real.exp ((k:ℝ)*t)))*
        (xah (xaa B) (xad (xaa B) h) n₂*
          w₂ (n₂/Real.exp ((k:ℝ)*t)))*
        (xaD B c*w (c/(Real.exp ((k:ℝ)*t)/T)))
      else 0
end
section
open Finset
noncomputable def xem (m B:ℕ) (x:xaa B→ Bool)
    (a:Fin m × Fin (xcq m B)):ℝ:=
  xeI (xaa B)
    (xmi B (xlL m (xcq m B))
      (xlM m (xcq m B))) x a
noncomputable def xcT (m B:ℕ) (d:Fin m)
    (x:xaa B→ Bool):ℝ:=
  (∑ r:Fin (xcq m B),xem m B x (d,r))/xay m
theorem xjN {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    0 < xcq m B:=by
  have h:=xef hm hB
  rw [xgq] at h
  exact Nat.pos_of_ne_zero (by intro he; simp [he] at h)
theorem xjP {m B:ℕ} (hm:0 < m) (hB:0 < B) :
    xay (xaz m B)*(xcq m B:ℝ)=xay m:=by
  have hm0:(m:ℝ) ≠ 0:=by exact_mod_cast hm.ne'
  have hk0:(xcq m B:ℝ) ≠ 0:=by
    exact_mod_cast (xjN hm hB).ne'
  unfold xay
  rw [xgq,Nat.cast_mul]
  field_simp
theorem xdR {m B:ℕ} (hm:0 < m)
    (d:Fin m) (x:xaa B→ Bool) :
    0≤xcT m B d x∧xcT m B d x≤1/xay m:=by
  have hp (a:Fin m × Fin (xcq m B)) :
      0≤xem m B x a:=xmy _ _ _ _
  have hsum:(∑ r,xem m B x (d,r))≤1:=by
    have hh:=single_le_sum (s:=univ) (f:=fun e:Fin m =>
      ∑ r,xem m B x (e,r))
      (fun e _ => sum_nonneg (fun r _ => hp (e,r))) (mem_univ d)
    have eq:(∑ e:Fin m,∑ r,xem m B x (e,r))≤1:=by
      rw [← Fintype.sum_prod_type]
      exact xmz _ _ _
    exact hh.trans eq
  unfold xcT
  exact ⟨div_nonneg (sum_nonneg (fun r _ => hp (d,r))) (xcr hm).le,
    div_le_div_of_nonneg_right hsum (xcr hm).le⟩
end
section
open Finset
noncomputable def xft {D R:Type*} [Fintype R]
    (δ:ℝ) (K:D × R→ D × R→ℝ) (d e:D):ℝ:=
  δ^2*∑ r,∑ s,K (d,r) (e,s)
noncomputable def xel (m B:ℕ)
    (K:Fin (xaz m B)→ Fin (xaz m B)→ℝ) :
    Fin m→ Fin m→ℝ:=
  xft (xay (xaz m B))
    (fun a b => K (xdc m B a) (xdc m B b))
noncomputable def xdi (m B:ℕ)
    (K:Fin (xaz m B)→ Fin (xaz m B)→ℝ)
    (x y:xaa B→ Bool):ℝ:=
  ∑ d,∑ e,xel m B K d e*
    xcT m B d x*xcT m B e y
end
section
open scoped Topology
noncomputable def xcG (K:Set (Fin 4→ℝ)) :
    MvPolynomial (Fin 4) ℝ→ₐ[ℝ] C(K,ℝ):=
  MvPolynomial.aeval (fun i =>⟨fun x => (x:Fin 4→ℝ) i,
    (continuous_apply i).comp continuous_subtype_val⟩)
theorem xhH (K:Set (Fin 4→ℝ))
    (P:MvPolynomial (Fin 4) ℝ) (x:K) :
    xcG K P x=MvPolynomial.eval (x:Fin 4→ℝ) P:=by
  induction P using MvPolynomial.induction_on with
  | C a => simp [xcG]
  | add p q hp hq => simp [map_add,hp,hq]
  | mul_X p i hp =>
    have hp':=hp
    unfold xcG at hp'
    simp [xcG,map_mul,hp']
theorem xpj (K:Set (Fin 4→ℝ)) :
    (xcG K).range.SeparatesPoints:=by
  intro x y hxy
  have hne:(x:Fin 4→ℝ) ≠ (y:Fin 4→ℝ):=fun he => hxy (Subtype.ext he)
  have hex : ∃ i:Fin 4,(x:Fin 4→ℝ) i ≠ (y:Fin 4→ℝ) i:=by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨i,hi⟩ :=hex
  refine ⟨fun x => xcG K (MvPolynomial.X i) x,
⟨xcG K (MvPolynomial.X i),
      (xcG K).mem_range_self (MvPolynomial.X i),rfl⟩,?_⟩
  simpa only [xhH,MvPolynomial.eval_X] using hi
theorem xkj (K:Set (Fin 4→ℝ))
    (hK:IsCompact K) (f:C(K,ℝ)) {ε:ℝ} (hε:0 < ε) :
    ∃ P:MvPolynomial (Fin 4) ℝ,∀ x:K,
      |MvPolynomial.eval (x:Fin 4→ℝ) P-f x| < ε:=by
  have:CompactSpace K:=isCompact_iff_compactSpace.mp hK
  obtain ⟨g,hg⟩ :=ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (xcG K).range (xpj K) f f.continuous ε hε
  obtain ⟨P,hP⟩ :=g.property
  refine ⟨P,?_⟩
  intro x
  have hh:=hg x
  rw [← hP] at hh
  change ‖xcG K P x-f x‖ < ε at hh
  simpa only [xhH,Real.norm_eq_abs] using hh
end
section
open Finset
open scoped SchwartzMap
noncomputable def xaK:ContDiffBump (9/4:ℝ) where
  rIn:=7/4
  rOut:=2
  rIn_pos:=by norm_num
  rIn_lt_rOut:=by norm_num
theorem xfP {x:ℝ} (hx:x∈Set.Icc (1/2) 4):xaK x=1:=by
  apply xaK.one_of_mem_closedBall
  change dist x (9/4:ℝ)≤(7/4:ℝ)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith [hx.1,hx.2]
theorem xhK {x:ℝ} (hx:x≤1/4∨17/4 < x):xaK x=0:=by
  apply xaK.zero_of_le_dist
  change (2:ℝ)≤dist x (9/4:ℝ)
  rw [Real.dist_eq]
  rcases hx with h | h
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · rw [abs_of_nonneg (by linarith)]
    linarith
noncomputable def xaA (n:ℕ):𝓢(ℝ,ℝ):=
  (xaK.hasCompactSupport.mul_left (f:=fun x:ℝ => x^n)).toSchwartzMap
    ((contDiff_id.pow n).mul xaK.contDiff)
theorem xfS (n:ℕ) (x:ℝ) :
    xaA n x=x^n*xaK x:=rfl
theorem xdD (n:ℕ) (x:ℝ) (hx:x≤1/4∨17/4 < x) :
    xaA n x=0:=by rw [xfS,xhK hx,mul_zero]
theorem xdA (w:𝓢(ℝ,ℝ)) :
    ∃ M D:ℝ,0≤M∧0≤D∧(∀ x,|w x| ≤ M)∧
      (∀ x,|deriv w x| ≤ D)∧Continuous (deriv w):=by
  refine ⟨SchwartzMap.seminorm ℝ 0 0 w,
    SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.derivCLM ℝ ℝ w),
    apply_nonneg _ _,apply_nonneg _ _,?_,?_,?_⟩
  · intro x
    simpa only [Real.norm_eq_abs] using SchwartzMap.norm_le_seminorm ℝ w x
  · intro x
    simpa only [Real.norm_eq_abs,SchwartzMap.derivCLM_apply] using
      SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.derivCLM ℝ ℝ w) x
  · exact (SchwartzMap.derivCLM ℝ ℝ w).continuous
theorem xhN (P:MvPolynomial (Fin 4) ℝ) (x y z s:ℝ) :
    MvPolynomial.eval ![x,y,z,s] P*xaK x*xaK y*xaK z =
      ∑ d∈P.support,(P.coeff d*s^(d 3))*
        xaA (d 0) x*xaA (d 1) y*xaA (d 2) z:=by
  rw [MvPolynomial.eval_eq']
  simp only [sum_mul]
  apply sum_congr rfl
  intro d _
  simp only [xfS]
  simp [Fin.prod_univ_succ]
  ring
end
section
open Finset Filter
open scoped Topology SchwartzMap
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
theorem schwartz_arithmetic_feature_comparison [hGiven:Fact LocalBounds]
    {a b l u t η R:ℝ} (ha:0 < a) (hab:a≤b) (hl:0 < l) (hlu:l≤u)
    (ht:0 < t) (hη:0 < η) (hR:0≤R)
    (w₁ w₂ w:𝓢(ℝ,ℝ))
    (ek : ∀ x,x≤a∨b < x→ w₁ x=0)
    (el : ∀ x,x≤a∨b < x→ w₂ x=0)
    (em : ∀ x,x≤l∨u < x→ w x=0) :
    ∃ c:ℕ→ℝ,c 0=xaN (1/2)∧0 < c 0∧
      ∃ H:ℕ,∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
      ∀ δ:ℝ,0 < δ→∃ m:ℕ,0 < m∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→
      (B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      ∀ r:ℤ→ℝ,(∀ k∈S,|r k| ≤ R)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      let d:=fun k:ℤ => r k*xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)
      let K:=xcC m B t (Real.log a) (Real.log b) S
        (xcO m B t (T/j) d w₁ w₂ w)
      T*|xdm B j a b l u T t S r g h w₁ w₂ w-
        (singularSeries j/(j:ℝ))*
          (∑ x,∑ y,xag (xaa B) x*xag (xaa B) y*
            g x*h y*xdi m B K x y)| ≤
        ε B+δ*(T/j)*singularSeries j:=by
  have hcut:=hGiven.out
  unfold LocalBounds at hcut
  rw [feature.choose_spec,grid.choose_spec,leading.choose_spec,series.choose_spec] at hcut
  exact hcut a b l u t η R ha hab hl hlu ht hη hR w₁ w₂ w ek el em
end
section
open Finset
noncomputable def xat (B j:ℕ) (a b l u T t:ℝ)
    (S:Finset ℤ) (W:ℤ→ℝ→ℝ→ℝ→ℝ)
    (g h:(xaa B→ Bool)→ℝ):ℝ:=
  B*∑ k∈S,
    ∑ c∈ Ioc ⌊l*(Real.exp ((k:ℝ)*t)/T)⌋₊ ⌊u*(Real.exp ((k:ℝ)*t)/T)⌋₊,
    ∑ n₂∈ Ioc ⌊a*Real.exp ((k:ℝ)*t)⌋₊ ⌊b*Real.exp ((k:ℝ)*t)⌋₊,
    ∑ n₁∈ Ioc ⌊a*Real.exp ((k:ℝ)*t)⌋₊ ⌊b*Real.exp ((k:ℝ)*t)⌋₊,
      if n₁=n₂+j*c then
        xah (xaa B) (xad (xaa B) g) n₁*
        xah (xaa B) (xad (xaa B) h) n₂*
        xaD B c*
        W k (n₁/Real.exp ((k:ℝ)*t)) (n₂/Real.exp ((k:ℝ)*t))
          (c/(Real.exp ((k:ℝ)*t)/T))
      else 0
theorem xfq (B j:ℕ) (a b l u T t:ℝ)
    (S:Finset ℤ) (r:ℤ→ℝ) (w₁ w₂ w₃:ℝ→ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    xat B j a b l u T t S
      (fun k x y z => r k*w₁ x*w₂ y*w₃ z) g h =
      xdm B j a b l u T t S r g h w₁ w₂ w₃:=by
  unfold xat xdm
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro n₂ _
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> ring
theorem xgK {ι:Type*} (I:Finset ι)
    (B j:ℕ) (a b l u T t:ℝ) (S:Finset ℤ)
    (W:ι→ℤ→ℝ→ℝ→ℝ→ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    xat B j a b l u T t S
      (fun k x y z => ∑ d∈I,W d k x y z) g h =
      ∑ d∈I,xat B j a b l u T t S (W d) g h:=by
  classical
  unfold xat
  simp only [mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n₂ _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> simp [mul_sum]
theorem xlE (P:MvPolynomial (Fin 4) ℝ)
    (s:ℤ→ℝ) (B j:ℕ) (a b l u T t:ℝ) (S:Finset ℤ)
    (g h:(xaa B→ Bool)→ℝ) :
    xat B j a b l u T t S
      (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*
        xaK x*xaK y*xaK z) g h =
      ∑ d∈P.support,xdm B j a b l u T t S
        (fun k => P.coeff d*(s k)^(d 3)) g h
        (xaA (d 0)) (xaA (d 1)) (xaA (d 2)):=by
  simp_rw [xhN]
  rw [xgK]
  apply sum_congr rfl
  intro d _
  exact xfq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
end
section
open Finset
theorem xeC (B j:ℕ) (a b l u T t:ℝ)
    (S:Finset ℤ) (W V:ℤ→ℝ→ℝ→ℝ→ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    xat B j a b l u T t S (fun k x y z => W k x y z-V k x y z) g h =
      xat B j a b l u T t S W g h-
        xat B j a b l u T t S V g h:=by
  unfold xat
  rw [← mul_sub,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro k _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro c _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₂ _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> ring
theorem xeB (B j:ℕ) (a b l u T t:ℝ)
    (S:Finset ℤ) (W:ℤ→ℝ→ℝ→ℝ→ℝ) (r:ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    xat B j a b l u T t S (fun k x y z => r*W k x y z) g h =
      r*xat B j a b l u T t S W g h:=by
  unfold xat
  simp only [mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro n₂ _
  apply sum_congr rfl
  intro n₁ _
  split_ifs <;> ring
theorem xeA (B j:ℕ) (a b l u T t:ℝ)
    (S:Finset ℤ) (W V:ℤ→ℝ→ℝ→ℝ→ℝ)
    (g h:(xaa B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1)
    (hWV : ∀ k∈S,∀ x y z,|W k x y z| ≤ V k x y z) :
    |xat B j a b l u T t S W g h| ≤
      xat B j a b l u T t S V (fun _ => 1) (fun _ => 1):=by
  have ah (f:(xaa B→ Bool)→ℝ) (hf : ∀ x,|f x| ≤ 1) (n:ℕ) :
      |xah (xaa B) (xad (xaa B) f) n| ≤
        xah (xaa B) (xad (xaa B) (fun _ => 1)) n:=by
    have eu:xad (xaa B) (fun _ => 1)=(fun _ => 1):=rfl
    rw [eu,xfI]
    exact xeO (xbA B) (fun _ _ => hf _) n
  have cb (n:ℕ) :
      0≤xah (xaa B) (xad (xaa B) (fun _ => 1)) n:=
    (abs_nonneg _).trans (ah (fun _ => 1) (by simp) n)
  unfold xat
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg B)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg B)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro k hk
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro c _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n₂ _
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro n₁ _
  split_ifs
  · simp only [abs_mul,abs_of_nonneg (xbB B c)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul (ah g hg n₁) (ah h hh n₂)
        (abs_nonneg _) (cb _)) (xbB B c))
      (hWV k hk _ _ _) (abs_nonneg _)
      (mul_nonneg (mul_nonneg (cb n₁) (cb n₂)) (xbB B c))
  · simp
end
section
open Finset
open scoped Topology
noncomputable def xaF (x y z:ℝ):ℝ:=
  xaK x*xaK y*xaK z
def xbY:Set (Fin 4→ℝ):=
  Set.Icc ![1/4,1/4,1/4,-3] ![17/4,17/4,17/4,3]
theorem xfR (x y z:ℝ):0≤xaF x y z:=by
  exact mul_nonneg (mul_nonneg xaK.nonneg xaK.nonneg)
    xaK.nonneg
theorem xps {x y z s:ℝ}
    (hx:x∈Set.Icc (1/4:ℝ) (17/4)) (hy:y∈Set.Icc (1/4:ℝ) (17/4))
    (hz:z∈Set.Icc (1/4:ℝ) (17/4)) (hs : |s| ≤ 3) :
    ![x,y,z,s]∈xbY:=by
  constructor
  · intro i
    fin_cases i
    · exact hx.1
    · exact hy.1
    · exact hz.1
    · exact (abs_le.mp hs).1
  · intro i
    fin_cases i
    · exact hx.2
    · exact hy.2
    · exact hz.2
    · exact (abs_le.mp hs).2
theorem xfQ {x:ℝ} (hx:x ∉ Set.Icc (1/4:ℝ) (17/4)) :
    xaK x=0:=by
  apply xhK
  by_cases h:x≤1/4
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge (fun h' => hx ⟨by linarith,h'⟩))
theorem xhS (F:(Fin 4→ℝ)→ℝ)
    (hF:ContinuousOn F xbY) {ε:ℝ} (hε:0 < ε) :
    ∃ P:MvPolynomial (Fin 4) ℝ,∀ s:ℝ,|s| ≤ 3→∀ x y z:ℝ,
      |F ![x,y,z,s]*xaF x y z-
        MvPolynomial.eval ![x,y,z,s] P*xaF x y z| ≤ ε*xaF x y z:=by
  let f:C(xbY,ℝ):=
⟨fun p => F p,continuousOn_iff_continuous_domRestrict.mp hF⟩
  obtain ⟨P,hP⟩ :=xkj xbY isCompact_Icc f hε
  refine ⟨P,?_⟩
  intro s hs x y z
  by_cases hx:x∈Set.Icc (1/4:ℝ) (17/4)
  · by_cases hy:y∈Set.Icc (1/4:ℝ) (17/4)
    · by_cases hz:z∈Set.Icc (1/4:ℝ) (17/4)
      · have hp:=(hP ⟨![x,y,z,s],xps hx hy hz hs⟩).le
        change |MvPolynomial.eval ![x,y,z,s] P-F ![x,y,z,s]| ≤ ε at hp
        rw [← sub_mul,abs_mul,abs_of_nonneg (xfR _ _ _),abs_sub_comm]
        exact mul_le_mul_of_nonneg_right hp (xfR _ _ _)
      · simp [xaF,xfQ hz]
    · simp [xaF,xfQ hy]
  · simp [xaF,xfQ hx]
theorem xoN (F:(Fin 4→ℝ)→ℝ)
    (hF:ContinuousOn F xbY) {ε:ℝ} (hε:0 < ε) :
    ∃ P:MvPolynomial (Fin 4) ℝ,∀ (B j:ℕ) (a b l u T t:ℝ) (S:Finset ℤ)
      (s:ℤ→ℝ),(∀ k∈S,|s k| ≤ 3)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      |xat B j a b l u T t S
          (fun k x y z => F ![x,y,z,s k]*xaF x y z) g h-
        xat B j a b l u T t S
          (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*xaF x y z) g h| ≤
        ε*xat B j a b l u T t S
          (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1):=by
  obtain ⟨P,hP⟩ :=xhS F hF hε
  refine ⟨P,?_⟩
  intro B j a b l u T t S s hs g h hg hh
  rw [← xeC,← xeB]
  exact xeA B j a b l u T t S _ _ g h hg hh
    (fun k hk x y z => hP (s k) (hs k hk) x y z)
end
section
open Finset
open scoped Topology
theorem xlF (P:MvPolynomial (Fin 4) ℝ)
    (s r:ℤ→ℝ) (B j:ℕ) (a b l u T t:ℝ) (S:Finset ℤ)
    (g h:(xaa B→ Bool)→ℝ) :
    xat B j a b l u T t S
      (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*
        xaK x*xaK y*xaK z)) g h =
      ∑ d∈P.support,xdm B j a b l u T t S
        (fun k => r k*(P.coeff d*(s k)^(d 3))) g h
        (xaA (d 0)) (xaA (d 1)) (xaA (d 2)):=by
  simp_rw [xhN,mul_sum]
  rw [xgK]
  apply sum_congr rfl
  intro d _
  have he (k:ℤ) (x y z:ℝ) :
      r k*(P.coeff d*(s k)^(d 3)*xaA (d 0) x*
        xaA (d 1) y*xaA (d 2) z) =
      (r k*(P.coeff d*(s k)^(d 3)))*xaA (d 0) x*
        xaA (d 1) y*xaA (d 2) z:=by ring
  simp_rw [he]
  exact xfq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
theorem xqa (F:(Fin 4→ℝ)→ℝ)
    (hF:ContinuousOn F xbY) {ε:ℝ} (hε:0 < ε) :
    ∃ P:MvPolynomial (Fin 4) ℝ,∀ (B j:ℕ) (a b l u T t:ℝ) (S:Finset ℤ)
      (s:ℤ→ℝ),(∀ k∈S,|s k| ≤ 3)→
      ∀ r:ℤ→ℝ,(∀ k∈S,|r k| ≤ 1)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      |xat B j a b l u T t S
          (fun k x y z => r k*(F ![x,y,z,s k]*xaF x y z)) g h-
        xat B j a b l u T t S
          (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*xaF x y z)) g h| ≤
        ε*xat B j a b l u T t S
          (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1):=by
  obtain ⟨P,hP⟩ :=xhS F hF hε
  refine ⟨P,?_⟩
  intro B j a b l u T t S s hs r hr g h hg hh
  rw [← xeC,← xeB]
  apply xeA B j a b l u T t S _ _ g h hg hh
  intro k hk x y z
  rw [← mul_sub,abs_mul]
  exact (mul_le_mul (hr k hk) (hP (s k) (hs k hk) x y z) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
end
section
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xeR (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4→₀ ℕ) (m B j:ℕ) (c:ℕ→ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s r:ℤ→ℝ) :
    (xaa B→ Bool)→(xaa B→ Bool)→ℝ:=
  xdi m B
    (xcC m B t (Real.log (1/4)) (Real.log (17/4)) S
      (xcO m B t (T/j)
        (fun k => (r k*(P.coeff d*(s k)^(d 3)))*
          xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B))
        (xaA (d 0)) (xaA (d 1)) (xaA (d 2))))
noncomputable def xcy (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B j:ℕ) (c:(Fin 4→₀ ℕ)→ℕ→ℝ)
    (H:(Fin 4→₀ ℕ)→ℕ) (T t:ℝ) (S:Finset ℤ) (s r:ℤ→ℝ)
    (x y:xaa B→ Bool):ℝ:=
  ∑ d∈P.support,xeR P d (m d) B j (c d) (H d) T t S s r x y
theorem xpO (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B j:ℕ) (c:(Fin 4→₀ ℕ)→ℕ→ℝ)
    (H:(Fin 4→₀ ℕ)→ℕ) (T t:ℝ) (S:Finset ℤ) (s r:ℤ→ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    (∑ x,∑ y,xag (xaa B) x*xag (xaa B) y*
      g x*h y*xcy P m B j c H T t S s r x y) =
    ∑ d∈P.support,∑ x,∑ y,
      xag (xaa B) x*xag (xaa B) y*
        g x*h y*xeR P d (m d) B j (c d) (H d) T t S s r x y:=by
  classical
  simp only [xcy,mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
theorem xpW [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H:(Fin 4→₀ ℕ)→ℕ,∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
      ∀ δ:ℝ,0 < δ→∃ m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→
      ∀ r:ℤ→ℝ,(∀ k∈S,|r k| ≤ 1)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xat B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*
          xaK x*xaK y*xaK z)) g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*
            g x*h y*xcy P m B j c H T t S s r x y)| ≤
        ε B+δ*(T/j)*singularSeries j:=by
  classical
  let R:=fun d:Fin 4→₀ ℕ => |P.coeff d| *(3:ℝ)^(d 3)
  have hex (d:Fin 4→₀ ℕ):=schwartz_arithmetic_feature_comparison
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤17/4)
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤17/4) ht hη
    (show 0≤R d by positivity) (xaA (d 0)) (xaA (d 1))
    (xaA (d 2)) (xdD _) (xdD _)
    (xdD _)
  choose c hc bl H e he aj using hex
  refine ⟨c,fun d =>⟨hc d,bl d⟩,H,fun B => ∑ d∈P.support,e d B,?_,?_⟩
  · simpa using tendsto_finsetSum P.support (fun d _ => he d)
  intro δ hδ
  let δ₀:=δ/((P.support.card:ℝ)+1)
  have bi:0 < δ₀:=div_pos hδ (by positivity)
  choose m hm hB using fun d => aj d δ₀ bi
  refine ⟨m,hm,?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hB d)] with B hB
  intro j _ Q hQ af hcut T hT hlag S hbox hlog s hs r hr g h hg hh
  let A:=fun d:Fin 4→₀ ℕ => xdm B j (1/4) (17/4) (1/4) (17/4)
    T t S (fun k => r k*(P.coeff d*(s k)^(d 3))) g h
    (xaA (d 0)) (xaA (d 1)) (xaA (d 2))
  let K:=fun d:Fin 4→₀ ℕ => ∑ x,∑ y,
    xag (xaa B) x*xag (xaa B) y*
      g x*h y*xeR P d (m d) B j (c d) (H d) T t S s r x y
  have ao : ∀ d∈P.support,
      T*|A d-(singularSeries j/(j:ℝ))*K d| ≤ e d B+δ₀*(T/j)*singularSeries j:=by
    intro d hd
    apply hB d hd j Q hQ af hcut T hT hlag S hbox hlog
      (fun k => r k*(P.coeff d*(s k)^(d 3))) _ g h hg hh
    intro k hk
    rw [abs_mul,abs_mul,abs_pow]
    have hp:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  rw [xlF,xpO,mul_sum,← sum_sub_distrib]
  calc
    _≤T*(∑ d∈P.support,|A d-(singularSeries j/(j:ℝ))*K d|):=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hT.le
    _ = ∑ d∈P.support,T*|A d-(singularSeries j/(j:ℝ))*K d|:=mul_sum _ _ _
    _ ≤ ∑ d∈P.support,(e d B+δ₀*(T/j)*singularSeries j):=sum_le_sum ao
    _=(∑ d∈P.support,e d B)+(P.support.card:ℝ)*δ₀*(T/j)*singularSeries j:=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _:=by
      have hcδ:(P.support.card:ℝ)*δ₀ ≤ δ:=by
        change (P.support.card:ℝ)*(δ/((P.support.card:ℝ)+1)) ≤ δ
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity:(0:ℝ) < (P.support.card:ℝ)+1)).mpr
        nlinarith
      have hSp:=(xcF hMP j).1
      have hm:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcδ (show 0≤T/(j:ℝ) by positivity)) hSp
      linarith
end
section
open Finset
theorem xlK {D R:Type*} [Fintype D] [Fintype R]
    (δ:ℝ) (K:D × R→ D × R→ℝ) {C:ℝ} (hδ:0 ≤ δ)
    (hrow : ∀ a,(∑ b,δ*|K a b|)≤C) (d e:D) :
    |xft δ K d e| ≤ δ*(Fintype.card R:ℝ)*C:=by
  have cA (r:R):(∑ s,δ*|K (d,r) (e,s)|)≤C:=by
    have hh:=single_le_sum (s:=univ) (f:=fun b:D => ∑ s,δ*|K (d,r) (b,s)|)
      (fun b _ => sum_nonneg (fun s _ => mul_nonneg hδ (abs_nonneg _))) (mem_univ e)
    exact hh.trans (by simpa only [Fintype.sum_prod_type] using hrow (d,r))
  calc
    _ = δ^2*|∑ r,∑ s,K (d,r) (e,s)|:=by
      rw [xft,abs_mul,abs_of_nonneg (sq_nonneg δ)]
    _ ≤ δ^2*(∑ r,∑ s,|K (d,r) (e,s)|):=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun r _ => abs_sum_le_sum_abs _ _))
    _ = δ*(∑ r,∑ s,δ*|K (d,r) (e,s)|):=by
      simp only [mul_sum]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      ring
    _ ≤ δ*(∑ _r:R,C):=mul_le_mul_of_nonneg_left (sum_le_sum (fun r _ => cA r)) hδ
    _ = _:=by simp only [sum_const,card_univ,nsmul_eq_mul]; ring
theorem xmK {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (K:Fin (xaz m B)→ Fin (xaz m B)→ℝ)
    {C:ℝ} (hrow : ∀ i,(∑ j,xay (xaz m B)*|K i j|)≤C)
    (d e:Fin m) : |xel m B K d e| ≤ xay m*C:=by
  have hr (a:Fin m × Fin (xcq m B)) :
      (∑ b,xay (xaz m B)*
        |K (xdc m B a) (xdc m B b)|)≤C:=by
    rw [(xdc m B).sum_comp
      (fun j => xay (xaz m B)*|K (xdc m B a) j|)]
    exact hrow _
  have hh:=xlK (xay (xaz m B))
    (fun a b => K (xdc m B a) (xdc m B b))
    (xcr (xef hm hB)).le hr d e
  simpa only [xel,Fintype.card_fin,xjP hm hB] using hh
theorem xmL {m B:ℕ} (hm:0 < m) (hB:0 < B)
    (K:Fin (xaz m B)→ Fin (xaz m B)→ℝ)
    {C:ℝ} (hC:0≤C)
    (hrow : ∀ i,(∑ j,xay (xaz m B)*|K i j|)≤C)
    (x y:xaa B→ Bool) :
    |xdi m B K x y| ≤ (m:ℝ)^2*C/xay m:=by
  have hμ:=xcr hm
  have bf (d e:Fin m) :
      |xel m B K d e*xcT m B d x*xcT m B e y| ≤
        C/xay m:=by
    rw [abs_mul,abs_mul,
      abs_of_nonneg (xdR hm d x).1,
      abs_of_nonneg (xdR hm e y).1]
    have hh:=mul_le_mul
      (mul_le_mul (xmK hm hB K hrow d e)
        (xdR hm d x).2 (xdR hm d x).1
        (mul_nonneg hμ.le hC))
      (xdR hm e y).2 (xdR hm e y).1
      (by positivity:0≤xay m*C*(1/xay m))
    exact hh.trans_eq (by field_simp)
  unfold xdi
  calc
    _ ≤ ∑ d:Fin m,∑ e:Fin m,
        |xel m B K d e*xcT m B d x*xcT m B e y|:=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _d:Fin m,∑ _e:Fin m,C/xay m:=
      sum_le_sum (fun d _ => sum_le_sum (fun e _ => bf d e))
    _ = _:=by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
end
section
open Finset
theorem xfs {m B:ℕ} (hm:0 < m) (hB:1≤B)
    {t β a b D M₁ M₂ M₀:ℝ} (ht:0 < t) (ha:0 < a) (hab:a≤b)
    (hD:0≤D) (aJ:0≤M₁) (aO:0≤M₂) (bB:0≤M₀)
    (S:Finset ℤ) (d:ℤ→ℝ) (w₁ w₂ w:ℝ→ℝ)
    (hd : ∀ k∈S,|d k| ≤ D)
    (aW : ∀ z,|w₁ z| ≤ M₁) (aX : ∀ z,|w₂ z| ≤ M₂) (hw : ∀ z,|w z| ≤ M₀)
    (x y:xaa B→ Bool) :
    |xdi m B
      (xcC m B t (Real.log a) (Real.log b) S
        (xcO m B t β d w₁ w₂ w)) x y| ≤
      (m:ℝ)^2*(2*((((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)))*
        (Real.log b-Real.log a+2))/xay m:=by
  have am:0 < B:=by omega
  have hBr:(0:ℝ) < B:=by exact_mod_cast am
  have hB1:(1:ℝ)≤B:=by exact_mod_cast hB
  have bH:=Real.log_le_log ha hab
  let M:=((1+Real.log b-Real.log a)/t+1)*(D*M₁*M₂*M₀)
  have dJ:0≤(1+Real.log b-Real.log a)/t+1:=
    add_nonneg (div_nonneg (by linarith) ht.le) zero_le_one
  have hM:0≤M:=mul_nonneg dJ (by positivity)
  have bg:0≤Real.log b-Real.log a+1:=by linarith
  have bz : 0≤Real.log b-Real.log a+2:=by linarith
  have ay:(B:ℝ)*xay (xaz m B)≤1:=
    (xff hm am).trans (by
      simpa using Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num : -(1/10:ℝ)≤0))
  obtain ⟨ds,aB⟩ :=xlG hm hB ht bH
    (by positivity:0≤D*M₁*M₂*M₀) S (xcO m B t β d w₁ w₂ w)
    (xla m B t β S d w₁ w₂ w hD aJ aO hd aW aX hw)
  have hr:=(xlp (xef hm am) _ hBr bg hM ay ds aB).1
  have hh:=xmL hm am
    (xcC m B t (Real.log a) (Real.log b) S
      (xcO m B t β d w₁ w₂ w)) (by positivity:0≤2*M*(Real.log b-Real.log a+2))
    (by intro i; convert! hr i using 1; ring) x y
  simpa only [M,sub_add_eq_add_sub,add_assoc] using hh
end
section
open Finset Filter
open scoped Topology
theorem xpP
    (hM:PI.xae)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4→₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ→ℝ) (hc:c 0=xaN (1/2))
    (H:ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0≤C∧∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k∈S,(9/10:ℝ)*B≤Real.log (Real.exp ((k:ℝ)*t)/T))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→
      ∀ r:ℤ→ℝ,(∀ k∈S,|r k| ≤ 1)→∀ x y,
        |xeR P d m B j c H T t S s r x y| ≤ C:=by
  obtain ⟨D,L,hD,_,hden⟩ :=xfg hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,_,bB,_,cm,_,_⟩ :=xdA (xaA (d 0))
  obtain ⟨M₁,_,aJ,_,aW,_,_⟩ :=xdA (xaA (d 1))
  obtain ⟨M₂,_,aO,_,aX,_,_⟩ :=xdA (xaA (d 2))
  let R:=|P.coeff d| *(3:ℝ)^(d 3)*D
  let C:=(m:ℝ)^2*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(R*M₀*M₁*M₂)))*
    (Real.log (17/4)-Real.log (1/4)+2))/xay m
  have hR:0≤R:=by positivity
  have bH:Real.log (1/4)≤Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hw:0≤1+Real.log (17/4)-Real.log (1/4):=by linarith
  have hw' : 0≤Real.log (17/4)-Real.log (1/4)+2:=by linarith
  have ay:=xcr hm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s hs r hr x y
  have bS : ∀ k∈S,|(r k*(P.coeff d*(s k)^(d 3)))*
      xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ R:=by
    intro k hk
    have aK : |xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ aK (abs_nonneg _) (by positivity)
    have hp:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) (d 3)) (abs_nonneg (P.coeff d))
    exact (mul_le_mul (hr k hk) hp (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) _)) zero_le_one).trans_eq (one_mul _)
  exact xfs hm hB ht (by norm_num) (by norm_num)
    hR bB aJ aO S _ _ _ _ bS cm aW aX x y
theorem xpN
    (hM:PI.xae)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4→₀ ℕ)→ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (hc : ∀ d,c d 0=xaN (1/2))
    (H:(Fin 4→₀ ℕ)→ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0≤C∧∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k∈S,(9/10:ℝ)*B≤Real.log (Real.exp ((k:ℝ)*t)/T))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→
      ∀ r:ℤ→ℝ,(∀ k∈S,|r k| ≤ 1)→∀ x y,
        |xcy P m B j c H T t S s r x y| ≤ C:=by
  choose C hC aa using fun d => xpP hM hMP P d (hm d) (c d) (hc d) (H d) ht
  refine ⟨∑ d∈P.support,C d,sum_nonneg (fun d _ => hC d),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => aa d)] with B hb
  intro j T S hlog s hs r hr x y
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d hd => hb d hd j T S hlog s hs r hr x y))
end
section
open Finset
theorem xlB (P:Finset ℕ):(∑ x,xag P x)=1:=
  xiI _
theorem xhb (B:ℕ)
    (K:(xaa B→ Bool)→(xaa B→ Bool)→ℝ)
    {C:ℝ} (hK : ∀ x y,|K x y| ≤ C) :
    |∑ x,∑ y,xag (xaa B) x*xag (xaa B) y*K x y| ≤ C:=by
  let μ:=xag (xaa B)
  have hμ : ∀ x,0 ≤ μ x:=xlA _ (xbA B)
  calc
    _ ≤ ∑ x,∑ y,μ x*μ y*|K x y|:=by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
      intro x _
      exact (abs_sum_le_sum_abs _ _).trans_eq (by
        apply sum_congr rfl
        intro y _
        rw [abs_mul,abs_of_nonneg (mul_nonneg (hμ x) (hμ y))])
    _ ≤ ∑ x,∑ y,μ x*μ y*C:=by
      apply sum_le_sum
      intro x _
      apply sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left (hK x y) (mul_nonneg (hμ x) (hμ y))
    _=C:=by
      simp only [mul_assoc,← mul_sum,← sum_mul,μ,xlB,one_mul]
end
section
open Finset Filter
open scoped Topology SchwartzMap
theorem xeP [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∃ C:ℝ,0≤C∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      T*xat B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1) ≤
        ε B+C*(T/j)*singularSeries j:=by
  let w:=xaA 0
  have hw (x:ℝ):w x=xaK x:=by simp [w,xfS]
  have hs : ∀ x,x≤1/4∨17/4 < x→ w x=0:=xdD 0
  obtain ⟨c,hc,_,H,ε,hε,aa⟩ :=schwartz_arithmetic_feature_comparison
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤17/4)
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤17/4)
    ht hη (by norm_num:(0:ℝ)≤1) w w w hs hs hs
  obtain ⟨m,hm,aj⟩ :=aa 1 (by norm_num)
  obtain ⟨D,L,hD,_,hden⟩ :=xfg hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  let K₀:=(m:ℝ)^2*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(D*1*1*1)))*
    (Real.log (17/4)-Real.log (1/4)+2))/xay m
  have bH:Real.log (1/4)≤Real.log (17/4):=
    Real.log_le_log (by norm_num) (by norm_num)
  have bg:0≤1+Real.log (17/4)-Real.log (1/4):=by linarith
  have bz : 0≤Real.log (17/4)-Real.log (1/4)+2:=by linarith
  have ay:=xcr hm
  have cn:0≤K₀:=by dsimp [K₀]; positivity
  refine ⟨1+K₀,by positivity,ε,hε,?_⟩
  filter_upwards [aj,hden,eventually_ge_atTop 1] with B hb hd hB
  intro j _ Q hQ af hcut T hT hlag S hbox hlog
  let d:=fun k:ℤ => xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)
  let K:=xcC m B t (Real.log (1/4)) (Real.log (17/4)) S
    (xcO m B t (T/j) d w w w)
  let E:=∑ x,∑ y,xag (xaa B) x*xag (xaa B) y*
    xdi m B K x y
  let A:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1)
  have hdb : ∀ k∈S,|d k| ≤ D:=by
    intro k hk
    apply hd.1
    apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
    nlinarith [(hlog k hk).1]
  have hwb (x:ℝ) : |w x| ≤ 1:=by
    rw [hw,abs_of_nonneg xaK.nonneg]
    exact xaK.le_one
  have hKb : ∀ x y,|xdi m B K x y| ≤ K₀:=by
    intro x y
    exact xfs hm hB ht (by norm_num) (by norm_num)
      hD (by norm_num) (by norm_num) (by norm_num) S d w w w hdb hwb hwb hwb x y
  have hE : |E| ≤ K₀:=xhb B _ hKb
  have he:=hb j Q hQ af hcut T hT hlag S hbox hlog
    (fun _ => 1) (by simp) (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  have hA:A=xdm B j (1/4) (17/4) (1/4) (17/4) T t S
      (fun _ => 1) (fun _ => 1) (fun _ => 1) w w w:=by
    calc
      A=xat B j (1/4) (17/4) (1/4) (17/4) T t S
          (fun _ x y z => 1*w x*w y*w z) (fun _ => 1) (fun _ => 1):=by
        dsimp only [A]
        congr 1
        funext k x y z
        simp [hw,xaF]
      _ = _:=xfq B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun _ => 1) w w w (fun _ => 1) (fun _ => 1)
  have he' : T*|A-(singularSeries j/(j:ℝ))*E| ≤ ε B+(T/j)*singularSeries j:=by
    simpa only [hA,d,K,E,mul_one,one_mul] using he
  have hSp:=(xcF hMP j).1
  have bd:0≤ singularSeries j/(j:ℝ):=div_nonneg hSp (Nat.cast_nonneg j)
  have hE' : (singularSeries j/(j:ℝ))*E≤(singularSeries j/(j:ℝ))*K₀:=
    mul_le_mul_of_nonneg_left ((le_abs_self E).trans hE) bd
  have dx:=le_abs_self (A-(singularSeries j/(j:ℝ))*E)
  have aQ:=mul_le_mul_of_nonneg_left dx hT.le
  have bW:=mul_le_mul_of_nonneg_left hE' hT.le
  change T*A ≤ _
  have hid:T*((singularSeries j/(j:ℝ))*K₀)=K₀*(T/j)*singularSeries j:=by ring
  rw [hid] at bW
  nlinarith
end
section
open Finset Filter
open scoped Topology
theorem xpZ [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    (F:(Fin 4→ℝ)→ℝ) (hF:ContinuousOn F xbY)
    {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∀ δ:ℝ,0 < δ→∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→
      ∀ r:ℤ→ℝ,(∀ k∈S,|r k| ≤ 1)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xat B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => r k*(F ![x,y,z,s k]*xaF x y z)) g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*
            g x*h y*xcy P m B j c H T t S s r x y)| ≤
        ε B+δ*(T/j)*singularSeries j∧
        ∀ x y,|xcy P m B j c H T t S s r x y| ≤ C₀:=by
  obtain ⟨C,hC,ε₀,aY,ah⟩ :=xeP hM hMP ht hη
  intro δ hδ
  let α:=δ/(2*(C+1))
  have hα:0 < α:=div_pos hδ (by positivity)
  obtain ⟨P,hP⟩ :=xqa F hF hα
  obtain ⟨c,hc,H,ε₁,bA,bs⟩ :=xpW
    hM hMP P ht hη
  obtain ⟨m,hm,aG⟩ :=bs (δ/2) (by positivity)
  obtain ⟨C₀,ak,bQ⟩ :=xpN hM hMP P m hm c
    (fun d => (hc d).1) H ht
  refine ⟨P,c,hc,H,m,hm,C₀,ak,fun B => α*ε₀ B+ε₁ B,?_,?_⟩
  · simpa using (aY.const_mul α).add bA
  filter_upwards [ah,aG,bQ] with B aT aG hkb
  intro j _ Q hQ af hcut T hT hlag S hbox hlog s hs r hr g h hg hh
  let A:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => r k*(F ![x,y,z,s k]*xaF x y z)) g h
  let Aₚ:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => r k*(MvPolynomial.eval ![x,y,z,s k] P*xaF x y z)) g h
  let V:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1)
  let K:=(singularSeries j/(j:ℝ))*(∑ x,∑ y,
    xag (xaa B) x*xag (xaa B) y*
      g x*h y*xcy P m B j c H T t S s r x y)
  have hap : |A-Aₚ| ≤ α*V:=hP B j _ _ _ _ T t S s hs r hr g h hg hh
  have hvol:T*V ≤ ε₀ B+C*(T/j)*singularSeries j:=
    aT j Q hQ af hcut T hT hlag S hbox hlog
  have hp:T*|Aₚ-K| ≤ ε₁ B+(δ/2)*(T/j)*singularSeries j:=by
    simpa only [Aₚ,K,xaF,mul_assoc] using
      aG j Q hQ af hcut T hT hlag S hbox hlog s hs r hr g h hg hh
  have bP:T*|A-Aₚ| ≤ α*(ε₀ B+C*(T/j)*singularSeries j):=by
    calc
      _≤T*(α*V):=mul_le_mul_of_nonneg_left hap hT.le
      _ = α*(T*V):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hvol hα.le
  have aP:α*C+δ/2 ≤ δ:=by
    have haC:α*C ≤ δ/2:=calc
      α*C ≤ α*(C+1):=mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = δ/2:=by dsimp [α]; field_simp
    linarith
  have hSp:=(xcF hMP j).1
  have cR:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right aP (show 0≤T/(j:ℝ) by positivity)) hSp
  constructor
  · change T*|A-K| ≤ _
    have htri:=mul_le_mul_of_nonneg_left (abs_sub_le A Aₚ K) hT.le
    nlinarith
  · exact hkb j T S (fun k hk => (hlog k hk).1) s hs r hr
end
section
open Finset Filter
open scoped Topology SchwartzMap
noncomputable def xeJ (P:MvPolynomial (Fin 4) ℝ)
    (d:Fin 4→₀ ℕ) (m B j:ℕ) (c:ℕ→ℝ) (H:ℕ)
    (T t:ℝ) (S:Finset ℤ) (s:ℤ→ℝ) :
    (xaa B→ Bool)→(xaa B→ Bool)→ℝ:=
  xdi m B
    (xcC m B t (Real.log (1/4)) (Real.log (17/4)) S
      (xcO m B t (T/j)
        (fun k => (P.coeff d*(s k)^(d 3))*
          xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B))
        (xaA (d 0)) (xaA (d 1)) (xaA (d 2))))
noncomputable def xct (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B j:ℕ) (c:(Fin 4→₀ ℕ)→ℕ→ℝ)
    (H:(Fin 4→₀ ℕ)→ℕ) (T t:ℝ) (S:Finset ℤ) (s:ℤ→ℝ)
    (x y:xaa B→ Bool):ℝ:=
  ∑ d∈P.support,xeJ P d (m d) B j (c d) (H d) T t S s x y
theorem xmD (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B j:ℕ) (c:(Fin 4→₀ ℕ)→ℕ→ℝ)
    (H:(Fin 4→₀ ℕ)→ℕ) (T t:ℝ) (S:Finset ℤ) (s:ℤ→ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    (∑ x,∑ y,xag (xaa B) x*xag (xaa B) y*
      g x*h y*xct P m B j c H T t S s x y) =
    ∑ d∈P.support,∑ x,∑ y,
      xag (xaa B) x*xag (xaa B) y*
        g x*h y*xeJ P d (m d) B j (c d) (H d) T t S s x y:=by
  classical
  simp only [xct,mul_sum]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  rw [sum_comm]
theorem xmF [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H:(Fin 4→₀ ℕ)→ℕ,∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
      ∀ δ:ℝ,0 < δ→∃ m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xat B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*
          xaK x*xaK y*xaK z) g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*
            g x*h y*xct P m B j c H T t S s x y)| ≤
        ε B+δ*(T/j)*singularSeries j:=by
  classical
  let R:=fun d:Fin 4→₀ ℕ => |P.coeff d| *(3:ℝ)^(d 3)
  have hex (d:Fin 4→₀ ℕ):=schwartz_arithmetic_feature_comparison
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤17/4)
    (by norm_num:(0:ℝ) < 1/4) (by norm_num:(1/4:ℝ)≤17/4) ht hη
    (show 0≤R d by positivity) (xaA (d 0)) (xaA (d 1))
    (xaA (d 2)) (xdD _) (xdD _)
    (xdD _)
  choose c hc bl H e he aj using hex
  refine ⟨c,fun d =>⟨hc d,bl d⟩,H,fun B => ∑ d∈P.support,e d B,?_,?_⟩
  · simpa using tendsto_finsetSum P.support (fun d _ => he d)
  intro δ hδ
  let δ₀:=δ/((P.support.card:ℝ)+1)
  have bi:0 < δ₀:=div_pos hδ (by positivity)
  choose m hm hB using fun d => aj d δ₀ bi
  refine ⟨m,hm,?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => hB d)] with B hB
  intro j _ Q hQ af hcut T hT hlag S hbox hlog s hs g h hg hh
  let A:=fun d:Fin 4→₀ ℕ => xdm B j (1/4) (17/4) (1/4) (17/4)
    T t S (fun k => P.coeff d*(s k)^(d 3)) g h
    (xaA (d 0)) (xaA (d 1)) (xaA (d 2))
  let K:=fun d:Fin 4→₀ ℕ => ∑ x,∑ y,
    xag (xaa B) x*xag (xaa B) y*
      g x*h y*xeJ P d (m d) B j (c d) (H d) T t S s x y
  have ao : ∀ d∈P.support,
      T*|A d-(singularSeries j/(j:ℝ))*K d| ≤ e d B+δ₀*(T/j)*singularSeries j:=by
    intro d hd
    apply hB d hd j Q hQ af hcut T hT hlag S hbox hlog
      (fun k => P.coeff d*(s k)^(d 3)) _ g h hg hh
    intro k hk
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) _) (abs_nonneg _)
  rw [xlE,xmD,mul_sum,← sum_sub_distrib]
  calc
    _≤T*(∑ d∈P.support,|A d-(singularSeries j/(j:ℝ))*K d|):=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hT.le
    _ = ∑ d∈P.support,T*|A d-(singularSeries j/(j:ℝ))*K d|:=mul_sum _ _ _
    _ ≤ ∑ d∈P.support,(e d B+δ₀*(T/j)*singularSeries j):=sum_le_sum ao
    _=(∑ d∈P.support,e d B)+(P.support.card:ℝ)*δ₀*(T/j)*singularSeries j:=by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _:=by
      have hcδ:(P.support.card:ℝ)*δ₀ ≤ δ:=by
        change (P.support.card:ℝ)*(δ/((P.support.card:ℝ)+1)) ≤ δ
        rw [← mul_div_assoc]
        apply (div_le_iff₀ (by positivity:(0:ℝ) < (P.support.card:ℝ)+1)).mpr
        nlinarith
      have hSp:=(xcF hMP j).1
      have hm:=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcδ (show 0≤T/(j:ℝ) by positivity)) hSp
      linarith
end
section
open Finset Filter
open scoped Topology
theorem xmE
    (hM:PI.xae)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (d:Fin 4→₀ ℕ)
    {m:ℕ} (hm:0 < m) (c:ℕ→ℝ) (hc:c 0=xaN (1/2))
    (H:ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0≤C∧∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k∈S,(9/10:ℝ)*B≤Real.log (Real.exp ((k:ℝ)*t)/T))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→∀ x y,
        |xeJ P d m B j c H T t S s x y| ≤ C:=by
  obtain ⟨D,L,hD,_,hden⟩ :=xfg hM hMP c hc
    (by norm_num:(0:ℝ) < 1/2) H
  obtain ⟨M₀,_,bB,_,cm,_,_⟩ :=xdA (xaA (d 0))
  obtain ⟨M₁,_,aJ,_,aW,_,_⟩ :=xdA (xaA (d 1))
  obtain ⟨M₂,_,aO,_,aX,_,_⟩ :=xdA (xaA (d 2))
  let R:=|P.coeff d| *(3:ℝ)^(d 3)*D
  let C:=(m:ℝ)^2*(2*((((1+Real.log (17/4)-Real.log (1/4))/t+1)*(R*M₀*M₁*M₂)))*
    (Real.log (17/4)-Real.log (1/4)+2))/xay m
  have hR:0≤R:=by positivity
  have bH:Real.log (1/4)≤Real.log (17/4):=Real.log_le_log (by norm_num) (by norm_num)
  have hw:0≤1+Real.log (17/4)-Real.log (1/4):=by linarith
  have hw' : 0≤Real.log (17/4)-Real.log (1/4)+2:=by linarith
  have ay:=xcr hm
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hden,eventually_ge_atTop 1] with B hd hB
  intro j T S hlog s hs x y
  have bS : ∀ k∈S,|(P.coeff d*(s k)^(d 3))*
      xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ R:=by
    intro k hk
    have aK : |xcd c H B (Real.log (Real.exp ((k:ℝ)*t)/T)/B)| ≤ D:=by
      apply hd.1
      apply (le_div_iff₀ (show (0:ℝ) < B by exact_mod_cast (Nat.zero_lt_of_lt hB))).mpr
      nlinarith [hlog k hk]
    rw [abs_mul,abs_mul,abs_pow]
    apply mul_le_mul _ aK (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hs k hk) _) (abs_nonneg _)
  exact xfs hm hB ht (by norm_num) (by norm_num)
    hR bB aJ aO S _ _ _ _ bS cm aW aX x y
theorem xmC
    (hM:PI.xae)
    (hMP:PI.xaM)
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4→₀ ℕ)→ℕ) (hm : ∀ d,0 < m d)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (hc : ∀ d,c d 0=xaN (1/2))
    (H:(Fin 4→₀ ℕ)→ℕ) {t:ℝ} (ht:0 < t) :
    ∃ C:ℝ,0≤C∧∀ᶠ B:ℕ in atTop,∀ (j:ℕ) (T:ℝ) (S:Finset ℤ),
      (∀ k∈S,(9/10:ℝ)*B≤Real.log (Real.exp ((k:ℝ)*t)/T))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→∀ x y,
        |xct P m B j c H T t S s x y| ≤ C:=by
  choose C hC aa using fun d => xmE hM hMP P d (hm d) (c d) (hc d) (H d) ht
  refine ⟨∑ d∈P.support,C d,sum_nonneg (fun d _ => hC d),?_⟩
  filter_upwards [(eventually_all_finset P.support).mpr (fun d _ => aa d)] with B hb
  intro j T S hlog s hs x y
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d hd => hb d hd j T S hlog s hs x y))
end
section
open Finset Filter
open scoped Topology
theorem xoM [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    (F:(Fin 4→ℝ)→ℝ) (hF:ContinuousOn F xbY)
    {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∀ δ:ℝ,0 < δ→∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xat B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => F ![x,y,z,s k]*xaF x y z) g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*
            g x*h y*xct P m B j c H T t S s x y)| ≤
        ε B+δ*(T/j)*singularSeries j∧
        ∀ x y,|xct P m B j c H T t S s x y| ≤ C₀:=by
  obtain ⟨C,hC,ε₀,aY,ah⟩ :=xeP hM hMP ht hη
  intro δ hδ
  let α:=δ/(2*(C+1))
  have hα:0 < α:=div_pos hδ (by positivity)
  obtain ⟨P,hP⟩ :=xoN F hF hα
  obtain ⟨c,hc,H,ε₁,bA,bs⟩ :=xmF
    hM hMP P ht hη
  obtain ⟨m,hm,aG⟩ :=bs (δ/2) (by positivity)
  obtain ⟨C₀,ak,bQ⟩ :=xmC hM hMP P m hm c
    (fun d => (hc d).1) H ht
  refine ⟨P,c,hc,H,m,hm,C₀,ak,fun B => α*ε₀ B+ε₁ B,?_,?_⟩
  · simpa using (aY.const_mul α).add bA
  filter_upwards [ah,aG,bQ] with B aT aG hkb
  intro j _ Q hQ af hcut T hT hlag S hbox hlog s hs g h hg hh
  let A:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => F ![x,y,z,s k]*xaF x y z) g h
  let Aₚ:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => MvPolynomial.eval ![x,y,z,s k] P*xaF x y z) g h
  let V:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1)
  let K:=(singularSeries j/(j:ℝ))*(∑ x,∑ y,
    xag (xaa B) x*xag (xaa B) y*
      g x*h y*xct P m B j c H T t S s x y)
  have hap : |A-Aₚ| ≤ α*V:=hP B j _ _ _ _ T t S s hs g h hg hh
  have hvol:T*V ≤ ε₀ B+C*(T/j)*singularSeries j:=
    aT j Q hQ af hcut T hT hlag S hbox hlog
  have hp:T*|Aₚ-K| ≤ ε₁ B+(δ/2)*(T/j)*singularSeries j:=by
    simpa only [Aₚ,K,xaF,mul_assoc] using
      aG j Q hQ af hcut T hT hlag S hbox hlog s hs g h hg hh
  have bP:T*|A-Aₚ| ≤ α*(ε₀ B+C*(T/j)*singularSeries j):=by
    calc
      _≤T*(α*V):=mul_le_mul_of_nonneg_left hap hT.le
      _ = α*(T*V):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hvol hα.le
  have aP:α*C+δ/2 ≤ δ:=by
    have haC:α*C ≤ δ/2:=calc
      α*C ≤ α*(C+1):=mul_le_mul_of_nonneg_left (by linarith) hα.le
      _ = δ/2:=by dsimp [α]; field_simp
    linarith
  have hSp:=(xcF hMP j).1
  have cR:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right aP (show 0≤T/(j:ℝ) by positivity)) hSp
  constructor
  · change T*|A-K| ≤ _
    have htri:=mul_le_mul_of_nonneg_left (abs_sub_le A Aₚ K) hT.le
    nlinarith
  · exact hkb j T S (fun k hk => (hlog k hk).1) s hs
end
section
open Finset
open scoped SchwartzMap
noncomputable def xby (x:ℝ):ℝ:=
  Real.smoothTransition (2-x)-Real.smoothTransition (2-2*x)
theorem xek {x:ℝ} (hx:x≤1/2∨2 < x) :
    xby x=0:=by
  unfold xby
  rcases hx with h | h
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith),sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith),sub_self]
theorem xgy (x:ℝ) :
    0≤xby x∧xby x≤1:=by
  by_cases hx:x≤1/2
  · rw [xek (Or.inl hx)]
    norm_num
  · have hx0:0≤x:=by linarith
    unfold xby
    have hm:=Real.smoothTransition.monotone (show 2-2*x≤2-x by linarith)
    have h0:=Real.smoothTransition.nonneg (2-2*x)
    have h1:=Real.smoothTransition.le_one (2-x)
    constructor <;> linarith
theorem xgz:ContDiff ℝ (⊤ : ℕ∞) xby:=by
  exact (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)).sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
theorem xkV (z:ℝ) (k:ℕ) :
    xby (z/(2:ℝ)^(k+1)) =
      Real.smoothTransition (2-z/(2:ℝ)^(k+1))-
        Real.smoothTransition (2-z/(2:ℝ)^k):=by
  unfold xby
  have he:2*(z/(2:ℝ)^(k+1))=z/(2:ℝ)^k:=by rw [pow_succ]; field_simp
  rw [he]
theorem xkW {L U:ℕ} (hLU:L≤U) (z:ℝ)
    (hlo:2≤z/(2:ℝ)^L) (hhi:z/(2:ℝ)^U≤1) :
    (∑ k∈Ico L U,xby (z/(2:ℝ)^(k+1)))=1:=by
  simp_rw [xkV]
  rw [sum_Ico_sub (fun k => Real.smoothTransition (2-z/(2:ℝ)^k)) hLU]
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num
end
section
open scoped Topology
noncomputable def xbv (x y z:ℝ):ℝ:=
  xai (x/z)*xai (y/z)*xby z
noncomputable def xda (v:Fin 4→ℝ):ℝ:=
  xai (v 3)*xbv (v 0) (v 1) (v 2)
noncomputable def xbq (B:ℕ) (s x y z:ℝ):ℝ:=
  xai (s+Real.log z/B)*xbv x y z
theorem xih :
    ContinuousOn xda xbY:=by
  have hv (i:Fin 4):ContinuousOn (fun v:Fin 4→ℝ => v i) xbY:=
    (continuous_apply i).continuousOn
  have hz : ∀ v∈xbY,v 2 ≠ 0:=by
    intro v hv
    have hh:(1/4:ℝ)≤v 2:=hv.1 2
    linarith
  exact (xai.continuous.comp_continuousOn (hv 3)).mul
    (((xai.continuous.comp_continuousOn ((hv 0).div (hv 2) hz)).mul
      (xai.continuous.comp_continuousOn ((hv 1).div (hv 2) hz))).mul
      (xgz.continuous.comp_continuousOn (hv 2)))
theorem xgb (x y z:ℝ) :
    0≤xbv x y z∧xbv x y z≤1:=by
  obtain ⟨ha,ha'⟩ :=xcZ (x/z)
  obtain ⟨hb,hb'⟩ :=xcZ (y/z)
  obtain ⟨hc,hc'⟩ :=xgy z
  exact ⟨mul_nonneg (mul_nonneg ha hb) hc,
    (mul_le_mul (mul_le_mul ha' hb' hb zero_le_one) hc' hc (by norm_num)).trans_eq (by ring)⟩
theorem xgc {x y z:ℝ}
    (h:xbv x y z ≠ 0):x∈Set.Icc (1/2:ℝ) 4∧y∈Set.Icc (1/2:ℝ) 4∧
      z∈Set.Icc (1/2:ℝ) 2:=by
  have ae:xai (x/z)*xai (y/z) ≠ 0:=
    left_ne_zero_of_mul h
  have hx:=xdG (left_ne_zero_of_mul ae)
  have hy:=xdG (right_ne_zero_of_mul ae)
  have hz:xby z ≠ 0:=right_ne_zero_of_mul h
  have hzlo:(1/2:ℝ) < z:=by
    by_contra hn
    exact hz (xek (Or.inl (le_of_not_gt hn)))
  have hzhi:z≤2:=by
    by_contra hn
    exact hz (xek (Or.inr (lt_of_not_ge hn)))
  have bh:0 < z:=by linarith
  have hxb:x∈Set.Icc (1/2:ℝ) 4:=by
    constructor
    · have he:=(lt_div_iff₀ bh).mp hx.1
      nlinarith
    · have he:=(div_lt_iff₀ bh).mp hx.2
      nlinarith
  have hyb:y∈Set.Icc (1/2:ℝ) 4:=by
    constructor
    · have he:=(lt_div_iff₀ bh).mp hy.1
      nlinarith
    · have he:=(div_lt_iff₀ bh).mp hy.2
      nlinarith
  exact ⟨hxb,hyb,⟨hzlo.le,hzhi⟩⟩
theorem xeX {x y z:ℝ}
    (h:xbv x y z ≠ 0):xaF x y z=1:=by
  obtain ⟨hx,hy,hz⟩ :=xgc h
  rw [xaF,xfP hx,xfP hy,
    xfP ⟨hz.1,hz.2.trans (by norm_num)⟩]
  norm_num
theorem xii (s x y z:ℝ) :
    xda ![x,y,z,s]*xaF x y z =
      xda ![x,y,z,s]:=by
  by_cases h:xbv x y z=0
  · simp [xda,h]
  · rw [xeX h,mul_one]
theorem xic :
    ∃ D:ℝ,0≤D∧∀ x y:ℝ,|xai y-xai x| ≤ D*|y-x|:=by
  let w:=xia.toSchwartzMap xib
  obtain ⟨_,D,_,hD,_,hd,_⟩ :=xdA w
  refine ⟨D,hD,?_⟩
  intro x y
  have he:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=(w:ℝ→ℝ)) (f':=deriv w) (s:=Set.univ)
    (fun x _ => (w.hasDerivAt x).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hd x)
    convex_univ (Set.mem_univ x) (Set.mem_univ y)
  have heq (z:ℝ):w z=xai z:=rfl
  rw [heq,heq] at he
  simpa only [Real.norm_eq_abs] using he
theorem xfZ :
    ∃ C:ℝ,0≤C∧∀ B:ℕ,0 < B→∀ s x y z:ℝ,
      |xbq B s x y z-xda ![x,y,z,s]| ≤
        (C/B)*xaF x y z:=by
  obtain ⟨D,hD,hlip⟩ :=xic
  have aS:0≤Real.log 2:=Real.log_nonneg (by norm_num)
  refine ⟨D*Real.log 2,mul_nonneg hD aS,?_⟩
  intro B hB s x y z
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB
  change |xai (s+Real.log z/B)*xbv x y z-
    xai s*xbv x y z| ≤ _
  by_cases h:xbv x y z=0
  · simp only [h,mul_zero,sub_self,abs_zero]
    exact mul_nonneg (div_nonneg (mul_nonneg hD aS) hBr.le) (xfR _ _ _)
  · have hcut:=xeX h
    have hz:xby z ≠ 0:=right_ne_zero_of_mul h
    have hzlo:(1/2:ℝ) < z:=by
      by_contra hn
      exact hz (xek (Or.inl (le_of_not_gt hn)))
    have hzhi:z≤2:=by
      by_contra hn
      exact hz (xek (Or.inr (lt_of_not_ge hn)))
    have bh:0 < z:=by linarith
    have hlog : |Real.log z| ≤ Real.log 2:=by
      rw [abs_le]
      constructor
      · have hh:=Real.log_le_log (by norm_num:(0:ℝ) < 1/2) hzlo.le
        rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,zero_sub] at hh
        exact hh
      · exact Real.log_le_log bh hzhi
    have aQ:=hlip s (s+Real.log z/B)
    rw [add_sub_cancel_left,abs_div,abs_of_pos hBr] at aQ
    have br : |xai (s+Real.log z/B)-xai s| ≤ D*Real.log 2/B:=by
      exact aQ.trans (by apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hBr.le) hD).trans_eq; ring)
    have hp:=xgb x y z
    rw [← sub_mul,abs_mul,abs_of_nonneg hp.1,hcut,mul_one]
    exact (mul_le_mul br hp.2 hp.1 (by positivity)).trans_eq (mul_one _)
end
section
open scoped Topology
noncomputable def xej (δ:ℝ) (v:Fin 4→ℝ):ℝ:=
  xbv (v 0) (v 1) (v 2)*xaV δ (v 3) (v 1/v 2)
noncomputable def xei (B:ℕ) (δ s σ x y z:ℝ):ℝ:=
  xbq B s x y z*xaV δ σ (y/z)
theorem xkx {δ:ℝ} (hδ:0 < δ) :
    ContinuousOn (xej δ) xbY:=by
  have hv (i:Fin 4):ContinuousOn (fun v:Fin 4→ℝ => v i) xbY:=
    (continuous_apply i).continuousOn
  have hz : ∀ v∈xbY,v 2 ≠ 0:=by
    intro v hv
    have hh:(1/4:ℝ)≤v 2:=hv.1 2
    linarith
  have hp:=((xai.continuous.comp_continuousOn ((hv 0).div (hv 2) hz)).mul
    (xai.continuous.comp_continuousOn ((hv 1).div (hv 2) hz))).mul
    (xgz.continuous.comp_continuousOn (hv 2))
  exact hp.mul ((xkt hδ).comp_continuousOn
    ((hv 3).prodMk ((hv 1).div (hv 2) hz)))
theorem xky (δ σ x y z:ℝ) :
    xej δ ![x,y,z,σ]*xaF x y z =
      xbv x y z*xaV δ σ (y/z):=by
  change (xbv x y z*xaV δ σ (y/z))*xaF x y z = _
  by_cases h:xbv x y z=0
  · simp only [h,zero_mul]
  · rw [xeX h,mul_one]
theorem xkn {δ:ℝ} (hδ:0 < δ) :
    ∃ C:ℝ,0≤C∧∀ B:ℕ,0 < B→∀ s σ x y z:ℝ,
      |xei B δ s σ x y z-
        xai s*(xej δ ![x,y,z,σ]*xaF x y z)| ≤
        (C/B)*xaF x y z:=by
  obtain ⟨C,hC,bq⟩ :=xfZ
  refine ⟨C,hC,?_⟩
  intro B hB s σ x y z
  rw [xky]
  change |xbq B s x y z*xaV δ σ (y/z)-
    xai s*(xbv x y z*xaV δ σ (y/z))| ≤ _
  have he:xbq B s x y z*xaV δ σ (y/z)-
      xai s*(xbv x y z*xaV δ σ (y/z)) =
      (xbq B s x y z-xda ![x,y,z,s])*
        xaV δ σ (y/z):=by
        change _=(xbq B s x y z-xai s*xbv x y z)*_
        ring
  rw [he,abs_mul,abs_of_nonneg (xfj hδ σ (y/z)).1]
  exact (mul_le_mul_of_nonneg_left (xfj hδ σ (y/z)).2 (abs_nonneg _)).trans
    (by simpa only [mul_one] using bq B hB s x y z)
end
section
open Finset Filter
open scoped Topology
theorem xkB [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    {t η δ:ℝ} (ht:0 < t) (hη:0 < η) (hδ:0 < δ) :
    ∀ ζ:ℝ,0 < ζ→∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      ∀ s σ:ℤ→ℝ,(∀ k∈S,|σ k| ≤ 3)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xat B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => xei B δ (s k) (σ k) x y z) g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*
            g x*h y*xcy P m B j c H T t S σ (fun k => xai (s k)) x y)| ≤
        ε B+ζ*(T/j)*singularSeries j∧
        ∀ x y,|xcy P m B j c H T t S σ (fun k => xai (s k)) x y| ≤ C₀:=by
  obtain ⟨C,hC,bq⟩ :=xkn hδ
  obtain ⟨D,hD,ε₀,aY,ah⟩ :=xeP hM hMP ht hη
  have bv:Tendsto (fun B:ℕ => C/(B:ℝ)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  intro ζ hζ
  obtain ⟨P,c,hc,H,m,hm,C₀,ak,e,he,aj⟩ :=xpZ
    hM hMP (xej δ) (xkx hδ) ht hη
    (ζ/2) (by positivity)
  have aP : ∀ᶠ B:ℕ in atTop,(C/(B:ℝ))*D ≤ ζ/2:=
    (bv.mul_const D).eventually_le_const (by simpa using half_pos hζ)
  refine ⟨P,c,hc,H,m,hm,C₀,ak,fun B => e B+(C/(B:ℝ))*ε₀ B,?_,?_⟩
  · simpa using he.add (bv.mul aY)
  filter_upwards [aj,ah,aP,eventually_gt_atTop 0] with B hb aT hbud hB
  intro j _ Q hQ af hcut T hT hlag S hbox hlog s σ hσ g h hg hh
  obtain ⟨az,aa⟩ :=hb j Q hQ af hcut T hT hlag S hbox hlog σ hσ
    (fun k => xai (s k)) (fun k _ => by
      rw [abs_of_nonneg (xcZ (s k)).1]
      exact (xcZ (s k)).2) g h hg hh
  refine ⟨?_,aa⟩
  let A:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => xei B δ (s k) (σ k) x y z) g h
  let A₀:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => xai (s k)*(xej δ ![x,y,z,σ k]*xaF x y z)) g h
  let V:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1)
  let K:=(singularSeries j/(j:ℝ))*(∑ x,∑ y,
    xag (xaa B) x*xag (xaa B) y*g x*h y*
      xcy P m B j c H T t S σ (fun k => xai (s k)) x y)
  have aQ : |A-A₀| ≤ (C/(B:ℝ))*V:=by
    change |xat B j (1/4) (17/4) (1/4) (17/4) T t S _ g h-
      xat B j (1/4) (17/4) (1/4) (17/4) T t S _ g h| ≤ _
    rw [← xeC,← xeB]
    apply xeA _ _ _ _ _ _ _ _ _ _ _ g h hg hh
    intro k _ x y z
    exact bq B hB (s k) (σ k) x y z
  have hV:T*V ≤ ε₀ B+D*(T/j)*singularSeries j:=
    aT j Q hQ af hcut T hT hlag S hbox hlog
  have dg : T*|A-A₀| ≤ (C/(B:ℝ))*(ε₀ B+D*(T/j)*singularSeries j):=by
    calc
      _≤T*((C/(B:ℝ))*V):=mul_le_mul_of_nonneg_left aQ hT.le
      _=(C/(B:ℝ))*(T*V):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hV (div_nonneg hC (Nat.cast_nonneg B))
  have hSp:=(xcF hMP j).1
  have cQ:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbud (show 0≤T/(j:ℝ) by positivity)) hSp
  have da : T*|A₀-K| ≤ e B+(ζ/2)*(T/j)*singularSeries j:=az
  change T*|A-K| ≤ _
  have htri:=mul_le_mul_of_nonneg_left (abs_sub_le A A₀ K) hT.le
  nlinarith
end
section
open Finset
noncomputable def xaw (L U:ℕ):Finset ℤ:=
  (Ico L U).image (fun k => ((k+1:ℕ):ℤ))
theorem xfk (k:ℕ):Real.exp ((k:ℝ)*Real.log 2)=(2:ℝ)^k:=by
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ) < 2)]
theorem xfr {L U:ℕ} (hLU:L≤U) (z:ℝ)
    (hlo:2≤z/(2:ℝ)^L) (hhi:z/(2:ℝ)^U≤1) :
    (∑ k∈xaw L U,xby (z/Real.exp ((k:ℝ)*Real.log 2)))=1:=by
  classical
  rw [xaw,sum_image]
  · simpa only [Int.cast_natCast,xfk] using xkW hLU z hlo hhi
  · intro a _ b _ h
    exact Nat.add_right_cancel (Int.ofNat_inj.mp h)
theorem xhZ (B:ℕ) {T N c:ℝ}
    (hT:0 < T) (hN:0 < N) (hc:0 < c) (a b:ℝ) :
    xbq B (Real.log (N/T)/B) (a/N) (b/N) (c/(N/T)) =
      xai (Real.log c/B)*xai (a/(T*c))*
        xai (b/(T*c))*xby (c/(N/T)):=by
  have hX:=div_pos hN hT
  have hlog:Real.log (N/T)/B+Real.log (c/(N/T))/B=Real.log c/B:=by
    rw [Real.log_div hc.ne' hX.ne']
    ring
  have ha:(a/N)/(c/(N/T))=a/(T*c):=by field_simp
  have hb:(b/N)/(c/(N/T))=b/(T*c):=by field_simp
  simp only [xbq,xbv,hlog,ha,hb]
  ring
end
section
open Finset
theorem xfp {α β:Type*} [DecidableEq α] [DecidableEq β]
    {A A' : Finset α} {C C' : Finset β} (hA:A ⊆ A') (hC:C ⊆ C')
    (f:β→α→α→ℝ)
    (aB : ∀ c b a,f c b a ≠ 0→ c∈C∧b∈A∧a∈A) :
    (∑ c∈C,∑ b∈A,∑ a∈A,f c b a) =
      ∑ c∈C',∑ b∈A',∑ a∈A',f c b a:=by
  calc
    _ = ∑ c∈C,∑ b∈A,∑ a∈A',f c b a:=by
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro b _
      apply sum_subset hA
      intro a _ ha
      by_contra h
      exact ha (aB c b a h).2.2
    _ = ∑ c∈C,∑ b∈A',∑ a∈A',f c b a:=by
      apply sum_congr rfl
      intro c _
      apply sum_subset hA
      intro b _ hb
      apply sum_eq_zero
      intro a _
      by_contra h
      exact hb (aB c b a h).2.1
    _ = _:=by
      apply sum_subset hC
      intro c _ hc
      apply sum_eq_zero
      intro b _
      apply sum_eq_zero
      intro a _
      by_contra h
      exact hc (aB c b a h).1
end
section
open Finset
theorem xfy {n:ℕ} {N:ℝ} (hN:0 < N)
    (hn:(n:ℝ)/N∈Set.Icc (1/2:ℝ) 4) :
    n∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊:=by
  have hlo:=(le_div_iff₀ hN).mp hn.1
  have hhi:=(div_le_iff₀ hN).mp hn.2
  apply mem_Ioc.mpr
  constructor
  · apply (Nat.floor_lt (show 0≤(1/4:ℝ)*N by positivity)).mpr
    nlinarith
  · apply (Nat.le_floor_iff (show 0≤(17/4:ℝ)*N by positivity)).mpr
    nlinarith
theorem xhY (B:ℕ) {T N:ℝ}
    (hT:0 < T) (hN:0 < N) (s:ℝ) (a b c:ℕ)
    (hw:xbq B s (a/N) (b/N) (c/(N/T)) ≠ 0) :
    c∈ Ioc ⌊(1/4:ℝ)*(N/T)⌋₊ ⌊(17/4:ℝ)*(N/T)⌋₊∧
    a∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊∧
    b∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊:=by
  obtain ⟨ha,hb,hc⟩ :=xgc (right_ne_zero_of_mul hw)
  exact ⟨xfy (div_pos hN hT) ⟨hc.1,hc.2.trans (by norm_num)⟩,
    xfy hN ha,xfy hN hb⟩
noncomputable def xbu (B j:ℕ) (T:ℝ)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ):ℝ:=
  if a=b+j*c then
    xah (xaa B) (xad (xaa B) g) a*
    xah (xaa B) (xad (xaa B) h) b*
    xaD B c*
    (xai (Real.log c/B)*xai (a/(T*c))*xai (b/(T*c)))
  else 0
noncomputable def xbO (B j:ℕ) (T N:ℝ)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ):ℝ:=
  if a=b+j*c then
    xah (xaa B) (xad (xaa B) g) a*
    xah (xaa B) (xad (xaa B) h) b*
    xaD B c*
    xbq B (Real.log (N/T)/B) (a/N) (b/N) (c/(N/T))
  else 0
theorem xeU (B j:ℕ) {T N:ℝ} (hT:0 < T) (hN:0 < N)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ)
    (hf:xbO B j T N g h c b a ≠ 0) :
    c∈ Ioc ⌊(1/4:ℝ)*(N/T)⌋₊ ⌊(17/4:ℝ)*(N/T)⌋₊∧
    b∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊∧
    a∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊:=by
  have hw:xbq B (Real.log (N/T)/B) (a/N) (b/N) (c/(N/T)) ≠ 0:=by
    intro hz
    apply hf
    simp only [xbO,hz,mul_zero,ite_self]
  obtain ⟨hc,ha,hb⟩ :=xhY B hT hN _ a b c hw
  exact ⟨hc,hb,ha⟩
theorem xeT (B j:ℕ) {T N:ℝ} (hT:0 < T) (hN:0 < N)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ) :
    xbO B j T N g h c b a =
      xbu B j T g h c b a*xby (c/(N/T)):=by
  by_cases hc:c=0
  · simp [xbO,xbu,hc,xaD]
  · have bl:(0:ℝ) < c:=by exact_mod_cast Nat.pos_of_ne_zero hc
    unfold xbO xbu
    rw [xhZ B hT hN bl]
    split_ifs <;> ring
theorem xeS {B:ℕ} (hB:0 < B) (j:ℕ) (T:ℝ)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ)
    (hf:xbu B j T g h c b a ≠ 0) :
    (B:ℝ)≤Real.log c∧Real.log c≤2*B:=by
  have hne:xai (Real.log c/B) ≠ 0:=by
    intro hz
    apply hf
    simp [xbu,hz]
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB
  have hh:=xdG hne
  have hlo:=(lt_div_iff₀ hBr).mp hh.1
  have hhi:=(div_lt_iff₀ hBr).mp hh.2
  constructor <;> nlinarith
end
section
open Finset
noncomputable def xau (B:ℕ) (T:ℝ):ℕ:=
  ⌊((B:ℝ)+Real.log T)/Real.log 2⌋₊-1
noncomputable def xal (B:ℕ) (T:ℝ):ℕ:=
  ⌈(2*(B:ℝ)+Real.log T)/Real.log 2⌉₊+1
theorem xdM {B:ℕ} (hB:30≤B) {T:ℝ} (hT:1≤T)
    (ar:Real.log T≤(B:ℝ)/10) :
    xau B T≤xal B T∧
    (∀ k∈xaw (xau B T) (xal B T),
      (k:ℝ)*Real.log 2∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B)∧
      Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))∧
    (∀ c:ℝ,0 < c→(B:ℝ)≤Real.log c→ Real.log c≤2*B→
      2≤(c*T)/(2:ℝ)^(xau B T)∧
      (c*T)/(2:ℝ)^(xal B T)≤1):=by
  have hBr:(30:ℝ)≤B:=by exact_mod_cast hB
  have av:0 < T:=lt_of_lt_of_le zero_lt_one hT
  have hlT:0≤Real.log T:=Real.log_nonneg hT
  have hl2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hl2' : Real.log 2 < 1:=by
    simpa only [show (2:ℝ)-1=1 by norm_num] using Real.log_lt_sub_one_of_pos (by norm_num:(0:ℝ) < 2) (by norm_num:(2:ℝ) ≠ 1)
  let v:=((B:ℝ)+Real.log T)/Real.log 2
  let w:=(2*(B:ℝ)+Real.log T)/Real.log 2
  have hv:(1:ℝ)≤v:=by
    apply (le_div_iff₀ hl2).mpr
    nlinarith
  have hw:0≤w:=by dsimp [w]; positivity
  have hvw:v≤w:=by dsimp [v,w]; gcongr; linarith
  have hf1:1 ≤ ⌊v⌋₊:=(Nat.le_floor_iff (by linarith:0≤v)).mpr (by simpa only [Nat.cast_one] using hv)
  have hL:xau B T+1 = ⌊v⌋₊:=Nat.sub_add_cancel hf1
  have hU:xal B T = ⌈w⌉₊+1:=rfl
  have bp:=Nat.floor_le (show 0≤v by linarith)
  have dq:=Nat.lt_floor_add_one v
  have cq:=Nat.le_ceil w
  have cW:=Nat.ceil_lt_add_one hw
  have hfv:(⌊v⌋₊ : ℝ)*Real.log 2≤(B:ℝ)+Real.log T:=by
    have hm:=mul_le_mul_of_nonneg_right bp hl2.le
    simpa only [v,div_mul_cancel₀ _ hl2.ne'] using hm
  have hfv' : (B:ℝ)+Real.log T-Real.log 2 < (⌊v⌋₊ : ℝ)*Real.log 2:=by
    have hm:=mul_lt_mul_of_pos_right dq hl2
    dsimp only [v] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    nlinarith
  have hcw:2*(B:ℝ)+Real.log T≤(xal B T:ℝ)*Real.log 2:=by
    have hm:=mul_le_mul_of_nonneg_right cq hl2.le
    dsimp only [w] at hm
    rw [div_mul_cancel₀ _ hl2.ne'] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hcw' : (xal B T:ℝ)*Real.log 2 < 2*(B:ℝ)+Real.log T+2*Real.log 2:=by
    have hm:=mul_lt_mul_of_pos_right cW hl2
    dsimp only [w] at hm
    rw [add_mul,div_mul_cancel₀ _ hl2.ne',one_mul] at hm
    rw [hU,Nat.cast_add,Nat.cast_one]
    nlinarith
  have hLU:xau B T≤xal B T:=by
    have hh:=(Nat.floor_mono hvw).trans (Nat.floor_le_ceil w)
    dsimp only [xau,xal]
    exact (Nat.sub_le _ _).trans (hh.trans (Nat.le_succ _))
  refine ⟨hLU,?_,?_⟩
  · intro k hk
    obtain ⟨n,hn,rfl⟩ :=mem_image.mp hk
    obtain ⟨hnL,hnU⟩ :=mem_Ico.mp hn
    have hlo : ⌊v⌋₊ ≤ n+1:=by rw [← hL]; omega
    have hhi:n+1≤xal B T:=by omega
    have hlo' : (⌊v⌋₊ : ℝ)≤(n+1:ℕ):=by exact_mod_cast hlo
    have hhi' : ((n+1:ℕ):ℝ)≤xal B T:=by exact_mod_cast hhi
    have eM:=mul_le_mul_of_nonneg_right hlo' hl2.le
    have eK:=mul_le_mul_of_nonneg_right hhi' hl2.le
    have hlog:Real.log (Real.exp (((n+1:ℕ):ℝ)*Real.log 2)/T) =
        ((n+1:ℕ):ℝ)*Real.log 2-Real.log T:=by
      rw [Real.log_div (Real.exp_pos _).ne' av.ne',Real.log_exp]
    simp only [Int.cast_natCast]
    rw [hlog]
    constructor <;> constructor <;> nlinarith
  · intro c hc hclo hchi
    have hct:=mul_pos hc av
    have cy:Real.log (c*T)=Real.log c+Real.log T:=Real.log_mul hc.ne' av.ne'
    constructor
    · apply (le_div_iff₀ (pow_pos (by norm_num:(0:ℝ) < 2) _)).mpr
      have hh:(2:ℝ)^(xau B T+1)≤c*T:=by
        rw [← xfk,← Real.exp_log hct]
        apply Real.exp_le_exp.mpr
        rw [cy,hL]
        exact hfv.trans (by linarith)
      simpa only [pow_succ,mul_comm] using hh
    · apply (div_le_one (pow_pos (by norm_num:(0:ℝ) < 2) _)).mpr
      rw [← xfk,← Real.exp_log hct]
      apply Real.exp_le_exp.mpr
      rw [cy]
      exact (show Real.log c+Real.log T≤2*(B:ℝ)+Real.log T by linarith).trans hcw
end
section
open Finset
noncomputable def xbN (B j:ℕ) (T:ℝ) (U V:ℕ)
    (g h:(xaa B→ Bool)→ℝ):ℝ:=
  B*∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
    xbu B j T g h c b a
theorem xfN {ι α β:Type*} (S:Finset ι) (A:Finset α) (C:Finset β)
    (f:ι→β→α→α→ℝ) :
    (∑ k∈S,∑ c∈C,∑ b∈A,∑ a∈A,f k c b a) =
      ∑ c∈C,∑ b∈A,∑ a∈A,∑ k∈S,f k c b a:=by
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  exact sum_comm
theorem xil {B:ℕ} (hB:30≤B) {T:ℝ}
    (hT:1≤T) (ar:Real.log T≤(B:ℝ)/10) (j U V:ℕ)
    (g h:(xaa B→ Bool)→ℝ)
    (hU : ∀ k∈xaw (xau B T) (xal B T),
      ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)
    (hV : ∀ k∈xaw (xau B T) (xal B T),
      ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V) :
    xat B j (1/4) (17/4) (1/4) (17/4) T (Real.log 2)
      (xaw (xau B T) (xal B T))
      (fun k x y z => xbq B (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B) x y z)
      g h=xbN B j T U V g h:=by
  have av:=lt_of_lt_of_le zero_lt_one hT
  let S:=xaw (xau B T) (xal B T)
  obtain ⟨hLU,_,bj⟩ :=xdM hB hT ar
  unfold xat xbN
  congr 1
  change (∑ k∈S,
      ∑ c∈ Ioc ⌊(1/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊
        ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊,
      ∑ b∈ Ioc ⌊(1/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊
        ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊,
      ∑ a∈ Ioc ⌊(1/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊
        ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊,
        xbO B j T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a) = _
  calc
    _ = ∑ k∈S,∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        xbO B j T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a:=by
      apply sum_congr rfl
      intro k hk
      apply xfp
      · intro n hn
        obtain ⟨hnl,hnu⟩ :=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hU k hk)⟩
      · intro n hn
        obtain ⟨hnl,hnu⟩ :=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hV k hk)⟩
      · exact xeU B j av (Real.exp_pos _) g h
    _ = ∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        ∑ k∈S,xbO B j T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a:=
      xfN S (Ioc 0 U) (Ioc 0 V) _
    _ = _:=by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      simp_rw [xeT B j av (Real.exp_pos _) g h c b a,div_div_eq_mul_div]
      rw [← mul_sum]
      by_cases he:xbu B j T g h c b a=0
      · simp [he]
      · have hBp:0 < B:=lt_of_lt_of_le (by norm_num) hB
        obtain ⟨hlo,hhi⟩ :=xeS hBp j T g h c b a he
        have hcp:(0:ℝ) < c:=by exact_mod_cast (mem_Ioc.mp hc).1
        obtain ⟨hcl,hcu⟩ :=bj c hcp hlo hhi
        rw [xfr hLU (c*T) hcl hcu,mul_one]
end
section
open Finset
theorem xms {N T:ℝ} (hN:N ≠ 0) (hT:T ≠ 0) (b c:ℝ) :
    (b/N)/(c/(N/T))=b/(T*c):=by
  by_cases hc:c=0
  · simp [hc]
  · field_simp [hN,hT,hc]
noncomputable def xdw (B j:ℕ) (T:ℝ) (U V:ℕ)
    (δ σ:ℝ) (g h:(xaa B→ Bool)→ℝ):ℝ:=
  B*∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
    xbu B j T g h c b a*xaV δ σ (b/(T*c))
theorem xkE {B:ℕ} (hB:30≤B) {T:ℝ}
    (hT:1≤T) (ar:Real.log T≤(B:ℝ)/10) (j U V:ℕ) (δ σ:ℝ)
    (g h:(xaa B→ Bool)→ℝ)
    (hU : ∀ k∈xaw (xau B T) (xal B T),
      ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)
    (hV : ∀ k∈xaw (xau B T) (xal B T),
      ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V) :
    xat B j (1/4) (17/4) (1/4) (17/4) T (Real.log 2)
      (xaw (xau B T) (xal B T))
      (fun k x y z => xei B δ (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B) σ x y z)
      g h=xdw B j T U V δ σ g h:=by
  have av:=lt_of_lt_of_le zero_lt_one hT
  let S:=xaw (xau B T) (xal B T)
  obtain ⟨hLU,_,bj⟩ :=xdM hB hT ar
  unfold xat xdw
  congr 1
  have cg (k:ℤ) (b c:ℕ) :
      ((b:ℝ)/Real.exp ((k:ℝ)*Real.log 2))/(c/(Real.exp ((k:ℝ)*Real.log 2)/T))=b/(T*c):=
    xms (Real.exp_pos _).ne' av.ne' _ _
  simp only [xei,cg]
  have aZ (c b a:ℕ) (k:ℤ) :
      (if a=b+j*c then
        xah (xaa B) (xad (xaa B) g) a*
        xah (xaa B) (xad (xaa B) h) b*
        xaD B c*
        (xbq B (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B)
          (a/Real.exp ((k:ℝ)*Real.log 2)) (b/Real.exp ((k:ℝ)*Real.log 2))
          (c/(Real.exp ((k:ℝ)*Real.log 2)/T))*xaV δ σ (b/(T*c))) else 0) =
      xbO B j T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a*
        xaV δ σ (b/(T*c)):=by
    unfold xbO
    split_ifs <;> ring
  simp only [aZ]
  change (∑ k∈S,
      ∑ c∈ Ioc ⌊(1/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊
        ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊,
      ∑ b∈ Ioc ⌊(1/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊
        ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊,
      ∑ a∈ Ioc ⌊(1/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊
        ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊,
        (xbO B j T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a*xaV δ σ (b/(T*c)))) = _
  calc
    _ = ∑ k∈S,∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        (xbO B j T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a*xaV δ σ (b/(T*c))):=by
      apply sum_congr rfl
      intro k hk
      apply xfp
      · intro n hn
        obtain ⟨hnl,hnu⟩ :=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hU k hk)⟩
      · intro n hn
        obtain ⟨hnl,hnu⟩ :=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hV k hk)⟩
      · intro c b a hf
        exact xeU B j av (Real.exp_pos _) g h c b a (left_ne_zero_of_mul hf)
    _ = ∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        ∑ k∈S,(xbO B j T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a*xaV δ σ (b/(T*c))):=
      xfN S (Ioc 0 U) (Ioc 0 V) _
    _ = _:=by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      simp_rw [xeT B j av (Real.exp_pos _) g h c b a,div_div_eq_mul_div]
      rw [show (∑ k∈S,xbu B j T g h c b a*
          xby ((c:ℝ)*T/Real.exp ((k:ℝ)*Real.log 2))*xaV δ σ (b/(T*c))) =
          (xbu B j T g h c b a*
            ∑ k∈S,xby ((c:ℝ)*T/Real.exp ((k:ℝ)*Real.log 2)))*xaV δ σ (b/(T*c)) by simp only [mul_sum,sum_mul]]
      by_cases he:xbu B j T g h c b a=0
      · simp [he]
      · have hBp:0 < B:=lt_of_lt_of_le (by norm_num) hB
        obtain ⟨hlo,hhi⟩ :=xeS hBp j T g h c b a he
        have hcp:(0:ℝ) < c:=by exact_mod_cast (mem_Ioc.mp hc).1
        obtain ⟨hcl,hcu⟩ :=bj c hcp hlo hhi
        rw [xfr hLU (c*T) hcl hcu,mul_one]
end
section
open Finset Filter
open scoped Topology
noncomputable def xde (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B j:ℕ) (c:(Fin 4→₀ ℕ)→ℕ→ℝ)
    (H:(Fin 4→₀ ℕ)→ℕ) (T σ:ℝ) :
    (xaa B→ Bool)→(xaa B→ Bool)→ℝ:=
  xcy P m B j c H T (Real.log 2)
    (xaw (xau B T) (xal B T))
    (fun _ => σ)
    (fun k => xai (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B))
theorem xkz [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    {η w:ℝ} (hη:0 < η) (hw:0 < w) :
    ∀ δ:ℝ,0 < δ→∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,1≤T→ Real.log T≤(B:ℝ)/10→η*T≤j→
      ∀ σ:ℝ,|σ| ≤ 3→
      ∀ U V:ℕ,
      (∀ k∈xaw (xau B T) (xal B T),
        ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
      (∀ k∈xaw (xau B T) (xal B T),
        ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xdw B j T U V w σ g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*g x*h y*
            xde P m B j c H T σ x y)| ≤ ε B+δ*(T/j)*singularSeries j∧
        ∀ x y,|xde P m B j c H T σ x y| ≤ C₀:=by
  intro δ hδ
  obtain ⟨P,c,hc,H,m,hm,C₀,ak,ε,hε,aj⟩ :=xkB
    hM hMP (Real.log_pos (by norm_num:(1:ℝ) < 2)) hη hw δ hδ
  refine ⟨P,c,hc,H,m,hm,C₀,ak,ε,hε,?_⟩
  filter_upwards [aj,eventually_ge_atTop 30] with B hb hB
  intro j _ Q hQ af hcut T hT ar hlag σ hσ U V hU hV g h hg hh
  obtain ⟨_,aV,_⟩ :=xdM hB hT ar
  let S:=xaw (xau B T) (xal B T)
  let s:=fun k:ℤ => Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B
  have he:=hb j Q hQ af hcut T (lt_of_lt_of_le zero_lt_one hT) hlag S
    (fun k hk => (aV k hk).1) (fun k hk => (aV k hk).2) s (fun _ => σ)
    (fun _ _ => hσ) g h hg hh
  rw [xkE hB hT ar j U V w σ g h hU hV] at he
  exact he
end
section
open Finset Filter Classical
open scoped Topology
theorem xfw (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ) (i k:Fin M) :
    xbU B L T H M τ C S χ i k =
      xbU B L T H M τ C S χ k i:=by
  unfold xbU xev
  apply sum_congr rfl
  intro e _
  dsimp only
  split_ifs <;> simp_all
theorem xfv (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ) (i:Fin M) :
    xbU B L T H M τ C S χ i i=0:=by
  unfold xbU xev
  apply sum_eq_zero
  intro e _
  have hord:=(xeG.mp e.property).2.1
  dsimp only
  by_cases hi:i=e.val.1.1 <;> by_cases hk:i=e.val.1.2
  · have hh:e.val.1.1=e.val.1.2:=hi.symm.trans hk
    rw [hh] at hord
    exact False.elim (lt_irrefl _ hord)
  all_goals simp [hi,hk,ne_of_lt hord,Ne.symm (ne_of_lt hord)]
theorem xmc {B L T H M:ℕ} {τ C:ℝ}
    (S R:Fin M→ Finset ℕ) (χ:xax M→ℝ)
    (i k:Fin M) (hi:S i=R i) (hk:S k=R k) :
    xbU B L T H M τ C S χ i k =
      xbU B L T H M τ C R χ i k:=by
  have hf (i k:Fin M) (hik:i < k) (hi:S i=R i) (hk:S k=R k) :
      xbU B L T H M τ C S χ i k =
        xbU B L T H M τ C R χ i k:=by
    rw [xeE B L T H τ C S χ i k hik,
      xeE B L T H τ C R χ i k hik]
    simp_rw [xgo]
    rw [hi,hk]
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik hi hk
  · rw [xfv,xfv]
  · rw [xfw B L T H M τ C S χ,
      xfw B L T H M τ C R χ]
    exact hf k i hki hk hi
noncomputable def xaR (B L T H M:ℕ) (τ C:ℝ)
    (χ:xax M→ℝ) (i k:Fin M) (a b:Finset ℕ):ℝ:=
  xbU B L T H M τ C (Function.update (fun _ => a) k b) χ i k
theorem xdJ (B L T H M:ℕ) (τ C:ℝ)
    (χ:xax M→ℝ) (i:Fin M) (a b:Finset ℕ) :
    xaR B L T H M τ C χ i i a b=0:=
  xfv _ _ _ _ _ _ _ _ _ _
theorem xfe (B L T H M:ℕ) (τ C:ℝ)
    (χ:xax M→ℝ) (i k:Fin M) (a b:Finset ℕ) :
    xaR B L T H M τ C χ i k a b =
      xaR B L T H M τ C χ k i b a:=by
  by_cases h:i=k
  · subst k
    rw [xdJ,xdJ]
  · unfold xaR
    rw [xfw]
    apply xmc <;> simp [h,Ne.symm h]
end
section
open Finset Filter Classical
open scoped Topology
noncomputable def xee (B L T H:ℕ) (τ C:ℝ)
    {M:ℕ} (i k:Fin M) (S R:Finset ℕ):Finset (Finset ℕ × Finset ℕ):=
  ((xbF B L τ C S).product (xbF B L τ C R)).filter
    (fun ab => xbt B L T H τ C ((i,k),ab))
theorem xmd (B L T H M:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ)
    (i k:Fin M) (hik:i < k) :
    xbU B L T H M τ C S χ i k =
      ∑ ab∈xee B L T H τ C i k (S i) (S k),
        xcc B L τ C S χ ((i,k),ab):=by
  rw [xeE B L T H τ C S χ i k hik]
  simp only [xee,Finset.sum_filter,Finset.product_eq_sprod,Finset.sum_product]
end
section
open Finset Classical
noncomputable def xch {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (χ:xax M→ℝ) (e:xax M):ℝ:=
  (xaT B L τ C (xbd e)*
    xaT B L τ C (xbk e)*
    xaT B L τ C (xaJ e))/(B:ℝ)*χ e*
      xbr B L τ C
theorem xjC {M:ℕ} (B L:ℕ) (τ C:ℝ)
    (S:Fin M→ Finset ℕ) (χ:xax M→ℝ) (e:xax M) :
    xcc B L τ C S χ e =
      xch B L τ C χ e*
        xaO B L τ C (S e.1.1 \ e.2.1)*
        xaO B L τ C (S e.1.2 \ e.2.2):=by
  rw [xgo]
  unfold xch
  ring
theorem xjA {B L M:ℕ} {τ C:ℝ}
    (χ:xax M→ℝ) (i t:Fin M) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hr : ¬ xaf B L τ C A) :
    xch B L τ C χ ((i,t),(A,D))=0:=by
  unfold xch xbd
  rw [xaT,xeh hA,if_neg hr]
  simp
theorem xjB {B L M:ℕ} {τ C:ℝ}
    (χ:xax M→ℝ) (i t:Fin M) {A D:Finset ℕ}
    (hD:D ⊆ xaa B) (hr : ¬ xaf B L τ C D) :
    xch B L τ C χ ((i,t),(A,D))=0:=by
  have hz:xaT B L τ C (xbk ((i,t),(A,D)))=0:=by
    change xaT B L τ C (∏ p∈D,p)=0
    rw [xaT,xeh hD,if_neg hr]
  simp only [xch,hz,mul_zero,zero_div,zero_mul]
theorem xew {B L T H M:ℕ} {τ C:ℝ}
    (χ:xax M→ℝ) (i t:Fin M) (hit:i < t) (S R:Finset ℕ) :
    xaR B L T H M τ C χ i t S R =
      ∑ ab∈xee B L T H τ C i t S R,
        xch B L τ C χ ((i,t),ab)*
          xaO B L τ C (S \ ab.1)*xaO B L τ C (R \ ab.2):=by
  unfold xaR
  rw [xmd B L T H M τ C _ χ i t hit]
  have hne:i ≠ t:=ne_of_lt hit
  simp only [Function.update_of_ne hne,Function.update_self]
  apply sum_congr rfl
  intro ab _
  rw [xjC]
  simp only [Function.update_of_ne hne,Function.update_self]
end
section
open Finset Classical
theorem xjJ {B L T H M:ℕ} {τ C:ℝ}
    (χ:xax M→ℝ) (i t:Fin M) (hit:i < t)
    (S R:Finset ℕ) (hS:S ⊆ xaa B) (hR:R ⊆ xaa B) :
    xaR B L T H M τ C χ i t S R =
      ∑ ab∈(xaa B).powerset.product (xaa B).powerset,
        if xbt B L T H τ C ((i,t),ab)∧ab.1 ⊆ S∧ab.2 ⊆ R then
          xch B L τ C χ ((i,t),ab)*
            xaO B L τ C (S \ ab.1)*xaO B L τ C (R \ ab.2)
        else 0:=by
  rw [xew χ i t hit S R]
  let J:=(xaa B).powerset.product (xaa B).powerset
  have hsub:xee B L T H τ C i t S R ⊆ J:=by
    intro ab hab
    obtain ⟨ha,hd⟩ :=mem_product.mp (mem_filter.mp hab).1
    exact mem_product.mpr ⟨mem_powerset.mpr ((xdP.mp ha).1.trans hS),
      mem_powerset.mpr ((xdP.mp hd).1.trans hR)⟩
  let w:=fun ab:Finset ℕ × Finset ℕ =>
    if xbt B L T H τ C ((i,t),ab)∧ab.1 ⊆ S∧ab.2 ⊆ R then
      xch B L τ C χ ((i,t),ab)*
        xaO B L τ C (S \ ab.1)*xaO B L τ C (R \ ab.2)
    else 0
  calc
    _ = ∑ ab∈xee B L T H τ C i t S R,w ab:=by
      apply sum_congr rfl
      intro ab hab
      obtain ⟨hp,he⟩ :=mem_filter.mp hab
      obtain ⟨ha,hd⟩ :=mem_product.mp hp
      exact (if_pos ⟨he,(xdP.mp ha).1,(xdP.mp hd).1⟩).symm
    _ = ∑ ab∈J,w ab:=by
      apply sum_subset hsub
      intro ab hab hnot
      dsimp only [w]
      split_ifs with hc
      · have al:=mem_product.mp hab
        have hA:=mem_powerset.mp al.1
        have hD:=mem_powerset.mp al.2
        by_cases ha:xaf B L τ C ab.1
        · by_cases hd:xaf B L τ C ab.2
          · by_cases hs:xaf B L τ C (S \ ab.1)
            · by_cases hr:xaf B L τ C (R \ ab.2)
              · exact False.elim (hnot (mem_filter.mpr ⟨mem_product.mpr
⟨xdP.mpr ⟨hc.2.1,ha,hs⟩,
                   xdP.mpr ⟨hc.2.2,hd,hr⟩⟩,hc.1⟩))
              · simp only [xaO,hr,ite_false,mul_zero]
            · simp only [xaO,hs,ite_false,mul_zero,zero_mul]
          · rw [xjB χ i t hD hd]
            simp
        · rw [xjA χ i t hA ha]
          simp
      · rfl
end
section
open Finset
open Classical in
theorem xjz {B L M:ℕ} {τ C:ℝ}
    (hB:1 < B) (χ:xax M→ℝ) (i t:Fin M)
    {S R A D:Finset ℕ} (hS:S ⊆ xaa B) (hR:R ⊆ xaa B)
    (hAS:A ⊆ S) (hDR:D ⊆ R) :
    xch B L τ C χ ((i,t),(A,D))*
      xaO B L τ C (S \ A)*xaO B L τ C (R \ D) =
    (B:ℝ)*xbr B L τ C*xaj S A*xaj R D*
      (if (xaf B L τ C A∧xaf B L τ C (S \ A))∧
          (xaf B L τ C D∧xaf B L τ C (R \ D)) then
        xaT B L τ C (xaJ ((i,t),(A,D)))*χ ((i,t),(A,D))
      else 0):=by
  have bX:=xhk (L:=L) (τ:=τ) (C:=C) hB hS hAS
  have dX:=xhk (L:=L) (τ:=τ) (C:=C) hB hR hDR
  have hB0:(B:ℝ) ≠ 0:=by exact_mod_cast (show B ≠ 0 by omega)
  unfold xch xbd xbk
  calc
    _=((xaT B L τ C (∏ p∈A,p)*
          xaO B L τ C (S \ A))*
        (xaT B L τ C (∏ p∈D,p)*
          xaO B L τ C (R \ D))/(B:ℝ))*
        xaT B L τ C (xaJ ((i,t),(A,D)))*
        χ ((i,t),(A,D))*xbr B L τ C:=by ring
    _ = _:=by
      rw [bX,dX]
      by_cases ha:xaf B L τ C A∧xaf B L τ C (S \ A)
      all_goals by_cases hd:xaf B L τ C D∧xaf B L τ C (R \ D)
      all_goals simp only [ha,hd,and_self,and_false,false_and,ite_true,ite_false,
        mul_zero,zero_mul]
      all_goals field_simp [hB0] <;> ring
open Classical in
theorem xjG {B L T H M:ℕ} {τ C:ℝ}
    (hB:1 < B) (χ:xax M→ℝ) (i t:Fin M) (hit:i < t)
    {S R:Finset ℕ} (hS:S ⊆ xaa B) (hR:R ⊆ xaa B) :
    xaR B L T H M τ C χ i t S R =
      (B:ℝ)*xbr B L τ C*
        ∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
          xaj S A*xaj R D*
            (if xbt B L T H τ C ((i,t),(A,D))∧
                (xaf B L τ C A∧xaf B L τ C (S \ A))∧
                (xaf B L τ C D∧xaf B L τ C (R \ D)) then
              xaT B L τ C (xaJ ((i,t),(A,D)))*χ ((i,t),(A,D))
            else 0):=by
  rw [xjJ χ i t hit S R hS hR,
    Finset.product_eq_sprod,Finset.sum_product]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  by_cases hAS:A ⊆ S
  · by_cases hDR:D ⊆ R
    · by_cases had:xbt B L T H τ C ((i,t),(A,D))
      · rw [if_pos ⟨had,hAS,hDR⟩,
          xjz hB χ i t hS hR hAS hDR]
        simp only [had,true_and]
        ring
      · simp [had]
    · simp [hDR,xaj]
  · simp [hAS,xaj]
end
section
open Finset
open Classical in
theorem xfK (P:Finset ℕ)
    (g:Finset ℕ→ℝ) (n:ℕ) (hn:n ∉ xao P) :
    xah P g n=0:=by
  have ae : ∀ A∈P.powerset,(∏ p∈A,p) ≠ n:=by
    intro A hA he
    exact hn (mem_image.mpr ⟨A,hA,he⟩)
  unfold xah
  apply sum_eq_zero
  intro S _
  have hz:xdC P S n=0:=by
    unfold xdC
    apply sum_eq_zero
    intro A hA
    rw [if_neg (ae A hA),mul_zero]
  rw [hz,mul_zero]
open Classical in
theorem xhv (P:Finset ℕ)
    (g:(P→ Bool)→ℝ) (F:ℕ→ℝ) (A:Finset ℕ)
    (hA:xao P ⊆ A) :
    (∑ n∈A,xah P (xad P g) n*F n) =
      ∑ x:P→ Bool,xag P x*g x*
        ∑ y:P→ Bool,xaZ x y*F (xbE P y):=by
  rw [← xoi]
  symm
  apply sum_subset hA
  intro n _ hn
  rw [xfK P _ n hn,zero_mul]
open Classical in
theorem xhu (P:Finset ℕ)
    (g h:(P→ Bool)→ℝ) (F:ℕ→ℕ→ℝ) (A D:Finset ℕ)
    (hA:xao P ⊆ A) (hD:xao P ⊆ D) :
    (∑ a∈A,∑ d∈D,
      xah P (xad P g) a*
        xah P (xad P h) d*F a d) =
      ∑ x:P→ Bool,∑ z:P→ Bool,
        xag P x*xag P z*g x*h z*
          ∑ y:P→ Bool,∑ w:P→ Bool,
            xaZ x y*xaZ z w*
              F (xbE P y) (xbE P w):=by
  calc
    _ = ∑ a∈A,xah P (xad P g) a*
        (∑ d∈D,xah P (xad P h) d*F a d):=by
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
    _ = ∑ x:P→ Bool,xag P x*g x*
        ∑ y:P→ Bool,xaZ x y*
          (∑ z:P→ Bool,xag P z*h z*
            ∑ w:P→ Bool,xaZ z w*
              F (xbE P y) (xbE P w)):=by
      rw [xhv P g _ A hA]
      simp_rw [xhv P h _ D hD]
    _ = _:=by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro z _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro w _
      ring
open Classical in
theorem xhg (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (z:ℝ) (F:ℕ→ℝ) :
    (∑ n∈xao P,xbI P z n*F n) =
      ∑ A∈P.powerset,xac P (fun p => z/p) A*F (∏ p∈A,p):=by
  unfold xao
  rw [sum_image]
  · apply sum_congr rfl
    intro A hA
    rw [xhe z hP (mem_powerset.mp hA)]
  · intro A hA D hD he
    exact xeL hP (mem_powerset.mp hA) (mem_powerset.mp hD) he
end
section
open Finset
open Classical in
noncomputable def xaQ (B j:ℕ) (T:ℝ) (c b a:ℕ):ℝ:=
  if a=b+j*c then xaD B c*
    (xai (Real.log c/B)*xai (a/(T*c))*
      xai (b/(T*c))) else 0
open Classical in
noncomputable def xdY (B j:ℕ) (T:ℝ) (V:ℕ)
    (x z:xaa B→ Bool):ℝ:=
  B*∑ c∈ Ioc 0 V,∑ y:xaa B→ Bool,∑ w:xaa B→ Bool,
    xaZ x y*xaZ z w*
      xaQ B j T c
        (xbE (xaa B) w)
        (xbE (xaa B) y)
theorem xhi {P:Finset ℕ}
    (hP : ∀ p∈P,p.Prime) {U:ℕ} (hU:(∏ p∈P,p)≤U) :
    xao P ⊆ Ioc 0 U:=by
  classical
  intro n hn
  obtain ⟨A,hA,rfl⟩ :=mem_image.mp hn
  have hAP:=mem_powerset.mp hA
  refine mem_Ioc.mpr ⟨prod_pos (fun p hp => (hP p (hAP hp)).pos),?_⟩
  exact (prod_le_prod_of_subset_of_one_le hAP (fun _ _ => Nat.zero_le _) (fun p hp _ => (hP p hp).one_le)).trans hU
open Classical in
theorem xfY (B j:ℕ) (T:ℝ)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ) :
    xbu B j T g h c b a =
      xah (xaa B) (xad (xaa B) g) a*
      xah (xaa B) (xad (xaa B) h) b*
        xaQ B j T c b a:=by
  unfold xbu xaQ
  split_ifs <;> ring
open Classical in
theorem xhX (B j:ℕ) (T:ℝ) (U V:ℕ)
    (hU:(∏ p∈xaa B,p)≤U)
    (g h:(xaa B→ Bool)→ℝ) :
    xbN B j T U V g h =
      ∑ x:xaa B→ Bool,∑ z:xaa B→ Bool,
        xag (xaa B) x*xag (xaa B) z*g x*h z*
          xdY B j T V x z:=by
  have bw:=xhi (xbA B) hU
  unfold xbN
  simp_rw [xfY]
  have al (c:ℕ):=xhu (xaa B) g h
    (fun a b => xaQ B j T c b a) (Ioc 0 U) (Ioc 0 U) bw bw
  have dW (c:ℕ) :
      (∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        xah (xaa B) (xad (xaa B) g) a*
        xah (xaa B) (xad (xaa B) h) b*
          xaQ B j T c b a) =
      ∑ x:xaa B→ Bool,∑ z:xaa B→ Bool,
        xag (xaa B) x*xag (xaa B) z*g x*h z*
          ∑ y:xaa B→ Bool,∑ w:xaa B→ Bool,
            xaZ x y*xaZ z w*
              xaQ B j T c
                (xbE (xaa B) w)
                (xbE (xaa B) y):=by
    rw [sum_comm]
    exact al c
  simp_rw [dW]
  unfold xdY
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro w _
  ring
end
section
open Finset
open Classical in
theorem xjZ {B n:ℕ}
    (hn:xaD B n ≠ 0) (au:(n:ℝ)≤xbn B) :
    Squarefree n∧n.primeFactors ⊆ xaa B:=by
  have ci:Disjoint n.primeFactors (Nat.primesLE (xab B)):=by
    by_contra hd
    exact hn (by simp [xaD,xbl,hd])
  have hsq:Squarefree n:=by
    by_contra hs
    exact hn (by simp [xaD,xbl,xcj,hs])
  refine ⟨hsq,?_⟩
  intro p hp
  have ad:=(Nat.mem_primeFactors.mp hp).1
  have hpn:=Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.mem_primeFactors.mp hp).2.1
  have bV:xab B < p:=by
    by_contra h
    exact disjoint_left.mp ci hp (Nat.mem_primesLE.mpr ⟨by omega,ad⟩)
  change p∈xaE (xbn B) (xab B)
  apply mem_filter.mpr
  refine ⟨Nat.mem_primesLE.mpr ⟨?_,ad⟩,?_⟩
  · exact (Nat.le_floor_iff (le_trans (Nat.cast_nonneg n) au)).mpr
      ((by exact_mod_cast hpn:(p:ℝ)≤n).trans au)
  · exact_mod_cast bV
open Classical in
theorem xjW {B n:ℕ}
    (hn:xaD B n ≠ 0) (au:(n:ℝ)≤xbn B) :
    n = ∏ p∈xav B n,p:=by
  obtain ⟨hsq,hsub⟩ :=xjZ hn au
  rw [xex hsq.ne_zero,inter_eq_left.mpr hsub]
  exact (Nat.prod_primeFactors_of_squarefree hsq).symm
theorem xjX (B n:ℕ):xaD B n≤xaq B:=by
  classical
  have h:xbl (Nat.primesLE (xab B)) (1/2) n≤(1:ℝ):=by
    unfold xbl xcj
    simp only [ArithmeticFunction.coe_mk]
    split_ifs
    · exact pow_le_one₀ (by norm_num) (by norm_num)
    all_goals norm_num
  exact (mul_le_mul_of_nonneg_left h (xbe B)).trans_eq (mul_one _)
end
section
open Finset
open Classical in
theorem xdn (B j:ℕ) (T:ℝ) (c b a:ℕ) :
    0≤xaQ B j T c b a∧
      xaQ B j T c b a≤xaq B:=by
  unfold xaQ
  split_ifs
  · have h1:=xcZ (Real.log c/B)
    have h2:=xcZ (a/(T*c))
    have h3:=xcZ (b/(T*c))
    have ae:0≤xai (Real.log c/B)*xai (a/(T*c))*
        xai (b/(T*c)):=mul_nonneg (mul_nonneg h1.1 h2.1) h3.1
    have dQ:xai (Real.log c/B)*xai (a/(T*c))*
        xai (b/(T*c))≤1:=by
      calc
        _≤(1:ℝ)*1*1:=mul_le_mul (mul_le_mul h1.2 h2.2 h2.1 (by norm_num))
          h3.2 h3.1 (by norm_num)
        _ = _:=by norm_num
    exact ⟨mul_nonneg (xbB B c) ae,
      (mul_le_of_le_one_right (xbB B c) dQ).trans
        (xjX B c)⟩
  · exact ⟨le_rfl,xbe B⟩
open Classical in
theorem xig (B:ℕ) {j:ℕ} (hj:0 < j)
    (T:ℝ) (V a b:ℕ) :
    (∑ c∈ Ioc 0 V,xaQ B j T c b a)≤xaq B:=by
  let C:=(Ioc 0 V).filter (fun c => a=b+j*c)
  have ai:C.card≤1:=by
    apply card_le_one.mpr
    intro c hc d hd
    have hc':=(mem_filter.mp hc).2
    have hd':=(mem_filter.mp hd).2
    exact Nat.mul_left_cancel hj (Nat.add_left_cancel (hc'.symm.trans hd'))
  calc
    _ = ∑ c∈C,xaQ B j T c b a:=by
      symm
      apply sum_subset (filter_subset _ _)
      intro c hc hnot
      have hrel:a ≠ b+j*c:=by
        intro he
        exact hnot (mem_filter.mpr ⟨hc,he⟩)
      simp [xaQ,hrel]
    _ ≤ ∑ _c∈C,xaq B:=
      sum_le_sum (fun c _ => (xdn B j T c b a).2)
    _=(C.card:ℝ)*xaq B:=by simp
    _≤(1:ℝ)*xaq B:=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ai) (xbe B)
    _ = _:=one_mul _
open Classical in
noncomputable def xbP (B j:ℕ) (T:ℝ) (V a b:ℕ):ℝ:=
  B*∑ c∈ Ioc 0 V,xaQ B j T c b a
theorem xif (B:ℕ) {j:ℕ} (hj:0 < j)
    (T:ℝ) (V a b:ℕ) :
    0≤xbP B j T V a b∧
      xbP B j T V a b≤(B:ℝ)*xaq B:=by
  unfold xbP
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg
    (fun c _ => (xdn B j T c b a).1)),
    mul_le_mul_of_nonneg_left (xig B hj T V a b) (Nat.cast_nonneg _)⟩
end
section
open Finset PI
noncomputable def xcD (P:Finset ℕ) (q r:ℕ→ℝ)
    (x:P.powerset × P.powerset):ℝ:=
  xac P q x.1.val*xac P r x.2.val
theorem xmY (P:Finset ℕ) (q r:ℕ→ℝ)
    (hq : ∀ p∈P,0≤q p∧q p≤1) (hr : ∀ p∈P,0≤r p∧r p≤1)
    (x:P.powerset × P.powerset):0≤xcD P q r x:=
  mul_nonneg (xbj (mem_powerset.mp x.1.property) hq)
    (xbj (mem_powerset.mp x.2.property) hr)
open Classical in
theorem xgg (P:Finset ℕ) (q:ℕ→ℝ) {p:ℕ} (hp:p∈P) :
    (∑ S:P.powerset,if p∈S.val then xac P q S.val else 0)=q p:=by
  rw [sum_coe_sort P.powerset (fun S => if p∈S then xac P q S else 0)]
  simpa only [singleton_subset_iff,prod_singleton] using
    xgf P {p} q (singleton_subset_iff.mpr hp)
open Classical in
theorem xmW (P:Finset ℕ) (q r:ℕ→ℝ) {p:ℕ} (hp:p∈P) :
    xbG (xcD P q r) (fun x => p∈x.1.val∧p∈x.2.val) =
      q p*r p:=by
  unfold xbG
  rw [Fintype.sum_prod_type]
  have he (S T:P.powerset) :
      (@ite ℝ (p∈S.val∧p∈T.val) (Classical.propDecidable _)
        (xcD P q r (S,T)) 0) =
      (if p∈S.val then xac P q S.val else 0) *
        (if p∈T.val then xac P r T.val else 0):=by
    by_cases hS:p∈S.val <;> by_cases hT:p∈T.val <;>
      simp [hS,hT,xcD]
  simp_rw [he]
  rw [← sum_mul_sum,xgg P q hp,
    xgg P r hp]
theorem xmU {P A D:Finset ℕ}
    (hP : ∀ p∈P,p.Prime) (hA:A ⊆ P) (hD:D ⊆ P) :
    (∏ p∈A,p).Coprime (∏ p∈D,p)↔Disjoint A D:=by
  rw [Nat.coprime_prod_left_iff]
  simp_rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h
    apply disjoint_left.mpr
    intro p hp hpd
    exact (Nat.coprime_primes (hP p (hA hp)) (hP p (hD hpd))).mp (h p hp p hpd) rfl
  · intro h p hp q hq
    apply (Nat.coprime_primes (hP p (hA hp)) (hP q (hD hq))).mpr
    intro heq
    subst q
    exact disjoint_left.mp h hp hq
open Classical in
theorem xmX (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (q r:ℕ→ℝ) (hq : ∀ p∈P,0≤q p∧q p≤1)
    (hr : ∀ p∈P,0≤r p∧r p≤1) :
    xbG (xcD P q r)
      (fun x => ¬(∏ p∈x.1.val,p).Coprime (∏ p∈x.2.val,p)) ≤
        ∑ p∈P,q p*r p:=by
  have hw:=xmY P q r hq hr
  calc
    _≤xbG (xcD P q r)
        (fun x => ∃ p∈P,p∈x.1.val∧p∈x.2.val):=by
      apply xlu _ hw
      intro x hx
      have hd : ¬Disjoint x.1.val x.2.val:=by
        simpa only [xmU hP
          (mem_powerset.mp x.1.property) (mem_powerset.mp x.2.property)] using hx
      obtain ⟨p,hp,hpd⟩ :=not_disjoint_iff.mp hd
      exact ⟨p,mem_powerset.mp x.1.property hp,hp,hpd⟩
    _ ≤ ∑ p∈P,xbG (xcD P q r)
        (fun x => p∈x.1.val∧p∈x.2.val):=
      xlt _ hw P _
    _ = _:=sum_congr rfl (fun p hp => xmW P q r hp)
theorem xgL (P:Finset ℕ) (hP : ∀ p∈P,p.Prime) :
    ∀ p∈P,0≤(1/2:ℝ)/p∧(1/2:ℝ)/p≤1:=by
  intro p hp
  have cf:(0:ℝ) < p:=by exact_mod_cast (hP p hp).pos
  have eP:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).two_le
  refine ⟨by positivity,(div_le_one cf).mpr ?_⟩
  linarith
open Classical in
theorem xlO (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    {N:ℕ} (hN:N ≠ 0) (hcut : ∀ p∈P,N < p) :
    xbG (xcD P (fun p => (1/2:ℝ)/p)
      (fun p => (1/2:ℝ)/p))
      (fun x => ¬(∏ p∈x.1.val,p).Coprime (∏ p∈x.2.val,p))≤1/(4*N:ℝ):=by
  have hb:=xmX P hP _ _
    (xgL P hP) (xgL P hP)
  refine hb.trans ?_
  have he (p:ℕ):((1/2:ℝ)/p)*((1/2:ℝ)/p)=(1/4:ℝ)*(1/(p:ℝ)^2):=by
    ring
  simp_rw [he]
  rw [← mul_sum]
  calc
    _≤(1/4:ℝ)*(1/(N:ℝ)):=
      mul_le_mul_of_nonneg_left (xeq P hN hcut) (by norm_num)
    _ = _:=by ring
theorem xhU {a b c j:ℕ} (heq:a=b+j*c) :
    a.Coprime b∧a.Coprime c∧b.Coprime c↔a.Coprime b:=by
  constructor
  · exact And.left
  · intro hab
    have hba:b.Coprime (b+j*c):=by simpa only [← heq] using hab.symm
    have hbc:b.Coprime c:=
      (Nat.coprime_self_add_right.mp hba).coprime_dvd_right (dvd_mul_left c j)
    have hac:a.Coprime c:=by
      rw [heq,Nat.coprime_add_mul_right_left]
      exact hbc
    exact ⟨hab,hac,hbc⟩
end
section
open Finset
theorem xfc {M:ℕ} {e:xax M} {c:ℕ}
    (hj:0 < xcz e)
    (he:xbk e=xbd e+xcz e*c) :
    xaJ e=c:=by
  unfold xaJ
  rw [he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left c hj]
open Classical in
theorem xeW {B j T c b a:ℕ}
    (hB:0 < B) (hT:0 < T) (hc:0 < c)
    (hw:xaQ B j T c b a ≠ 0) :
    a=b+j*c∧xaD B c ≠ 0∧
      (B:ℝ)≤Real.log c∧Real.log c≤2*B∧
      T*c≤b∧b≤2*T*c∧T*c≤a∧a≤2*T*c∧
      c = ∏ p∈xav B c,p:=by
  have he:a=b+j*c:=by
    by_contra h
    exact hw (by simp [xaQ,h])
  rw [xaQ,if_pos he] at hw
  obtain ⟨aq,ae⟩ :=mul_ne_zero_iff.mp hw
  obtain ⟨ae,hb⟩ :=mul_ne_zero_iff.mp ae
  obtain ⟨hlog,ha⟩ :=mul_ne_zero_iff.mp ae
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB
  have hcr:(0:ℝ) < c:=by exact_mod_cast hc
  have hTC:(0:ℝ) < T*c:=by positivity
  have hl:=xdG hlog
  have hla:=xdG ha
  have hlb:=xdG hb
  have dC:(B:ℝ)≤Real.log c:=by
    have:=(lt_div_iff₀ hBr).mp hl.1
    linarith
  have dA:Real.log c≤2*B:=((div_lt_iff₀ hBr).mp hl.2).le
  have hlo (n:ℕ) (h:1 < (n:ℝ)/(T*c)):T*c≤n:=by
    have:=(lt_div_iff₀ hTC).mp h
    have hn:(T:ℝ)*c≤n:=by simpa only [one_mul] using this.le
    exact_mod_cast hn
  have hhi (n:ℕ) (h:(n:ℝ)/(T*c) < 2):n≤2*T*c:=by
    have hh:=(div_lt_iff₀ hTC).mp h
    have hn:(n:ℝ)≤2*(T:ℝ)*c:=by simpa only [mul_assoc] using hh.le
    exact_mod_cast hn
  refine ⟨he,aq,dC,dA,hlo b hlb.1,hhi b hlb.2,
    hlo a hla.1,hhi a hla.2,?_⟩
  apply xjW aq
  change (c:ℝ)≤Real.exp (4*(B:ℝ))
  rw [← Real.exp_log hcr]
  apply Real.exp_le_exp.mpr
  linarith
open Classical in
theorem xgn {B L T H M c:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) (hc:0 < c)
    {i t:Fin M} (hit:i < t) {A D:Finset ℕ}
    (hH:H < t.val-i.val) (hjT:t.val-i.val < T)
    (hw:xaQ B (t.val-i.val) T c
      (∏ p∈A,p) (∏ p∈D,p) ≠ 0)
    (hcop:(∏ p∈A,p).Coprime (∏ p∈D,p))
    (hreg:xaf B L τ C (xav B c)) :
    xbt B L T H τ C ((i,t),(A,D)):=by
  obtain ⟨he,aq,hlo,hhi,hbl,hbu,hal,hau,ae⟩ :=
    xeW hB hT hc hw
  have hj:0 < xcz ((i,t),(A,D)):=by
    change 0 < t.val-i.val
    exact Nat.sub_pos_of_lt hit
  have heq:xbk ((i,t),(A,D)) =
      xbd ((i,t),(A,D))+xcz ((i,t),(A,D))*c:=he
  have hq:=xfc hj heq
  have cr:=(xhU he).mpr hcop.symm
  unfold xbt
  rw [hq]
  exact ⟨hit,hH,hjT,hc,heq,hcop,cr.2.2,cr.2.1,ae,hreg,
    hlo,hhi,hbl,hbu,hal,hau⟩
open Classical in
noncomputable def xen {M:ℕ} (B L T H:ℕ) (τ C:ℝ)
    (e:xax M):ℝ:=
  if xbt B L T H τ C e then
    xaT B L τ C (xaJ e)*
      xcp (xco B) (xcn T) e
  else 0
open Classical in
theorem xnm {B L T H M c:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T) (hc:0 < c)
    {i t:Fin M} (hit:i < t) {A D:Finset ℕ}
    (hH:H < t.val-i.val) (hjT:t.val-i.val < T)
    (he:(∏ p∈D,p)=(∏ p∈A,p)+(t.val-i.val)*c) :
    xen B L T H τ C ((i,t),(A,D)) =
      if (∏ p∈A,p).Coprime (∏ p∈D,p)∧
          xaf B L τ C (xav B c) then
        xaQ B (t.val-i.val) T c (∏ p∈A,p) (∏ p∈D,p)
      else 0:=by
  have hj:0 < xcz ((i,t),(A,D)):=Nat.sub_pos_of_lt hit
  have hq:xaJ ((i,t),(A,D))=c:=xfc hj he
  have hcut:xcp (xco B) (xcn T)
      ((i,t),(A,D)) =
      xai (Real.log c/B)*xai ((∏ p∈D,p:ℕ)/(T*c:ℝ))*
        xai ((∏ p∈A,p:ℕ)/(T*c:ℝ)):=by
    simp only [xcp,xco,xcn,
      hq,xbk,xbd]
  by_cases ha:xbt B L T H τ C ((i,t),(A,D))
  · have hp:(∏ p∈A,p).Coprime (∏ p∈D,p)∧
        xaf B L τ C (xav B c):=by
      exact ⟨ha.2.2.2.2.2.1,by simpa only [hq] using ha.2.2.2.2.2.2.2.2.2.1⟩
    rw [xen,if_pos ha,if_pos hp,hq,hcut,
      xaT,if_pos hp.2,
      xaQ,if_pos he]
  · rw [xen,if_neg ha]
    by_cases hp:(∏ p∈A,p).Coprime (∏ p∈D,p)∧
        xaf B L τ C (xav B c)
    · rw [if_pos hp]
      symm
      by_contra hw
      exact ha (xgn hB hT hc hit hH hjT hw hp.1 hp.2)
    · rw [if_neg hp]
end
section
open Finset
open Classical in
noncomputable def xcU (B L j:ℕ) (τ C:ℝ) (T:ℕ)
    (c b a:ℕ):ℝ:=
  if b.Coprime a∧xaf B L τ C (xav B c) then
    xaQ B j T c b a else 0
open Classical in
theorem xnn {B L T H M V:ℕ} {τ C:ℝ}
    (hB:0 < B) (hT:0 < T)
    (hV : ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V)
    {i t:Fin M} (hit:i < t) {A D:Finset ℕ}
    (hH:H < t.val-i.val) (hjT:t.val-i.val < T) :
    xen B L T H τ C ((i,t),(A,D)) =
      ∑ c∈ Ioc 0 V,xcU B L (t.val-i.val) τ C T c
        (∏ p∈A,p) (∏ p∈D,p):=by
  have hj:0 < xcz ((i,t),(A,D)):=Nat.sub_pos_of_lt hit
  symm
  by_cases ha:xbt B L T H τ C ((i,t),(A,D))
  · rcases ha with ⟨_,_,_,hq,he,_,_,_,_,_,_,hqhi,_,_,_,_⟩
    have hmem:xaJ ((i,t),(A,D))∈ Ioc 0 V:=by
      refine mem_Ioc.mpr ⟨hq,?_⟩
      apply le_trans _ hV
      apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
      rw [← Real.exp_log (by exact_mod_cast hq:(0:ℝ) < xaJ ((i,t),(A,D)))]
      exact Real.exp_le_exp.mpr hqhi
    rw [sum_eq_single (xaJ ((i,t),(A,D)))]
    · exact (xnm hB hT hq hit hH hjT he).symm
    · intro c hc hne
      by_contra hn
      have hp:(∏ p∈A,p).Coprime (∏ p∈D,p)∧
          xaf B L τ C (xav B c):=by
        by_contra hp
        exact hn (by simp only [xcU,if_neg hp])
      have hw:xaQ B (t.val-i.val) T c
          (∏ p∈A,p) (∏ p∈D,p) ≠ 0:=by
        simpa only [xcU,if_pos hp] using hn
      have hec:=(xeW hB hT (mem_Ioc.mp hc).1 hw).1
      exact hne (xfc hj hec).symm
    · intro hnot
      exact False.elim (hnot hmem)
  · rw [xen,if_neg ha]
    apply sum_eq_zero
    intro c hc
    by_cases hp:(∏ p∈A,p).Coprime (∏ p∈D,p)∧
        xaf B L τ C (xav B c)
    · rw [xcU,if_pos hp]
      by_contra hw
      exact ha (xgn hB hT (mem_Ioc.mp hc).1 hit hH hjT hw hp.1 hp.2)
    · exact if_neg hp
end
section
open Finset
open Classical in
theorem xnX {P S A:Finset ℕ} (hA:A ⊆ S) :
    xac P (fun p => 1/(p:ℝ)) S*xaj S A =
      xaW P A (S \ A):=by
  have hd:Disjoint A (S \ A):=by
    apply disjoint_left.mpr
    intro p hp hps
    exact (Finset.mem_sdiff.mp hps).2 hp
  simp only [xaj,if_pos hA,xaW,
    if_pos hd,union_sdiff_of_subset hA]
open Classical in
theorem xhs {P A:Finset ℕ} (hA:A ⊆ P)
    (F:Finset ℕ→ℝ) :
    (∑ S∈P.powerset,xac P (fun p => 1/(p:ℝ)) S*
      xaj S A*F (S \ A)) =
      ∑ R∈P.powerset,xaW P A R*F R:=by
  have hsub:(P \ A).powerset ⊆ P.powerset:=by
    intro R hR
    exact mem_powerset.mpr ((mem_powerset.mp hR).trans sdiff_subset)
  have hext:(∑ R∈(P \ A).powerset,xaW P A R*F R) =
      ∑ R∈P.powerset,xaW P A R*F R:=by
    apply sum_subset hsub
    intro R hR hn
    have hd : ¬ Disjoint A R:=by
      intro hd
      apply hn
      apply mem_powerset.mpr
      intro p hp
      exact Finset.mem_sdiff.mpr ⟨mem_powerset.mp hR hp,
        fun ha => disjoint_left.mp hd ha hp⟩
    simp only [xaW,if_neg hd,zero_mul]
  rw [← hext]
  calc
    _ = ∑ S∈P.powerset.filter (fun S => A ⊆ S),
        xac P (fun p => 1/(p:ℝ)) S*xaj S A*F (S \ A):=by
      rw [sum_filter]
      apply sum_congr rfl
      intro S _
      by_cases hs:A ⊆ S
      · rw [if_pos hs]
      · simp only [xaj,if_neg hs,mul_zero,zero_mul]
    _ = _:=by
      apply sum_bij (fun S _ => S \ A)
      · intro S hS
        exact mem_powerset.mpr (sdiff_subset_sdiff
          (mem_powerset.mp (mem_filter.mp hS).1) subset_rfl)
      · intro S hS T hT he
        have hs:=sdiff_union_of_subset (mem_filter.mp hS).2
        have ht:=sdiff_union_of_subset (mem_filter.mp hT).2
        rw [he] at hs
        exact hs.symm.trans ht
      · intro R hR
        have hr:=mem_powerset.mp hR
        refine ⟨A∪R,mem_filter.mpr ⟨mem_powerset.mpr
          (union_subset hA (hr.trans sdiff_subset)),subset_union_left⟩,?_⟩
        ext p
        have hp:p∈R→ p ∉ A:=fun h => (Finset.mem_sdiff.mp (hr h)).2
        simp only [Finset.mem_sdiff,mem_union]
        tauto
      · intro S hS
        rw [xnX (mem_filter.mp hS).2]
open Classical in
theorem xnW {P A D:Finset ℕ} (hA:A ⊆ P) (hD:D ⊆ P)
    (F:Finset ℕ→ Finset ℕ→ℝ) :
    (∑ S∈P.powerset,∑ R∈P.powerset,
      xac P (fun p => 1/(p:ℝ)) S*
      xac P (fun p => 1/(p:ℝ)) R*
      xaj S A*xaj R D*F (S \ A) (R \ D)) =
      ∑ U∈P.powerset,∑ V∈P.powerset,
        xaW P A U*xaW P D V*F U V:=by
  calc
    _ = ∑ S∈P.powerset,
        xac P (fun p => 1/(p:ℝ)) S*xaj S A*
          (∑ R∈P.powerset,xac P (fun p => 1/(p:ℝ)) R*
            xaj R D*F (S \ A) (R \ D)):=by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      ring
    _ = ∑ S∈P.powerset,
        xac P (fun p => 1/(p:ℝ)) S*xaj S A*
          (∑ V∈P.powerset,xaW P D V*F (S \ A) V):=by
      simp_rw [xhs hD]
    _ = ∑ U∈P.powerset,xaW P A U*
        (∑ V∈P.powerset,xaW P D V*F U V):=
      xhs hA (fun U =>
        ∑ V∈P.powerset,xaW P D V*F U V)
    _ = _:=by simp_rw [mul_sum,mul_assoc]
open Classical in
theorem xnu (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    (∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,
      xac (xaa B) (fun p => 1/(p:ℝ)) S*
      xac (xaa B) (fun p => 1/(p:ℝ)) R*
      xaj S A*xaj R D*
        (if xaf B L τ C (S \ A)∧xaf B L τ C (R \ D)
          then 0 else 1))=xcs B L τ C A D:=by
  rw [xnW hA hD (fun U V =>
    if xaf B L τ C U∧xaf B L τ C V then 0 else 1)]
  unfold xcs
  apply sum_congr rfl
  intro U _
  apply sum_congr rfl
  intro V _
  split_ifs <;> simp only [mul_zero,mul_one]
end
section
open Finset
open Classical in
theorem xol (B L:ℕ) (τ C:ℝ) {A D:Finset ℕ}
    (hA:A ⊆ xaa B) (hD:D ⊆ xaa B)
    (g h:Finset ℕ→ℝ) (hg : ∀ S,|g S| ≤ 1) (hh : ∀ R,|h R| ≤ 1) (F:ℝ) :
    |(∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,
        xac (xaa B) (fun p => 1/(p:ℝ)) S*
        xac (xaa B) (fun p => 1/(p:ℝ)) R*g S*h R*
        xaj S A*xaj R D*F)-
      (∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,
        if xaf B L τ C (S \ A)∧xaf B L τ C (R \ D) then
          xac (xaa B) (fun p => 1/(p:ℝ)) S*
          xac (xaa B) (fun p => 1/(p:ℝ)) R*g S*h R*
          xaj S A*xaj R D*F else 0)| ≤
      |F| *xcs B L τ C A D:=by
  let P:=xaa B
  let μ:=xac P (fun p => 1/(p:ℝ))
  let w:=fun S R => μ S*μ R*xaj S A*xaj R D
  let E:=fun S R => xaf B L τ C (S \ A)∧xaf B L τ C (R \ D)
  have hμ (S:Finset ℕ) (hS:S∈P.powerset):0 ≤ μ S:=by
    apply xbj (mem_powerset.mp hS)
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (xbA B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  have hr (S A:Finset ℕ):0≤xaj S A:=by
    unfold xaj
    split_ifs <;> positivity
  have hw (S R:Finset ℕ) (hS:S∈P.powerset) (hR:R∈P.powerset):0≤w S R:=
    mul_nonneg (mul_nonneg (mul_nonneg (hμ S hS) (hμ R hR)) (hr S A)) (hr R D)
  have he :
      (∑ S∈P.powerset,∑ R∈P.powerset,μ S*μ R*g S*h R*
        xaj S A*xaj R D*F)-
      (∑ S∈P.powerset,∑ R∈P.powerset,if E S R then μ S*μ R*g S*h R*
        xaj S A*xaj R D*F else 0) =
      ∑ S∈P.powerset,∑ R∈P.powerset,
        if E S R then 0 else w S R*g S*h R*F:=by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro R _
    dsimp only [w]
    split_ifs <;> ring
  change |(∑ S∈P.powerset,∑ R∈P.powerset,μ S*μ R*g S*h R*
      xaj S A*xaj R D*F)-
    (∑ S∈P.powerset,∑ R∈P.powerset,if E S R then μ S*μ R*g S*h R*
      xaj S A*xaj R D*F else 0)| ≤ _
  rw [he]
  calc
    _ ≤ ∑ S∈P.powerset,∑ R∈P.powerset,
        |if E S R then 0 else w S R*g S*h R*F|:=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun S _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ S∈P.powerset,∑ R∈P.powerset,
        w S R*|F| *(if E S R then 0 else 1):=by
      apply sum_le_sum
      intro S hS
      apply sum_le_sum
      intro R hR
      by_cases hE:E S R
      · rw [if_pos hE,if_pos hE,abs_zero,mul_zero]
      · rw [if_neg hE,if_neg hE,mul_one]
        simp only [abs_mul,abs_of_nonneg (hw S R hS hR)]
        have hgh : |g S| *|h R| ≤ 1:=
          (mul_le_mul (hg S) (hh R) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
        calc
          _=w S R*(|g S| *|h R|)*|F|:=by ring
          _≤w S R*1*|F|:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgh (hw S R hS hR))
              (abs_nonneg F)
          _ = _:=by ring
    _ = |F| *(∑ S∈P.powerset,∑ R∈P.powerset,
        w S R*(if E S R then 0 else 1)):=by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      ring
    _ = _:=by
      rw [show (∑ S∈P.powerset,∑ R∈P.powerset,
        w S R*(if E S R then 0 else 1))=xcs B L τ C A D from
        xnu B L τ C hA hD]
end
section
open Finset Filter
open scoped Topology
open Classical in
theorem xpY
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ C:ℝ,0≤C→∀ F:Finset ℕ→ Finset ℕ→ℝ,
          (∀ A∈(xaa B).powerset,∀ D∈(xaa B).powerset,
            0≤F A D)→
          (∀ A∈(xaa B).powerset,∀ D∈(xaa B).powerset,
            F A D ≠ 0→(∏ p∈A,p:ℕ)≤Real.exp ((16/5:ℝ)*B)∧
              (∏ p∈D,p:ℕ)≤Real.exp ((16/5:ℝ)*B))→
          (∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
            F A D*xcs B L τ C A D) ≤
          K*(ε B+Real.exp (-(1/10:ℝ)*C))*
            (∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
              xac (xaa B) (fun p => (1/2:ℝ)/p) A*
              xac (xaa B) (fun p => (1/2:ℝ)/p) D*F A D):=by
  obtain ⟨K,hK,ap⟩ :=xln hM
    (by norm_num:(0:ℝ) < 16/5)
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,ap⟩ :=ap L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [ap] with B hb
  intro C hC F hF hs
  simp_rw [mul_sum]
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  by_cases hz:F A D=0
  · simp only [hz,zero_mul,mul_zero]
    exact le_rfl
  · have au:=hs A hA D hD hz
    have hh:=mul_le_mul_of_nonneg_left
      (hb A D C hC (mem_powerset.mp hA) (mem_powerset.mp hD) au.1 au.2) (hF A hA D hD)
    convert! hh using 1
    ring
end
section
open Finset
noncomputable def xbJ (P:Finset ℕ) (F:Finset ℕ→ Finset ℕ→ℝ)
    (S R:Finset ℕ):ℝ:=
  ∑ A∈P.powerset,∑ D∈P.powerset,xaj S A*xaj R D*F A D
open Classical in
noncomputable def xcv (B L:ℕ) (τ C:ℝ)
    (F:Finset ℕ→ Finset ℕ→ℝ) (S R:Finset ℕ):ℝ:=
  ∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
    if xaf B L τ C (S \ A)∧xaf B L τ C (R \ D) then
      xaj S A*xaj R D*F A D else 0
private theorem xgI (P:Finset ℕ)
    (f:Finset ℕ→ Finset ℕ→ Finset ℕ→ Finset ℕ→ℝ) :
    (∑ S∈P.powerset,∑ R∈P.powerset,∑ A∈P.powerset,∑ D∈P.powerset,
      f S R A D) =
    ∑ A∈P.powerset,∑ D∈P.powerset,∑ S∈P.powerset,∑ R∈P.powerset,
      f S R A D:=by
  conv_lhs => arg 2; ext S; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext A; arg 2; ext S; rw [sum_comm]
  conv_lhs => arg 2; ext A; rw [sum_comm]
open Classical in
theorem xnC (B L:ℕ) (τ C:ℝ)
    (F:Finset ℕ→ Finset ℕ→ℝ)
    (g h:Finset ℕ→ℝ) (hg : ∀ S,|g S| ≤ 1) (hh : ∀ R,|h R| ≤ 1) :
    |(∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,
        xac (xaa B) (fun p => 1/(p:ℝ)) S*
        xac (xaa B) (fun p => 1/(p:ℝ)) R*g S*h R*
          xbJ (xaa B) F S R)-
      (∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,
        xac (xaa B) (fun p => 1/(p:ℝ)) S*
        xac (xaa B) (fun p => 1/(p:ℝ)) R*g S*h R*
          xcv B L τ C F S R)| ≤
      ∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
        |F A D| *xcs B L τ C A D:=by
  let P:=xaa B
  let μ:=xac P (fun p => 1/(p:ℝ))
  let v:=fun S R A D => μ S*μ R*g S*h R*xaj S A*xaj R D*F A D
  let E:=fun S R A D => xaf B L τ C (S \ A)∧xaf B L τ C (R \ D)
  have he :
      (∑ S∈P.powerset,∑ R∈P.powerset,μ S*μ R*g S*h R*xbJ P F S R)-
      (∑ S∈P.powerset,∑ R∈P.powerset,μ S*μ R*g S*h R*xcv B L τ C F S R) =
      ∑ A∈P.powerset,∑ D∈P.powerset,
        ((∑ S∈P.powerset,∑ R∈P.powerset,v S R A D)-
          ∑ S∈P.powerset,∑ R∈P.powerset,if E S R A D then v S R A D else 0):=by
    have ct:(∑ S∈P.powerset,∑ R∈P.powerset,
        μ S*μ R*g S*h R*xbJ P F S R) =
        ∑ A∈P.powerset,∑ D∈P.powerset,∑ S∈P.powerset,∑ R∈P.powerset,
          v S R A D:=by
      rw [← xgI]
      unfold xbJ
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro D _
      dsimp only [v]
      ring
    have dU:(∑ S∈P.powerset,∑ R∈P.powerset,
        μ S*μ R*g S*h R*xcv B L τ C F S R) =
        ∑ A∈P.powerset,∑ D∈P.powerset,∑ S∈P.powerset,∑ R∈P.powerset,
          if E S R A D then v S R A D else 0:=by
      rw [← xgI]
      unfold xcv
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro D _
      dsimp only [v,E]
      split_ifs <;> ring
    rw [ct,dU,← sum_sub_distrib]
    apply sum_congr rfl
    intro A _
    rw [sum_sub_distrib]
  change |(∑ S∈P.powerset,∑ R∈P.powerset,
      μ S*μ R*g S*h R*xbJ P F S R)-
    (∑ S∈P.powerset,∑ R∈P.powerset,
      μ S*μ R*g S*h R*xcv B L τ C F S R)| ≤ _
  rw [he]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro A hA
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro D hD
  exact xol B L τ C (mem_powerset.mp hA) (mem_powerset.mp hD) g h hg hh (F A D)
end
section
open Finset Filter
open scoped Topology
noncomputable def xaG (B:ℕ) (g h:Finset ℕ→ℝ)
    (K:Finset ℕ→ Finset ℕ→ℝ):ℝ:=
  ∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,
    xac (xaa B) (fun p => 1/(p:ℝ)) S*
    xac (xaa B) (fun p => 1/(p:ℝ)) R*g S*h R*K S R
open Classical in
theorem xnt
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ C:ℝ,0≤C→∀ F:Finset ℕ→ Finset ℕ→ℝ,
          (∀ A∈(xaa B).powerset,∀ D∈(xaa B).powerset,
            0≤F A D)→
          (∀ A∈(xaa B).powerset,∀ D∈(xaa B).powerset,
            F A D ≠ 0→(∏ p∈A,p:ℕ)≤Real.exp ((16/5:ℝ)*B)∧
              (∏ p∈D,p:ℕ)≤Real.exp ((16/5:ℝ)*B))→
          ∀ g h:Finset ℕ→ℝ,(∀ S,|g S| ≤ 1)→(∀ R,|h R| ≤ 1)→
          |xaG B g h (xbJ (xaa B) F)-
            xaG B g h (xcv B L τ C F)| ≤
          K*(ε B+Real.exp (-(1/10:ℝ)*C))*
            (∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
              xac (xaa B) (fun p => (1/2:ℝ)/p) A*
              xac (xaa B) (fun p => (1/2:ℝ)/p) D*F A D):=by
  obtain ⟨K,hK,ap⟩ :=xpY hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,ap⟩ :=ap L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [ap] with B hb
  intro C hC F hF hs g h hg hh
  calc
    _ ≤ ∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
        |F A D| *xcs B L τ C A D:=
      xnC B L τ C F g h hg hh
    _ = ∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
        F A D*xcs B L τ C A D:=by
      apply sum_congr rfl
      intro A hA
      apply sum_congr rfl
      intro D hD
      rw [abs_of_nonneg (hF A hA D hD)]
    _ ≤ _:=hb C hC F hF hs
end
section
open Finset
open Classical in
noncomputable def xcA (B L j:ℕ) (τ C:ℝ) (T V:ℕ)
    (A D:Finset ℕ):ℝ:=
  if xaf B L τ C A∧xaf B L τ C D then
    B*∑ c∈ Ioc 0 V,xcU B L j τ C T c (∏ p∈A,p) (∏ p∈D,p)
  else 0
open Classical in
theorem xfd (B L j:ℕ) (τ C:ℝ) (T V:ℕ) (A D:Finset ℕ) :
    0≤xcA B L j τ C T V A D∧
      xcA B L j τ C T V A D ≤
        xbP B j T V (∏ p∈D,p) (∏ p∈A,p):=by
  have bd (c:ℕ) :
      0≤xcU B L j τ C T c (∏ p∈A,p) (∏ p∈D,p)∧
      xcU B L j τ C T c (∏ p∈A,p) (∏ p∈D,p) ≤
        xaQ B j T c (∏ p∈A,p) (∏ p∈D,p):=by
    unfold xcU
    split_ifs
    · exact ⟨(xdn ..).1,le_rfl⟩
    · exact ⟨le_rfl,(xdn ..).1⟩
  unfold xcA xbP
  split_ifs
  · exact ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun c _ => (bd c).1)),
      mul_le_mul_of_nonneg_left (sum_le_sum (fun c _ => (bd c).2)) (Nat.cast_nonneg _)⟩
  · exact ⟨le_rfl,mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg (fun c _ => (xdn ..).1))⟩
open Classical in
theorem xjF {B L j T V:ℕ} {τ C:ℝ}
    (hB:30≤B) (hT:0 < T) (ar:Real.log T≤(B:ℝ)/10)
    {A D:Finset ℕ} (hw:xcA B L j τ C T V A D ≠ 0) :
    (∏ p∈A,p:ℕ)≤Real.exp ((16/5:ℝ)*B)∧
      (∏ p∈D,p:ℕ)≤Real.exp ((16/5:ℝ)*B):=by
  have bM:=xfd B L j τ C T V A D
  have ae:xbP B j T V (∏ p∈D,p) (∏ p∈A,p) ≠ 0:=by
    intro hz
    exact hw (le_antisymm (bM.2.trans_eq hz) bM.1)
  unfold xbP at ae
  obtain ⟨c,hc,hcne⟩ :=exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul ae)
  obtain ⟨_,_,_,cZ,hlo,hhi,ha,had,_⟩ :=xeW
    (show 0 < B by omega) hT (mem_Ioc.mp hc).1 hcne
  have hBr:(30:ℝ)≤B:=by exact_mod_cast hB
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hcr:(0:ℝ) < c:=by exact_mod_cast (mem_Ioc.mp hc).1
  have cH:(T:ℝ)≤Real.exp ((B:ℝ)/10):=by
    rw [← Real.exp_log hTr]
    exact Real.exp_le_exp.mpr ar
  have cX:(c:ℝ)≤Real.exp (2*(B:ℝ)):=by
    rw [← Real.exp_log hcr]
    exact Real.exp_le_exp.mpr cZ
  have htwo:(2:ℝ)≤Real.exp ((11/10:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((11/10:ℝ)*B)
    linarith
  have aI:(2*T*c:ℕ)≤Real.exp ((16/5:ℝ)*B):=by
    have hh:(2:ℝ)*T*c ≤
        Real.exp ((11/10:ℝ)*B)*Real.exp ((B:ℝ)/10)*Real.exp (2*(B:ℝ)):=
      mul_le_mul (mul_le_mul htwo cH (Nat.cast_nonneg _) (Real.exp_pos _).le)
        cX (Nat.cast_nonneg _) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    have he:Real.exp ((11/10:ℝ)*B)*Real.exp ((B:ℝ)/10)*Real.exp (2*(B:ℝ)) =
        Real.exp ((16/5:ℝ)*B):=by
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring
    rw [he] at hh
    exact_mod_cast hh
  exact ⟨(by exact_mod_cast hhi:((∏ p∈A,p:ℕ):ℝ)≤(2*T*c:ℕ)).trans aI,
    (by exact_mod_cast had:((∏ p∈D,p:ℕ):ℝ)≤(2*T*c:ℕ)).trans aI⟩
end
section
open Filter Finset
open scoped Topology
open Classical in
noncomputable def xdr (B:ℕ) (j:ℤ) (a b c:ℕ):ℝ:=
  if (a:ℤ)=b+j*c then
    xaD B a*xaD B b*xaD B c else 0
theorem xjS (B:ℕ) (j:ℤ) (a b c:ℕ) :
    xdr B (-j) a b c=xdr B j b a c:=by
  have hh:((a:ℤ)=b + -j*c)↔((b:ℤ)=a+j*c):=by constructor <;> intro h <;> linarith
  unfold xdr
  simp only [hh]
  split_ifs <;> ring
theorem xfi (B j a b c:ℕ) :
    xdr B (j:ℤ) a b c =
      if a=b+j*c then xaH B j b c else 0:=by
  have hh:((a:ℤ)=b+(j:ℤ)*c)↔a=b+j*c:=by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.cast_inj]
  unfold xdr
  simp only [hh]
  split_ifs with h
  · rw [h]
    unfold xaH
    ring
  · rfl
end
section
open Filter Finset
open scoped Topology
def xbx (B L:ℕ) (τ C:ℝ) (a b c:ℕ):Prop:=
  xaf B L τ C (xav B a)∧
  xaf B L τ C (xav B b)∧
  xaf B L τ C (xav B c)
theorem xgt (B L:ℕ) (τ C:ℝ) (a b c:ℕ) :
    xbx B L τ C a b c↔xbx B L τ C b a c:=by
  simp only [xbx,and_left_comm]
theorem xjR (B L j b c:ℕ) (τ C:ℝ) :
    (∀ k:Fin 3,xaf B L τ C (xav B (xaC k j b c)))↔
      xbx B L τ C (b+j*c) b c:=by
  constructor
  · intro h
    exact ⟨by simpa [xaC] using h 2,
      by simpa [xaC] using h 0,by simpa [xaC] using h 1⟩
  · rintro ⟨ha,hb,hc⟩ k
    fin_cases k <;> simpa [xaC] using (by assumption)
open Classical in
noncomputable def xcB (B L:ℕ) (τ C:ℝ) (j:ℤ) (a b c:ℕ):ℝ:=
  if xbx B L τ C a b c then 0 else xdr B j a b c
noncomputable def xdk (B L:ℕ) (τ C:ℝ)
    (j:ℤ) (I J:Finset ℕ):ℝ:=
  ∑ a∈I,∑ b∈I,∑ c∈J,xcB B L τ C j a b c
theorem xkO (B L:ℕ) (τ C:ℝ) (j:ℤ) (a b c:ℕ) :
    xcB B L τ C (-j) a b c=xcB B L τ C j b a c:=by
  by_cases h:xbx B L τ C a b c
  · have h':=(xgt B L τ C a b c).mp h
    simp only [xcB,h,h',ite_true]
  · have h':=(xgt B L τ C a b c).not.mp h
    simp only [xcB,h,h',ite_false,xjS]
theorem xoe (B L:ℕ) (τ C:ℝ) (j:ℤ) (I J:Finset ℕ) :
    xdk B L τ C (-j) I J=xdk B L τ C j I J:=by
  unfold xdk
  simp_rw [xkO]
  exact sum_comm
theorem xkN (B L j a b c:ℕ) (τ C:ℝ) :
    xcB B L τ C (j:ℤ) a b c =
      if a=b+j*c then xdg B L j b c τ C else 0:=by
  classical
  unfold xcB
  rw [xfi]
  by_cases h:a=b+j*c
  · subst a
    simp only [ite_true,xdg,xjR]
  · simp only [h,ite_false,ite_self]
theorem xkM (B L j b c:ℕ) (τ C:ℝ) :
    0≤xdg B L j b c τ C:=by
  unfold xdg
  split_ifs
  · rfl
  · exact xer ..
theorem xod (B L j:ℕ) (τ C:ℝ) (I J:Finset ℕ) :
    xdk B L τ C (j:ℤ) I J ≤
      ∑ b∈I,∑ c∈J,xdg B L j b c τ C:=by
  classical
  unfold xdk
  rw [sum_comm]
  apply sum_le_sum
  intro b _
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  simp_rw [xkN]
  rw [sum_ite_eq']
  split_ifs
  · exact le_rfl
  · exact xkM ..
theorem xoj
    (ac:PI.xaP)
    (hM:PI.xae)
    {δ:ℝ} (hδ:0 < δ) (cE:δ≤32) :
    ∃ K:ℝ,0 < K∧∀ (L:ℕ) (τ:ℝ),0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (j:ℤ) (l₁ r₁ l₂ r₂:ℕ),
          0≤C→ j ≠ 0→ l₁≤r₁→ l₂≤r₂→
          Real.exp (δ*B)≤(r₁:ℝ) - l₁→ Real.exp (δ*B)≤(r₂:ℝ) - l₂→
          xdk B L τ C j (Ico l₁ r₁) (Ico l₂ r₂) ≤
            K*((r₁:ℝ) - l₁)*((r₂:ℝ) - l₂)*xas 24 j.natAbs *
              (ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,aa⟩ :=xke ac hM hδ cE
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε,hlim,aR⟩ :=aa L τ hL hτ
  refine ⟨ε,hε,hlim,?_⟩
  filter_upwards [aR] with B hB
  intro C j l₁ r₁ l₂ r₂ hC hj hI hJ bE bF
  have hh:=(xod B L j.natAbs τ C (Ico l₁ r₁) (Ico l₂ r₂)).trans
    (hB C j.natAbs l₁ r₁ l₂ r₂ hC (Int.natAbs_ne_zero.mpr hj) hI hJ bE bF)
  rcases Int.natAbs_eq j with cl | cl
  · simpa only [← cl] using hh
  · rw [cl,xoe]
    simpa only [Int.natAbs_neg,Int.natAbs_natCast] using hh
end
section
open Finset Filter
open scoped Topology
open Classical in
noncomputable def xdB (B L j:ℕ) (τ C:ℝ)
    (I J:Finset ℕ) (g h:(xaa B→ Bool)→ℝ)
    (W:ℕ→ℕ→ℕ→ℝ):ℝ:=
  ∑ a∈I,∑ b∈I,∑ c∈J,
    if a=b+j*c∧¬ xbx B L τ C a b c then
      |(B:ℝ)*xah (xaa B)
          (xad (xaa B) g) a*
        xah (xaa B) (xad (xaa B) h) b*
        xaD B c*W a b c| else 0
open Classical in
theorem xok
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ᶠ B:ℕ in atTop,∀ L j:ℕ,∀ τ C:ℝ,
      ∀ X:ℝ,0 < X→∀ I J:Finset ℕ,
      (∀ n∈I,X≤n∧(n:ℝ)≤Real.exp ((16/5:ℝ)*B))→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      ∀ W:ℕ→ℕ→ℕ→ℝ,(∀ a∈I,∀ b∈I,∀ c∈J,|W a b c| ≤ 1)→
      xdB B L j τ C I J g h W ≤
        (K^2/((B:ℝ)*X^2))*xdk B L τ C j I J:=by
  obtain ⟨K,hK,aa⟩ :=xoh hM
  refine ⟨K,hK,?_⟩
  filter_upwards [aa,eventually_gt_atTop 0] with B hb hB
  intro L j τ C X hX I J hI g h hg hh W hW
  have hBr:(0:ℝ) < B:=by exact_mod_cast hB
  have hBX:0 < (B:ℝ)*X:=mul_pos hBr hX
  have bL (f:(xaa B→ Bool)→ℝ) (hf : ∀ x,|f x| ≤ 1)
      (n:ℕ) (hn:n∈I) :
      |xah (xaa B) (xad (xaa B) f) n| ≤
        (K/((B:ℝ)*X))*xaD B n:=by
    have bJ:0 < n:=by exact_mod_cast (hX.trans_le (hI n hn).1)
    have hh:=hb (xad (xaa B) f) (fun S _ => hf _) n bJ (hI n hn).2
    calc
      _≤K*xaD B n/((B:ℝ)*n):=hh
      _≤K*xaD B n/((B:ℝ)*X):=
        div_le_div_of_nonneg_left (mul_nonneg hK.le (xbB _ _)) hBX
          (mul_le_mul_of_nonneg_left (hI n hn).1 hBr.le)
      _ = _:=by ring
  unfold xdB xdk
  rw [mul_sum]
  apply sum_le_sum
  intro a ha
  rw [mul_sum]
  apply sum_le_sum
  intro b hbI
  rw [mul_sum]
  apply sum_le_sum
  intro c hc
  by_cases hrel:a=b+j*c
  · by_cases hreg:xbx B L τ C a b c
    · simp only [hreg,not_true_eq_false,and_false,ite_false,xcB,
        ite_true,mul_zero]
      exact le_rfl
    · rw [if_pos ⟨hrel,hreg⟩,xcB,if_neg hreg,
        xfi,if_pos hrel]
      have hga:=bL g hg a ha
      have hhb:=bL h hh b hbI
      have hA:=xbB B a
      have hD:=xbB B b
      have hC:=xbB B c
      have al:=mul_le_mul hga hhb (abs_nonneg _) (by positivity)
      rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos hBr,abs_of_nonneg hC]
      calc
        _≤(B:ℝ)*((K/((B:ℝ)*X))*xaD B a*
            ((K/((B:ℝ)*X))*xaD B b))*xaD B c*1:=by
          apply mul_le_mul
          · simpa only [mul_assoc] using
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left al hBr.le) hC
          · exact hW a ha b hbI c hc
          · exact abs_nonneg _
          · positivity
        _ = _:=by
          unfold xaH
          rw [← hrel]
          field_simp
  · have hz:xdr B (j:ℤ) a b c=0:=by
      rw [xfi,if_neg hrel]
    simp [hrel,xcB,hz]
end
section
open Finset Filter
open scoped Topology
noncomputable def xbh (X:ℝ):ℕ:=⌊(1/4:ℝ)*X⌋₊+1
noncomputable def xbi (X:ℝ):ℕ:=⌊(17/4:ℝ)*X⌋₊+1
theorem xhM {X:ℝ} (hX:1≤X) :
    3*X≤(xbi X:ℝ)-xbh X∧
      (xbi X:ℝ)-xbh X≤5*X:=by
  have hl:=Nat.floor_le (show 0≤(1/4:ℝ)*X by linarith)
  have hl':=Nat.lt_floor_add_one ((1/4:ℝ)*X)
  have hu:=Nat.floor_le (show 0≤(17/4:ℝ)*X by linarith)
  have hu':=Nat.lt_floor_add_one ((17/4:ℝ)*X)
  simp only [xbi,xbh,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith
theorem xhL {X:ℝ} (hX:0≤X) :
    xbh X≤xbi X:=by
  unfold xbh xbi
  exact Nat.add_le_add_right (Nat.floor_mono (by linarith:(1/4:ℝ)*X≤(17/4:ℝ)*X)) 1
theorem xpr {X:ℝ} (hX:0≤X) {n:ℕ}
    (hn:n∈Ico (xbh X) (xbi X)) :
    X/4≤n∧(n:ℝ)≤(17/4:ℝ)*X:=by
  obtain ⟨hlo,hhi⟩ :=mem_Ico.mp hn
  have hl : ⌊(1/4:ℝ)*X⌋₊ < n:=by
    change ⌊(1/4:ℝ)*X⌋₊+1≤n at hlo
    omega
  have hl':=(Nat.floor_lt (show 0≤(1/4:ℝ)*X by positivity)).mp hl
  have hu:n ≤ ⌊(17/4:ℝ)*X⌋₊:=by
    change n < ⌊(17/4:ℝ)*X⌋₊+1 at hhi
    omega
  have hu' : (n:ℝ) ≤ ⌊(17/4:ℝ)*X⌋₊:=by exact_mod_cast hu
  exact ⟨by linarith,hu'.trans (Nat.floor_le (by positivity))⟩
open Classical in
theorem xpq
    (ac:PI.xaP)
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (C N T:ℝ) (j:ℕ),
          0≤C→1≤N→0 < T→1≤N/T→ j ≠ 0→
          Real.exp ((1/2:ℝ)*B)≤3*N→
          Real.exp ((1/2:ℝ)*B)≤3*(N/T)→
          (17/4:ℝ)*N≤Real.exp ((16/5:ℝ)*B)→
          ∀ g h:(xaa B→ Bool)→ℝ,
          (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
          ∀ W:ℕ→ℕ→ℕ→ℝ,
          (∀ a∈Ico (xbh N) (xbi N),
            ∀ b∈Ico (xbh N) (xbi N),
            ∀ c∈Ico (xbh (N/T)) (xbi (N/T)),|W a b c| ≤ 1)→
          xdB B L j τ C
            (Ico (xbh N) (xbi N))
            (Ico (xbh (N/T)) (xbi (N/T))) g h W ≤
              K/((B:ℝ)*T)*xas 24 j*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K₀,cn,ax⟩ :=xok hM
  obtain ⟨K₁,ey,hbox⟩ :=xoj ac hM
    (by norm_num:(0:ℝ) < 1/2) (by norm_num:(1/2:ℝ)≤32)
  refine ⟨400*K₀^2*K₁,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hbox⟩ :=hbox L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [ax,hbox,eventually_gt_atTop 0] with B hp hb hB
  intro C N T j hC hN hT hNT hj hlen dw au g h hg hh W hW
  have hN0:0 < N:=by linarith
  have hB0:(0:ℝ) < B:=by exact_mod_cast hB
  have bg:=xhM hN
  have bz:=xhM hNT
  have aa:=hb C j (xbh N) (xbi N)
    (xbh (N/T)) (xbi (N/T)) hC
    (by exact_mod_cast hj) (xhL hN0.le)
    (xhL (div_pos hN0 hT).le) (hlen.trans bg.1) (dw.trans bz.1)
  have ax:=hp L j τ C (N/4) (by positivity) _ _
    (fun n hn => by
      have hn':=xpr hN0.le hn
      exact ⟨hn'.1,hn'.2.trans au⟩) g h hg hh W hW
  have he0:0 ≤ ε B+Real.exp (-(1/10:ℝ)*C):=add_nonneg (hε0 B) (Real.exp_pos _).le
  have hs0:0≤xas 24 j:=zero_le_one.trans (xdl (by norm_num) j)
  calc
    _≤K₀^2/((B:ℝ)*(N/4)^2)*
        (K₁*((xbi N:ℝ)-xbh N)*
          ((xbi (N/T):ℝ)-xbh (N/T))*
          xas 24 j*(ε B+Real.exp (-(1/10:ℝ)*C))):=
      ax.trans (mul_le_mul_of_nonneg_left aa (by positivity))
    _≤K₀^2/((B:ℝ)*(N/4)^2)*
        (K₁*(5*N)*(5*(N/T))*xas 24 j*
          (ε B+Real.exp (-(1/10:ℝ)*C))):=by
      gcongr
      · linarith [bz.1]
      · exact bg.2
      · exact bz.2
    _ = _:=by field_simp; ring
end
section
open Finset Filter
open scoped Topology
theorem xkZ {B:ℕ} (hB:30≤B) {T:ℝ}
    (hT:1≤T) (hlog:Real.log T≤(B:ℝ)/10) {k:ℤ}
    (hk:k∈xaw (xau B T) (xal B T)) :
    let N:=Real.exp ((k:ℝ)*Real.log 2)
    1≤N∧1≤N/T∧Real.exp ((1/2:ℝ)*B)≤3*N∧
      Real.exp ((1/2:ℝ)*B)≤3*(N/T)∧
      (17/4:ℝ)*N≤Real.exp ((16/5:ℝ)*B):=by
  dsimp only
  have hBr:(30:ℝ)≤B:=by exact_mod_cast hB
  have hwin:=(xdM hB hT hlog).2.1 k hk
  have hmin:Real.exp ((9/10:ℝ)*B)≤Real.exp ((k:ℝ)*Real.log 2):=
    Real.exp_le_exp.mpr hwin.1.1
  have hmax:Real.exp ((k:ℝ)*Real.log 2)≤Real.exp ((5/2:ℝ)*B):=
    Real.exp_le_exp.mpr hwin.1.2
  have hdiv:Real.exp ((9/10:ℝ)*B)≤Real.exp ((k:ℝ)*Real.log 2)/T:=by
    have he:=Real.exp_le_exp.mpr hwin.2.1
    rwa [Real.exp_log (div_pos (Real.exp_pos _) (lt_of_lt_of_le zero_lt_one hT))] at he
  have hone:1≤Real.exp ((9/10:ℝ)*B):=Real.one_le_exp_iff.mpr (by linarith)
  have hmid:Real.exp ((1/2:ℝ)*B)≤Real.exp ((9/10:ℝ)*B):=
    Real.exp_le_exp.mpr (by linarith)
  have aZ:(17/4:ℝ)≤Real.exp ((7/10:ℝ)*B):=by
    have hh:=Real.add_one_le_exp ((7/10:ℝ)*B)
    linarith
  refine ⟨hone.trans hmin,hone.trans hdiv,by linarith,by linarith,?_⟩
  calc
    _≤Real.exp ((7/10:ℝ)*B)*Real.exp ((5/2:ℝ)*B):=
      mul_le_mul aZ hmax (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _:=by rw [← Real.exp_add]; congr 1; ring
open Classical in
theorem xkU
    (ac:PI.xaP)
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ T:ℝ,1≤T→ Real.log T≤(B:ℝ)/10→
          ∀ k∈xaw (xau B T) (xal B T),
          ∀ (C:ℝ) (j:ℕ),0≤C→ j ≠ 0→
          ∀ g h:(xaa B→ Bool)→ℝ,
          (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
          let N:=Real.exp ((k:ℝ)*Real.log 2)
          xdB B L j τ C
            (Ico (xbh N) (xbi N))
            (Ico (xbh (N/T)) (xbi (N/T))) g h
            (fun a b c => xbq B (Real.log (N/T)/B)
              (a/N) (b/N) (c/(N/T))) ≤
            K/((B:ℝ)*T)*xas 24 j*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,hbox⟩ :=xpq ac hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hbox⟩ :=hbox L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hbox,eventually_ge_atTop 30] with B hb hB
  intro T hT hlog k hk C j hC hj g h hg hh
  have hs:=xkZ hB hT hlog hk
  dsimp only at hs ⊢
  apply hb C _ T j hC hs.1 (lt_of_lt_of_le zero_lt_one hT) hs.2.1 hj
    hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 g h hg hh
  intro a _ b _ c _
  unfold xbq
  have h1:=xcZ
    (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B+
      Real.log (c/(Real.exp ((k:ℝ)*Real.log 2)/T))/B)
  have h2:=xgb (a/Real.exp ((k:ℝ)*Real.log 2))
    (b/Real.exp ((k:ℝ)*Real.log 2)) (c/(Real.exp ((k:ℝ)*Real.log 2)/T))
  rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
  exact (mul_le_mul h1.2 h2.2 h2.1 zero_le_one).trans_eq (mul_one 1)
end
section
open Finset
open Classical in
noncomputable def xdf (B L j:ℕ) (τ C T:ℝ)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ):ℝ:=
  if xbx B L τ C a b c then 0 else
    |(B:ℝ)*xbu B j T g h c b a|
open Classical in
noncomputable def xcN (B L j:ℕ) (τ C T N:ℝ)
    (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ):ℝ:=
  if xbx B L τ C a b c then 0 else
    |(B:ℝ)*xbO B j T N g h c b a|
open Classical in
theorem xkI (B L j:ℕ) (τ C:ℝ) {T N:ℝ}
    (hT:0 < T) (hN:0 < N) (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ) :
    xcN B L j τ C T N g h c b a =
      xdf B L j τ C T g h c b a*xby (c/(N/T)):=by
  unfold xcN xdf
  rw [xeT B j hT hN]
  by_cases hr:xbx B L τ C a b c
  · simp only [hr,ite_true,zero_mul]
  · simp only [hr,ite_false]
    rw [← mul_assoc,abs_mul,abs_of_nonneg (xgy _).1]
open Classical in
theorem xkJ (B L j:ℕ) (τ C:ℝ) {T N:ℝ}
    (hT:0 < T) (hN:0 < N) (g h:(xaa B→ Bool)→ℝ) (c b a:ℕ)
    (hn:xcN B L j τ C T N g h c b a ≠ 0) :
    c∈ Ioc ⌊(1/4:ℝ)*(N/T)⌋₊ ⌊(17/4:ℝ)*(N/T)⌋₊∧
    b∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊∧
    a∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊:=by
  apply xeU B j hT hN g h
  intro hz
  exact hn (by simp [xcN,hz])
open Classical in
theorem xkK (B L j:ℕ) (τ C T N:ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    (∑ c∈ Ioc ⌊(1/4:ℝ)*(N/T)⌋₊ ⌊(17/4:ℝ)*(N/T)⌋₊,
      ∑ b∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊,
      ∑ a∈ Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊,
        xcN B L j τ C T N g h c b a) =
    xdB B L j τ C
      (Ico (xbh N) (xbi N))
      (Ico (xbh (N/T)) (xbi (N/T))) g h
      (fun a b c => xbq B (Real.log (N/T)/B)
        (a/N) (b/N) (c/(N/T))):=by
  have hi (a b:ℕ):Ico (a+1) (b+1)=Ioc a b:=by
    ext n
    simp only [mem_Ico,mem_Ioc]
    omega
  unfold xdB
  simp only [xbh,xbi,hi]
  rw [sum_comm]
  simp_rw [sum_comm (s:=Ioc ⌊(1/4:ℝ)*(N/T)⌋₊ ⌊(17/4:ℝ)*(N/T)⌋₊)
    (t:=Ioc ⌊(1/4:ℝ)*N⌋₊ ⌊(17/4:ℝ)*N⌋₊)]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  unfold xcN xbO
  by_cases hr:xbx B L τ C a b c
  · rw [if_pos hr,if_neg (show ¬ (a=b+j*c∧
        ¬ xbx B L τ C a b c) from fun hh => hh.2 hr)]
  · rw [if_neg hr]
    by_cases he:a=b+j*c
    · rw [if_pos he,if_pos ⟨he,hr⟩]
      congr 1
      ring
    · rw [if_neg he,if_neg (fun hh => he hh.1)]
      simp only [mul_zero,abs_zero]
open Classical in
theorem xkP {B:ℕ} (hB:30≤B) {T:ℝ}
    (hT:1≤T) (ar:Real.log T≤(B:ℝ)/10) (L j U V:ℕ) (τ C:ℝ)
    (g h:(xaa B→ Bool)→ℝ)
    (hU : ∀ k∈xaw (xau B T) (xal B T),
      ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)
    (hV : ∀ k∈xaw (xau B T) (xal B T),
      ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V) :
    (∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
      xdf B L j τ C T g h c b a) =
    ∑ k∈xaw (xau B T) (xal B T),
      xdB B L j τ C
        (Ico (xbh (Real.exp ((k:ℝ)*Real.log 2)))
          (xbi (Real.exp ((k:ℝ)*Real.log 2))))
        (Ico (xbh (Real.exp ((k:ℝ)*Real.log 2)/T))
          (xbi (Real.exp ((k:ℝ)*Real.log 2)/T))) g h
        (fun a b c => xbq B (Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B)
          (a/Real.exp ((k:ℝ)*Real.log 2)) (b/Real.exp ((k:ℝ)*Real.log 2))
          (c/(Real.exp ((k:ℝ)*Real.log 2)/T))):=by
  have av:=lt_of_lt_of_le zero_lt_one hT
  let S:=xaw (xau B T) (xal B T)
  obtain ⟨hLU,_,bj⟩ :=xdM hB hT ar
  symm
  simp_rw [← xkK]
  change (∑ k∈S,∑ c∈_,∑ b∈_,∑ a∈_,
    xcN B L j τ C T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a) = _
  calc
    _ = ∑ k∈S,∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        xcN B L j τ C T (Real.exp ((k:ℝ)*Real.log 2)) g h c b a:=by
      apply sum_congr rfl
      intro k hk
      apply xfp
      · intro n hn
        obtain ⟨hnl,hnu⟩ :=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hU k hk)⟩
      · intro n hn
        obtain ⟨hnl,hnu⟩ :=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨Nat.lt_of_le_of_lt (Nat.zero_le _) hnl,hnu.trans (hV k hk)⟩
      · exact xkJ B L j τ C av (Real.exp_pos _) g h
    _ = ∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        ∑ k∈S,xcN B L j τ C T
          (Real.exp ((k:ℝ)*Real.log 2)) g h c b a:=
      xfN S (Ioc 0 U) (Ioc 0 V) _
    _ = _:=by
      apply sum_congr rfl
      intro c hc
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro a _
      simp_rw [xkI B L j τ C av (Real.exp_pos _) g h c b a,
        div_div_eq_mul_div]
      rw [← mul_sum]
      by_cases he:xdf B L j τ C T g h c b a=0
      · simp [he]
      · have cK:xbu B j T g h c b a ≠ 0:=by
          intro hz
          exact he (by simp [xdf,hz])
        have hBp:0 < B:=lt_of_lt_of_le (by norm_num) hB
        obtain ⟨hlo,hhi⟩ :=xeS hBp j T g h c b a cK
        have hcp:(0:ℝ) < c:=by exact_mod_cast (mem_Ioc.mp hc).1
        obtain ⟨hcl,hcu⟩ :=bj c hcp hlo hhi
        rw [xfr hLU (c*T) hcl hcu,mul_one]
end
section
open Finset Filter
open scoped Topology
theorem xkT {B:ℕ} (hB:30≤B) {T:ℝ}
    (hT:1≤T) (hlog:Real.log T≤(B:ℝ)/10) :
    ((xaw (xau B T) (xal B T)).card:ℝ)≤5*B:=by
  have hBr:(30:ℝ)≤B:=by exact_mod_cast hB
  have aS:(1/2:ℝ)≤Real.log 2:=by linarith [Real.log_two_gt_d9]
  have hnon:0≤(2*(B:ℝ)+Real.log T)/Real.log 2:=
    div_nonneg (by linarith [Real.log_nonneg hT]) (by linarith)
  have cq:=Nat.ceil_lt_add_one hnon
  have bU:(2*(B:ℝ)+Real.log T)/Real.log 2≤(21/5:ℝ)*B:=by
    apply (div_le_iff₀ (by linarith:0 < Real.log 2)).mpr
    nlinarith
  have hU:(xal B T:ℝ)≤5*B:=by
    simp only [xal,Nat.cast_add,Nat.cast_one]
    linarith
  have ai:(xaw (xau B T) (xal B T)).card ≤
      xal B T:=by
    unfold xaw
    exact card_image_le.trans (by rw [Nat.card_Ico]; exact Nat.sub_le _ _)
  exact (by exact_mod_cast ai :
    ((xaw (xau B T) (xal B T)).card:ℝ) ≤
      xal B T).trans hU
open Classical in
theorem xip
    (ac:PI.xaP)
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ T:ℝ,1≤T→ Real.log T≤(B:ℝ)/10→
          ∀ (C:ℝ) (j U V:ℕ),0≤C→ j ≠ 0→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
          ∀ g h:(xaa B→ Bool)→ℝ,
          (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
          (∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
            xdf B L j τ C T g h c b a) ≤
            K/T*xas 24 j*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,hbox⟩ :=xkU ac hM
  refine ⟨5*K,by positivity,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,hbox⟩ :=hbox L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [hbox,eventually_ge_atTop 30] with B hb hB
  intro T hT hlog C j U V hC hj hU hV g h hg hh
  rw [xkP hB hT hlog L j U V τ C g h hU hV]
  have hT0:0 < T:=lt_of_lt_of_le zero_lt_one hT
  have hB0:(0:ℝ) < B:=by exact_mod_cast (show 0 < B by omega)
  have hA0:0≤K/((B:ℝ)*T)*xas 24 j*
      (ε B+Real.exp (-(1/10:ℝ)*C)):=by
    apply mul_nonneg
    · exact mul_nonneg (by positivity)
        (zero_le_one.trans (xdl (by norm_num) j))
    · exact add_nonneg (hε0 B) (Real.exp_pos _).le
  calc
    _ ≤ ∑ _k∈xaw (xau B T) (xal B T),
        K/((B:ℝ)*T)*xas 24 j*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
      apply sum_le_sum
      intro k hk
      exact hb T hT hlog k hk C j hC hj g h hg hh
    _=((xaw (xau B T) (xal B T)).card:ℝ)*
        (K/((B:ℝ)*T)*xas 24 j*(ε B+Real.exp (-(1/10:ℝ)*C))):=by
      rw [sum_const,nsmul_eq_mul]
    _≤(5*(B:ℝ))*(K/((B:ℝ)*T)*xas 24 j*
        (ε B+Real.exp (-(1/10:ℝ)*C))):=
      mul_le_mul_of_nonneg_right (xkT hB hT hlog) hA0
    _ = _:=by field_simp
end
section
open Finset
open Classical in
noncomputable def xbV (B L j:ℕ) (τ C:ℝ) (T V:ℕ)
    (a b:ℕ):ℝ:=
  B*∑ c∈ Ioc 0 V,if xbx B L τ C a b c then
    xaQ B j T c b a else 0
open Classical in
theorem xfD (B L j:ℕ) (τ C:ℝ) (T V a b:ℕ) :
    0≤xbV B L j τ C T V a b∧
      xbV B L j τ C T V a b≤xbP B j T V a b:=by
  unfold xbV xbP
  have bf (c:ℕ) :
      0≤(if xbx B L τ C a b c then xaQ B j T c b a else 0)∧
      (if xbx B L τ C a b c then xaQ B j T c b a else 0) ≤
        xaQ B j T c b a:=by
    split_ifs
    · exact ⟨(xdn ..).1,le_rfl⟩
    · exact ⟨le_rfl,(xdn ..).1⟩
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (sum_nonneg (fun c _ => (bf c).1)),
    mul_le_mul_of_nonneg_left (sum_le_sum (fun c _ => (bf c).2)) (Nat.cast_nonneg _)⟩
open Classical in
theorem xjD (B L j:ℕ) (τ C:ℝ) (T V:ℕ)
    {A D:Finset ℕ} (hA:A ⊆ xaa B) (hD:D ⊆ xaa B) :
    xcA B L j τ C T V A D =
      if (∏ p∈A,p).Coprime (∏ p∈D,p) then
        xbV B L j τ C T V (∏ p∈D,p) (∏ p∈A,p) else 0:=by
  unfold xcA xbV xcU
  simp only [xbx,xeh hA,
    xeh hD]
  by_cases hc:(∏ p∈A,p).Coprime (∏ p∈D,p)
  · simp_rw [ite_and,if_pos hc]
    by_cases ha:xaf B L τ C A
    all_goals by_cases hd:xaf B L τ C D
    all_goals simp only [ha,hd,ite_true,ite_false,sum_const_zero,mul_zero]
  · simp_rw [ite_and,if_neg hc]
    simp only [sum_const_zero,mul_zero,ite_self]
end
section
open Finset
open Classical in
theorem xoZ (B:ℕ) (g h:Finset ℕ→ℝ) (f:ℕ→ℕ→ℝ) :
    xaG B g h (xbJ (xaa B)
      (fun A D => f (∏ p∈A,p) (∏ p∈D,p))) =
    ∑ a∈xao (xaa B),
      ∑ b∈xao (xaa B),
        xah (xaa B) g a*
        xah (xaa B) h b*f a b:=by
  let P:=xaa B
  let μ:=xac P (fun p => 1/(p:ℝ))
  have hone (a:ℕ) :
      (∑ b∈xao P,xah P h b*f a b) =
      ∑ R∈P.powerset,μ R*h R*∑ D∈P.powerset,xaj R D*f a (∏ p∈D,p):=
    xfJ P h (f a)
  symm
  calc
    _ = ∑ a∈xao P,xah P g a*
        (∑ b∈xao P,xah P h b*f a b):=by
      simp only [P,mul_sum,mul_assoc]
    _ = ∑ a∈xao P,xah P g a*
        (∑ R∈P.powerset,μ R*h R*
          ∑ D∈P.powerset,xaj R D*f a (∏ p∈D,p)):=by
      simp_rw [hone]
    _ = ∑ S∈P.powerset,μ S*g S*
        ∑ A∈P.powerset,xaj S A*
          (∑ R∈P.powerset,μ R*h R*
            ∑ D∈P.powerset,xaj R D*f (∏ p∈A,p) (∏ p∈D,p)):=
      xfJ P g (fun a =>
        ∑ R∈P.powerset,μ R*h R*
          ∑ D∈P.powerset,xaj R D*f a (∏ p∈D,p))
    _ = _:=by
      unfold xaG xbJ
      simp_rw [mul_sum]
      conv_lhs => arg 2; ext S; rw [sum_comm]
      apply sum_congr rfl
      intro S _
      apply sum_congr rfl
      intro R _
      apply sum_congr rfl
      intro A _
      apply sum_congr rfl
      intro D _
      dsimp only [μ]
      ring
end
section
open Finset
open Classical in
theorem xog (P:Finset ℕ) (g h:Finset ℕ→ℝ)
    (f:ℕ→ℕ→ℝ) (I:Finset ℕ) (hI:xao P ⊆ I) :
    (∑ a∈I,∑ b∈I,xah P g a*xah P h b*f a b) =
    ∑ a∈xao P,∑ b∈xao P,
      xah P g a*xah P h b*f a b:=by
  symm
  calc
    _ = ∑ a∈I,∑ b∈xao P,
        xah P g a*xah P h b*f a b:=by
      apply sum_subset hI
      intro a _ ha
      rw [xfK P g a ha]
      simp only [zero_mul,sum_const_zero]
    _ = _:=by
      apply sum_congr rfl
      intro a _
      apply sum_subset hI
      intro b _ hb
      rw [xfK P h b hb]
      simp only [mul_zero,zero_mul]
end
section
open Finset
noncomputable def xbL (B L j:ℕ) (τ C:ℝ) (T V:ℕ)
    (q:ℕ→ℕ→ℝ) (A D:Finset ℕ):ℝ:=
  xcA B L j τ C T V A D*q (∏ p∈D,p) (∏ p∈A,p)
open Classical in
theorem xpM (B L j:ℕ) (τ C:ℝ) (T V:ℕ)
    (q:ℕ→ℕ→ℝ) (g h:Finset ℕ→ℝ) :
    xaG B g h (xbJ (xaa B)
      (xbL B L j τ C T V q)) =
    ∑ a∈xao (xaa B),
      ∑ b∈xao (xaa B),
        if b.Coprime a then xah (xaa B) h a*
          xah (xaa B) g b*
          (xbV B L j τ C T V a b*q a b) else 0:=by
  have hk:xbJ (xaa B) (xbL B L j τ C T V q) =
      xbJ (xaa B) (fun A D =>
        if (∏ p∈A,p).Coprime (∏ p∈D,p) then
          xbV B L j τ C T V (∏ p∈D,p) (∏ p∈A,p)*
            q (∏ p∈D,p) (∏ p∈A,p) else 0):=by
    funext S R
    unfold xbJ
    apply sum_congr rfl
    intro A hA
    apply sum_congr rfl
    intro D hD
    rw [xbL,xjD B L j τ C T V
      (mem_powerset.mp hA) (mem_powerset.mp hD)]
    dsimp only
    by_cases hc:(∏ p∈A,p).Coprime (∏ p∈D,p)
    · rw [if_pos hc,if_pos hc]
    · rw [if_neg hc,if_neg hc,zero_mul]
  rw [hk,xoZ B g h (fun b a =>
    if b.Coprime a then xbV B L j τ C T V a b*q a b else 0),sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  by_cases hc:b.Coprime a
  · rw [if_pos hc,if_pos hc]
    ring
  · rw [if_neg hc,if_neg hc,mul_zero]
open Classical in
noncomputable def xdE (B j:ℕ) (T:ℝ) (U V:ℕ)
    (q:ℕ→ℕ→ℝ) (g h:(xaa B→ Bool)→ℝ):ℝ:=
  B*∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
    xbu B j T g h c b a*q a b
open Classical in
noncomputable def xdX (B L j:ℕ) (τ C T:ℝ) (U V:ℕ)
    (q:ℕ→ℕ→ℝ) (g h:(xaa B→ Bool)→ℝ):ℝ:=
  B*∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
    if xbx B L τ C a b c then
      xbu B j T g h c b a*q a b else 0
open Classical in
theorem xpQ (B L j:ℕ) (τ C:ℝ)
    (T U V:ℕ) (hU:(∏ p∈xaa B,p)≤U)
    (q:ℕ→ℕ→ℝ) (g h:(xaa B→ Bool)→ℝ) :
    xdX B L j τ C T U V q g h =
    ∑ a∈xao (xaa B),
      ∑ b∈xao (xaa B),
        xah (xaa B) (xad (xaa B) g) a*
        xah (xaa B) (xad (xaa B) h) b*
        (xbV B L j τ C T V a b*q a b):=by
  rw [← xog (xaa B) _ _ _ (Ioc 0 U)
    (xhi (xbA B) hU)]
  unfold xdX xbV
  simp_rw [xfY,mul_sum,sum_mul]
  conv_lhs => arg 2; ext c; rw [sum_comm]
  rw [sum_comm]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [mul_sum]
  apply sum_congr rfl
  intro c _
  split_ifs <;> ring
open Classical in
theorem xpR (B L j:ℕ) (τ C T:ℝ) (U V:ℕ)
    (q:ℕ→ℕ→ℝ) (hq : ∀ a b,|q a b| ≤ 1)
    (g h:(xaa B→ Bool)→ℝ) :
    |xdE B j T U V q g h-
        xdX B L j τ C T U V q g h| ≤
      ∑ c∈ Ioc 0 V,∑ b∈ Ioc 0 U,∑ a∈ Ioc 0 U,
        xdf B L j τ C T g h c b a:=by
  unfold xdE xdX
  simp_rw [mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro c _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro b _
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro a _
  unfold xdf
  split_ifs
  · simp
  · simp only [mul_zero,sub_zero]
    rw [← mul_assoc,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hq a b) (abs_nonneg _)).trans_eq (mul_one _)
end
section
open Finset Filter
open Classical in
theorem xhf (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    (z:ℝ) (F:ℕ→ℕ→ℝ) :
    (∑ a∈xao P,∑ b∈xao P,
      xbI P z a*xbI P z b*F a b) =
      ∑ A∈P.powerset,∑ D∈P.powerset,
        xac P (fun p => z/p) A*
          xac P (fun p => z/p) D*F (∏ p∈A,p) (∏ p∈D,p):=by
  calc
    _ = ∑ a∈xao P,xbI P z a*
        (∑ b∈xao P,xbI P z b*F a b):=by
      simp_rw [mul_sum,mul_assoc]
    _ = ∑ A∈P.powerset,xac P (fun p => z/p) A*
        (∑ D∈P.powerset,xac P (fun p => z/p) D*
          F (∏ p∈A,p) (∏ p∈D,p)):=by
      rw [xhg P hP]
      simp_rw [xhg P hP]
    _ = _:=by simp_rw [mul_sum,mul_assoc]
open Classical in
theorem xlN (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    {N:ℕ} (hN:N ≠ 0) (hcut : ∀ p∈P,N < p) :
    (∑ a∈xao P,∑ b∈xao P,
      xbI P (1/2) a*xbI P (1/2) b*
        (if a.Coprime b then 0 else 1))≤1/(4*N:ℝ):=by
  rw [xhf P hP]
  have he:(∑ A∈P.powerset,∑ D∈P.powerset,
      xac P (fun p => (1/2:ℝ)/p) A*
        xac P (fun p => (1/2:ℝ)/p) D*
          (if (∏ p∈A,p).Coprime (∏ p∈D,p) then 0 else 1)) =
      xbG (xcD P (fun p => (1/2:ℝ)/p) (fun p => (1/2:ℝ)/p))
        (fun x => ¬(∏ p∈x.1.val,p).Coprime (∏ p∈x.2.val,p)):=by
    classical
    simp only [xbG,xcD,Fintype.sum_prod_type]
    have hout:=sum_coe_sort P.powerset (fun A =>
      ∑ D:P.powerset,if ¬(∏ p∈A,p).Coprime (∏ p∈D.val,p) then
        xac P (fun p => (1/2:ℝ)/p) A*
          xac P (fun p => (1/2:ℝ)/p) D.val else 0)
    convert! hout.symm using 1
    apply sum_congr rfl
    intro A _
    have hin:=sum_coe_sort P.powerset (fun D =>
      if ¬(∏ p∈A,p).Coprime (∏ p∈D,p) then
        xac P (fun p => (1/2:ℝ)/p) A*
          xac P (fun p => (1/2:ℝ)/p) D else 0)
    rw [hin]
    apply sum_congr rfl
    intro D _
    by_cases h:(∏ p∈A,p).Coprime (∏ p∈D,p) <;> simp [h]
  rw [he]
  exact xlO P hP hN hcut
open Classical in
theorem xof (P:Finset ℕ) (hP : ∀ p∈P,p.Prime)
    {N:ℕ} (hN:N ≠ 0) (hcut : ∀ p∈P,N < p)
    (g h:(P→ Bool)→ℝ) (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1)
    (F:ℕ→ℕ→ℝ) {L:ℝ} (hL:0≤L) (hF : ∀ a b,|F a b| ≤ L) :
    |(∑ a∈xao P,∑ b∈xao P,
      xah P (xad P g) a*
        xah P (xad P h) b*F a b)-
      (∑ a∈xao P,∑ b∈xao P,
        if a.Coprime b then xah P (xad P g) a*
          xah P (xad P h) b*F a b else 0)| ≤ L/(4*N:ℝ):=by
  let γ:=xah P (xad P g)
  let δ:=xah P (xad P h)
  let p:=xbI P (1/2)
  have hg' (a:ℕ) : |γ a| ≤ p a:=xeO hP (fun S _ => hg _) a
  have hh' (b:ℕ) : |δ b| ≤ p b:=xeO hP (fun S _ => hh _) b
  have hp (a:ℕ):0≤p a:=(abs_nonneg _).trans (hg' a)
  change |(∑ a∈xao P,∑ b∈xao P,γ a*δ b*F a b)-
    (∑ a∈xao P,∑ b∈xao P,
      if a.Coprime b then γ a*δ b*F a b else 0)| ≤ _
  have he:(∑ a∈xao P,∑ b∈xao P,γ a*δ b*F a b)-
      (∑ a∈xao P,∑ b∈xao P,
        if a.Coprime b then γ a*δ b*F a b else 0) =
      ∑ a∈xao P,∑ b∈xao P,
        if a.Coprime b then 0 else γ a*δ b*F a b:=by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro b _
    split_ifs <;> ring
  rw [he]
  calc
    _ ≤ ∑ a∈xao P,∑ b∈xao P,
        |if a.Coprime b then 0 else γ a*δ b*F a b|:=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun a _ => abs_sum_le_sum_abs _ _))
    _ ≤ ∑ a∈xao P,∑ b∈xao P,
        p a*p b*L*(if a.Coprime b then 0 else 1):=by
      apply sum_le_sum
      intro a _
      apply sum_le_sum
      intro b _
      by_cases hab:a.Coprime b
      · rw [if_pos hab,if_pos hab,abs_zero,mul_zero]
      · simp only [hab,ite_false,mul_one,abs_mul]
        exact mul_le_mul (mul_le_mul (hg' a) (hh' b) (abs_nonneg _) (hp a))
          (hF a b) (abs_nonneg _) (mul_nonneg (hp a) (hp b))
    _=L*(∑ a∈xao P,∑ b∈xao P,
        p a*p b*(if a.Coprime b then 0 else 1)):=by
      simp_rw [mul_sum]
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      ring
    _≤L*(1/(4*N:ℝ)):=mul_le_mul_of_nonneg_left (xlN P hP hN hcut) hL
    _ = _:=by ring
open Classical in
theorem xid (B j:ℕ) (T:ℝ) (V:ℕ)
    (g h:(xaa B→ Bool)→ℝ) :
    (∑ x:xaa B→ Bool,∑ z:xaa B→ Bool,
      xag (xaa B) x*xag (xaa B) z*g x*h z*
        xdY B j T V x z) =
    ∑ a∈xao (xaa B),
      ∑ b∈xao (xaa B),
        xah (xaa B) (xad (xaa B) g) a*
          xah (xaa B) (xad (xaa B) h) b*
            xbP B j T V a b:=by
  have hinner (x z:xaa B→ Bool) :
      (∑ y:xaa B→ Bool,∑ w:xaa B→ Bool,
        xaZ x y*xaZ z w*
          xbP B j T V
            (xbE (xaa B) y)
            (xbE (xaa B) w)) =
      xdY B j T V x z:=by
    unfold xbP xdY
    simp_rw [mul_sum]
    simp_rw [sum_comm (s:=univ) (t:=Ioc 0 V)]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro y _
    apply sum_congr rfl
    intro w _
    ring
  rw [xhu (xaa B) g h
    (xbP B j T V) _ _ (Subset.refl _) (Subset.refl _)]
  simp_rw [hinner]
theorem xim :
    Filter.Tendsto (fun B:ℕ => (xca B:ℝ)*
      (((B:ℝ)*xaq B)/(4*(xab B:ℝ))))
      Filter.atTop (nhds 0):=by
  have ht:=((tendsto_pow_atTop (by norm_num:(997:ℕ) ≠ 0)).comp
    tendsto_natCast_atTop_atTop :
      Filter.Tendsto (fun B:ℕ => (B:ℝ)^997) Filter.atTop Filter.atTop)
  have hlim:Filter.Tendsto (fun B:ℕ => (1/4:ℝ)*((B:ℝ)^997)⁻¹)
      Filter.atTop (nhds 0):=by
    simpa using (tendsto_inv_atTop_zero.comp ht).const_mul (1/4:ℝ)
  apply squeeze_zero'
    (Filter.Eventually.of_forall fun B => mul_nonneg (Nat.cast_nonneg _)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (xbe _))
        (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))) _ hlim
  filter_upwards [xgs,xie,
    Filter.eventually_gt_atTop 1] with B af hmul hB
  have hBr:(1:ℝ) < B:=by exact_mod_cast hB
  have hB0:(0:ℝ) < B:=by linarith
  have hT:(xca B:ℝ)≤B:=hmul.2.2.trans (by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hBr.le (by norm_num:(8/25:ℝ)≤1)))
  calc
    _≤(B:ℝ)*(((B:ℝ)*B)/(4*(xab B:ℝ))):=by
      apply mul_le_mul hT
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left af hB0.le)
          (by positivity)
      · exact div_nonneg (mul_nonneg hB0.le (xbe B)) (by positivity)
      · exact hB0.le
    _=(1/4:ℝ)*((B:ℝ)^997)⁻¹:=by
      simp only [xab,Nat.cast_pow]
      have hp:(B:ℝ)^1000=(B:ℝ)^997*(B:ℝ)^3:=by rw [← pow_add]
      rw [hp]
      field_simp
end
section
open Finset Filter
open scoped Topology
open Classical in
theorem xpJ {B j:ℕ} (hB:0 < B) (hj:0 < j)
    (L T U V:ℕ) (τ C:ℝ) (hU:(∏ p∈xaa B,p)≤U)
    (q:ℕ→ℕ→ℝ) (hq : ∀ a b,|q a b| ≤ 1)
    (g h:(xaa B→ Bool)→ℝ)
    (hg : ∀ x,|g x| ≤ 1) (hh : ∀ x,|h x| ≤ 1) :
    |xaG B (xad (xaa B) g) (xad (xaa B) h)
        (xbJ (xaa B) (xbL B L j τ C T V q))-
      xdX B L j τ C T U V q h g| ≤
      ((B:ℝ)*xaq B)/(4*(xab B:ℝ)):=by
  rw [abs_sub_comm,xpQ B L j τ C T U V hU,
    xpM]
  have he :
      (∑ a∈xao (xaa B),
        ∑ b∈xao (xaa B),
          if b.Coprime a then
            xah (xaa B) (xad (xaa B) h) a*
            xah (xaa B) (xad (xaa B) g) b*
            (xbV B L j τ C T V a b*q a b) else 0) =
      ∑ a∈xao (xaa B),
        ∑ b∈xao (xaa B),
          if a.Coprime b then
            xah (xaa B) (xad (xaa B) h) a*
            xah (xaa B) (xad (xaa B) g) b*
            (xbV B L j τ C T V a b*q a b) else 0:=by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases hc:a.Coprime b
    · rw [if_pos hc.symm,if_pos hc]
    · rw [if_neg (fun hba => hc hba.symm),if_neg hc]
  rw [he]
  apply xof (xaa B) (xbA B)
    (show xab B ≠ 0 by exact pow_ne_zero _ (Nat.ne_of_gt hB))
    (fun p hp => by exact_mod_cast (mem_filter.mp hp).2) h g hh hg
    (fun a b => xbV B L j τ C T V a b*q a b) (mul_nonneg (Nat.cast_nonneg _) (xbe B))
  intro a b
  rw [abs_mul,abs_of_nonneg (xfD B L j τ C T V a b).1]
  calc
    _≤xbV B L j τ C T V a b:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hq a b)
        (xfD B L j τ C T V a b).1
    _ ≤ _:=(xfD B L j τ C T V a b).2.trans
      (xif B hj T V a b).2
end
section
open Finset Filter
open scoped Topology
theorem xik [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    {t η:ℝ} (ht:0 < t) (hη:0 < η) :
    ∀ δ:ℝ,0 < δ→∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,0 < T→η*T≤j→∀ S:Finset ℤ,
      (∀ k∈S,(k:ℝ)*t∈Set.Icc ((9/10:ℝ)*B) ((5/2:ℝ)*B))→
      (∀ k∈S,Real.log (Real.exp ((k:ℝ)*t)/T)∈
        Set.Icc ((9/10:ℝ)*B) ((11/5:ℝ)*B))→
      ∀ s:ℤ→ℝ,(∀ k∈S,|s k| ≤ 3)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xat B j (1/4) (17/4) (1/4) (17/4) T t S
        (fun k x y z => xbq B (s k) x y z) g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*
            g x*h y*xct P m B j c H T t S s x y)| ≤
        ε B+δ*(T/j)*singularSeries j∧
        ∀ x y,|xct P m B j c H T t S s x y| ≤ C₀:=by
  obtain ⟨C,hC,bq⟩ :=xfZ
  obtain ⟨D,hD,ε₀,aY,ah⟩ :=xeP hM hMP ht hη
  have bv:Tendsto (fun B:ℕ => C/(B:ℝ)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  intro δ hδ
  obtain ⟨P,c,hc,H,m,hm,C₀,ak,ε₁,bA,aj⟩ :=xoM
    hM hMP xda xih ht hη
    (δ/2) (by positivity)
  have aP : ∀ᶠ B:ℕ in atTop,(C/(B:ℝ))*D ≤ δ/2:=
    (bv.mul_const D).eventually_le_const (by simpa using half_pos hδ)
  refine ⟨P,c,hc,H,m,hm,C₀,ak,fun B => ε₁ B+(C/(B:ℝ))*ε₀ B,?_,?_⟩
  · simpa using bA.add (bv.mul aY)
  filter_upwards [aj,ah,aP,eventually_gt_atTop 0] with B hb aT hbud hB
  intro j _ Q hQ af hcut T hT hlag S hbox hlog s hs g h hg hh
  obtain ⟨az,aa⟩ :=hb j Q hQ af hcut T hT hlag S hbox hlog s hs g h hg hh
  refine ⟨?_,aa⟩
  let A:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => xbq B (s k) x y z) g h
  let A₀:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun k x y z => xda ![x,y,z,s k]*xaF x y z) g h
  let V:=xat B j (1/4) (17/4) (1/4) (17/4) T t S
    (fun _ x y z => xaF x y z) (fun _ => 1) (fun _ => 1)
  let K:=(singularSeries j/(j:ℝ))*(∑ x,∑ y,
    xag (xaa B) x*xag (xaa B) y*g x*h y*
      xct P m B j c H T t S s x y)
  have aQ : |A-A₀| ≤ (C/(B:ℝ))*V:=by
    change |xat B j (1/4) (17/4) (1/4) (17/4) T t S _ g h-
      xat B j (1/4) (17/4) (1/4) (17/4) T t S _ g h| ≤ _
    rw [← xeC,← xeB]
    apply xeA _ _ _ _ _ _ _ _ _ _ _ g h hg hh
    intro k _ x y z
    rw [xii]
    exact bq B hB (s k) x y z
  have hV:T*V ≤ ε₀ B+D*(T/j)*singularSeries j:=
    aT j Q hQ af hcut T hT hlag S hbox hlog
  have dg : T*|A-A₀| ≤ (C/(B:ℝ))*(ε₀ B+D*(T/j)*singularSeries j):=by
    calc
      _≤T*((C/(B:ℝ))*V):=mul_le_mul_of_nonneg_left aQ hT.le
      _=(C/(B:ℝ))*(T*V):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left hV (div_nonneg hC (Nat.cast_nonneg B))
  have hSp:=(xcF hMP j).1
  have cQ:=mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbud (show 0≤T/(j:ℝ) by positivity)) hSp
  have da : T*|A₀-K| ≤ ε₁ B+(δ/2)*(T/j)*singularSeries j:=az
  change T*|A-K| ≤ _
  have htri:=mul_le_mul_of_nonneg_left (abs_sub_le A A₀ K) hT.le
  nlinarith
end
section
open Finset Filter
open scoped Topology
noncomputable def xeV (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B j:ℕ) (c:(Fin 4→₀ ℕ)→ℕ→ℝ)
    (H:(Fin 4→₀ ℕ)→ℕ) (T:ℝ) :
    (xaa B→ Bool)→(xaa B→ Bool)→ℝ:=
  xct P m B j c H T (Real.log 2)
    (xaw (xau B T) (xal B T))
    (fun k => Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B)
theorem xij [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    {η:ℝ} (hη:0 < η) :
    ∀ δ:ℝ,0 < δ→∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ H m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧∀ᶠ B:ℕ in atTop,
      ∀ j:ℕ,[NeZero j]→∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
      ∀ T:ℝ,1≤T→ Real.log T≤(B:ℝ)/10→η*T≤j→
      ∀ U V:ℕ,
      (∀ k∈xaw (xau B T) (xal B T),
        ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
      (∀ k∈xaw (xau B T) (xal B T),
        ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      T*|xbN B j T U V g h-
        (singularSeries j/(j:ℝ))*(∑ x,∑ y,
          xag (xaa B) x*xag (xaa B) y*g x*h y*
            xeV P m B j c H T x y)| ≤ ε B+δ*(T/j)*singularSeries j∧
        ∀ x y,|xeV P m B j c H T x y| ≤ C₀:=by
  intro δ hδ
  obtain ⟨P,c,hc,H,m,hm,C₀,ak,ε,hε,aj⟩ :=xik
    hM hMP (Real.log_pos (by norm_num:(1:ℝ) < 2)) hη δ hδ
  refine ⟨P,c,hc,H,m,hm,C₀,ak,ε,hε,?_⟩
  filter_upwards [aj,eventually_ge_atTop 30] with B hb hB
  intro j _ Q hQ af hcut T hT ar hlag U V hU hV g h hg hh
  obtain ⟨_,aV,_⟩ :=xdM hB hT ar
  let S:=xaw (xau B T) (xal B T)
  let s:=fun k:ℤ => Real.log (Real.exp ((k:ℝ)*Real.log 2)/T)/B
  have am:(0:ℝ) < B:=by exact_mod_cast (lt_of_lt_of_le (by norm_num:0 < 30) hB)
  have hs : ∀ k∈S,|s k| ≤ 3:=by
    intro k hk
    rw [abs_le]
    constructor
    · apply (le_div_iff₀ am).mpr
      nlinarith [(aV k hk).2.1]
    · apply (div_le_iff₀ am).mpr
      nlinarith [(aV k hk).2.2]
  have he:=hb j Q hQ af hcut T (lt_of_lt_of_le zero_lt_one hT) hlag S
    (fun k hk => (aV k hk).1) (fun k hk => (aV k hk).2) s hs g h hg hh
  rw [xil hB hT ar j U V g h hU hV] at he
  exact he
end
section
open Finset Filter
open scoped Topology
theorem xin [hGiven:Fact LocalBounds]
    (hM:PI.xae)
    (hMP:PI.xaM)
    {η:ℝ} (hη:0 < η) :
    ∃ K:ℝ,0≤K∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
      ∀ᶠ B:ℕ in atTop,∀ j:ℕ,[NeZero j]→
        ∀ Q:ℕ,0 < Q→ j*Q≤B→(B:ℝ)^(2/5:ℝ)≤Q→
        ∀ T:ℝ,1≤T→ Real.log T≤(B:ℝ)/10→η*T≤j→
        ∀ U V:ℕ,
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
          T*xbN B j T U V (fun _ => 1) (fun _ => 1) ≤
            ε B+K*(T/j)*singularSeries j:=by
  obtain ⟨P,c,hc,H,m,hm,K,hK,ε,hε,az⟩ :=
    xij hM hMP hη 1 (by norm_num)
  refine ⟨K+1,by linarith,ε,hε,?_⟩
  filter_upwards [az] with B hb
  intro j _ Q hQ af hcut T hT hlog hlag U V hU hV
  obtain ⟨he,dt⟩ :=hb j Q hQ af hcut T hT hlog hlag U V hU hV
    (fun _ => 1) (fun _ => 1) (by simp) (by simp)
  let E:=∑ x,∑ y,xag (xaa B) x*
    xag (xaa B) y*xeV P m B j c H T x y
  have hE : |E| ≤ K:=xhb B _ dt
  have hSp:=(xcF hMP j).1
  have bd:0≤ singularSeries j/(j:ℝ):=div_nonneg hSp (Nat.cast_nonneg _)
  have dG:T*((singularSeries j/(j:ℝ))*E)≤T*((singularSeries j/(j:ℝ))*K):=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((le_abs_self E).trans hE) bd)
      (lt_of_lt_of_le zero_lt_one hT).le
  have herr:T*(xbN B j T U V (fun _ => 1) (fun _ => 1)-
      (singularSeries j/(j:ℝ))*E) ≤ ε B+(T/j)*singularSeries j:=by
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (lt_of_lt_of_le zero_lt_one hT).le).trans
      (by simpa only [mul_one,one_mul] using he)
  have hid:T*((singularSeries j/(j:ℝ))*K)=K*(T/j)*singularSeries j:=by ring
  rw [hid] at dG
  nlinarith
end
section
open Finset
open Classical in
theorem xio (B j T U V:ℕ)
    (hU:(∏ p∈xaa B,p)≤U) :
    (∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
      xac (xaa B) (fun p => (1/2:ℝ)/p) A*
      xac (xaa B) (fun p => (1/2:ℝ)/p) D*
      xbP B j T V (∏ p∈D,p) (∏ p∈A,p)) =
      xbN B j T U V (fun _ => 1) (fun _ => 1):=by
  have hs:=xhX B j T U V hU (fun _ => 1) (fun _ => 1)
  rw [xid] at hs
  have bL:xad (xaa B) (fun _ => (1:ℝ))=(fun _ => 1):=rfl
  rw [bL] at hs
  simp_rw [xfI] at hs
  rw [hs,xhf (xaa B) (xbA B)]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  ring
open Classical in
theorem xjE (B L j T U V:ℕ) (τ C:ℝ)
    (hU:(∏ p∈xaa B,p)≤U) :
    (∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
      xac (xaa B) (fun p => (1/2:ℝ)/p) A*
      xac (xaa B) (fun p => (1/2:ℝ)/p) D*
      xcA B L j τ C T V A D) ≤
      xbN B j T U V (fun _ => 1) (fun _ => 1):=by
  rw [← xio B j T U V hU]
  apply sum_le_sum
  intro A hA
  apply sum_le_sum
  intro D hD
  have hq : ∀ p∈xaa B,0≤(1/2:ℝ)/p∧(1/2:ℝ)/p≤1:=by
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (xbA B p hp).two_le
    exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
  exact mul_le_mul_of_nonneg_left (xfd B L j τ C T V A D).2
    (mul_nonneg (xbj (mem_powerset.mp hA) hq)
      (xbj (mem_powerset.mp hD) hq))
end
section
open Finset
open Classical in
theorem xjI {B L T H M V:ℕ} {τ C:ℝ}
    (hB:1 < B) (hT:0 < T) (hV : ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V)
    (i t:Fin M) (hit:i < t) (hH:H < t.val-i.val) (hjT:t.val-i.val < T)
    (q:ℕ→ℕ→ℝ)
    {S R:Finset ℕ} (hS:S ⊆ xaa B) (hR:R ⊆ xaa B) :
    xaR B L T H M τ C
      (fun e => xcp (xco B) (xcn T) e*
        q (xbk e) (xbd e)) i t S R =
      xbr B L τ C*xcv B L τ C
        (xbL B L (t.val-i.val) τ C T V q) S R:=by
  rw [xjG hB _ i t hit hS hR]
  unfold xcv xbL xcA
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro D _
  have he:=xnn (L:=L) (τ:=τ) (C:=C) (by omega:0 < B) hT hV (A:=A) (D:=D) hit hH hjT
  change (if xbt B L T H τ C ((i,t),(A,D)) then
    xaT B L τ C (xaJ ((i,t),(A,D)))*
      xcp (xco B) (xcn T) ((i,t),(A,D)) else 0) = _ at he
  by_cases ha:xaf B L τ C A
  all_goals by_cases hd:xaf B L τ C D
  all_goals by_cases hs:xaf B L τ C (S \ A)
  all_goals by_cases hr:xaf B L τ C (R \ D)
  all_goals simp only [ha,hd,hs,hr,and_self,and_true,and_false,
    ite_true,ite_false,mul_zero,zero_mul]
  by_cases had:xbt B L T H τ C ((i,t),(A,D))
  · rw [if_pos had] at he
    rw [if_pos had,← mul_sum,← he]
    change _=xbr B L τ C*
      (xaj S A*xaj R D*
        (B*(xaT B L τ C (xaJ ((i,t),(A,D)))*
          xcp (xco B) (xcn T) ((i,t),(A,D)))*
          q (xbk ((i,t),(A,D))) (xbd ((i,t),(A,D)))))
    ring
  · rw [if_neg had] at he
    rw [if_neg had,← mul_sum,← he]
    simp only [mul_zero,zero_mul]
end
section
open Finset Filter
open scoped Topology
theorem xpL (B L j:ℕ) (τ C:ℝ) (T V:ℕ)
    (q:ℕ→ℕ→ℝ) (hq : ∀ a b,0≤q a b∧q a b≤1) (A D:Finset ℕ) :
    0≤xbL B L j τ C T V q A D∧
      xbL B L j τ C T V q A D≤xcA B L j τ C T V A D:=by
  have hf:=(xfd B L j τ C T V A D).1
  exact ⟨mul_nonneg hf (hq _ _).1,
    (mul_le_mul_of_nonneg_left (hq _ _).2 hf).trans_eq (mul_one _)⟩
open Classical in
theorem xpU
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ C:ℝ,0≤C→∀ j T U V:ℕ,
          0 < T→ Real.log T≤(B:ℝ)/10→(∏ p∈xaa B,p)≤U→
          ∀ q:ℕ→ℕ→ℝ,(∀ a b,0≤q a b∧q a b≤1)→
          ∀ g h:Finset ℕ→ℝ,(∀ S,|g S| ≤ 1)→(∀ R,|h R| ≤ 1)→
          |xaG B g h (xbJ (xaa B)
              (xbL B L j τ C T V q))-
            xaG B g h (xcv B L τ C
              (xbL B L j τ C T V q))| ≤
          K*(ε B+Real.exp (-(1/10:ℝ)*C))*
            xbN B j T U V (fun _ => 1) (fun _ => 1):=by
  obtain ⟨K,hK,ap⟩ :=xnt hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,ap⟩ :=ap L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [ap,eventually_ge_atTop 30] with B hb hB
  intro C hC j T U V hT hlog hU q hq g h hg hh
  have hbnd:=xpL B L j τ C T V q hq
  have he:=hb C hC (xbL B L j τ C T V q)
    (fun A _ D _ => (hbnd A D).1)
    (fun A _ D _ hne => xjF hB hT hlog
      (left_ne_zero_of_mul hne)) g h hg hh
  have ah:(∑ A∈(xaa B).powerset,∑ D∈(xaa B).powerset,
      xac (xaa B) (fun p => (1/2:ℝ)/p) A*
      xac (xaa B) (fun p => (1/2:ℝ)/p) D*
      xbL B L j τ C T V q A D) ≤
      xbN B j T U V (fun _ => 1) (fun _ => 1):=by
    apply le_trans _ (xjE B L j T U V τ C hU)
    apply sum_le_sum
    intro A hA
    apply sum_le_sum
    intro D hD
    have hp : ∀ p∈xaa B,0≤(1/2:ℝ)/p∧(1/2:ℝ)/p≤1:=by
      intro p hp
      have hp2:(2:ℝ)≤p:=by exact_mod_cast (xbA B p hp).two_le
      exact ⟨by positivity,(div_le_one (by linarith)).mpr (by linarith)⟩
    exact mul_le_mul_of_nonneg_left (hbnd A D).2
      (mul_nonneg (xbj (mem_powerset.mp hA) hp)
        (xbj (mem_powerset.mp hD) hp))
  exact he.trans (mul_le_mul_of_nonneg_left ah
    (mul_nonneg hK.le (add_nonneg (hε0 B) (Real.exp_pos _).le)))
open Classical in
theorem xpT
    (ac:PI.xaP)
    (hM:PI.xae) :
    ∃ K:ℝ,0 < K∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ T:ℕ,0 < T→ Real.log T≤(B:ℝ)/10→
          ∀ (C:ℝ) (j U V:ℕ),0≤C→0 < j→(∏ p∈xaa B,p)≤U→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
          ∀ q:ℕ→ℕ→ℝ,(∀ a b,|q a b| ≤ 1)→
          ∀ g h:(xaa B→ Bool)→ℝ,
          (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
          |xaG B (xad (xaa B) g) (xad (xaa B) h)
              (xbJ (xaa B) (xbL B L j τ C T V q))-
            xdE B j T U V q h g| ≤
            ((B:ℝ)*xaq B)/(4*(xab B:ℝ))+
              K/T*xas 24 j*(ε B+Real.exp (-(1/10:ℝ)*C)):=by
  obtain ⟨K,hK,ap⟩ :=xip ac hM
  refine ⟨K,hK,?_⟩
  intro L τ hL hτ
  obtain ⟨ε,hε0,hε,ap⟩ :=ap L τ hL hτ
  refine ⟨ε,hε0,hε,?_⟩
  filter_upwards [ap,eventually_gt_atTop 0] with B hb hB
  intro T hT hlog C j U V hC hj hU hdyU hdyV q hq g h hg hh
  have hT1:(1:ℝ)≤T:=by exact_mod_cast hT
  have hc:=(xpR B L j τ C T U V q hq h g).trans
    (hb T hT1 hlog C j U V hC (Nat.ne_of_gt hj) hdyU hdyV h g hh hg)
  rw [abs_sub_comm] at hc
  exact (abs_sub_le _ (xdX B L j τ C T U V q h g) _).trans
    (add_le_add (xpJ hB hj L T U V τ C hU q hq g h hg hh) hc)
end
section
open Finset Filter
open scoped Topology
open Classical in
theorem xpK {B L T H M V:ℕ} {τ C:ℝ}
    (hB:1 < B) (hT:0 < T) (hV : ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V)
    (i t:Fin M) (hit:i < t) (hH:H < t.val-i.val) (hjT:t.val-i.val < T)
    (q:ℕ→ℕ→ℝ) (g h:Finset ℕ→ℝ) :
    xaG B g h
      (xaR B L T H M τ C
        (fun e => xcp (xco B) (xcn T) e*
          q (xbk e) (xbd e)) i t) =
    xbr B L τ C*xaG B g h
      (xcv B L τ C (xbL B L (t.val-i.val) τ C T V q)):=by
  unfold xaG
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro R hR
  rw [xjI hB hT hV i t hit hH hjT q
    (mem_powerset.mp hS) (mem_powerset.mp hR)]
  ring
open Classical in
theorem xpS
    (ac:PI.xaP)
    (hM:PI.xae) :
    ∃ Kr Kc:ℝ,0 < Kr∧0 < Kc∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ er ec:ℕ→ℝ,(∀ B,0≤er B)∧(∀ B,0≤ec B)∧
        Tendsto er atTop (𝓝 0)∧Tendsto ec atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V:ℕ),
          0≤C→0 < T→ Real.log T≤(B:ℝ)/10→
          (∏ p∈xaa B,p)≤U→
          ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
          ∀ i t:Fin M,i < t→ H < t.val-i.val→ t.val-i.val < T→
          ∀ q:ℕ→ℕ→ℝ,(∀ a b,0≤q a b∧q a b≤1)→
          ∀ g h:(xaa B→ Bool)→ℝ,
          (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
          |xaG B (xad (xaa B) g)
              (xad (xaa B) h)
              (xaR B L T H M τ C
                (fun e => xcp (xco B) (xcn T) e*
          q (xbk e) (xbd e)) i t)-
            xbr B L τ C*xdE B (t.val-i.val) T U V q h g| ≤
          xbr B L τ C*
            (Kr*(er B+Real.exp (-(1/10:ℝ)*C))*
                xbN B (t.val-i.val) T U V (fun _ => 1) (fun _ => 1)+
              ((B:ℝ)*xaq B)/(4*(xab B:ℝ))+
              Kc/T*xas 24 (t.val-i.val)*(ec B+Real.exp (-(1/10:ℝ)*C))):=by
  obtain ⟨Kr,hKr,hrem⟩ :=xpU hM
  obtain ⟨Kc,hKc,aq⟩ :=xpT ac hM
  refine ⟨Kr,Kc,hKr,hKc,?_⟩
  intro L τ hL hτ
  obtain ⟨er,her0,her,hrem⟩ :=hrem L τ hL hτ
  obtain ⟨ec,hec0,hec,aq⟩ :=aq L τ hL hτ
  refine ⟨er,ec,her0,hec0,her,hec,?_⟩
  filter_upwards [hrem,aq,eventually_ge_atTop 30] with B hr hc hB
  intro C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT q hq g h hg hh
  have hB1:1 < B:=by omega
  have hj:0 < t.val-i.val:=Nat.sub_pos_of_lt hit
  have her:=hr C hC (t.val-i.val) T U V hT hlog hU
    q hq (xad (xaa B) g) (xad (xaa B) h)
    (fun S => hg _) (fun R => hh _)
  have hec:=hc T hT hlog C (t.val-i.val) U V hC hj hU hdyU hdyV q (fun a b => by rw [abs_of_nonneg (hq a b).1]; exact (hq a b).2) g h hg hh
  rw [xpK hB1 hT hV i t hit hH hjT q]
  rw [← mul_sub,abs_mul,abs_of_nonneg (xeD B L τ C)]
  apply mul_le_mul_of_nonneg_left _ (xeD B L τ C)
  have hs:=abs_sub_le
    (xaG B (xad (xaa B) g)
      (xad (xaa B) h)
      (xcv B L τ C (xbL B L (t.val-i.val) τ C T V q)))
    (xaG B (xad (xaa B) g)
      (xad (xaa B) h)
      (xbJ (xaa B) (xbL B L (t.val-i.val) τ C T V q)))
    (xdE B (t.val-i.val) T U V q h g)
  rw [abs_sub_comm] at her
  exact hs.trans (by linarith only [her,hec])
end
section
open Finset
noncomputable def xcE {M:ℕ} (B T:ℕ) (δ σ:ℝ)
    (e:xax M):ℝ:=
  xcp (xco B) (xcn T) e*
    xaV δ σ ((xbd e:ℝ)/(T*xaJ e))
noncomputable def xdT (T j:ℕ) (δ σ:ℝ) (a b:ℕ):ℝ:=
  xaV δ σ ((b:ℝ)/(T*((a-b)/j:ℕ)))
theorem xnf {δ:ℝ} (hδ:0 < δ) (T j:ℕ) (σ:ℝ) (a b:ℕ) :
    0≤xdT T j δ σ a b∧xdT T j δ σ a b≤1:=
  xfj hδ σ _
open Classical in
theorem xjH {B L T H M:ℕ} {τ C:ℝ}
    (χ ψ:xax M→ℝ) (i t:Fin M) (hit:i < t)
    (hχ : ∀ A D,χ ((i,t),(A,D)) = ψ ((i,t),(A,D))) (S R:Finset ℕ) :
    xaR B L T H M τ C χ i t S R =
      xaR B L T H M τ C ψ i t S R:=by
  rw [xew χ i t hit,xew ψ i t hit]
  apply sum_congr rfl
  intro ab _
  unfold xch
  rw [hχ]
theorem xne {M:ℕ} (B T:ℕ) (δ σ:ℝ)
    (i t:Fin M) (A D:Finset ℕ) :
    xcE B T δ σ ((i,t),(A,D)) =
      xcp (xco B) (xcn T) ((i,t),(A,D))*
        xdT T (t.val-i.val) δ σ
          (xbk ((i,t),(A,D))) (xbd ((i,t),(A,D))):=rfl
open Classical in
theorem xnd (B j T U V:ℕ) (hj:0 < j) (δ σ:ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    xdw B j T U V δ σ g h =
      xdE B j T U V (xdT T j δ σ) g h:=by
  unfold xdw xdE
  congr 1
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  by_cases he:a=b+j*c
  · have hq:(a-b)/j=c:=by rw [he,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left c hj]
    simp only [xdT,hq]
  · simp only [xbu,if_neg he,zero_mul]
end
section
open Finset Filter
open scoped Topology
open Classical in
theorem xng
    (ac:PI.xaP)
    (hM:PI.xae) :
    ∃ Kr Kc:ℝ,0 < Kr∧0 < Kc∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ er ec:ℕ→ℝ,(∀ B,0≤er B)∧(∀ B,0≤ec B)∧
        Tendsto er atTop (𝓝 0)∧Tendsto ec atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V:ℕ),
          0≤C→0 < T→ Real.log T≤(B:ℝ)/10→
          (∏ p∈xaa B,p)≤U→
          ⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
          ∀ i t:Fin M,i < t→ H < t.val-i.val→ t.val-i.val < T→
          ∀ δ σ:ℝ,0 < δ→
          ∀ g h:(xaa B→ Bool)→ℝ,
          (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
          |xaG B (xad (xaa B) g)
              (xad (xaa B) h)
              (xaR B L T H M τ C
                (xcE B T δ σ) i t)-
            xbr B L τ C*xdw B (t.val-i.val) T U V δ σ h g| ≤
          xbr B L τ C*
            (Kr*(er B+Real.exp (-(1/10:ℝ)*C))*
                xbN B (t.val-i.val) T U V (fun _ => 1) (fun _ => 1)+
              ((B:ℝ)*xaq B)/(4*(xab B:ℝ))+
              Kc/T*xas 24 (t.val-i.val)*(ec B+Real.exp (-(1/10:ℝ)*C))):=by
  obtain ⟨Kr,Kc,hKr,hKc,az⟩ :=xpS ac hM
  refine ⟨Kr,Kc,hKr,hKc,?_⟩
  intro L τ hL hτ
  obtain ⟨er,ec,her0,hec0,her,hec,az⟩ :=az L τ hL hτ
  refine ⟨er,ec,her0,hec0,her,hec,?_⟩
  filter_upwards [az] with B hb
  intro C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT δ σ hδ g h hg hh
  let q:=xdT T (t.val-i.val) δ σ
  have he:=hb C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT
    q (xnf hδ T (t.val-i.val) σ) g h hg hh
  have hk:xaR B L T H M τ C (xcE B T δ σ) i t =
      xaR B L T H M τ C
        (fun e => xcp (xco B) (xcn T) e*
          q (xbk e) (xbd e)) i t:=by
    funext S R
    exact xjH _ _ i t hit
      (xne B T δ σ i t) S R
  rw [← hk] at he
  have ha:=xnd B (t.val-i.val) T U V (Nat.sub_pos_of_lt hit) δ σ h g
  rw [← ha] at he
  exact he
end
section
open Finset Classical
noncomputable def xfM (B:ℕ)
    (K:(xaa B→ Bool)→(xaa B→ Bool)→ℝ)
    (S R:Finset ℕ):ℝ:=
  K (fun p => decide (p.val∈S)) (fun p => decide (p.val∈R))
theorem xoX (B:ℕ)
    (g h:(xaa B→ Bool)→ℝ)
    (K:(xaa B→ Bool)→(xaa B→ Bool)→ℝ) :
    xaG B (xad (xaa B) g)
      (xad (xaa B) h) (xfM B K) =
      ∑ x,∑ y,xag (xaa B) x*xag (xaa B) y*
        g x*h y*K x y:=by
  rw [← (xaX (xaa B)).sum_comp]
  simp_rw [← (xaX (xaa B)).sum_comp
    (fun y => xag (xaa B) _*xag (xaa B) y*
      g _*h y*K _ y)]
  simp_rw [xgJ]
  let F (S R:Finset ℕ):=
    xac (xaa B) (fun p => 1/(p:ℝ)) S*
    xac (xaa B) (fun p => 1/(p:ℝ)) R*
    xad (xaa B) g S*xad (xaa B) h R*
    xfM B K S R
  change (∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,F S R) =
    ∑ S:(xaa B).powerset,∑ R:(xaa B).powerset,F S.val R.val
  symm
  exact (sum_coe_sort (xaa B).powerset
    (fun S => ∑ R:(xaa B).powerset,F S R.val)).trans
    (sum_congr rfl (fun S _ => sum_coe_sort (xaa B).powerset (F S)))
end
section
open Finset
theorem xoV (B:ℕ) (g h:Finset ℕ→ℝ)
    (K:Finset ℕ→ Finset ℕ→ℝ) (c:ℝ) :
    xaG B g h (fun S R => c*K S R)=c*xaG B g h K:=by
  unfold xaG
  simp only [mul_sum]
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro R _
  ring
noncomputable def xdd (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B L j:ℕ) (τ C:ℝ)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (H:(Fin 4→₀ ℕ)→ℕ) (T σ:ℝ)
    (S R:Finset ℕ):ℝ:=
  (xbr B L τ C*(singularSeries j/(j:ℝ)))*
    xfM B (fun x y => xde P m B j c H T σ y x) S R
theorem xko (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B L j:ℕ) (τ C:ℝ)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (H:(Fin 4→₀ ℕ)→ℕ) (T σ:ℝ)
    (g h:(xaa B→ Bool)→ℝ) :
    xaG B (xad (xaa B) g)
      (xad (xaa B) h) (xdd P m B L j τ C c H T σ) =
    xbr B L τ C*((singularSeries j/(j:ℝ))*(∑ x,∑ y,
      xag (xaa B) x*xag (xaa B) y*h x*g y*
        xde P m B j c H T σ x y)):=by
  unfold xdd
  rw [xoV,xoX]
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring
end
section
open Finset Filter Classical
open scoped Topology
theorem xkD [hGiven:Fact LocalBounds]
    (ac:PI.xaP)
    (hM:PI.xae)
    (hMP:PI.xaM)
    :
    ∃ Kr Kc:ℝ,0 < Kr∧0 < Kc∧∀ L:ℕ,∀ τ:ℝ,0 < L→0 < τ→
      ∃ er ec:ℕ→ℝ,(∀ B,0≤er B)∧(∀ B,0≤ec B)∧
        Tendsto er atTop (𝓝 0)∧Tendsto ec atTop (𝓝 0)∧
        ∀ η w δ:ℝ,0 < η→0 < w→0 < δ→
        ∃ P:MvPolynomial (Fin 4) ℝ,
        ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
        (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
        ∃ D m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
        ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,Tendsto ε atTop (𝓝 0)∧
        ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V Q:ℕ),
          0≤C→0 < T→ Real.log T≤(B:ℝ)/10→
          (∏ p∈xaa B,p)≤U→⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
          (∀ k∈xaw (xau B T) (xal B T),
            ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
          0 < Q→(B:ℝ)^(2/5:ℝ)≤Q→
          ∀ i t:Fin M,i < t→ H < t.val-i.val→ t.val-i.val < T→
          (t.val-i.val)*Q≤B→η*T≤((t.val-i.val:ℕ):ℝ)→
          ∀ σ:ℝ,|σ| ≤ 3→
          ∀ g h:(xaa B→ Bool)→ℝ,
          (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
          (T:ℝ)*|xaG B (xad (xaa B) g)
              (xad (xaa B) h)
              (xaR B L T H M τ C (xcE B T w σ) i t)-
            xaG B (xad (xaa B) g)
              (xad (xaa B) h)
              (xdd P m B L (t.val-i.val) τ C c D T σ)| ≤
          xbr B L τ C*
            ((T:ℝ)*(Kr*(er B+Real.exp (-(1/10:ℝ)*C))*
                xbN B (t.val-i.val) T U V (fun _ => 1) (fun _ => 1)+
              ((B:ℝ)*xaq B)/(4*(xab B:ℝ))+
              Kc/T*xas 24 (t.val-i.val)*(ec B+Real.exp (-(1/10:ℝ)*C)))+
              ε B+δ*((T:ℝ)/((t.val-i.val:ℕ):ℝ))*singularSeries (t.val-i.val))∧
          ∀ x y,|xde P m B (t.val-i.val) c D T σ x y| ≤ C₀:=by
  obtain ⟨Kr,Kc,hKr,hKc,bR⟩ :=xng ac hM
  refine ⟨Kr,Kc,hKr,hKc,?_⟩
  intro L τ hL hτ
  obtain ⟨er,ec,her0,hec0,her,hec,bR⟩ :=bR L τ hL hτ
  refine ⟨er,ec,her0,hec0,her,hec,?_⟩
  intro η w δ hη hw hδ
  obtain ⟨P,c,hc,D,m,hm,C₀,ak,ε,hε,dn⟩ :=
    xkz hM hMP hη hw δ hδ
  refine ⟨P,c,hc,D,m,hm,C₀,ak,ε,hε,?_⟩
  filter_upwards [bR,dn] with B hb hf
  intro C T H M U V Q hC hT hlog hU hV hdyU hdyV hQ hcut i t hit hH hjT af hlag σ hσ g h hg hh
  let j:=t.val-i.val
  have:NeZero j:=⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hit)⟩
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hT1:(1:ℝ)≤T:=by exact_mod_cast hT
  have ha:=hb C T H M U V hC hT hlog hU hV hdyU hdyV i t hit hH hjT w σ hw g h hg hh
  obtain ⟨hf,aa⟩ :=hf j Q hQ af hcut T hT1 hlog hlag σ hσ U V hdyU hdyV h g hh hg
  refine ⟨?_,aa⟩
  rw [xko]
  let A:=xaG B (xad (xaa B) g)
    (xad (xaa B) h)
    (xaR B L T H M τ C (xcE B T w σ) i t)
  let R:=xbr B L τ C
  let S:=(singularSeries j/(j:ℝ))*(∑ x,∑ y,
    xag (xaa B) x*xag (xaa B) y*h x*g y*
      xde P m B j c D T σ x y)
  let a:=xdw B j T U V w σ h g
  have hR:0≤R:=xeD ..
  have ht : |A-R*S| ≤ |A-R*a|+R*|a-S|:=by
    have h:=abs_sub_le A (R*a) (R*S)
    have he : |R*a-R*S| = R*|a-S|:=by rw [← mul_sub,abs_mul,abs_of_nonneg hR]
    exact h.trans_eq (congrArg (fun z => |A-R*a|+z) he)
  calc
    _=(T:ℝ)*|A-R*S|:=rfl
    _≤(T:ℝ)*|A-R*a|+R*((T:ℝ)*|a-S|):=
      (mul_le_mul_of_nonneg_left ht hTr.le).trans_eq (by ring)
    _≤(T:ℝ)*(R*(Kr*(er B+Real.exp (-(1/10:ℝ)*C))*
                xbN B j T U V (fun _ => 1) (fun _ => 1)+
              ((B:ℝ)*xaq B)/(4*(xab B:ℝ))+
              Kc/T*xas 24 j*(ec B+Real.exp (-(1/10:ℝ)*C))))+
        R*(ε B+δ*((T:ℝ)/j)*singularSeries j):=
      add_le_add (mul_le_mul_of_nonneg_left ha hTr.le) (mul_le_mul_of_nonneg_left hf hR)
    _ = _:=by dsimp only [R,j]; ring
end
section
open Finset Filter Classical
open scoped Topology
theorem xjK {B L T H M:ℕ} {τ C:ℝ}
    (χ:xax M→ℝ) (i k:Fin M) (a b:Finset ℕ)
    (hfar:T≤Nat.dist i.val k.val) :
    xaR B L T H M τ C χ i k a b=0:=by
  rcases lt_trichotomy i k with hik | rfl | hki
  · rw [Nat.dist_eq_sub_of_le hik.le] at hfar
    exact xgP _ _ _ _ hik hfar
  · exact xdJ _ _ _ _ _ _ _ _ _ _ _
  · rw [xfe]
    rw [Nat.dist_eq_sub_of_le_right hki.le] at hfar
    exact xgP _ _ _ _ hki hfar
theorem xiE {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if k < i∧i.val-k.val < T then xas 24 (i.val-k.val) else 0) ≤
      Real.exp 24*(T:ℝ):=by
  let I:Finset (Fin M):=univ.filter (fun k => k < i∧i.val-k.val < T)
  have hinj:Set.InjOn (fun k:Fin M => i.val-k.val) I:=by
    intro k hk l hl he
    have hk' : k.val < i.val:=(mem_filter.mp hk).2.1
    have hl' : l.val < i.val:=(mem_filter.mp hl).2.1
    apply Fin.ext
    dsimp only at he
    omega
  have hsub:I.image (fun k => i.val-k.val) ⊆ Ioc 0 T:=by
    intro j hj
    obtain ⟨k,hk,rfl⟩ :=mem_image.mp hj
    have hk:=(mem_filter.mp hk).2
    have hik:k.val < i.val:=hk.1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ k∈I,xas 24 (i.val-k.val):=(sum_filter _ _).symm
    _ = ∑ j∈I.image (fun k => i.val-k.val),xas 24 j:=(sum_image hinj).symm
    _ ≤ ∑ j∈ Ioc 0 T,xas 24 j:=sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => zero_le_one.trans (xdl (by norm_num) j))
    _ ≤ _:=by
      simpa only [pow_one,Nat.cast_one,Nat.sub_self,pow_zero,one_mul,mul_one] using
        xhw (by norm_num:(0:ℝ)≤24) 1 T
theorem xkQ {M:ℕ} (i:Fin M) (T:ℕ) :
    (∑ k:Fin M,if i ≠ k∧Nat.dist i.val k.val < T then
      xas 24 (Nat.dist i.val k.val) else 0)≤2*Real.exp 24*(T:ℝ):=by
  have he (k:Fin M) :
      (if i ≠ k∧Nat.dist i.val k.val < T then xas 24 (Nat.dist i.val k.val) else 0) =
      (if i < k∧k.val-i.val < T then xas 24 (k.val-i.val) else 0) +
      (if k < i∧i.val-k.val < T then xas 24 (i.val-k.val) else 0):=by
    rcases lt_trichotomy i k with h | rfl | h
    · simp [h,ne_of_lt h,not_lt_of_ge h.le,Nat.dist_eq_sub_of_le h.le]
    · simp
    · simp [h,Ne.symm (ne_of_lt h),not_lt_of_ge h.le,Nat.dist_eq_sub_of_le_right h.le]
  simp_rw [he]
  rw [sum_add_distrib]
  have hf:=xlz i T
  have hb:=xiE i T
  linarith
end
section
open Finset
theorem xpB {j:ℕ} (hj:0 < j) :
    (j:ℝ)/j.totient≤xas 24 j:=by
  have hjr:(0:ℝ) < j:=by exact_mod_cast hj
  have hp (p:ℕ) (h:p∈j.primeFactors):(2:ℝ)≤p:=by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).two_le
  have aZ (p:ℕ) (h:p∈j.primeFactors):0 < 1-1/(p:ℝ):=by
    have hpp:=hp p h
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have ae:(0:ℝ) < ∏ p∈j.primeFactors,(1-1/(p:ℝ)):=prod_pos aZ
  have he:(j:ℝ)/j.totient = ∏ p∈j.primeFactors,(1-1/(p:ℝ))⁻¹:=by
    rw [xhP,prod_inv_distrib]
    field_simp
  rw [he]
  apply Finset.prod_le_prod
  · intro p h
    exact inv_nonneg.mpr (aZ p h).le
  · intro p h
    have hpp:=hp p h
    have hp0:(p:ℝ) ≠ 0:=by linarith
    have hp1:(0:ℝ) < p-1:=by linarith
    have heq:(1-1/(p:ℝ))⁻¹=p/(p-1):=by field_simp
    rw [heq]
    apply (div_le_iff₀ hp1).mpr
    have hh:(1+24/(p:ℝ))*(p-1)-(p:ℝ)=(23*p-24)/p:=by field_simp; ring
    have cc:0≤(23*(p:ℝ)-24)/p:=div_nonneg (by linarith) (by linarith)
    linarith
theorem xor
    (hMP:PI.xaM) {j:ℕ} (hj:0 < j) :
    singularSeries j≤xas 24 j:=
  (xcF hMP j).2.trans (xpB hj)
end
section
open Finset Classical
noncomputable def xcM (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (D:(Fin 4→₀ ℕ)→ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xaa B).powerset):ℝ:=
  if i < k then
    if H < k.val-i.val∧k.val-i.val < T then
      xdd P m B L (k.val-i.val) τ C c D T σ a.val b.val else 0
  else if k < i then
    if H < i.val-k.val∧i.val-k.val < T then
      xdd P m B L (i.val-k.val) τ C c D T σ b.val a.val else 0
  else 0
theorem xey (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (D:(Fin 4→₀ ℕ)→ℕ) (σ:ℝ)
    (i:Fin M) (a b:(xaa B).powerset) :
    xcM P m B L T H M τ C c D σ i i a b=0:=by
  simp only [xcM,lt_self_iff_false,ite_false]
theorem xkw (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B L T H M:ℕ) (τ C:ℝ)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (D:(Fin 4→₀ ℕ)→ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xaa B).powerset) :
    xcM P m B L T H M τ C c D σ i k a b =
      xcM P m B L T H M τ C c D σ k i b a:=by
  rcases lt_trichotomy i k with h | rfl | h
  · simp only [xcM,h,not_lt_of_ge h.le,ite_true,ite_false]
  · rw [xey,xey]
  · simp only [xcM,h,not_lt_of_ge h.le,ite_true,ite_false]
end
section
open Finset Classical PI
noncomputable def xce {M:ℕ} (T:ℕ) (D:ℝ) (i k:Fin M):ℝ:=
  if i ≠ k∧Nat.dist i.val k.val < T then D/(T:ℝ)*xas 24 (Nat.dist i.val k.val) else 0
theorem xgN {M:ℕ} (T:ℕ) {D:ℝ} (hD:0≤D) (i k:Fin M) :
    0≤xce T D i k:=by
  unfold xce
  split_ifs
  · exact mul_nonneg (div_nonneg hD (Nat.cast_nonneg _))
      (zero_le_one.trans (xdl (by norm_num) _))
  · exact le_rfl
theorem xma {M T:ℕ} (hT:0 < T) {D:ℝ} (hD:0≤D) (i:Fin M) :
    (∑ k,xce T D i k)≤2*D*Real.exp 24:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have he (k:Fin M):xce T D i k=D/(T:ℝ)*
      (if i ≠ k∧Nat.dist i.val k.val < T then xas 24 (Nat.dist i.val k.val) else 0):=by
    unfold xce
    split_ifs <;> simp only [mul_zero]
  simp_rw [he]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (xkQ i T) (div_nonneg hD hTr.le)).trans_eq
    (by field_simp)
end
section
open Filter
open scoped Topology
noncomputable def xdL (R Kr Kc Kp η:ℝ)
    (er ec ep ef:ℕ→ℝ) (B:ℕ):ℝ:=
  R*(Kr*(er B+1)*|ep B|+
    (xca B:ℝ)*(((B:ℝ)*xaq B)/(4*(xab B:ℝ)))+
    Kc*ec B+|ef B|+(Kr*Kp/η)*er B)
theorem xkq {R Kr Kc Kp η:ℝ}
    (hR:0≤R) (hKr:0≤Kr) (hKc:0≤Kc) (hKp:0≤Kp) (hη:0 ≤ η)
    {er ec ep ef:ℕ→ℝ} (her : ∀ B,0≤er B) (hec : ∀ B,0≤ec B) (B:ℕ) :
    0≤xdL R Kr Kc Kp η er ec ep ef B:=by
  have hg:0≤(xca B:ℝ)*
      (((B:ℝ)*xaq B)/(4*(xab B:ℝ))):=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (xbe _)) (by positivity))
  unfold xdL
  exact mul_nonneg hR (add_nonneg (add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg (mul_nonneg hKr (by linarith [her B])) (abs_nonneg _)) hg)
    (mul_nonneg hKc (hec B))) (abs_nonneg _))
    (mul_nonneg (div_nonneg (mul_nonneg hKr hKp) hη) (her B)))
theorem xkr (R Kr Kc Kp η:ℝ)
    {er ec ep ef:ℕ→ℝ} (her:Tendsto er atTop (𝓝 0))
    (hec:Tendsto ec atTop (𝓝 0)) (hep:Tendsto ep atTop (𝓝 0))
    (hef:Tendsto ef atTop (𝓝 0)) :
    Tendsto (xdL R Kr Kc Kp η er ec ep ef) atTop (𝓝 0):=by
  unfold xdL
  have hp:=((her.add_const 1).const_mul Kr).mul hep.abs
  have h:=((((hp.add xim).add (hec.const_mul Kc)).add hef.abs).add
    (her.const_mul (Kr*Kp/η))).const_mul R
  simpa only [zero_add,add_zero,zero_mul,mul_zero,abs_zero] using h
theorem xkp {R Kr Kc Kp η er ec ep ef g δ q s:ℝ}
    (hR:0≤R) (hKr:0≤Kr) (her:0≤er) (hep:0≤ep)
    (hef:0≤ef) (hg:0≤g) (hq:q≤1) (hs:1≤ s) :
    R*(Kr*(er+q)*(ep+(Kp/η)*s)+g+Kc*s*(ec+q)+ef+(δ/η)*s) ≤
      (R*(Kr*(er+1)*ep+g+Kc*ec+ef+(Kr*Kp/η)*er)+
        R*(Kr*Kp/η+Kc)*q+R*δ/η)*s:=by
  have hpos:0≤R*(Kr*ep*(er*(s-1)+(s-q))+(g+ef)*(s-1)):=by
    apply mul_nonneg hR
    exact add_nonneg
      (mul_nonneg (mul_nonneg hKr hep)
        (add_nonneg (mul_nonneg her (by linarith)) (by linarith)))
      (mul_nonneg (add_nonneg hg hef) (by linarith))
  have he:(R*(Kr*(er+1)*ep+g+Kc*ec+ef+(Kr*Kp/η)*er)+
        R*(Kr*Kp/η+Kc)*q+R*δ/η)*s-
      R*(Kr*(er+q)*(ep+(Kp/η)*s)+g+Kc*s*(ec+q)+ef+(δ/η)*s) =
      R*(Kr*ep*(er*(s-1)+(s-q))+(g+ef)*(s-1)):=by ring
  linarith only [hpos,he]
end
section
theorem xks
    {T j η R r Kr Kc Kp er ec ep ef pa g G δ q s Sj x:ℝ}
    (hT:0 < T) (hη:0 < η) (hlag:η*T≤j)
    (hr:0≤r) (hrR:r≤R) (hKr:0≤Kr) (hKc:0≤Kc) (hKp:0≤Kp)
    (her:0≤er) (hec:0≤ec) (hG:0≤G) (hq0:0≤q) (hq:q≤1)
    (hδ:0 ≤ δ) (hs:1≤ s) (hSj:0≤Sj) (hSjs:Sj≤ s)
    (hg:T*g≤G) (hp:T*pa≤ep+Kp*(T/j)*Sj)
    (hx:T*x≤r*(T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj)) :
    T*x≤(R*(Kr*(er+1)*|ep|+G+Kc*ec+|ef|+(Kr*Kp/η)*er)+
      R*(Kr*Kp/η+Kc)*q+R*δ/η)*s:=by
  have hj:0 < j:=(mul_pos hη hT).trans_le hlag
  have hR:0≤R:=hr.trans hrR
  have cg:T/j≤1/η:=(div_le_div_iff₀ hj hη).mpr (by nlinarith only [hlag])
  have hSJ:(T/j)*Sj≤ s/η:=
    (mul_le_mul cg hSjs hSj (by positivity)).trans_eq (by ring)
  have hpa:T*pa ≤ |ep|+(Kp/η)*s:=by
    have he:=mul_le_mul_of_nonneg_left hSJ hKp
    calc
      _≤ep+Kp*((T/j)*Sj):=by simpa only [mul_assoc] using hp
      _ ≤ |ep|+Kp*(s/η):=add_le_add (le_abs_self _) he
      _ = _:=by ring
  let V:=Kr*(er+q)*(|ep|+(Kp/η)*s)+G+Kc*s*(ec+q)+|ef|+(δ/η)*s
  have hraw:T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj≤V:=by
    have he:T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj =
        Kr*(er+q)*(T*pa)+T*g+Kc*s*(ec+q)+ef+δ*((T/j)*Sj):=by
      field_simp
    rw [he]
    dsimp only [V]
    have hδS:=mul_le_mul_of_nonneg_left hSJ hδ
    calc
      _≤Kr*(er+q)*(|ep|+(Kp/η)*s)+G+Kc*s*(ec+q)+|ef|+δ*(s/η):=by
        exact add_le_add
          (add_le_add (add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left hpa (mul_nonneg hKr (add_nonneg her hq0))) hg)
            le_rfl) (le_abs_self ef)) hδS
      _ = _:=by ring
  have hV:0≤V:=by
    dsimp [V]
    positivity
  calc
    T*x≤r*(T*(Kr*(er+q)*pa+g+Kc/T*s*(ec+q))+ef+δ*(T/j)*Sj):=hx
    _≤r*V:=mul_le_mul_of_nonneg_left hraw hr
    _≤R*V:=mul_le_mul_of_nonneg_right hrR hV
    _ ≤ _:=xkp hR hKr her (abs_nonneg _) (abs_nonneg _) hG hq hs
end
section
open Finset Filter Classical
open scoped Topology
theorem xkC [hGiven:Fact LocalBounds]
    (ac:PI.xaP)
    (hM:PI.xae)
    (hMP:PI.xaM)
    {L:ℕ} {τ η w δ:ℝ} (hL:0 < L) (hτ:0 < τ)
    (hη:0 < η) (hw:0 < w) (hδ:0 < δ) :
    ∃ K:ℝ,0≤K∧∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ D m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V Q:ℕ),
        0≤C→0 < T→ T≤xca B→ Real.log T≤(B:ℝ)/10→
        (∏ p∈xaa B,p)≤U→⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V→
        (∀ k∈xaw (xau B T) (xal B T),
          ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
        (∀ k∈xaw (xau B T) (xal B T),
          ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
        0 < Q→(B:ℝ)^(2/5:ℝ)≤Q→
        ∀ i t:Fin M,i < t→ H < t.val-i.val→ t.val-i.val < T→
        (t.val-i.val)*Q≤B→η*T≤((t.val-i.val:ℕ):ℝ)→
        ∀ σ:ℝ,|σ| ≤ 3→
        ∀ g h:(xaa B→ Bool)→ℝ,
        (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
        (T:ℝ)*|xaG B (xad (xaa B) g)
            (xad (xaa B) h)
            (xaR B L T H M τ C (xcE B T w σ) i t)-
          xaG B (xad (xaa B) g)
            (xad (xaa B) h)
            (xdd P m B L (t.val-i.val) τ C c D T σ)| ≤
          (ε B+K*Real.exp (-(1/10:ℝ)*C)+δ)*xas 24 (t.val-i.val)∧
        ∀ x y,|xde P m B (t.val-i.val) c D T σ x y| ≤ C₀:=by
  obtain ⟨Kr,Kc,hKr,hKc,aj⟩ :=xkD ac hM hMP
  obtain ⟨er,ec,her0,hec0,her,hec,aj⟩ :=aj L τ hL hτ
  obtain ⟨R,hR,bb⟩ :=xlU hM
  obtain ⟨Kp,hKp,ep,hep,dN⟩ :=xin hM hMP hη
  let δ₀:=δ*η/R
  have bi:0 < δ₀:=div_pos (mul_pos hδ hη) hR
  obtain ⟨P,c,hc,D,m,hm,C₀,ak,ef,hef,aj⟩ :=aj η w δ₀ hη hw bi
  let K:=R*(Kr*Kp/η+Kc)
  let ε:=xdL R Kr Kc Kp η er ec ep ef
  refine ⟨K,by dsimp [K]; positivity,P,c,hc,D,m,hm,C₀,ak,ε,
    xkq hR.le hKr.le hKc.le hKp hη.le her0 hec0,
    xkr R Kr Kc Kp η her hec hep hef,?_⟩
  filter_upwards [aj,dN,bb] with B hb hp hr
  intro C T H M U V Q hC hT bO hlog hU hV hdyU hdyV hQ hcut i t hit hH hjT af hlag σ hσ g h hg hh
  let j:=t.val-i.val
  have hj:0 < j:=Nat.sub_pos_of_lt hit
  have:NeZero j:=⟨hj.ne'⟩
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hT1:(1:ℝ)≤T:=by exact_mod_cast hT
  obtain ⟨he,aa⟩ :=hb C T H M U V Q hC hT hlog hU hV hdyU hdyV hQ hcut
    i t hit hH hjT af hlag σ hσ g h hg hh
  have hpa:=hp j Q hQ af hcut T hT1 hlog hlag U V hdyU hdyV
  refine ⟨?_,aa⟩
  have hG:0≤(xca B:ℝ)*
      (((B:ℝ)*xaq B)/(4*(xab B:ℝ))):=
    mul_nonneg (Nat.cast_nonneg _) (div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (xbe _)) (by positivity))
  have hgcd:(T:ℝ)*(((B:ℝ)*xaq B)/(4*(xab B:ℝ))) ≤
      (xca B:ℝ)*(((B:ℝ)*xaq B)/(4*(xab B:ℝ))):=
    mul_le_mul_of_nonneg_right (by exact_mod_cast bO)
      (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (xbe _)) (by positivity))
  have hq:Real.exp (-(1/10:ℝ)*C)≤1:=Real.exp_le_one_iff.mpr (by linarith)
  have he':=xks hTr hη hlag (xeD B L τ C)
    (hr L τ C) hKr.le hKc.le hKp (her0 B) (hec0 B) hG (Real.exp_pos _).le hq bi.le
    (xdl (by norm_num) j) (xcF hMP j).1
    (xor hMP hj) hgcd hpa he
  have hd:R*δ₀/η = δ:=by dsimp [δ₀]; field_simp
  simpa only [hd,ε,xdL,K,j] using he'
end
section
open Finset Classical
theorem xjL {B L T H M:ℕ} {τ C:ℝ}
    (χ:xax M→ℝ) (i t:Fin M) (S R:Finset ℕ)
    (ck:Nat.dist i.val t.val≤H) :
    xaR B L T H M τ C χ i t S R=0:=by
  have hf (i t:Fin M) (hit:i < t) (S R:Finset ℕ)
      (ck:t.val-i.val≤H):xaR B L T H M τ C χ i t S R=0:=by
    rw [xew χ i t hit]
    apply sum_eq_zero
    intro ab hab
    have he:=(mem_filter.mp hab).2
    have hlag:=he.2.1
    change H < t.val-i.val at hlag
    omega
  rcases lt_trichotomy i t with hit | rfl | hti
  · apply hf i t hit S R
    simpa only [Nat.dist_eq_sub_of_le hit.le] using ck
  · exact xdJ _ _ _ _ _ _ _ _ _ _ _
  · rw [xfe]
    apply hf t i hti R S
    simpa only [Nat.dist_eq_sub_of_le_right hti.le] using ck
end
section
open Finset Filter Classical
open scoped Topology
noncomputable def xdO (B L T H M:ℕ) (τ C:ℝ)
    (χ:xax M→ℝ) (i k:Fin M)
    (a b:(xaa B).powerset):ℝ:=
  xaR B L T H M τ C χ i k a.val b.val
end
section
open Finset Filter Classical
open scoped Topology
theorem xlS (B:ℕ) (F:Finset ℕ→ Finset ℕ→ℝ) :
    xak (xaS B) (fun S =>
      xak (xaS B) (fun R => F S.val R.val)) =
    ∑ S∈(xaa B).powerset,∑ R∈(xaa B).powerset,
      xac (xaa B) (fun p => 1/(p:ℝ)) S*
      xac (xaa B) (fun p => 1/(p:ℝ)) R*F S R:=by
  unfold xak xaS
  calc
    _ = ∑ S∈(xaa B).powerset,
        xac (xaa B) (fun p => 1/(p:ℝ)) S*
          ∑ R:(xaa B).powerset,
            xac (xaa B) (fun p => 1/(p:ℝ)) R.val*F S R.val:=
      sum_coe_sort _ _
    _ = _:=by
      apply sum_congr rfl
      intro S _
      rw [sum_coe_sort (xaa B).powerset
        (fun R => xac (xaa B) (fun p => 1/(p:ℝ)) R*F S R),mul_sum]
      apply sum_congr rfl
      intro R _
      ring
end
section
open Finset Classical
noncomputable def xfl (B:ℕ) (g:(xaa B).powerset→ℝ)
    (x:xaa B→ Bool):ℝ:=
  g ((xaX (xaa B)).symm x)
theorem xle (B:ℕ) (g:(xaa B).powerset→ℝ)
    (S:(xaa B).powerset) :
    xad (xaa B) (xfl B g) S.val=g S:=by
  change g ((xaX (xaa B)).symm (xaX (xaa B) S))=g S
  rw [Equiv.symm_apply_apply]
theorem xoW (B:ℕ) (g h:Finset ℕ→ℝ)
    (F:Finset ℕ→ Finset ℕ→ℝ) :
    xaG B g h F =
      xak (xaS B) (fun S =>
        xak (xaS B) (fun R => F S.val R.val*g S.val*h R.val)):=by
  rw [xlS B (fun S R => F S R*g S*h R)]
  unfold xaG
  apply sum_congr rfl
  intro S _
  apply sum_congr rfl
  intro R _
  ring
theorem xoY (B:ℕ) (g h:Finset ℕ→ℝ)
    (F G:Finset ℕ→ Finset ℕ→ℝ) :
    xaG B g h (fun S R => F S R-G S R) =
      xaG B g h F-xaG B g h G:=by
  simp only [xaG,mul_sub,sum_sub_distrib]
theorem xpd (B:ℕ) (F G:Finset ℕ→ Finset ℕ→ℝ)
    {ε:ℝ}
    (hFG : ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      |xaG B (xad (xaa B) g)
        (xad (xaa B) h) F-
       xaG B (xad (xaa B) g)
        (xad (xaa B) h) G| ≤ ε)
    (g h:(xaa B).powerset→ℝ)
    (hg : ∀ S,|g S| ≤ 1) (hh : ∀ S,|h S| ≤ 1) :
    |xak (xaS B) (fun S =>
      xak (xaS B)
        (fun R => (F S.val R.val-G S.val R.val)*g S*h R))| ≤ ε:=by
  have hf:=hFG (xfl B g) (xfl B h)
    (fun x => hg _) (fun x => hh _)
  rw [← xoY,xoW] at hf
  simpa only [xle] using hf
end
section
open Finset Classical PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
noncomputable def xep (p:ι→ A→ℝ) (E:ι→ι→ A→ A→ℝ)
    (g h:ι→ A→ℝ):ℝ:=
  xak (xcf p)
    (fun x => ∑ i,∑ j,E i j (x i) (x j)*g i (x i)*h j (x j))
end
section
open Finset PI
variable {ι A:Type*} [Fintype ι] [DecidableEq ι] [Fintype A]
theorem xoA (p:ι→ A→ℝ)
    (aH : ∀ i,∑ a,p i a=1) (E:ι→ι→ A→ A→ℝ)
    (bm : ∀ i a,E i i a a=0) (r:ι→ι→ℝ) (ch : ∀ i,0≤r i i)
    (al : ∀ i j,i ≠ j→∀ g h:A→ℝ,
      (∀ a,|g a| ≤ 1)→(∀ b,|h b| ≤ 1)→
      xak (p i) (fun a => xak (p j)
        (fun b => E i j a b*g a*h b))≤r i j)
    (g h:ι→ A→ℝ) (hg : ∀ i a,|g i a| ≤ 1) (hh : ∀ i a,|h i a| ≤ 1) :
    xep p E g h ≤ ∑ i,∑ j,r i j:=by
  unfold xep
  rw [xgG]
  apply sum_le_sum
  intro i _
  rw [xgG]
  apply sum_le_sum
  intro j _
  by_cases hij:i=j
  · subst j
    simp only [bm,zero_mul,xak,mul_zero,sum_const_zero]
    exact ch i
  · exact (xox p aH hij
      (fun a b => E i j a b*g i a*h j b)).trans_le
      (al i j hij (g i) (h j) (hg i) (hh j))
theorem xoz (p:ι→ A→ℝ)
    (aH : ∀ i,∑ a,p i a=1) (E:ι→ι→ A→ A→ℝ)
    (bm : ∀ i a,E i i a a=0) (r:ι→ι→ℝ) (ch : ∀ i,0≤r i i)
    (al : ∀ i j,i ≠ j→∀ g h:A→ℝ,
      (∀ a,|g a| ≤ 1)→(∀ b,|h b| ≤ 1)→
      xak (p i) (fun a => xak (p j)
        (fun b => E i j a b*g a*h b))≤r i j)
    {e:ℝ} (hr : ∀ i,(∑ j,r i j)≤e)
    (g h:ι→ A→ℝ) (hg : ∀ i a,|g i a| ≤ 1) (hh : ∀ i a,|h i a| ≤ 1) :
    xep p E g h≤(Fintype.card ι:ℝ)*e:=
  (xoA p aH E bm r ch al g h hg hh).trans
    ((sum_le_sum (fun i _ => hr i)).trans_eq (by simp))
end
section
open Finset Classical PI
theorem xls {A B:Type*} [Fintype A] [Fintype B]
    (p:A→ℝ) (q:B→ℝ) (F:A→ B→ℝ) :
    xak p (fun a => xak q (F a)) =
      xak q (fun b => xak p (fun a => F a b)):=by
  unfold xak
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  ring
noncomputable def xbT (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B L T H M:ℕ) (τ C w:ℝ)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (D:(Fin 4→₀ ℕ)→ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xaa B).powerset):ℝ:=
  xdO B L T H M τ C (xcE B T w σ) i k a b-
    xcM P m B L T H M τ C c D σ i k a b
theorem xkv (P:MvPolynomial (Fin 4) ℝ)
    (m:(Fin 4→₀ ℕ)→ℕ) (B L T H M:ℕ) (τ C w:ℝ)
    (c:(Fin 4→₀ ℕ)→ℕ→ℝ) (D:(Fin 4→₀ ℕ)→ℕ) (σ:ℝ)
    (i k:Fin M) (a b:(xaa B).powerset) :
    xbT P m B L T H M τ C w c D σ i k a b =
      xbT P m B L T H M τ C w c D σ k i b a:=by
  unfold xbT xdO
  rw [xfe,xkw]
end
section
open Finset Classical PI
theorem xku
    (P:MvPolynomial (Fin 4) ℝ) (m:(Fin 4→₀ ℕ)→ℕ)
    (B L T H M:ℕ) (τ C w:ℝ) (c:(Fin 4→₀ ℕ)→ℕ→ℝ)
    (D:(Fin 4→₀ ℕ)→ℕ) (σ r:ℝ) (hT:0 < T) (hr:0≤r)
    (bP : ∀ i k:Fin M,i < k→ H < k.val-i.val→ k.val-i.val < T→
      ∀ g h:(xaa B→ Bool)→ℝ,
      (∀ x,|g x| ≤ 1)→(∀ x,|h x| ≤ 1)→
      (T:ℝ)*|xaG B (xad (xaa B) g)
          (xad (xaa B) h)
          (xaR B L T H M τ C (xcE B T w σ) i k)-
        xaG B (xad (xaa B) g)
          (xad (xaa B) h)
          (xdd P m B L (k.val-i.val) τ C c D T σ)| ≤
        r*xas 24 (k.val-i.val))
    (i k:Fin M) (g h:(xaa B).powerset→ℝ)
    (hg : ∀ a,|g a| ≤ 1) (hh : ∀ b,|h b| ≤ 1) :
    |xak (xaS B) (fun a =>
      xak (xaS B) (fun b =>
        xbT P m B L T H M τ C w c D σ i k a b*g a*h b))| ≤ xce T r i k:=by
  have hTr:(0:ℝ) < T:=by exact_mod_cast hT
  have hf (i k:Fin M) (hik:i < k) (g h:(xaa B).powerset→ℝ)
      (hg : ∀ a,|g a| ≤ 1) (hh : ∀ b,|h b| ≤ 1) :
      |xak (xaS B) (fun a =>
        xak (xaS B) (fun b =>
          xbT P m B L T H M τ C w c D σ i k a b*g a*h b))| ≤ xce T r i k:=by
    by_cases ha:H < k.val-i.val∧k.val-i.val < T
    · have hp:=xpd B
        (xaR B L T H M τ C (xcE B T w σ) i k)
        (xdd P m B L (k.val-i.val) τ C c D T σ)
        (fun g h hg hh => (le_div_iff₀ hTr).mpr (by
          simpa only [mul_comm] using bP i k hik ha.1 ha.2 g h hg hh)) g h hg hh
      have he:xce T r i k=(r*xas 24 (k.val-i.val))/(T:ℝ):=by
        rw [xce,if_pos ⟨ne_of_lt hik,by simpa [Nat.dist_eq_sub_of_le hik.le] using ha.2⟩,
          Nat.dist_eq_sub_of_le hik.le]
        ring
      rw [he]
      simpa only [xbT,xdO,xcM,hik,ite_true,ha,and_self] using hp
    · have hz (a b:(xaa B).powerset) :
          xbT P m B L T H M τ C w c D σ i k a b=0:=by
        have aC:xaR B L T H M τ C (xcE B T w σ) i k a.val b.val=0:=by
          by_cases hs:k.val-i.val≤H
          · exact xjL _ i k _ _ (by
              simpa only [Nat.dist_eq_sub_of_le hik.le] using hs)
          · have hfar:T≤k.val-i.val:=by omega
            exact xjK _ i k _ _ (by
              simpa only [Nat.dist_eq_sub_of_le hik.le] using hfar)
        simp only [xbT,xdO,aC,xcM,hik,ite_true,ha,ite_false,sub_self]
      simp only [hz,zero_mul,xak,mul_zero,sum_const_zero,abs_zero]
      exact xgN T hr i k
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact hf i k hik g h hg hh
  · simp only [xbT,xdO,xdJ,xey,
      sub_self,zero_mul,xak,mul_zero,sum_const_zero,abs_zero,xce,
      ne_eq,not_true_eq_false,false_and,ite_false,le_refl]
  · have he:xak (xaS B) (fun a =>
        xak (xaS B) (fun b =>
          xbT P m B L T H M τ C w c D σ i k a b*g a*h b)) =
        xak (xaS B) (fun b =>
          xak (xaS B) (fun a =>
            xbT P m B L T H M τ C w c D σ k i b a*h b*g a)):=by
      rw [xls]
      apply congrArg (xak (xaS B))
      funext b
      apply congrArg (xak (xaS B))
      funext a
      rw [xkv]
      ring
    rw [he]
    simpa only [xce,Nat.dist_comm,ne_comm] using hf k i hki h g hh hg
end
section
open Finset PI
variable {M T:ℕ} {A:Type*} [Fintype A]
theorem xoy (hT:0 < T) {r:ℝ} (hr:0≤r)
    (p:Fin M→ A→ℝ) (aH : ∀ i,∑ a,p i a=1)
    (E:Fin M→ Fin M→ A→ A→ℝ) (bm : ∀ i a,E i i a a=0)
    (al : ∀ i j,i ≠ j→∀ g h:A→ℝ,
      (∀ a,|g a| ≤ 1)→(∀ b,|h b| ≤ 1)→
      |xak (p i) (fun a => xak (p j)
        (fun b => E i j a b*g a*h b))| ≤ xce T r i j)
    (g h:Fin M→ A→ℝ) (hg : ∀ i a,|g i a| ≤ 1) (hh : ∀ i a,|h i a| ≤ 1) :
    xep p E g h≤(M:ℝ)*(2*r*Real.exp 24):=by
  simpa only [Fintype.card_fin] using xoz p aH E bm (xce T r)
    (fun i => xgN T hr i i)
    (fun i j hij g h hg hh => (le_abs_self _).trans (al i j hij g h hg hh))
    (fun i => xma hT hr i) g h hg hh
end
section
open Finset Filter Classical PI
open scoped Topology
theorem xkA [hGiven:Fact LocalBounds]
    (ac:xaP) (hM:xae)
    (hMP:xaM) {L:ℕ} {τ η w δ:ℝ} (hL:0 < L) (hτ:0 < τ)
    (hη:0 < η) (hw:0 < w) (hδ:0 < δ) :
    ∃ K:ℝ,0≤K∧∃ P:MvPolynomial (Fin 4) ℝ,
      ∃ c:(Fin 4→₀ ℕ)→ℕ→ℝ,
      (∀ d,c d 0=xaN (1/2)∧0 < c d 0)∧
      ∃ D m:(Fin 4→₀ ℕ)→ℕ,(∀ d,0 < m d)∧
      ∃ C₀:ℝ,0≤C₀∧∃ ε:ℕ→ℝ,(∀ B,0 ≤ ε B)∧Tendsto ε atTop (𝓝 0)∧
      ∀ᶠ B:ℕ in atTop,∀ (C:ℝ) (T H M U V Q:ℕ),
        0≤C→0 < T→ T≤xca B→ Real.log T≤(B:ℝ)/10→
        (∏ p∈xaa B,p)≤U→⌊Real.exp (2*(B:ℝ))⌋₊ ≤ V→
        (∀ k∈xaw (xau B T) (xal B T),
          ⌊(17/4:ℝ)*Real.exp ((k:ℝ)*Real.log 2)⌋₊ ≤ U)→
        (∀ k∈xaw (xau B T) (xal B T),
          ⌊(17/4:ℝ)*(Real.exp ((k:ℝ)*Real.log 2)/T)⌋₊ ≤ V)→
        0 < Q→(B:ℝ)^(2/5:ℝ)≤Q→ T*Q≤B→η*T≤H→ T≤M→
        ∀ σ:ℝ,|σ| ≤ 3→
        (∀ j:ℕ,H < j→ j < T→
          ∀ x y,|xde P m B j c D T σ x y| ≤ C₀)∧
        (∀ g h:Fin M→(xaa B).powerset→ℝ,
          (∀ i a,|g i a| ≤ 1)→(∀ i a,|h i a| ≤ 1)→
          xep (fun _:Fin M => xaS B)
            (xbT P m B L T H M τ C w c D σ) g h ≤
            (M:ℝ)*(2*(ε B+K*Real.exp (-(1/10:ℝ)*C)+δ)*Real.exp 24)):=by
  obtain ⟨K,hK,P,c,hc,D,m,hm,C₀,ak,ε,hε0,hε,az⟩ :=
    xkC ac hM hMP hL hτ hη hw hδ
  refine ⟨K,hK,P,c,hc,D,m,hm,C₀,ak,ε,hε0,hε,?_⟩
  filter_upwards [az] with B hb
  intro C T H M U V Q hC hT bO hlog hU hV hdyU hdyV hQ hcut af hH hTM σ hσ
  have cG:0 < M:=hT.trans_le hTM
  have eG:0 ≤ ε B:=hε0 B
  have al (i k:Fin M) (hik:i < k) (hiH:H < k.val-i.val) (hkT:k.val-i.val < T):=
    hb C T H M U V Q hC hT bO hlog hU hV hdyU hdyV hQ hcut i k hik hiH hkT
      ((Nat.mul_le_mul_right Q hkT.le).trans af)
      (hH.trans (by exact_mod_cast hiH.le)) σ hσ
  constructor
  · intro j hjH hjT x y
    let i:Fin M:=⟨0,cG⟩
    let k:Fin M:=⟨j,hjT.trans_le hTM⟩
    have hik:i < k:=by change (0:ℕ) < j; omega
    have he:=(al i k hik (by simpa only [i,k,Nat.sub_zero] using hjH)
      (by simpa only [i,k,Nat.sub_zero] using hjT) (fun _ => 0) (fun _ => 0)
      (by simp) (by simp)).2 x y
    simpa only [i,k,Nat.sub_zero] using he
  · intro g h hg hh
    apply xoy hT
      (show 0 ≤ ε B+K*Real.exp (-(1/10:ℝ)*C)+δ by positivity)
      (fun _:Fin M => xaS B) (fun _ => xlT B)
      (xbT P m B L T H M τ C w c D σ)
    · intro i a
      simp only [xbT,xdO,xdJ,xey,sub_self]
    · intro i k _ f h hf hh
      exact xku P m B L T H M τ C w c D σ
        (ε B+K*Real.exp (-(1/10:ℝ)*C)+δ) hT (by positivity)
        (fun i k hik hiH hkT f h hf hh => (al i k hik hiH hkT f h hf hh).1)
        i k f h hf hh
    · exact hg
    · exact hh
end
end OAI.JD

open OAI.JD
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2:=by
  intro hr hp hf
  letI:Fact LocalBounds:=⟨hf⟩
  rw [kr.choose_spec,boxes.choose_spec,testSum.choose_spec,leading.choose_spec]
  intro D L t a w d
  exact xkA xlw hr hp (L:=L) (τ:=t) (η:=a) (w:=w) (δ:=d)
