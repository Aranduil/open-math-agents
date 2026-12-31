import OMAReductions.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
/-!
改编自 OpenAI/math 0364b3e06d1c3b91010358658966a9ae79491f15 的 JointDickman，
素数倒数估计取自 erdos-371.R1.H1 已移植的 PrimeNumberTheoremAnd
c39a751132c88b6e8080b74c74023fd95b3d8be0。按依赖裁剪并缩短局部引理名。
-/
section
open Filter Topology Real Finset OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
open scoped ComplexConjugate
def zai:Prop:=
  (Tendsto (fun x:ℝ => log x*∏ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))
    atTop (𝓝 (exp (-eulerMascheroniConstant)))) ∧
  (∃ M C:ℝ,0≤C∧∀ x:ℝ,2≤x→|(∑ p∈(Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ))-log (log x)-M|≤C/log x) ∧
  (∀ B:ℝ,1/2≤B→∃ A δ:ℝ,0<A∧0<δ∧∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),U^(1/2:ℝ)≤|Z|→|Z|≤U^B→U≤(L:ℝ)→(R:ℝ)≤2*U→‖∑ n∈Icc L R,Complex.exp ((2*Real.pi*(a*(n:ℝ)+Z*log (n:ℝ)):ℝ)*Complex.I)‖≤A*U^(1-δ))
end
namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
namespace PublishedInputs
def PrimeReciprocalMertensInput:Prop:=
  ∃ M C:ℝ,0≤C ∧ ∀ x:ℝ,2≤x →
    |(∑ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,1/(p:ℝ)) -
      Real.log (Real.log x) - M| ≤ C/Real.log x
def PrimeProductMertensInput:Prop:=
  Tendsto (fun x:ℝ => Real.log x *
    ∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,(1 - 1/(p:ℝ)))
    atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant)))
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Asymptotics
open scoped Topology
theorem zbz (r:ℝ) {s:ℝ} (hs:0 < s) :
    Tendsto (fun B:ℝ => (Real.log B)^r/B^s) atTop (𝓝 0):=
  (isLittleO_log_rpow_rpow_atTop r hs).tendsto_div_nhds_zero
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology BigOperators
noncomputable def zba (N y:ℝ):Finset ℕ:=
  (Nat.primesLE ⌊N⌋₊).filter (fun p => y < (p:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
noncomputable def zaR (x:ℝ):ℝ:=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊,1/(p:ℝ)
theorem zdu (N:ℕ) :
    Nat.primesLE N=(Icc 2 N).filter Nat.Prime:=by
  apply Finset.ext
  intro p
  simp only [Nat.mem_primesLE,mem_filter,mem_Icc]
  constructor
  · rintro ⟨hle,hp⟩
    exact ⟨⟨hp.two_le,hle⟩,hp⟩
  · rintro ⟨⟨_,hle⟩,hp⟩
    exact ⟨hle,hp⟩
theorem zfz {N y:ℝ} (hy:0≤y) :
    zba N y=Nat.primesLE ⌊N⌋₊ \ Nat.primesLE ⌊y⌋₊:=by
  apply Finset.ext
  intro p
  rw [Finset.mem_sdiff]
  simp only [zba,Finset.mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hpN,hp⟩,hpy⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    rintro ⟨hpy',_⟩
    exact (not_le_of_gt hpy) ((Nat.le_floor_iff hy).mp hpy')
  · rintro ⟨⟨hpN,hp⟩,hnot⟩
    refine ⟨⟨hpN,hp⟩,?_⟩
    by_contra h
    exact hnot ⟨Nat.le_floor (le_of_not_gt h),hp⟩
theorem zfA {N y:ℝ} (hy:0≤y) (hyN:y≤N) :
    (∑ p ∈ zba N y,1/(p:ℝ))=zaR N - zaR y:=by
  have hsub:Nat.primesLE ⌊y⌋₊ ⊆ Nat.primesLE ⌊N⌋₊:=by
    intro p hp
    obtain ⟨hpy,hp⟩:=Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hpy.trans (Nat.floor_mono hyN),hp⟩
  rw [zfz hy]
  exact eq_sub_of_add_eq (sum_sdiff hsub)
namespace PublishedInputs
def ChebyshevPrimeCountingInput:Prop:=
  ∃ C:ℝ,0≤C ∧ ∀ t:ℝ,2≤t →
    (Nat.primeCounting ⌊t⌋₊ : ℝ)≤C*t/Real.log t
end PublishedInputs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open scoped BigOperators
noncomputable def zaq {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) (S:Finset α):ℝ:=
  (∏ p ∈ S,q p) * ∏ p ∈ P \ S,(1 - q p)
theorem zcj {α:Type*} [DecidableEq α]
    {P S:Finset α} {q:α → ℝ} (hS:S ⊆ P)
    (hq : ∀ p ∈ P,0≤q p ∧ q p≤1) :
    0≤zaq P q S:=by
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun p hp => (hq p (hS hp)).1)
  · exact Finset.prod_nonneg (fun p hp => sub_nonneg.mpr (hq p
      (Finset.mem_sdiff.mp hp).1).2)
theorem zeg {α:Type*} [DecidableEq α]
    (P:Finset α) (q:α → ℝ) :
    ∑ S ∈ P.powerset,zaq P q S=1:=by
  simp only [zaq]
  rw [← Finset.prod_add]
  simp
theorem zeh {α:Type*} [DecidableEq α]
    (P:Finset α) (q v:α → ℝ) :
    ∑ S ∈ P.powerset,zaq P q S*(∏ p ∈ S,v p) =
      ∏ p ∈ P,(1 - q p+q p*v p):=by
  calc
    _ = ∑ S ∈ P.powerset,
        (∏ p ∈ S,q p*v p) * ∏ p ∈ P \ S,(1 - q p):=by
      apply Finset.sum_congr rfl
      intro S _
      rw [Finset.prod_mul_distrib]
      unfold zaq
      ring
    _ = _:=by rw [← Finset.prod_add]; congr 1; ext p; ring
theorem ziG {P:Finset ℕ} (hP : ∀ p ∈ P,p.Prime)
    {S T:Finset ℕ} (hS:S ⊆ P) (hT:T ⊆ P)
    (heq:(∏ p ∈ S,p) = ∏ p ∈ T,p):S=T:=by
  have hSF:=Nat.primeFactors_prod (fun p hp => hP p (hS hp))
  have hTF:=Nat.primeFactors_prod (fun p hp => hP p (hT hp))
  rw [← hSF,← hTF,heq]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zfG {x:ℝ} (hx:0≤x) (hxhalf:x≤1/2) :
    |Real.log (1 - x)+x| ≤ 2*x^2:=by
  have habs : |x| < 1:=by rw [abs_of_nonneg hx]; linarith
  have h:=Real.abs_log_sub_add_sum_range_le habs 1
  have hbase : |Real.log (1 - x)+x| ≤ x^2/(1 - x):=by
    simpa [abs_of_nonneg hx,add_comm] using h
  have hden:0 < 1 - x:=by linarith
  apply hbase.trans
  apply (div_le_iff₀ hden).mpr
  nlinarith [sq_nonneg x,mul_nonneg (sq_nonneg x) (show 0≤1 - 2*x by linarith)]
theorem zfv {ι:Type*} (P:Finset ι) (x:ι → ℝ)
    (hx : ∀ i ∈ P,0≤x i ∧ x i≤1/2) :
    (∏ i ∈ P,(1 - x i)⁻¹)≤Real.exp (2 * ∑ i ∈ P,x i):=by
  have hpoint (i:ι) (hi:i ∈ P):(1 - x i)⁻¹≤Real.exp (2*x i):=by
    have hpos:0 < 1 - x i:=by linarith [(hx i hi).2]
    have herr:=zfG (hx i hi).1 (hx i hi).2
    have hlog:Real.log ((1 - x i)⁻¹)≤2*x i:=by
      rw [Real.log_inv]
      have hmul:=mul_nonneg (hx i hi).1 (show 0≤1 - 2*x i by linarith [(hx i hi).2])
      nlinarith [(abs_le.mp herr).1]
    calc
      _=Real.exp (Real.log ((1 - x i)⁻¹)):=(Real.exp_log (inv_pos.mpr hpos)).symm
      _ ≤ _:=Real.exp_le_exp.mpr hlog
  calc
    _ ≤ ∏ i ∈ P,Real.exp (2*x i):=Finset.prod_le_prod
      (fun i hi => inv_nonneg.mpr (by linarith [(hx i hi).2])) hpoint
    _=Real.exp (∑ i ∈ P,2*x i):=(Real.exp_sum P (fun i => 2*x i)).symm
    _ = _:=by rw [← mul_sum]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
theorem ziJ
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ C:ℝ,0≤C ∧ ∀ X Y:ℝ,2≤X → X≤Y →
      |(∑ p ∈ zba Y X,1/(p:ℝ)) -
        (Real.log (Real.log Y) - Real.log (Real.log X))| ≤
        C/Real.log Y+C/Real.log X:=by
  obtain ⟨M,C,hC,hbound⟩:=hM
  refine ⟨C,hC,fun X Y hX hXY => ?_⟩
  have hY:2≤Y:=hX.trans hXY
  have h₁ : |zaR X - Real.log (Real.log X) - M| ≤ C/Real.log X:=by
    simpa [zaR,zdu] using hbound X hX
  have h₂ : |zaR Y - Real.log (Real.log Y) - M| ≤ C/Real.log Y:=by
    simpa [zaR,zdu] using hbound Y hY
  rw [zfA (by linarith) hXY]
  calc
    _ = |(zaR Y - Real.log (Real.log Y) - M) -
        (zaR X - Real.log (Real.log X) - M)|:=by congr 1; ring
    _ ≤ |zaR Y - Real.log (Real.log Y) - M| +
        |zaR X - Real.log (Real.log X) - M|:=abs_sub _ _
    _ ≤ _:=add_le_add h₂ h₁
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaw {ι:Type*} [DecidableEq ι]
    (S E:Finset ι):ℝ:=if Disjoint S E then 1 else 0
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbt {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (D:Finset ℕ):ℝ:=
  ∑ x,if D ⊆ E x then w x else 0
noncomputable def zaL {X:Type*} [Fintype X]
    (E:X → Finset ℕ) (w:X → ℝ) (M:ℝ) (g:ℕ → ℝ)
    (D:Finset ℕ):ℝ:=zbt E w D - M * ∏ p ∈ D,g p
def zaM (P:Finset ℕ) (g:ℕ → ℝ) (κ A z:ℝ):Prop:=
  ∀ y v:ℝ,2≤y → y≤v → v≤z →
    (∏ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v),(1 - g p)⁻¹) ≤
      (Real.log v/Real.log y)^κ*Real.exp (A/Real.log y)
namespace PublishedInputs
def FordUpperSieveInput:Prop:=
  ∀ κ A:ℝ,0 < κ → 0≤A → ∃ C:ℝ,0 < C ∧
    ∀ (X:Type) [Fintype X] (P:Finset ℕ) (E:X → Finset ℕ)
      (w:X → ℝ) (M z:ℝ) (g:ℕ → ℝ),
      2≤z → 0≤M → (∀ x,0≤w x) →
      (∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z) →
      (∀ p ∈ P,0≤g p ∧ g p < 1) →
      zaM P g κ A z →
      (∑ x,w x*zaw P (E x)) ≤
        C*M*(∏ p ∈ P,(1 - g p)) +
          ∑ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),
            |zaL E w M g D|
end PublishedInputs
theorem zaM.subset {P S:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hd:zaM P g κ A z) (hS:S ⊆ P)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) :
    zaM S g κ A z:=by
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeR
    (hM:PublishedInputs.PrimeReciprocalMertensInput) :
    ∃ K:ℝ,0≤K ∧ ∀ (P:Finset ℕ) (y v:ℝ),
      (∀ p ∈ P,p.Prime) → 2≤y → y≤v →
      (∑ p ∈ P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v),
        1/(p:ℝ))≤Real.log (Real.log v/Real.log y)+K/Real.log y:=by
  obtain ⟨C,hC,hbound⟩:=ziJ hM
  refine ⟨2*C+1,by positivity,?_⟩
  intro P y v hP hy hyv
  have hy0:0≤y:=by linarith
  have hly:0 < Real.log y:=Real.log_pos (by linarith)
  have hlv:0 < Real.log v:=Real.log_pos (by linarith)
  have hlogle:Real.log y≤Real.log v:=Real.log_le_log (by linarith) hyv
  have hnle:(⌊y⌋₊ : ℝ)≤y:=Nat.floor_le hy0
  have hln:Real.log y≤(⌊y⌋₊ : ℝ):=by
    linarith [Real.log_le_sub_one_of_pos (show 0 < y by linarith),Nat.lt_floor_add_one y]
  have hnpos:(0:ℝ) < ⌊y⌋₊:=hly.trans_le hln
  have hnot : ⌊y⌋₊ ∉ zba v y:=by
    intro hn
    exact (not_lt_of_ge hnle) (mem_filter.mp hn).2
  have hsub:P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v) ⊆
      insert ⌊y⌋₊ (zba v y):=by
    intro p hp
    obtain ⟨hpP,hpy,hpv⟩:=mem_filter.mp hp
    by_cases hlt:y < (p:ℝ)
    · apply mem_insert_of_mem
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_floor hpv,hP p hpP⟩,hlt⟩
    · have heq:(p:ℝ)=y:=le_antisymm (le_of_not_gt hlt) hpy
      apply mem_insert.mpr
      left
      rw [← heq,Nat.floor_natCast]
  calc
    _ ≤ ∑ p ∈ insert ⌊y⌋₊ (zba v y),1/(p:ℝ):=
      sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
    _=1/(⌊y⌋₊ : ℝ) + ∑ p ∈ zba v y,1/(p:ℝ):=sum_insert hnot
    _≤1/Real.log y +
        ((Real.log (Real.log v) - Real.log (Real.log y)) +
          (C/Real.log v+C/Real.log y)):=by
      apply add_le_add
      · exact one_div_le_one_div_of_le hly hln
      · linarith [(abs_le.mp (hbound y v hy hyv)).2]
    _≤Real.log (Real.log v/Real.log y)+(2*C+1)/Real.log y:=by
      rw [Real.log_div hlv.ne' hly.ne']
      have hd:=div_le_div_of_nonneg_left hC hly hlogle
      simp only [add_div,mul_div_assoc]
      linarith
theorem zjd
    (hM:PublishedInputs.PrimeReciprocalMertensInput) {k:ℝ} (hk:0 < k) :
    ∃ A:ℝ,0≤A ∧ ∀ (P:Finset ℕ) (g:ℕ → ℝ) (z:ℝ),
      (∀ p ∈ P,p.Prime) →
      (∀ p ∈ P,0≤g p ∧ g p≤1/2 ∧ g p≤k/(p:ℝ)) →
      zaM P g (2*k) A z:=by
  obtain ⟨K,hK,hbound⟩:=zeR hM
  refine ⟨2*k*K,by positivity,?_⟩
  intro P g z hP hg y v hy hyv _
  let S:=P.filter (fun p:ℕ => y≤(p:ℝ) ∧ (p:ℝ)≤v)
  have hsub:S ⊆ P:=filter_subset _ _
  have hsum:(∑ p ∈ S,g p)≤k * ∑ p ∈ S,1/(p:ℝ):=by
    rw [mul_sum]
    exact sum_le_sum (fun p hp => by simpa only [mul_one_div] using (hg p (hsub hp)).2.2)
  calc
    _≤Real.exp (2 * ∑ p ∈ S,g p):=
      zfv S g (fun p hp => ⟨(hg p (hsub hp)).1,(hg p (hsub hp)).2.1⟩)
    _≤Real.exp (2*k *
        (Real.log (Real.log v/Real.log y)+K/Real.log y)):=by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left (hbound P y v hP hy hyv) hk.le]
    _=(Real.log v/Real.log y)^(2*k) *
        Real.exp ((2*k*K)/Real.log y):=by
      have hp:0 < Real.log v/Real.log y:=
        div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      rw [Real.rpow_def_of_pos hp,← Real.exp_add]
      congr 1
      ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open Classical in
theorem zef {α:Type*} [DecidableEq α]
    (P A:Finset α) (q:α → ℝ) (hA:A ⊆ P) :
    (∑ S ∈ P.powerset,if A ⊆ S then zaq P q S else 0) =
      ∏ p ∈ A,q p:=by
  have hm {S:Finset α} (hS:S ⊆ P) (hAS:A ⊆ S) :
      zaq P q S =
        (∏ p ∈ A,q p)*zaq (P \ A) q (S \ A):=by
    have he:(P \ A) \ (S \ A)=P \ S:=by
      ext p
      simp only [Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hp,ha⟩,hs⟩
        exact ⟨hp,fun h => hs ⟨h,ha⟩⟩
      · rintro ⟨hp,hs⟩
        exact ⟨⟨hp,fun h => hs (hAS h)⟩,fun h => hs h.1⟩
    unfold zaq
    rw [he,← prod_sdiff hAS]
    ring
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => A ⊆ S),zaq P q S:=by
      rw [sum_filter]
    _ = ∑ T ∈ (P \ A).powerset,(∏ p ∈ A,q p)*zaq (P \ A) q T:=by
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
        refine ⟨A ∪ T,mem_filter.mpr ⟨mem_powerset.mpr (union_subset hA (ht.trans sdiff_subset)),
          subset_union_left⟩,?_⟩
        ext p
        have hp:p ∈ T → p ∉ A:=fun h => (Finset.mem_sdiff.mp (ht h)).2
        simp only [Finset.mem_sdiff,mem_union]
        tauto
      · intro S hS
        exact hm (mem_powerset.mp (mem_filter.mp hS).1) (mem_filter.mp hS).2
    _ = _:=by rw [← mul_sum,zeg,mul_one]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaA (S:Finset ℕ) (m:ℕ):ℝ:=
  ∑ D ∈ S.powerset.filter (fun D => D.card ≤ m),(-1:ℝ)^D.card
theorem zeD (S:Finset ℕ) (m:ℕ) :
    zaA S m = ∑ k ∈ range (m+1),(-1:ℝ)^k*(S.card.choose k):=by
  classical
  have hf:=sum_fiberwise_of_maps_to (g:=Finset.card)
    (s:=S.powerset.filter (fun D => D.card ≤ m)) (t:=range (m+1))
    (fun D hD => mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2))
    (fun D => (-1:ℝ)^D.card)
  rw [zaA,← hf]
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
  trans ∑ _D ∈ S.powersetCard k,(-1:ℝ)^k
  · apply sum_congr rfl
    intro D hD
    rw [(mem_powersetCard.mp hD).2]
  · simp [mul_comm]
theorem zbQ (S:Finset ℕ) (r:ℕ) :
    zaA S (2*r)=if S = ∅ then 1 else ((S.card-1).choose (2*r):ℝ):=by
  classical
  rw [zeD]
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
theorem zcm (S:Finset ℕ) (r:ℕ):0≤zaA S (2*r):=by
  rw [zbQ]
  split_ifs <;> positivity
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeE (S:Finset ℕ) (r:ℕ) :
    zaA S (2*r)≤(if S = ∅ then 1 else 0)+(4:ℝ)^S.card/(4:ℝ)^r:=by
  classical
  rw [zbQ]
  by_cases hS:S = ∅
  · simp only [hS,ite_true,card_empty,pow_zero]
    have h:0≤(1:ℝ)/4^r:=by positivity
    linarith
  · simp only [hS,ite_false,zero_add]
    by_cases hcard:S.card≤2*r
    · have hlt:S.card-1 < 2*r:=by
        have hp:=card_pos.mpr (nonempty_iff_ne_empty.mpr hS)
        omega
      rw [Nat.choose_eq_zero_of_lt hlt,Nat.cast_zero]
      positivity
    · have hcr:2*r≤S.card:=by omega
      have hchoose:((S.card-1).choose (2*r):ℝ)≤(2:ℝ)^(S.card-1):=by
        exact_mod_cast Nat.choose_le_two_pow (S.card-1) (2*r)
      apply hchoose.trans
      apply (le_div_iff₀ (by positivity:(0:ℝ) < 4^r)).mpr
      calc
        (2:ℝ)^(S.card-1)*4^r=2^(S.card-1+2*r):=by
          rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_add]
        _≤2^(2*S.card):=pow_le_pow_right₀ (by norm_num) (by omega)
        _=4^S.card:=by rw [show (4:ℝ)=2^2 by norm_num,pow_mul]
noncomputable def brunMean (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ):ℝ:=
  ∑ E ∈ P.powerset,zaq P g E*zaA E (2*r)
theorem zet (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p≤1) {B:ℝ} (hB : ∑ p ∈ P,g p≤B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=by
  classical
  have he:(∑ E ∈ P.powerset,zaq P g E*(if E = ∅ then 1 else 0)) =
      ∏ p ∈ P,(1-g p):=by
    rw [sum_eq_single ∅]
    · simp [zaq]
    · intro E _ hE
      simp [hE]
    · simp
  have hm:(∑ E ∈ P.powerset,zaq P g E*(4:ℝ)^E.card) =
      ∏ p ∈ P,(1+3*g p):=by
    simpa only [prod_const,show ∀ p,1-g p+g p*4=1+3*g p by intro p; ring] using
      zeh P g (fun _ => 4)
  have hp:(∏ p ∈ P,(1+3*g p))≤Real.exp (3*B):=by
    calc
      _ ≤ ∏ p ∈ P,Real.exp (3*g p):=Finset.prod_le_prod
        (fun p hp => by linarith [(hg p hp).1])
        (fun p _ => by simpa only [add_comm] using Real.add_one_le_exp (3*g p))
      _=Real.exp (3*∑ p ∈ P,g p):=by rw [mul_sum,Real.exp_sum]
      _ ≤ _:=Real.exp_le_exp.mpr (by linarith)
  calc
    _ ≤ ∑ E ∈ P.powerset,zaq P g E *
        ((if E = ∅ then 1 else 0)+(4:ℝ)^E.card/(4:ℝ)^r):=by
      apply sum_le_sum
      intro E hE
      exact mul_le_mul_of_nonneg_left (zeE E r)
        (zcj (mem_powerset.mp hE) hg)
    _=(∏ p ∈ P,(1-g p))+(∏ p ∈ P,(1+3*g p))/(4:ℝ)^r:=by
      simp only [mul_add,← mul_div_assoc,sum_add_distrib,← sum_div,he,hm]
    _ ≤ _:=add_le_add le_rfl (div_le_div_of_nonneg_right hp (pow_nonneg (by norm_num:(0:ℝ)≤4) r))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zcl (P E:Finset ℕ) (m:ℕ) :
    zaA (P ∩ E) m = ∑ D ∈ P.powerset.filter (fun D => D.card ≤ m),
      if D ⊆ E then (-1:ℝ)^D.card else 0:=by
  classical
  rw [zaA,← sum_filter]
  apply sum_congr
  · ext D
    simp only [mem_filter,mem_powerset,subset_inter_iff]
    tauto
  · intros; rfl
theorem zes (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ) :
    brunMean P g r = ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
      (-1:ℝ)^D.card * ∏ p ∈ D,g p:=by
  classical
  have he (E:Finset ℕ) (hE:E ∈ P.powerset):E=P ∩ E:=by
    symm
    exact inter_eq_right.mpr (mem_powerset.mp hE)
  have hexp (E:Finset ℕ) (hE:E ∈ P.powerset):zaA E (2*r) =
      ∑ D ∈ P.powerset.filter (fun D => D.card≤2*r),
        if D ⊆ E then (-1:ℝ)^D.card else 0:=
    (congrArg (fun T => zaA T (2*r)) (he E hE)).trans (zcl P E (2*r))
  unfold brunMean
  rw [sum_congr rfl (fun E hE => congrArg (fun t => zaq P g E*t) (hexp E hE))]
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D hD
  calc
    _=(-1:ℝ)^D.card * ∑ E ∈ P.powerset,
        if D ⊆ E then zaq P g E else 0:=by
      rw [mul_sum]
      apply sum_congr rfl
      intro E _
      split_ifs <;> ring
    _ = _:=by rw [zef P D g (mem_powerset.mp (mem_filter.mp hD).1)]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaE {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ):Finset (ι → Finset ℕ):=by
  classical
  exact Fintype.piFinset (fun i => (P i).powerset.filter (fun D => D.card≤2*r i))
noncomputable def zag {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):Finset ℕ:=
  univ.biUnion D
noncomputable def zaT {ι:Type*} [Fintype ι] (D:ι → Finset ℕ):ℝ:=
  ∏ i,(-1:ℝ)^(D i).card
theorem zbk {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (D:ι → Finset ℕ):D ∈ zaE P r ↔ ∀ i,D i ⊆ P i ∧ (D i).card≤2*r i:=by
  classical
  simp only [zaE,Fintype.mem_piFinset,mem_filter,mem_powerset]
theorem zel {ι:Type*} [Fintype ι] (D:ι → Finset ℕ) : |zaT D| = 1:=by
  simp [zaT,abs_prod,abs_pow]
theorem zck {ι:Type*} [Fintype ι] (P D:ι → Finset ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hD : ∀ i,D i ⊆ P i) (i:ι) :
    zag D ∩ P i=D i:=by
  classical
  ext p
  simp only [mem_inter]
  constructor
  · rintro ⟨hp,hpi⟩
    obtain ⟨j,_,hpj⟩:=mem_biUnion.mp hp
    by_cases hji:j=i
    · simpa [hji] using hpj
    · exact False.elim (disjoint_left.mp (hP hji) (hD j hpj) hpi)
  · intro hp
    exact ⟨mem_biUnion.mpr ⟨i,mem_univ i,hp⟩,hD i hp⟩
theorem zem {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) :
    Set.InjOn zag (zaE P r:Set (ι → Finset ℕ)):=by
  intro D hD F hF he
  funext i
  rw [← zck P D hP (fun i => (zbk P r D).mp hD i |>.1),
    ← zck P F hP (fun i => (zbk P r F).mp hF i |>.1),he]
theorem zer {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ):zaw (zag P) E ≤
      ∏ i,zaA (P i ∩ E) (2*r i):=by
  classical
  by_cases hd:Disjoint (zag P) E
  · have he (i:ι):P i ∩ E = ∅:=by
      apply disjoint_iff_inter_eq_empty.mp
      apply disjoint_left.mpr
      intro p hp hpe
      exact disjoint_left.mp hd (mem_biUnion.mpr ⟨i,mem_univ i,hp⟩) hpe
    simp [zaw,hd,he,zbQ]
  · simp only [zaw,hd,ite_false]
    exact prod_nonneg (fun i _ => zcm _ _)
theorem zen {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (E:Finset ℕ) :
    (∏ i,zaA (P i ∩ E) (2*r i)) =
      ∑ D ∈ zaE P r,if zag D ⊆ E then zaT D else 0:=by
  classical
  simp_rw [zcl]
  rw [prod_univ_sum]
  unfold zaE
  apply sum_congr rfl
  intro D _
  rw [Fintype.prod_ite_zero]
  have he:(∀ i,D i ⊆ E) ↔ zag D ⊆ E:=by
    simp only [zag,biUnion_subset,mem_univ,forall_true_left]
  simp only [he,zaT]
theorem zeo {ι:Type*} [Fintype ι] (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (g:ℕ → ℝ) :
    (∑ D ∈ zaE P r,zaT D * ∏ p ∈ zag D,g p) =
      ∏ i,brunMean (P i) g (r i):=by
  classical
  simp_rw [zes]
  rw [prod_univ_sum]
  unfold zaE
  apply sum_congr rfl
  intro D hD
  have hDP (i:ι):D i ⊆ P i:=((zbk P r D).mp hD i).1
  have hd:(↑(univ:Finset ι):Set ι).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (hP hij).mono (hDP i) (hDP j)
  rw [zag,prod_biUnion hd,zaT,← prod_mul_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zee {P Q E:Finset ℕ} (hQP:Q ⊆ P) :
    zaw P E≤zaw Q E:=by
  classical
  by_cases h:Disjoint P E
  · simp [zaw,h,h.mono_left hQP]
  · simp only [zaw,h,ite_false]
    split_ifs <;> norm_num
theorem zeq {X ι:Type*} [Fintype X] [Fintype ι]
    (P:ι → Finset ℕ) (r:ι → ℕ) (E:X → Finset ℕ) (w:X → ℝ) :
    (∑ x,w x * ∏ i,zaA (P i ∩ E x) (2*r i)) =
      ∑ D ∈ zaE P r,zaT D*zbt E w (zag D):=by
  classical
  simp_rw [zen,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro D _
  rw [zbt,mul_sum]
  apply sum_congr rfl
  intro x _
  split_ifs <;> ring
theorem zep {X ι:Type*} [Fintype X] [Fintype ι]
    (Q:Finset ℕ) (P:ι → Finset ℕ) (r:ι → ℕ)
    (hP:Pairwise (fun i j => Disjoint (P i) (P j))) (hPQ : ∀ i,P i ⊆ Q)
    (E:X → Finset ℕ) (w:X → ℝ) (hw : ∀ x,0≤w x)
    (M z:ℝ) (g:ℕ → ℝ)
    (hcut : ∀ D ∈ zaE P r,(∏ p ∈ zag D,p:ℕ)≤z) :
    (∑ x,w x*zaw Q (E x)) ≤
      M*(∏ i,brunMean (P i) g (r i)) +
      ∑ D ∈ Q.powerset.filter (fun D => (∏ p ∈ D,p:ℕ)≤z),|zaL E w M g D|:=by
  classical
  have hUQ:zag P ⊆ Q:=by
    intro p hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    exact hPQ i hi
  calc
    _ ≤ ∑ x,w x * ∏ i,zaA (P i ∩ E x) (2*r i):=by
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hw x)
      exact (zee hUQ).trans (zer P r (E x))
    _=M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ zaE P r,zaT D*zaL E w M g (zag D):=by
      rw [zeq,← zeo P r hP,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro D _
      rw [zaL]
      ring
    _≤M*(∏ i,brunMean (P i) g (r i)) +
        ∑ D ∈ zaE P r,|zaL E w M g (zag D)|:=by
      apply add_le_add le_rfl
      apply sum_le_sum
      intro D _
      calc
        _ ≤ |zaT D*zaL E w M g (zag D)|:=le_abs_self _
        _ = _:=by rw [abs_mul,zel,one_mul]
    _ ≤ _:=by
      apply add_le_add le_rfl
      refine le_trans (b:=∑ D ∈ (zaE P r).image zag,
        |zaL E w M g D|) ?_ ?_
      · rw [Finset.sum_image (zem P r hP)]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro F hF
        obtain ⟨D,hD,rfl⟩:=mem_image.mp hF
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr ?_,hcut D hD⟩
        intro p hp
        obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
        exact hPQ i (((zbk P r D).mp hD i).1 hi)
      · intro D _ _
        exact abs_nonneg _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zjt (P:Finset ℕ) (g:ℕ → ℝ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) :
    (∑ p ∈ P,g p)≤Real.log (∏ p ∈ P,(1-g p)⁻¹):=by
  rw [Real.log_prod (fun p hp => inv_ne_zero (by linarith [(hg p hp).2]))]
  apply sum_le_sum
  intro p hp
  rw [Real.log_inv]
  have h:=Real.log_le_sub_one_of_pos (show 0 < 1-g p by linarith [(hg p hp).2])
  linarith
theorem zeu (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p≤1):0≤brunMean P g r:=by
  classical
  apply sum_nonneg
  intro E hE
  exact mul_nonneg (zcj (mem_powerset.mp hE) hg)
    (zcm E r)
theorem zev (P:Finset ℕ) (g:ℕ → ℝ) (r:ℕ)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) {B:ℝ}
    (hB:(∏ p ∈ P,(1-g p)⁻¹)≤Real.exp B) :
    brunMean P g r≤(∏ p ∈ P,(1-g p))*(1+Real.exp (4*B)/(4:ℝ)^r):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hsum:(∑ p ∈ P,g p)≤B:=by
    apply (zjt P g hg).trans
    exact (Real.log_le_log (prod_pos (fun p hp => inv_pos.mpr (by linarith [(hg p hp).2]))) hB).trans_eq (Real.log_exp B)
  have hmul:1≤(∏ p ∈ P,(1-g p))*Real.exp B:=by
    rw [prod_inv_distrib] at hB
    have h:=mul_le_mul_of_nonneg_left hB hpos.le
    rwa [mul_inv_cancel₀ hpos.ne'] at h
  have he:Real.exp (3*B)≤(∏ p ∈ P,(1-g p))*Real.exp (4*B):=by
    have h:=mul_le_mul_of_nonneg_right hmul (Real.exp_pos (3*B)).le
    rw [show 4*B=B+3*B by ring,Real.exp_add]
    nlinarith
  calc
    _≤(∏ p ∈ P,(1-g p))+Real.exp (3*B)/(4:ℝ)^r:=
      zet P g r (fun p hp => ⟨(hg p hp).1,(hg p hp).2.le⟩) hsum
    _≤(∏ p ∈ P,(1-g p))+((∏ p ∈ P,(1-g p))*Real.exp (4*B))/(4:ℝ)^r:=
      add_le_add le_rfl (div_le_div_of_nonneg_right he (by positivity))
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeL (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)=4-2*((N:ℝ)+2)/(2:ℝ)^N:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    push_cast
    field_simp
    ring
theorem zeM (N:ℕ) :
    (∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j)≤4:=by
  rw [zeL]
  have:0≤2*((N:ℝ)+2)/(2:ℝ)^N:=by positivity
  linarith
theorem zeI (N:ℕ) :
    (∑ j ∈ range N,1/(4:ℝ)^(j+1))=(1-1/(4:ℝ)^N)/3:=by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ,ih,pow_succ]
    field_simp
    ring
theorem zeK (N:ℕ):(∑ j ∈ range N,1/(4:ℝ)^(j+1))≤1:=by
  rw [zeI]
  have:0≤1/(4:ℝ)^N:=by positivity
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zeH {ι:Type*} [Fintype ι] (e:ι → ℝ)
    (he : ∀ i,0≤e i):(∏ i,(1+e i))≤Real.exp (∑ i,e i):=by
  calc
    _ ≤ ∏ i,Real.exp (e i):=Finset.prod_le_prod (fun i _ => by linarith [he i])
      (fun i _ => by simpa only [add_comm] using Real.add_one_le_exp (e i))
    _ = _:=(Real.exp_sum _ _).symm
theorem zeJ (N:ℕ):(∑ i:Fin N,1/(4:ℝ)^(i.val+1))≤1:=by
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ => 1/(4:ℝ)^(j+1)) N]
  exact zeK N
theorem zeG (N:ℕ) (B:ℝ) :
    (∏ i:Fin N,(1+Real.exp (4*B)/(4:ℝ)^(i.val+1)))≤Real.exp (Real.exp (4*B)):=by
  have hs:(∑ i:Fin N,Real.exp (4*B)/(4:ℝ)^(i.val+1))≤Real.exp (4*B):=by
    calc
      _=Real.exp (4*B)*(∑ i:Fin N,1/(4:ℝ)^(i.val+1)):=by rw [mul_sum]; simp only [mul_one_div]
      _ ≤ _:=mul_le_of_le_one_right (Real.exp_pos _).le (zeJ N)
  exact (zeH (fun i:Fin N => Real.exp (4*B)/(4:ℝ)^(i.val+1))
    (fun i => by positivity)).trans (Real.exp_le_exp.mpr hs)
theorem zeF {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (hg : ∀ i p,p ∈ P i → g p≤1) :
    0 ≤ ∏ i,∏ p ∈ P i,(1-g p):=by
  apply prod_nonneg
  intro i _
  exact prod_nonneg (fun p hp => sub_nonneg.mpr (hg i p hp))
theorem zek {ι:Type*} [Fintype ι]
    (P:ι → Finset ℕ) (g:ℕ → ℝ) (r:ι → ℕ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (r i)) ≤
      (∏ i,∏ p ∈ P i,(1-g p)) * ∏ i,(1+Real.exp (4*B)/(4:ℝ)^(r i)):=by
  rw [← prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro i _
    exact zeu (P i) g (r i) (fun p hp => ⟨(hg i p hp).1,(hg i p hp).2.le⟩)
  · intro i _
    exact zev (P i) g (r i) (hg i) (hB i)
theorem zej (N:ℕ) (P:Fin N → Finset ℕ) (g:ℕ → ℝ) {B:ℝ}
    (hg : ∀ i p,p ∈ P i → 0≤g p ∧ g p < 1)
    (hB : ∀ i,(∏ p ∈ P i,(1-g p)⁻¹)≤Real.exp B) :
    (∏ i,brunMean (P i) g (i.val+1)) ≤
      (∏ i,∏ p ∈ P i,(1-g p))*Real.exp (Real.exp (4*B)):=by
  exact (zek P g (fun i => i.val+1) hg hB).trans
    (mul_le_mul_of_nonneg_left (zeG N B)
      (zeF P g (fun i p hp => (hg i p hp).2.le)))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zdy {P Q:Finset ℕ} {g:ℕ → ℝ} {κ A z a b R:ℝ}
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1)
    (hp : ∀ p ∈ P,0 < (p:ℝ)) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zaM P g κ A z) (hQP:Q ⊆ P)
    (ha:Real.log 2≤a) (hab:a≤b) (hbz:b≤Real.log z) (hz:0 < z)
    (hQ : ∀ p ∈ Q,a≤Real.log p ∧ Real.log p≤b)
    (hR:0 < R) (hba:b≤R*a) :
    (∏ p ∈ Q,(1-g p)⁻¹)≤Real.exp (κ*Real.log R+A/Real.log 2):=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have ha0:0 < a:=h2.trans_le ha
  have hsub:Q ⊆ P.filter (fun p:ℕ => Real.exp a≤(p:ℝ) ∧ (p:ℝ)≤Real.exp b):=by
    intro p hq
    refine mem_filter.mpr ⟨hQP hq,?_,?_⟩
    · exact (Real.exp_le_exp.mpr (hQ p hq).1).trans_eq (Real.exp_log (hp p (hQP hq)))
    · exact (Real.exp_log (hp p (hQP hq))).symm.trans_le (Real.exp_le_exp.mpr (hQ p hq).2)
  calc
    _ ≤ ∏ p ∈ P.filter (fun p:ℕ => Real.exp a≤(p:ℝ) ∧ (p:ℝ)≤Real.exp b),(1-g p)⁻¹:=by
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
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zaz (P:Finset ℕ) (L:ℝ) (j:ℕ):Finset ℕ:=
  P.filter (fun p => L/(2:ℝ)^(j+1) < Real.log p ∧ Real.log p≤L/(2:ℝ)^j)
theorem zbv (P:Finset ℕ) (L:ℝ) (j:ℕ):zaz P L j ⊆ P:=
  filter_subset _ _
theorem zbl {L:ℝ} (hL:0≤L) {i j:ℕ} (hij:i≤j) :
    L/(2:ℝ)^j≤L/(2:ℝ)^i:=by
  exact div_le_div_of_nonneg_left hL (by positivity)
    (pow_le_pow_right₀ (by norm_num) hij)
theorem zew (P:Finset ℕ) {L:ℝ} (hL:0≤L) :
    Pairwise (fun i j:ℕ => Disjoint (zaz P L i) (zaz P L j)):=by
  intro i j hij
  apply disjoint_left.mpr
  intro p hpi hpj
  have hi:=(mem_filter.mp hpi).2
  have hj:=(mem_filter.mp hpj).2
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (not_lt_of_ge (hj.2.trans (zbl hL hlt))) hi.1
  · exact (not_lt_of_ge (hi.2.trans (zbl hL hgt))) hj.1
theorem zbP (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ) :
    Pairwise (fun i j:Fin N => Disjoint (zaz P L i.val) (zaz P L j.val)):=by
  intro i j hij
  exact zew P hL (fun h => hij (Fin.ext h))
theorem zeB (P:Finset ℕ) {L:ℝ} (hL:0≤L) (N:ℕ)
    (hN : ∀ p ∈ P,L/(2:ℝ)^N < Real.log p) :
    zag (fun j:Fin N => zaz P L j.val) =
      P.filter (fun p:ℕ => Real.log p≤L):=by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hp
    obtain ⟨hp,hlo,hhi⟩:=mem_filter.mp hi
    exact mem_filter.mpr ⟨hp,hhi.trans (by simpa using zbl hL (Nat.zero_le i.val))⟩
  · intro hp
    obtain ⟨hp,hpL⟩:=mem_filter.mp hp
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
theorem zeY (L:ℝ) : ∃ N:ℕ,L/(2:ℝ)^N < Real.log 2:=by
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (L/Real.log 2) (by norm_num:(1:ℝ)<2)
  refine ⟨N,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  exact (div_lt_iff₀ hlog).mp hN |>.trans_eq (mul_comm _ _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zch {p:ℕ} (hp:p.Prime):Real.log 2≤Real.log p:=
  Real.log_le_log (by norm_num) (by exact_mod_cast hp.two_le)
theorem zex {P:Finset ℕ} {g:ℕ → ℝ} {κ A z L:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zaM P g κ A z) (hz:2≤z) (hL:0≤L) (hLz:L≤Real.log z)
    (j:ℕ) :
    (∏ p ∈ zaz P L j,(1-g p)⁻¹)≤Real.exp (κ*Real.log 2+A/Real.log 2):=by
  let a:=max (Real.log 2) (L/(2:ℝ)^(j+1))
  let b:=max (Real.log 2) (L/(2:ℝ)^j)
  have ha0:0≤a:=(Real.log_pos (by norm_num:(1:ℝ)<2)).le.trans (le_max_left _ _)
  have hb:b≤Real.log z:=max_le
    (Real.log_le_log (by norm_num) hz)
    ((zbl hL (Nat.zero_le j)).trans (by simpa using hLz))
  have hba:b≤2*a:=by
    apply max_le
    · have:=le_max_left (Real.log 2) (L/(2:ℝ)^(j+1))
      dsimp [a] at ha0 ⊢
      linarith
    · have hh:L/(2:ℝ)^j=2*(L/(2:ℝ)^(j+1)):=by rw [pow_succ]; field_simp
      rw [hh]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  apply zdy hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd (zbv P L j) (le_max_left _ _)
    (max_le_max le_rfl (zbl hL (Nat.le_succ j))) hb (by linarith) _ (by norm_num) hba
  intro p hp
  have hh:=mem_filter.mp hp
  exact ⟨max_le (zch (hP p hh.1).1) hh.2.1.le,hh.2.2.trans (le_max_right _ _)⟩
theorem zeC {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zaM P g κ A z) (hz:2≤z) :
    (∏ p ∈ P \ P.filter (fun p:ℕ => Real.log p≤Real.log z/8),(1-g p)⁻¹) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2):=by
  have hz0:0 < z:=by linarith
  have hlz:0≤Real.log z:=Real.log_nonneg (by linarith)
  apply zdy (a:=max (Real.log 2) (Real.log z/8)) (b:=Real.log z) (R:=8)
    hg (fun p hp => by exact_mod_cast (hP p hp).1.pos)
    hκ hA hd sdiff_subset (le_max_left _ _)
    (max_le (Real.log_le_log (by norm_num) hz) (by linarith)) le_rfl hz0 _ (by norm_num) _
  · intro p hp
    have hh:=Finset.mem_sdiff.mp hp
    have hlo:Real.log z/8≤Real.log p:=by
      have hn : ¬ Real.log p≤Real.log z/8:=fun h => hh.2 (mem_filter.mpr ⟨hh.1,h⟩)
      linarith
    exact ⟨max_le (zch (hP p hh.1).1) hlo,
      Real.log_le_log (by exact_mod_cast (hP p hh.1).1.pos) (hP p hh.1).2⟩
  · have hh:=le_max_right (Real.log 2) (Real.log z/8)
    linarith
theorem zjh {P Q:Finset ℕ} {g:ℕ → ℝ} {C:ℝ}
    (hQP:Q ⊆ P) (hg : ∀ p ∈ P,0≤g p ∧ g p < 1)
    (hC:(∏ p ∈ P \ Q,(1-g p)⁻¹)≤C) :
    (∏ p ∈ Q,(1-g p))≤C*(∏ p ∈ P,(1-g p)):=by
  have hpos:0 < ∏ p ∈ P,(1-g p):=prod_pos (fun p hp => by linarith [(hg p hp).2])
  have hne:(∏ p ∈ P \ Q,(1-g p)) ≠ 0:=
    (prod_pos (fun p hp => by linarith [(hg p (Finset.mem_sdiff.mp hp).1).2])).ne'
  have heq:(∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹) = ∏ p ∈ Q,(1-g p):=by
    rw [prod_inv_distrib,← prod_sdiff hQP]
    field_simp
  calc
    _=(∏ p ∈ P,(1-g p))*(∏ p ∈ P \ Q,(1-g p)⁻¹):=heq.symm
    _≤(∏ p ∈ P,(1-g p))*C:=mul_le_mul_of_nonneg_left hC hpos.le
    _ = _:=mul_comm _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zey (P:Finset ℕ) {L z:ℝ} (hL:0≤L)
    (hscale:8*L≤Real.log z) (hz:0 < z) (hp : ∀ p ∈ P,0 < (p:ℝ)) (N:ℕ)
    (D:Fin N → Finset ℕ)
    (hD:D ∈ zaE (fun j:Fin N => zaz P L j.val) (fun j => j.val+1)) :
    (∏ p ∈ zag D,p:ℕ)≤z:=by
  classical
  have hchoice:=(zbk _ _ D).mp hD
  have hd:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint D:=by
    intro i _ j _ hij
    exact (zbP P hL N hij).mono (hchoice i).1 (hchoice j).1
  have hDP (p:ℕ) (hpu:p ∈ zag D):p ∈ P:=by
    obtain ⟨i,_,hi⟩:=mem_biUnion.mp hpu
    exact zbv P L i.val ((hchoice i).1 hi)
  have hpos:0 < (∏ p ∈ zag D,(p:ℝ)):=prod_pos (fun p hpu => hp p (hDP p hpu))
  have heq:((∏ p ∈ zag D,p:ℕ):ℝ) = ∏ p ∈ zag D,(p:ℝ):=by simp only [Nat.cast_prod]
  rw [heq]
  apply (Real.log_le_log_iff hpos hz).mp
  calc
    _ = ∑ i:Fin N,∑ p ∈ D i,Real.log p:=by
      rw [Real.log_prod (fun p hpu => (hp p (hDP p hpu)).ne'),zag,sum_biUnion hd]
    _ ≤ ∑ i:Fin N,(2*((i.val:ℝ)+1))*(L/(2:ℝ)^i.val):=by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _p ∈ D i,L/(2:ℝ)^i.val:=by
          apply sum_le_sum
          intro p hpi
          exact (mem_filter.mp ((hchoice i).1 hpi)).2.2
        _=(D i).card*(L/(2:ℝ)^i.val):=by simp
        _ ≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast (hchoice i).2) (by positivity)
    _=2*L*(∑ j ∈ range N,((j:ℝ)+1)/(2:ℝ)^j):=by
      rw [Fin.sum_univ_eq_sum_range (fun i:ℕ => (2*((i:ℝ)+1))*(L/(2:ℝ)^i)) N,mul_sum]
      apply sum_congr rfl
      intro i _
      ring
    _≤2*L*4:=mul_le_mul_of_nonneg_left (zeM N) (by positivity)
    _≤Real.log z:=by linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
noncomputable def zbw (κ A:ℝ):ℝ:=
  Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))+(κ*Real.log 8+A/Real.log 2))
theorem zeA {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zaM P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,∏ p ∈ zaz P (Real.log z/8) i.val,(1-g p)) ≤
      Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)):=by
  have hL:0≤Real.log z/8:=div_nonneg (Real.log_nonneg (by linarith)) (by norm_num)
  have hdj:(↑(univ:Finset (Fin N)):Set (Fin N)).PairwiseDisjoint
      (fun i:Fin N => zaz P (Real.log z/8) i.val):=by
    intro i _ j _ hij
    exact zbP P hL N hij
  rw [← prod_biUnion hdj]
  change (∏ p ∈ zag (fun i:Fin N => zaz P (Real.log z/8) i.val),(1-g p)) ≤ _
  rw [zeB P hL N hN]
  exact zjh (filter_subset _ _) hg (zeC hP hg hκ hA hd hz)
theorem zez {P:Finset ℕ} {g:ℕ → ℝ} {κ A z:ℝ}
    (hP : ∀ p ∈ P,p.Prime ∧ (p:ℝ)≤z)
    (hg : ∀ p ∈ P,0≤g p ∧ g p < 1) (hκ:0 ≤ κ) (hA:0≤A)
    (hd:zaM P g κ A z) (hz:2≤z) (N:ℕ)
    (hN : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p) :
    (∏ i:Fin N,brunMean (zaz P (Real.log z/8) i.val) g (i.val+1)) ≤
      zbw κ A*(∏ p ∈ P,(1-g p)):=by
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  have hLz:Real.log z/8≤Real.log z:=by linarith
  calc
    _≤(∏ i:Fin N,∏ p ∈ zaz P (Real.log z/8) i.val,(1-g p))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=by
      apply zej
      · intro i p hp
        exact hg p (zbv _ _ _ hp)
      · intro i
        exact zex hP hg hκ hA hd hz hL hLz i.val
    _≤(Real.exp (κ*Real.log 8+A/Real.log 2)*(∏ p ∈ P,(1-g p)))*
        Real.exp (Real.exp (4*(κ*Real.log 2+A/Real.log 2))):=
      mul_le_mul_of_nonneg_right (zeA hP hg hκ hA hd hz N hN) (Real.exp_pos _).le
    _ = _:=by
      conv_rhs => rw [zbw,Real.exp_add]
      ring
theorem zfi:PublishedInputs.FordUpperSieveInput:=by
  intro κ A hκ hA
  refine ⟨zbw κ A,Real.exp_pos _,?_⟩
  intro X _ P E w M z g hz hM hw hP hg hd
  have hlog:0≤Real.log z:=Real.log_nonneg (by linarith)
  have hL:0≤Real.log z/8:=by positivity
  obtain ⟨N,hN⟩:=zeY (Real.log z/8)
  have hNP : ∀ p ∈ P,(Real.log z/8)/(2:ℝ)^N < Real.log p:=
    fun p hp => hN.trans_le (zch (hP p hp).1)
  have hpop:=zep P (fun i:Fin N => zaz P (Real.log z/8) i.val)
    (fun i => i.val+1) (zbP P hL N)
    (fun i => zbv _ _ _) E w hw M z g
    (fun D hD => zey P hL (by linarith) (by linarith)
      (fun p hp => by exact_mod_cast (hP p hp).1.pos) N D hD)
  apply hpop.trans
  apply add_le_add _ le_rfl
  calc
    _≤M*(zbw κ A*(∏ p ∈ P,(1-g p))):=
      mul_le_mul_of_nonneg_left (zez hP hg hκ.le hA hd hz N hNP) hM
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ziH [hGiven:Fact zai] : PublishedInputs.PrimeReciprocalMertensInput:=by
  exact hGiven.out.2.1
theorem ziE [hGiven:Fact zai] : PublishedInputs.PrimeProductMertensInput:=by
  exact hGiven.out.1
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem ziB (N:ℕ):Nat.primeCounting N≤N:=by
  rw [← Nat.primesLE_card_eq_primeCounting]
  calc
    _≤(Icc 1 N).card:=card_le_card (fun p hp =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,(Nat.mem_primesLE.mp hp).1⟩)
    _=N:=by simp
theorem zeQ:PublishedInputs.ChebyshevPrimeCountingInput:=by
  obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp
    (Chebyshev.eventually_primeCounting_le (by norm_num:(0:ℝ) < 1))
  let C:ℝ:=max (Real.log 4+1) (Real.log (max 2 x₀))
  have hC:0≤C:=(by positivity:(0:ℝ)≤Real.log 4+1).trans (le_max_left _ _)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hlog:0 < Real.log x:=Real.log_pos (by linarith)
  by_cases hxx:x₀≤x
  · exact (hx₀ x hxx).trans (by
      apply div_le_div_of_nonneg_right _ hlog.le
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
  · have hpn:(Nat.primeCounting ⌊x⌋₊ : ℝ)≤(⌊x⌋₊ : ℝ):=by
      exact_mod_cast ziB ⌊x⌋₊
    have hp:(Nat.primeCounting ⌊x⌋₊ : ℝ)≤x:=
      hpn.trans (Nat.floor_le (by linarith))
    have hlC:Real.log x≤C:=
      (Real.log_le_log (by linarith) ((le_of_not_ge hxx).trans (le_max_right _ _))).trans
        (le_max_right _ _)
    apply (le_div_iff₀ hlog).mpr
    calc
      _≤x*Real.log x:=mul_le_mul_of_nonneg_right hp hlog.le
      _≤x*C:=mul_le_mul_of_nonneg_left hlC (by linarith)
      _ = _:=mul_comm _ _
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma zju {R:Type*} [AddCommMonoid R]
    (P:Finset ℕ) (F:ℕ → R) (L:ℕ → ℕ) (hL:Monotone L) (J:ℕ) :
    (∑ j ∈ range J,∑ p ∈ P.filter (fun p => L j < p ∧ p≤L (j+1)),F p) =
      ∑ p ∈ P.filter (fun p => L 0 < p ∧ p≤L J),F p:=by
  induction J with
  | zero =>
    simp only [range_zero,sum_empty,sum_filter]
    symm
    apply sum_eq_zero
    intro p hp
    split_ifs with h
    · omega
    · rfl
  | succ J ih =>
    rw [sum_range_succ,ih]
    simp only [sum_filter]
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    have h0J:=hL (Nat.zero_le J)
    have hJS:=hL (Nat.le_succ J)
    by_cases h0:L 0 < p
    · by_cases hJ:p≤L J
      · have hS:p≤L (J+1):=hJ.trans hJS
        have hn : ¬ L J < p:=by omega
        simp [h0,hJ,hS,hn]
      · have hJ' : L J < p:=by omega
        by_cases hS:p≤L (J+1) <;> simp [h0,hJ,hJ',hS]
    · have hJ : ¬ L J < p:=by omega
      simp [h0,hJ]
lemma zjs {R:Type*} [AddCommMonoid R]
    (P:Finset ℕ) (F:ℕ → R) (Z J:ℕ)
    (hP : ∀ p ∈ P,Z < p ∧ p≤2^J*Z) :
    (∑ p ∈ P,F p) = ∑ j ∈ range J,
      ∑ p ∈ P.filter (fun p => 2^j*Z < p ∧ p≤2^(j+1)*Z),F p:=by
  rw [zju P F (fun j => 2^j*Z)
    (fun i j hij => Nat.mul_le_mul_right Z (Nat.pow_le_pow_right (by norm_num) hij))]
  simp only [pow_zero,one_mul]
  symm
  apply sum_filter_of_ne
  intro p hp hn
  exact hP p hp
lemma zeX (N:ℕ) :
    ((Nat.log 2 N+1:ℕ):ℝ)≤1+Real.log N/Real.log 2:=by
  have h:=Real.natLog_le_logb N 2
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Real.logb,add_comm] using
    add_le_add h (le_refl (1:ℝ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
noncomputable def zak (S:Finset ℕ) (a:ℕ → ℂ) (t:ℝ):ℂ:=
  ∑ n ∈ S,(a n/(n:ℂ))*Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)
end JointDickman
end OAI

namespace OAI
open scoped BigOperators
namespace TwoPointCorrelations
def zbd (f:ℕ → ℂ):Prop:=
  ∀ m n:ℕ,0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n
def zad (f:ℕ → ℂ):Prop:=∀ n:ℕ,0 < n → ‖f n‖ ≤ 1
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma zjr (f:ℕ → ℂ) (v D:ℕ) :
    (∑ n ∈ Icc (v+1) (v+D),f n) = ∑ m ∈ range D,f (v+m+1):=by
  symm
  apply sum_bij (fun m _ => v+m+1)
  · intro m hm
    simp only [mem_range] at hm
    simp only [mem_Icc]
    omega
  · intro m hm n hn he
    omega
  · intro n hn
    simp only [mem_Icc] at hn
    refine ⟨n - (v+1),?_,?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro m _
    rfl
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
def zac (P:Finset ℕ) (n:ℕ):ℕ:=
  ∑ p ∈ P,if p ∣ n then 1 else 0
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def zbI (d n:ℕ):ℂ:=if d ∣ n then 1 else 0
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open scoped BigOperators
def zbK (u:ℕ → ℂ) (Y:ℕ):ℂ:=
  ∑ v ∈ Finset.range Y,u (v+1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma zbL (F:ℕ → ℂ) (X:ℕ) :
    zbK F X = ∑ n ∈ Icc 1 X,F n:=by
  simpa only [Nat.zero_add,zbK] using (zjr F 0 X).symm
theorem zco (F:ℕ → ℂ) (u X:ℕ) (hu:0 < u) :
    zbK (fun n => zbI u n*F n) X =
      zbK (fun z => F (u*z)) (X/u):=by
  calc
    _ = ∑ n ∈ (Icc 1 X).filter (fun n => u ∣ n),F n:=by
      rw [zbL,sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hn:u ∣ n <;> simp only [zbI,hn,ite_true,ite_false,
        one_mul,zero_mul]
    _ = ∑ z ∈ Icc 1 (X/u),F (u*z):=by
      symm
      apply sum_bij (fun z _ => u*z)
      · intro z hz
        obtain ⟨hz₁,hzX⟩:=mem_Icc.mp hz
        apply mem_filter.mpr
        refine ⟨mem_Icc.mpr ⟨Nat.mul_pos hu hz₁,?_⟩,dvd_mul_right u z⟩
        simpa only [Nat.mul_comm] using (Nat.le_div_iff_mul_le hu).mp hzX
      · intro z _ w _ heq
        exact Nat.eq_of_mul_eq_mul_left hu heq
      · intro n hn
        obtain ⟨hnI,hdiv⟩:=mem_filter.mp hn
        obtain ⟨hn₁,hnX⟩:=mem_Icc.mp hnI
        refine ⟨n/u,mem_Icc.mpr ⟨?_,Nat.div_le_div_right hnX⟩,Nat.mul_div_cancel' hdiv⟩
        exact Nat.div_pos (Nat.le_of_dvd hn₁ hdiv) hu
      · intro z _
        rfl
    _ = _:=(zbL (fun z => F (u*z)) (X/u)).symm
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma zbS (P:Finset ℕ) (n:ℕ) :
    zac P n=(P.filter (fun p => p ∣ n)).card:=by
  simp [zac,sum_boole]
lemma zfa {P:Finset ℕ} {p:ℕ} (hp:p ∉ P) (n:ℕ) :
    zac (insert p P) n =
      (if p ∣ n then 1 else 0)+zac P n:=by
  simp only [zac,sum_insert hp]
lemma zby {P:Finset ℕ} {p n:ℕ}
    (hp:p ∈ P) (hpn:p ∣ n):0 < zac P n:=by
  rw [zbS,card_pos]
  exact ⟨p,mem_filter.mpr ⟨hp,hpn⟩⟩
theorem zcZ (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {p:ℕ} (hp:p ∈ P) (m:ℕ) :
    zac P (p*m) =
      (if p ∣ m then 0 else 1)+zac P m:=by
  have hc (n:ℕ):zac P n =
      (if p ∣ n then 1 else 0)+zac (P.erase p) n:=by
    conv_lhs => rw [← insert_erase hp]
    exact zfa (notMem_erase p P) n
  have he:zac (P.erase p) (p*m) =
      zac (P.erase p) m:=by
    unfold zac
    apply sum_congr rfl
    intro q hq
    have hq':=mem_erase.mp hq
    have hqprime:=hP q hq'.2
    have hqp : ¬q ∣ p:=by
      intro hdiv
      exact hq'.1 ((Nat.prime_dvd_prime_iff_eq hqprime (hP p hp)).mp hdiv)
    simp only [hqprime.dvd_mul,hqp,false_or]
  rw [hc (p*m),hc m,he]
  simp only [dvd_mul_right,ite_true]
  split_ifs <;> omega
lemma zia (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ) :
    (∑ p ∈ P,if p ∣ n then F n/(zac P n:ℂ) else 0) =
      if zac P n=0 then 0 else F n:=by
  rw [← sum_filter]
  simp only [sum_const,nsmul_eq_mul,← zbS]
  by_cases hn:zac P n=0
  · simp [hn]
  · rw [if_neg hn]
    have hn' : (zac P n:ℂ) ≠ 0:=by exact_mod_cast hn
    field_simp
theorem zif (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (F:ℕ → ℂ) (n:ℕ) :
    (if zac P n=0 then 0 else F n) =
      ∑ p ∈ P,if p ∣ n then
        F (p*(n/p)) /
          (((if p ∣ n/p then 0 else 1)+zac P (n/p):ℕ):ℂ)
        else 0:=by
  rw [← zia P F n]
  apply sum_congr rfl
  intro p hp
  by_cases hpn:p ∣ n
  · simp only [hpn,ite_true]
    have he:=Nat.mul_div_cancel' hpn
    have hc:=zcZ P hP hp (n/p)
    rw [he] at hc ⊢
    rw [hc]
  · simp only [hpn,ite_false]
lemma zhx {k:ℕ} (hk:0 < k) :
    ‖(k:ℂ)⁻¹ - ((k+1:ℕ):ℂ)⁻¹‖ ≤ 1:=by
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hkC:(k:ℂ) ≠ 0:=by exact_mod_cast hk.ne'
  have hk1C:((k+1:ℕ):ℂ) ≠ 0:=by exact_mod_cast Nat.succ_ne_zero k
  have he:(k:ℂ)⁻¹ - ((k+1:ℕ):ℂ)⁻¹ =
      ((1/((k:ℝ)*(k+1)):ℝ):ℂ):=by
    push_cast
    field_simp
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (div_le_one (by positivity)).mpr
  have hk1:(1:ℝ)≤k:=by exact_mod_cast hk
  nlinarith
theorem zie (P:Finset ℕ) {p m:ℕ}
    (hp:p ∈ P) (z:ℂ) :
    ‖z/(((if p ∣ m then 0 else 1)+zac P m:ℕ):ℂ) -
      z/((zac P m+1:ℕ):ℂ)‖ ≤
        if p ∣ m then ‖z‖ else 0:=by
  by_cases hpm:p ∣ m
  · simp only [hpm,ite_true,zero_add]
    rw [div_eq_mul_inv,div_eq_mul_inv,← mul_sub,norm_mul]
    have hk:=zby hp hpm
    exact (mul_le_mul_of_nonneg_left (zhx hk)
      (norm_nonneg z)).trans_eq (mul_one _)
  · simp only [hpm,ite_false,Nat.add_comm 1,sub_self,norm_zero,le_refl]
lemma zcS {p:ℕ} (hp:0 < p) (N:ℕ) :
    (∑ m ∈ Icc 1 N,if p ∣ m then (1:ℝ) else 0)=(N/p:ℕ):=by
  have he:=zco (fun _ => (1:ℂ)) p N hp
  simp only [zbL,zbI,mul_one,
    sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one] at he
  have hr:=congrArg Complex.re he
  simpa only [Complex.re_sum,apply_ite,Complex.one_re,Complex.zero_re,
    Complex.natCast_re] using hr
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def zau (P:Finset ℕ) (n p:ℕ):ℝ:=
  if p ∣ n then 1/((zac P (n/p)+1:ℕ):ℝ) else 0
lemma zca (P:Finset ℕ) (n p:ℕ) :
    0≤zau P n p:=by
  unfold zau
  split_ifs <;> positivity
lemma zig (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) {p n:ℕ} (hp:p ∈ P) (hpn:p ∣ n) :
    zau P n p≤1/(zac P n:ℝ):=by
  have hcount:=zcZ P hP hp (n/p)
  rw [Nat.mul_div_cancel' hpn] at hcount
  have hc:zac P n≤zac P (n/p)+1:=by
    rw [hcount]
    split_ifs <;> omega
  have hpos:(0:ℝ) < zac P n:=by
    exact_mod_cast zby hp hpn
  rw [zau,if_pos hpn]
  exact one_div_le_one_div_of_le hpos (by exact_mod_cast hc)
theorem zdf (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (n:ℕ) :
    (∑ p ∈ P,zau P n p)≤1:=by
  by_cases hc:zac P n=0
  · have hz : ∀ p ∈ P,¬p ∣ n:=by
      intro p hp hpn
      have:=zby hp hpn
      omega
    have hs:(∑ p ∈ P,zau P n p)=0:=by
      apply sum_eq_zero
      intro p hp
      simp only [zau,if_neg (hz p hp)]
    rw [hs]
    norm_num
  · calc
      _ ≤ ∑ p ∈ P,if p ∣ n then 1/(zac P n:ℝ) else 0:=by
        apply sum_le_sum
        intro p hp
        by_cases hpn:p ∣ n
        · rw [if_pos hpn]
          exact zig P hP hp hpn
        · simp only [zau,if_neg hpn,le_refl]
      _=1:=by
        rw [← sum_filter,sum_const,nsmul_eq_mul,← zbS]
        exact mul_one_div_cancel (by exact_mod_cast hc)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Set
noncomputable def zap (T ω t:ℝ):ℂ:=
  (Real.exp (-|t| / T):ℂ)*Complex.exp ((ω*t:ℝ)*Complex.I)
lemma zcN {T:ℝ} (ω:ℝ) {t:ℝ} (ht:0≤t) :
    zap T ω t =
      Complex.exp ((((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
  simp only [zap,abs_of_nonneg ht,
    Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_div,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_one]
  congr 1
  ring
lemma zcM {T:ℝ} (ω:ℝ) {t:ℝ} (ht:t≤0) :
    zap T ω t =
      Complex.exp ((((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
  simp only [zap,abs_of_nonpos ht,neg_neg,
    Complex.ofReal_exp,← Complex.exp_add,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_one]
  congr 1
  ring
lemma zbB {T:ℝ} (hT:0 < T) (ω:ℝ) :
    Integrable (zap T ω):=by
  have hr:IntegrableOn (zap T ω) (Ioi 0):=by
    apply (integrableOn_exp_mul_complex_Ioi
      (a:=((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)
      (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0).congr_fun
        (fun t ht => ?_) measurableSet_Ioi
    simpa using (zcN ω ht.le).symm
  have hl:IntegrableOn (zap T ω) (Iic 0):=by
    apply (integrableOn_exp_mul_complex_Iic
      (a:=((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)
      (by simpa using one_div_pos.mpr hT) 0).congr_fun
        (fun t ht => ?_) measurableSet_Iic
    exact (zcM ω ht).symm
  simpa only [Iic_union_Ioi,integrableOn_univ] using hl.union hr
theorem zcs {T:ℝ} (hT:0 < T) (ω:ℝ) :
    (∫ t:ℝ,zap T ω t) =
      ((2*T/(1+T^2*ω^2):ℝ):ℂ):=by
  have hi:=zbB hT ω
  have hr:(∫ t in Ioi (0:ℝ),zap T ω t) =
      -1/(((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I):=by
    calc
      _ = ∫ t in Ioi (0:ℝ),Complex.exp
          ((((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro t ht
        simpa using zcN ω ht.le
      _ = _:=by
        simpa using integral_exp_mul_complex_Ioi
          (a:=((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I)
          (by simpa using neg_lt_zero.mpr (one_div_pos.mpr hT)) 0
  have hl:(∫ t in Iic (0:ℝ),zap T ω t) =
      1/(((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I):=by
    calc
      _ = ∫ t in Iic (0:ℝ),Complex.exp
          ((((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)*t):=by
        apply setIntegral_congr_fun measurableSet_Iic
        intro t ht
        exact zcM ω ht
      _ = _:=by
        simpa using integral_exp_mul_complex_Iic
          (a:=((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I)
          (by simpa using one_div_pos.mpr hT) 0
  rw [← integral_add_compl measurableSet_Iic hi,compl_Iic,hl,hr]
  have hTp:(T:ℂ) ≠ 0:=by exact_mod_cast hT.ne'
  have hp:(((1/T:ℝ):ℂ)+(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    have he:(1/T:ℝ)=0:=by simpa using this
    exact (one_div_pos.mpr hT).ne' he
  have hm:(((-(1/T):ℝ):ℂ)+(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    have he : -(1/T:ℝ)=0:=by simpa using this
    exact (neg_lt_zero.mpr (one_div_pos.mpr hT)).ne he
  have hp1:(1+(T:ℂ)*(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    norm_num at this
  have hm1:(-1+(T:ℂ)*(ω:ℂ)*Complex.I) ≠ 0:=by
    intro h
    have:=congrArg Complex.re h
    norm_num at this
  have hd:(1+T^2*ω^2:ℝ) ≠ 0:=by positivity
  have hdc:(1+(T:ℂ)^2*(ω:ℂ)^2) ≠ 0:=by exact_mod_cast hd
  push_cast
  field_simp
  ring_nf
  field_simp [hp1,hm1,hdc]
  ring_nf
  simp only [Complex.I_sq]
  ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped BigOperators
lemma zcW {x y N:ℝ} (hx:0 < x) (hxy:x≤y) (hyN:y≤N) :
    (y - x)/N≤Real.log y - Real.log x:=by
  have hy:0 < y:=hx.trans_le hxy
  have hN:0 < N:=hy.trans_le hyN
  have hlog:=Real.one_sub_inv_le_log_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne',inv_div] at hlog
  calc
    (y - x)/N≤(y - x)/y:=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hxy) hy hyN
    _=1 - x/y:=by field_simp
    _ ≤ _:=hlog
lemma zhZ {R:ℝ} (hR:0 < R) (N:ℕ) :
    (∑ k ∈ Ioc 0 N,(1+((k:ℝ)/R)^2)⁻¹)≤2*R+1:=by
  let K:=Nat.ceil R
  let M:=max K N
  have hK:0 < K:=Nat.ceil_pos.mpr hR
  have hRK:R≤(K:ℝ):=Nat.le_ceil R
  have hKR:(K:ℝ) < R+1:=Nat.ceil_lt_add_one hR.le
  have hK0:(0:ℝ) < K:=by exact_mod_cast hK
  have hKM:K≤M:=le_max_left _ _
  have hsplit:Ioc 0 M=Ioc 0 K ∪ Ioc K M:=by
    ext k
    simp only [mem_Ioc,mem_union]
    omega
  have hd:Disjoint (Ioc 0 K) (Ioc K M):=by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hnear:(∑ k ∈ Ioc 0 K,(1+((k:ℝ)/R)^2)⁻¹)≤(K:ℝ):=by
    calc
      _ ≤ ∑ _k ∈ Ioc 0 K,(1:ℝ):=by
        apply sum_le_sum
        intro k _
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ((k:ℝ)/R)])
      _ = _:=by simp
  have hfar:(∑ k ∈ Ioc K M,(1+((k:ℝ)/R)^2)⁻¹)≤R:=by
    calc
      _ ≤ ∑ k ∈ Ioc K M,R^2*((k:ℝ)^2)⁻¹:=by
        apply sum_le_sum
        intro k hk
        have hk0:(0:ℝ) < k:=by exact_mod_cast (hK.trans (mem_Ioc.mp hk).1)
        calc
          _≤(((k:ℝ)/R)^2)⁻¹:=by
            apply inv_anti₀ (sq_pos_of_pos (div_pos hk0 hR))
            linarith
          _ = _:=by field_simp
      _=R^2 * ∑ k ∈ Ioc K M,((k:ℝ)^2)⁻¹:=(mul_sum _ _ _).symm
      _≤R^2*((K:ℝ)⁻¹ - (M:ℝ)⁻¹):=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub (α:=ℝ) hK.ne' hKM)
          (sq_nonneg R)
      _≤R^2*(K:ℝ)⁻¹:=by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
        exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg M))
      _≤R:=by
        rw [← div_eq_mul_inv,div_le_iff₀ hK0]
        nlinarith
  calc
    _ ≤ ∑ k ∈ Ioc 0 M,(1+((k:ℝ)/R)^2)⁻¹:=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_Ioc] at hk ⊢
        exact ⟨hk.1,hk.2.trans (le_max_right _ _)⟩
      · intro k _ _
        positivity
    _=(∑ k ∈ Ioc 0 K,(1+((k:ℝ)/R)^2)⁻¹) +
        ∑ k ∈ Ioc K M,(1+((k:ℝ)/R)^2)⁻¹:=by rw [hsplit,sum_union hd]
    _≤(K:ℝ)+R:=add_le_add hnear hfar
    _≤2*R+1:=by linarith
lemma zhD (φ:ℕ → ℝ) (hφ : ∀ k,0 ≤ φ k)
    {m N:ℕ} (hm:m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,φ (Nat.dist n m)) ≤
      φ 0+2 * ∑ k ∈ Ioc 0 N,φ k:=by
  have hm':=mem_Ioc.mp hm
  have hsplit:Ioc 0 N=Ioc 0 m ∪ Ioc m N:=by
    ext n
    simp only [mem_Ioc,mem_union]
    omega
  have hd:Disjoint (Ioc 0 m) (Ioc m N):=by
    rw [disjoint_left]
    simp only [mem_Ioc]
    omega
  have hleft:(∑ n ∈ Ioc 0 m,φ (Nat.dist n m)) = ∑ k ∈ range m,φ k:=by
    apply sum_bij (fun n _ => m - n)
    · intro n hn
      have hn':=mem_Ioc.mp hn
      simp only [mem_range]
      omega
    · intro n hn n' hn' he
      have h1:=mem_Ioc.mp hn
      have h2:=mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk':=mem_range.mp hk
      refine ⟨m - k,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le (mem_Ioc.mp hn).2]
  have hright:(∑ n ∈ Ioc m N,φ (Nat.dist n m)) = ∑ k ∈ Ioc 0 (N - m),φ k:=by
    apply sum_bij (fun n _ => n - m)
    · intro n hn
      have hn':=mem_Ioc.mp hn
      simp only [mem_Ioc]
      omega
    · intro n hn n' hn' he
      have h1:=mem_Ioc.mp hn
      have h2:=mem_Ioc.mp hn'
      omega
    · intro k hk
      have hk':=mem_Ioc.mp hk
      refine ⟨m+k,mem_Ioc.mpr ⟨by omega,by omega⟩,?_⟩
      omega
    · intro n hn
      rw [Nat.dist_eq_sub_of_le_right (mem_Ioc.mp hn).1.le]
  have hrange:range m=insert 0 (Ioc 0 (m - 1)):=by
    ext k
    simp only [mem_range,mem_insert,mem_Ioc]
    omega
  have hzero:0 ∉ Ioc 0 (m - 1):=by simp
  conv_lhs => rw [hsplit,sum_union hd,hleft,hright,hrange,sum_insert hzero]
  have hL:(∑ k ∈ Ioc 0 (m - 1),φ k) ≤ ∑ k ∈ Ioc 0 N,φ k:=by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk':=mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1,by omega⟩
    · intro k _ _
      exact hφ k
  have hR:(∑ k ∈ Ioc 0 (N - m),φ k) ≤ ∑ k ∈ Ioc 0 N,φ k:=by
    apply sum_le_sum_of_subset_of_nonneg
    · intro k hk
      have hk':=mem_Ioc.mp hk
      exact mem_Ioc.mpr ⟨hk'.1,by omega⟩
    · intro k _ _
      exact hφ k
  linarith
lemma zhB {m n N:ℕ} (hm:m ∈ Ioc 0 N) (hn:n ∈ Ioc 0 N) :
    (Nat.dist m n:ℝ)/(N:ℝ) ≤ |Real.log (m:ℝ) - Real.log (n:ℝ)|:=by
  have hm':=mem_Ioc.mp hm
  have hn':=mem_Ioc.mp hn
  have hm0:(0:ℝ) < m:=by exact_mod_cast hm'.1
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn'.1
  rcases le_total m n with h | h
  · rw [Nat.dist_eq_sub_of_le h,Nat.cast_sub h,
      abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm0 (by exact_mod_cast h)))]
    exact zcW hm0 (by exact_mod_cast h) (by exact_mod_cast hn'.2)
  · rw [Nat.dist_eq_sub_of_le_right h,Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 (by exact_mod_cast h)))]
    exact zcW hn0 (by exact_mod_cast h) (by exact_mod_cast hm'.2)
theorem zcX {T:ℝ} (hT:0 < T) {N m:ℕ}
    (hm:m ∈ Ioc 0 N) :
    (∑ n ∈ Ioc 0 N,
      2*T/(1+T^2*(Real.log (m:ℝ) - Real.log (n:ℝ))^2)) ≤
      8*(T+(N:ℝ)):=by
  have hN:(0:ℝ) < N:=by exact_mod_cast (mem_Ioc.mp hm).1.trans_le (mem_Ioc.mp hm).2
  let R:=(N:ℝ)/T
  have hR:0 < R:=div_pos hN hT
  have hterm (n:ℕ) (hn:n ∈ Ioc 0 N) :
      2*T/(1+T^2*(Real.log (m:ℝ) - Real.log (n:ℝ))^2) ≤
      2*T*(1+((Nat.dist n m:ℝ)/R)^2)⁻¹:=by
    have hgap:=zhB hn hm
    rw [abs_sub_comm] at hgap
    have hsq:((Nat.dist n m:ℝ)/(N:ℝ))^2 ≤
        (Real.log (m:ℝ) - Real.log (n:ℝ))^2:=by
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hgap 2
    have he:((Nat.dist n m:ℝ)/R)^2 =
        T^2*((Nat.dist n m:ℝ)/(N:ℝ))^2:=by
      dsimp only [R]
      field_simp
    rw [he,div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply inv_anti₀ (by positivity)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (sq_nonneg T))
  calc
    _ ≤ ∑ n ∈ Ioc 0 N,2*T*(1+((Nat.dist n m:ℝ)/R)^2)⁻¹:=
      sum_le_sum hterm
    _=2*T * ∑ n ∈ Ioc 0 N,(1+((Nat.dist n m:ℝ)/R)^2)⁻¹:=
      (mul_sum _ _ _).symm
    _≤2*T*(1+2*(2*R+1)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hd:=zhD (fun k => (1+((k:ℝ)/R)^2)⁻¹)
        (fun _ => by positivity) hm
      have hd' : (∑ n ∈ Ioc 0 N,(1+((Nat.dist n m:ℝ)/R)^2)⁻¹) ≤
          1+2 * ∑ k ∈ Ioc 0 N,(1+((k:ℝ)/R)^2)⁻¹:=by
        simpa only [Nat.cast_zero,zero_div,zero_pow (by decide:2 ≠ 0),add_zero,
          inv_one] using hd
      exact hd'.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (zhZ hR N)
          (by norm_num:(0:ℝ)≤2)))
    _≤8*(T+(N:ℝ)):=by
      dsimp only [R]
      have hc:T*((N:ℝ)/T)=N:=mul_div_cancel₀ _ hT.ne'
      nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Finset Set
open scoped BigOperators ComplexConjugate
noncomputable def zaa {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) (t:ℝ):ℂ:=
  ∑ i ∈ S,a i*Complex.exp ((freq i*t:ℝ)*Complex.I)
lemma zcd (x y:ℝ) :
    Complex.exp ((x:ℂ)*Complex.I) *
        conj (Complex.exp ((y:ℂ)*Complex.I)) =
      Complex.exp (((x - y:ℝ):ℂ)*Complex.I):=by
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,conj_ofReal,conj_I,ofReal_sub]
  ring
lemma zdl {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) (T t:ℝ) :
    ((Real.exp (-|t| / T) * ‖zaa S a freq t‖ ^ 2:ℝ):ℂ) =
      ∑ i ∈ S,∑ j ∈ S,
        (a i*conj (a j))*zap T (freq i - freq j) t:=by
  rw [ofReal_mul,ofReal_pow,← Complex.mul_conj']
  simp only [zaa,map_sum,sum_mul,mul_sum]
  rw [sum_comm (s:=S) (t:=S)]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_mul]
  have hp:=zcd (freq i*t) (freq j*t)
  have he:(((freq i - freq j)*t:ℝ):ℂ)*Complex.I =
      ((freq i*t - freq j*t:ℝ):ℂ)*Complex.I:=by congr 1; push_cast; ring
  dsimp only [zap]
  rw [he,← hp]
  ring
lemma zip {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    Integrable (fun t:ℝ => Real.exp (-|t| / T) *
      ‖zaa S a freq t‖ ^ 2):=by
  have hi:Integrable (fun t:ℝ => ∑ i ∈ S,∑ j ∈ S,
      (a i*conj (a j))*zap T (freq i - freq j) t):=by
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (zbB hT (freq i - freq j)).const_mul _
  have he:(fun t:ℝ => ∑ i ∈ S,∑ j ∈ S,
      (a i*conj (a j))*zap T (freq i - freq j) t) =
      fun t => ((Real.exp (-|t| / T) *
        ‖zaa S a freq t‖ ^ 2:ℝ):ℂ):=by
    funext t
    exact (zdl S a freq T t).symm
  rw [he] at hi
  simpa only [RCLike.re_to_complex,ofReal_re] using hi.re
theorem zdj {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖zaa S a freq t‖ ^ 2) =
      ∑ i ∈ S,∑ j ∈ S,(a i*conj (a j)).re *
        (2*T/(1+T^2*(freq i - freq j)^2)):=by
  have he:(∫ t:ℝ,((Real.exp (-|t| / T) *
      ‖zaa S a freq t‖ ^ 2:ℝ):ℂ)) =
      ∑ i ∈ S,∑ j ∈ S,(a i*conj (a j)) *
        ((2*T/(1+T^2*(freq i - freq j)^2):ℝ):ℂ):=by
    simp_rw [zdl]
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro i _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro j _
        rw [integral_const_mul,zcs hT]
      · intro j _
        exact (zbB hT (freq i - freq j)).const_mul _
    · intro i _
      apply integrable_finsetSum
      intro j _
      exact (zbB hT (freq i - freq j)).const_mul _
  rw [integral_complex_ofReal] at he
  have hr:=congrArg Complex.re he
  simpa only [ofReal_re,Complex.re_sum,mul_re,ofReal_im,mul_zero,sub_zero] using hr
lemma zin {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖zaa S a freq t‖ ^ 2) ≤
      ∑ i ∈ S,∑ j ∈ S,‖a i‖ * ‖a j‖ *
        (2*T/(1+T^2*(freq i - freq j)^2)):=by
  rw [zdj S a freq hT]
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [norm_mul,norm_conj] using Complex.re_le_norm (a i*conj (a j))
lemma zcf {ι:Type*} (S:Finset ι) (K:ι → ι → ℝ)
    (v:ι → ℝ) (C:ℝ) (hK : ∀ i ∈ S,∀ j ∈ S,0≤K i j)
    (hsymm : ∀ i ∈ S,∀ j ∈ S,K i j=K j i)
    (hrow : ∀ i ∈ S,∑ j ∈ S,K i j≤C) :
    (∑ i ∈ S,∑ j ∈ S,v i*v j*K i j)≤C * ∑ i ∈ S,(v i)^2:=by
  have he:(∑ i ∈ S,∑ j ∈ S,((v i)^2+(v j)^2)/2*K i j) =
      ∑ i ∈ S,(v i)^2 * ∑ j ∈ S,K i j:=by
    simp only [add_div,add_mul,sum_add_distrib]
    rw [sum_comm (s:=S) (t:=S) (f:=fun i j => (v j)^2/2*K i j)]
    simp only [← mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have hk:(∑ j ∈ S,K j i) = ∑ j ∈ S,K i j:=
      sum_congr rfl fun j hj => hsymm j hj i hi
    rw [hk]
    ring
  calc
    _ ≤ ∑ i ∈ S,∑ j ∈ S,((v i)^2+(v j)^2)/2*K i j:=by
      apply sum_le_sum
      intro i hi
      apply sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_right _ (hK i hi j hj)
      nlinarith [sq_nonneg (v i - v j)]
    _ = _:=he
    _ ≤ ∑ i ∈ S,(v i)^2*C:=by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
    _ = _:=by rw [← sum_mul,mul_comm]
theorem zdk {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T C:ℝ} (hT:0 < T)
    (hrow : ∀ i ∈ S,(∑ j ∈ S,2*T/(1+T^2*(freq i - freq j)^2))≤C) :
    (∫ t:ℝ,Real.exp (-|t| / T) * ‖zaa S a freq t‖ ^ 2) ≤
      C * ∑ i ∈ S,‖a i‖ ^ 2:=by
  apply (zin S a freq hT).trans
  apply zcf S _ (fun i => ‖a i‖) C
    (fun _ _ _ _ => by positivity) _ hrow
  intro i _ j _
  rw [show (freq i - freq j)^2=(freq j - freq i)^2 by ring]
lemma zaX {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ):Continuous (zaa S a freq):=by
  unfold zaa
  fun_prop
lemma zdh {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zaa S a freq t‖ ^ 2) ≤
      Real.exp 1 * ∫ t:ℝ,Real.exp (-|t| / T) *
        ‖zaa S a freq t‖ ^ 2:=by
  have hf:=(zaX S a freq).norm.pow 2
  have hi:=zip S a freq hT
  have hc:Continuous (fun t:ℝ => Real.exp (-|t| / T) *
      ‖zaa S a freq t‖ ^ 2):=by
    exact (Real.continuous_exp.comp (continuous_abs.neg.div_const T)).mul hf
  have hb : -T≤T:=by linarith
  calc
    _ ≤ ∫ t in -T..T,Real.exp 1*(Real.exp (-|t| / T) *
        ‖zaa S a freq t‖ ^ 2):=by
      apply intervalIntegral.integral_mono_on hb (hf.intervalIntegrable (-T) T)
        ((continuous_const.mul hc).intervalIntegrable (-T) T)
      intro t ht
      have hat : |t| ≤ T:=abs_le.mpr ht
      have hh:0≤1 + -|t| / T:=by
        have:=(div_le_one hT).mpr hat
        rw [neg_div]
        linarith
      have he:1≤Real.exp 1*Real.exp (-|t| / T):=by
        rw [← Real.exp_add]
        exact Real.one_le_exp hh
      change ‖zaa S a freq t‖ ^ 2 ≤
        Real.exp 1*(Real.exp (-|t| / T) * ‖zaa S a freq t‖ ^ 2)
      nlinarith [sq_nonneg ‖zaa S a freq t‖]
    _=Real.exp 1 * ∫ t in -T..T,Real.exp (-|t| / T) *
        ‖zaa S a freq t‖ ^ 2:=intervalIntegral.integral_const_mul _ _
    _ ≤ _:=by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rw [intervalIntegral.integral_of_le hb]
      exact setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by positivity)
theorem zcT (N:ℕ) (a:ℕ → ℂ) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,
      ‖zaa (Finset.Ioc 0 N) a (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      8*Real.exp 1*(T+(N:ℝ)) * ∑ n ∈ Finset.Ioc 0 N,‖a n‖ ^ 2:=by
  have hrow : ∀ m ∈ Finset.Ioc 0 N,
      (∑ n ∈ Finset.Ioc 0 N,2*T /
        (1+T^2*(-Real.log (m:ℝ) - -Real.log (n:ℝ))^2)) ≤
          8*(T+(N:ℝ)):=by
    intro m hm
    convert! zcX hT hm using 1
    apply sum_congr rfl
    intro n _
    congr 2
    ring
  calc
    _≤Real.exp 1 * ∫ t:ℝ,Real.exp (-|t| / T) *
        ‖zaa (Finset.Ioc 0 N) a (fun n => -Real.log (n:ℝ)) t‖ ^ 2:=
      zdh _ _ _ hT
    _≤Real.exp 1*(8*(T+(N:ℝ)) * ∑ n ∈ Finset.Ioc 0 N,‖a n‖ ^ 2):=
      mul_le_mul_of_nonneg_left (zdk _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _:=by ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Complex MeasureTheory Finset
open scoped BigOperators
theorem zbH (S:Finset ℕ) {N:ℕ}
    (hS:S ⊆ Ioc 0 N) (a:ℕ → ℂ) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,
      ‖zaa S a (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      8*Real.exp 1*(T+(N:ℝ)) * ∑ n ∈ S,‖a n‖ ^ 2:=by
  have hrow : ∀ m ∈ S,
      (∑ n ∈ S,2*T /
        (1+T^2*(-Real.log (m:ℝ) - -Real.log (n:ℝ))^2)) ≤
          8*(T+(N:ℝ)):=by
    intro m hm
    calc
      _ ≤ ∑ n ∈ Ioc 0 N,2*T /
          (1+T^2*(-Real.log (m:ℝ) - -Real.log (n:ℝ))^2):=
        sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = ∑ n ∈ Ioc 0 N,2*T /
          (1+T^2*(Real.log (m:ℝ) - Real.log (n:ℝ))^2):=by
        apply sum_congr rfl
        intro n _
        have he (a b:ℝ):(-a - -b)^2=(a - b)^2:=by ring
        simp only [he]
      _ ≤ _:=zcX hT (hS hm)
  calc
    _≤Real.exp 1 * ∫ t:ℝ,Real.exp (-|t| / T) *
        ‖zaa S a (fun n => -Real.log (n:ℝ)) t‖ ^ 2:=
      zdh _ _ _ hT
    _≤Real.exp 1*(8*(T+(N:ℝ)) * ∑ n ∈ S,‖a n‖ ^ 2):=
      mul_le_mul_of_nonneg_left (zdk _ _ _ hT hrow)
        (Real.exp_pos _).le
    _ = _:=by ring
noncomputable def zax (b:ℕ → ℂ) (N:ℕ) (t:ℝ):ℂ:=
  zaa (Ioc N (2*N))
    (fun n => b n/(n:ℂ)) (fun n => -Real.log (n:ℝ)) t
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
noncomputable def zaC (N:ℕ) (δ:ℝ):Finset ℕ:=
  Ioc N ⌊δ*(N:ℝ)⌋₊ ∪ Ioc (2*N) ⌊δ*(2*N:ℕ)⌋₊
lemma zhC (N n:ℕ) {δ:ℝ} (hδ:1 ≤ δ) :
    n ∈ zaC N δ ↔
      (N < n ∧ (n:ℝ) ≤ δ*N) ∨
        (2*N < n ∧ (n:ℝ) ≤ δ*(2*N:ℕ)):=by
  have hδ0:0 ≤ δ:=by linarith
  simp only [zaC,mem_union,mem_Ioc,
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg N)),
    Nat.le_floor_iff (mul_nonneg hδ0 (Nat.cast_nonneg (2*N)))]
lemma zcQ (N:ℕ) {δ:ℝ} (hδ:1 ≤ δ) :
    ((Ioc N ⌊δ*(N:ℝ)⌋₊).card:ℝ)≤(δ - 1)*N:=by
  have hN:(0:ℝ)≤N:=Nat.cast_nonneg N
  have hl:(N:ℝ) ≤ δ*N:=by nlinarith
  have hf:N ≤ ⌊δ*(N:ℝ)⌋₊:=Nat.le_floor hl
  rw [Nat.card_Ioc,Nat.cast_sub hf]
  have hu:=Nat.floor_le (show 0 ≤ δ*(N:ℝ) by positivity)
  nlinarith
theorem zgY (N:ℕ) {δ:ℝ} (hδ:1 ≤ δ) :
    ((zaC N δ).card:ℝ)≤3*(δ - 1)*N:=by
  have hc:=card_union_le (Ioc N ⌊δ*(N:ℝ)⌋₊)
    (Ioc (2*N) ⌊δ*(2*N:ℕ)⌋₊)
  have hc' : ((zaC N δ).card:ℝ) ≤
      ((Ioc N ⌊δ*(N:ℝ)⌋₊).card:ℝ) +
        ((Ioc (2*N) ⌊δ*(2*N:ℕ)⌋₊).card:ℝ):=by
    exact_mod_cast hc
  have h1:=zcQ N hδ
  have h2:=zcQ (2*N) hδ
  conv at h2 => rhs; rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith
lemma zbF {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:δ≤2)
    {n:ℕ} (hn:n ∈ zaC N δ):N < n ∧ n≤4*N:=by
  have hn':=mem_union.mp hn
  have hh : ∀ M:ℕ,⌊δ*(M:ℝ)⌋₊ ≤ 2*M:=by
    intro M
    apply Nat.floor_le_of_le
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_right hδ (show (0:ℝ)≤M from Nat.cast_nonneg M)
  rcases hn' with hn' | hn'
  · have hd:=mem_Ioc.mp hn'
    exact ⟨hd.1,(hd.2.trans (hh N)).trans (by omega)⟩
  · have hd:=mem_Ioc.mp hn'
    have hu:=hd.2.trans (hh (2*N))
    exact ⟨by omega,by omega⟩
theorem zgZ (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hb : ∀ n ∈ zaC N δ,‖b n‖ ≤ 1)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zaa (zaC N δ)
      (fun n => b n/(n:ℂ)) (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      96*Real.exp 1*(T/(N:ℝ)+1)*(δ - 1):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have hrange:zaC N δ ⊆ Ioc 0 (4*N):=by
    intro n hn
    obtain ⟨hn1,hn2⟩:=zbF hN hδ2 hn
    exact mem_Ioc.mpr ⟨by omega,hn2⟩
  have hcoeff:(∑ n ∈ zaC N δ,‖b n/(n:ℂ)‖ ^ 2) ≤
      3*(δ - 1)/(N:ℝ):=by
    calc
      _ ≤ ∑ _n ∈ zaC N δ,(1/(N:ℝ))^2:=by
        apply sum_le_sum
        intro n hn
        rw [norm_div,Complex.norm_natCast]
        apply pow_le_pow_left₀ (by positivity)
        exact div_le_div₀ (by norm_num) (hb n hn) hNr
          (by exact_mod_cast (zbF hN hδ2 hn).1.le)
      _=((zaC N δ).card:ℝ)*(1/(N:ℝ))^2:=by simp
      _≤(3*(δ - 1)*N)*(1/(N:ℝ))^2:=
        mul_le_mul_of_nonneg_right (zgY N hδ) (by positivity)
      _ = _:=by field_simp
  apply (zbH (zaC N δ) hrange
    (fun n => b n/(n:ℂ)) hT).trans
  calc
    _≤8*Real.exp 1*(T+(4*N:ℕ))*(3*(δ - 1)/(N:ℝ)):=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _=24*Real.exp 1*(T/(N:ℝ)+4)*(δ - 1):=by
      push_cast
      field_simp; ring
    _ ≤ _:=by
      have hd:0≤Real.exp 1*(δ - 1):=mul_nonneg (Real.exp_pos _).le (by linarith)
      have ht:=mul_nonneg (div_nonneg hT.le hNr.le) hd
      nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def zbc (P:Finset ℕ) (L:ℕ → ℝ)
    (N n:ℕ):ℝ:=
  ∑ p ∈ P,zau P n p *
    if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N then 1 else 0
lemma zgP (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ) :
    0≤zbc P L N n:=by
  apply sum_nonneg
  intro p _
  exact mul_nonneg (zca P n p) (by split_ifs <;> norm_num)
lemma zhj (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (L:ℕ → ℝ) (N n:ℕ):zbc P L N n≤1:=by
  apply le_trans _ (zdf P hP n)
  apply sum_le_sum
  intro p _
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]
    exact zca P n p
lemma zcR {X δ a p m n:ℝ} (hδ:1 ≤ δ)
    (hm:0 ≤ m) (hl:a≤p) (hu:p ≤ δ*a) (hn:p*m=n)
    (hwindow:X < a*m ∧ a*m≤2*X) :
    X < n ∧ n≤2*δ*X:=by
  have h1:=mul_le_mul_of_nonneg_right hl hm
  have h2:=mul_le_mul_of_nonneg_right hu hm
  have h3:=mul_le_mul_of_nonneg_left hwindow.2 (show 0 ≤ δ by linarith)
  constructor <;> nlinarith
lemma zhl {X δ a p m n:ℝ} (hδ:1 ≤ δ)
    (hm:0 ≤ m) (hl:a≤p) (hu:p ≤ δ*a) (hn:p*m=n)
    (hinterior:δ*X < n ∧ n≤2*X) :
    X < a*m ∧ a*m≤2*X:=by
  have h1:=mul_le_mul_of_nonneg_right hl hm
  have h2:=mul_le_mul_of_nonneg_right hu hm
  have hd:0 < δ:=by linarith
  constructor
  · apply (mul_lt_mul_iff_right₀ hd).mp
    nlinarith
  · linarith
lemma zhk (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (hn : ¬((N:ℝ) < n ∧ (n:ℝ)≤2*δ*N)) :
    zbc P L N n=0:=by
  apply sum_eq_zero
  intro p hp
  by_cases hpn:p ∣ n
  · have hmul:(p:ℝ)*(n/p:ℕ)=n:=by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw : ¬((N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N):=by
      intro h
      exact hn (zcR hδ (Nat.cast_nonneg _) (hL p hp).1
        (hL p hp).2 hmul h)
    rw [if_neg hw,mul_zero]
  · simp only [zau,if_neg hpn,zero_mul]
lemma zhi (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (hn:δ*N < (n:ℝ) ∧ (n:ℝ)≤2*N) :
    zbc P L N n = ∑ p ∈ P,zau P n p:=by
  apply sum_congr rfl
  intro p hp
  by_cases hpn:p ∣ n
  · have hmul:(p:ℝ)*(n/p:ℕ)=n:=by
      exact_mod_cast Nat.mul_div_cancel' hpn
    have hw:=zhl hδ (Nat.cast_nonneg _) (hL p hp).1
      (hL p hp).2 hmul hn
    rw [if_pos hw,mul_one]
  · simp only [zau,if_neg hpn,zero_mul]
noncomputable def zaV (P:Finset ℕ) (L:ℕ → ℝ)
    (N n:ℕ):ℝ:=
  (if N < n ∧ n≤2*N then ∑ p ∈ P,zau P n p else 0) -
    zbc P L N n
lemma zha (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (L:ℕ → ℝ) (N n:ℕ) : |zaV P L N n| ≤ 1:=by
  have hc0:=zgP P L N n
  have hc1:=zhj P hP L N n
  have hr0:0 ≤ ∑ p ∈ P,zau P n p:=
    sum_nonneg fun p _ => zca P n p
  have hr1:=zdf P hP n
  unfold zaV
  split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith
theorem zhe (P:Finset ℕ) (L:ℕ → ℝ) (N n:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (hn:n ∉ zaC N δ):zaV P L N n=0:=by
  have hnot:=mt (zhC N n hδ).mpr hn
  unfold zaV
  by_cases hwindow:N < n ∧ n≤2*N
  · have hi:δ*N < (n:ℝ) ∧ (n:ℝ)≤2*N:=by
      constructor
      · by_contra h
        exact hnot (Or.inl ⟨hwindow.1,le_of_not_gt h⟩)
      · exact_mod_cast hwindow.2
    rw [if_pos hwindow,zhi P L N n hδ hL hi,sub_self]
  · have ho : ¬((N:ℝ) < n ∧ (n:ℝ)≤2*δ*N):=by
      rintro ⟨hnN,hnU⟩
      have hnN' : N < n:=by exact_mod_cast hnN
      have hn2:2*N < n:=by omega
      apply hnot
      right
      refine ⟨hn2,?_⟩
      convert! hnU using 1
      push_cast
      ring
    rw [if_neg hwindow,zhk P L N n hδ hL ho,sub_self]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def zaj (P:Finset ℕ) (n:ℕ):ℝ:=
  ∑ p ∈ P,if p^2 ∣ n then 1 else 0
lemma zbZ (P:Finset ℕ) (n:ℕ) :
    0≤zaj P n:=by
  unfold zaj
  exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
lemma zhV (N p q:ℕ) (hp:p.Prime) (hq:q.Prime) :
    (∑ n ∈ Icc 1 N,(if p^2 ∣ n then (1:ℝ) else 0) *
      (if q^2 ∣ n then (1:ℝ) else 0)) ≤
      (N:ℝ)*((if p=q then 1/(p:ℝ)^2 else 0) +
        (1/(p:ℝ)^2)*(1/(q:ℝ)^2)):=by
  by_cases hpq:p=q
  · subst q
    have he (n:ℕ):(if p^2 ∣ n then (1:ℝ) else 0) *
        (if p^2 ∣ n then (1:ℝ) else 0) =
        (if p^2 ∣ n then (1:ℝ) else 0):=by split_ifs <;> norm_num
    simp_rw [he]
    rw [zcS (pow_pos hp.pos 2)]
    simp only [ite_true]
    calc
      _≤(N:ℝ)/(p^2:ℕ):=Nat.cast_div_le
      _=(N:ℝ)*(1/(p:ℝ)^2):=by push_cast; ring
      _ ≤ _:=mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (Nat.cast_nonneg N)
  · have hc:Nat.Coprime (p^2) (q^2):=((Nat.coprime_primes hp hq).mpr hpq).pow 2 2
    have hd (n:ℕ):p^2*q^2 ∣ n ↔ p^2 ∣ n ∧ q^2 ∣ n:=by
      constructor
      · intro h
        exact ⟨dvd_trans (dvd_mul_right _ _) h,dvd_trans (dvd_mul_left _ _) h⟩
      · rintro ⟨h1,h2⟩
        exact hc.mul_dvd_of_dvd_of_dvd h1 h2
    have he (n:ℕ):(if p^2 ∣ n then (1:ℝ) else 0) *
        (if q^2 ∣ n then (1:ℝ) else 0) =
        (if p^2*q^2 ∣ n then (1:ℝ) else 0):=by
      simp only [hd]
      split_ifs <;> simp_all
    simp_rw [he]
    rw [zcS (Nat.mul_pos (pow_pos hp.pos 2) (pow_pos hq.pos 2)),
      if_neg hpq,zero_add]
    convert! (Nat.cast_div_le (m:=N) (n:=p^2*q^2) :
      ((N/(p^2*q^2):ℕ):ℝ)≤(N:ℝ)/(p^2*q^2:ℕ)) using 1
    push_cast
    ring
theorem zdd (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (N:ℕ) :
    (∑ n ∈ Icc 1 N,(zaj P n)^2) ≤
      (N:ℝ)*((∑ p ∈ P,1/(p:ℝ)^2) +
        (∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have he (n:ℕ):(zaj P n)^2 =
      ∑ p ∈ P,∑ q ∈ P,(if p^2 ∣ n then (1:ℝ) else 0) *
        (if q^2 ∣ n then (1:ℝ) else 0):=by
    unfold zaj
    rw [pow_two,sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
  simp_rw [he]
  rw [sum_comm (s:=Icc 1 N) (t:=P)]
  calc
    _ = ∑ p ∈ P,∑ q ∈ P,∑ n ∈ Icc 1 N,
        (if p^2 ∣ n then (1:ℝ) else 0) *
        (if q^2 ∣ n then (1:ℝ) else 0):=by
      apply sum_congr rfl
      intro p _
      exact sum_comm
    _ ≤ ∑ p ∈ P,∑ q ∈ P,(N:ℝ) *
        ((if p=q then 1/(p:ℝ)^2 else 0) +
          (1/(p:ℝ)^2)*(1/(q:ℝ)^2)):=by
      apply sum_le_sum
      intro p hp
      apply sum_le_sum
      intro q hq
      exact zhV N p q (hP p hp) (hP q hq)
    _ = _:=by
      simp_rw [← mul_sum]
      congr 1
      simp only [sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro p hp
        simp [hp]
      · calc
          _ = ∑ p ∈ P,(1/(p:ℝ)^2)*(∑ q ∈ P,1/(q:ℝ)^2):=by
            apply sum_congr rfl
            intro p _
            exact (mul_sum _ _ _).symm
          _ = _:=by rw [← sum_mul,pow_two]
theorem zhT (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (2*N),‖b n‖ ≤ zaj P n) :
    (∑ n ∈ Ioc N (2*N),‖b n/(n:ℂ)‖ ^ 2) ≤
      (2/(N:ℝ))*((∑ p ∈ P,1/(p:ℝ)^2) +
        (∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (2*N),((zaj P n)/(N:ℝ))^2:=by
      apply sum_le_sum
      intro n hn
      rw [norm_div,Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (zbZ P n) (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _=(N:ℝ)⁻¹^2 * ∑ n ∈ Ioc N (2*N),(zaj P n)^2:=by
      simp_rw [div_eq_mul_inv,mul_pow]
      rw [← sum_mul,mul_comm]
    _≤(N:ℝ)⁻¹^2 * ∑ n ∈ Icc 1 (2*N),(zaj P n)^2:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _≤(N:ℝ)⁻¹^2*((2*N:ℕ) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (zdd P hP (2*N))
        (by positivity)
    _ = _:=by
      push_cast
      field_simp
theorem zhU (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (2*N),‖b n‖ ≤ zaj P n)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zax b N t‖ ^ 2) ≤
      32*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have hm:=zbH (Ioc N (2*N)) (N:=2*N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n/(n:ℂ)) hT
  apply hm.trans
  calc
    _≤8*Real.exp 1*(T+(2*N:ℕ))*((2/(N:ℝ)) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (zhT P hP b hN hb)
        (by positivity)
    _=16*Real.exp 1*(T/(N:ℝ)+2) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
      push_cast
      field_simp; ring
    _ ≤ _:=by
      have hc:0≤(∑ p ∈ P,1/(p:ℝ)^2) +
          (∑ p ∈ P,1/(p:ℝ)^2)^2:=by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def zaZ (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ):ℂ:=
  (if zac P n=0 then 0 else F n) -
    ∑ p ∈ P,if p ∣ n then
      F n/((zac P (n/p)+1:ℕ):ℂ) else 0
theorem zib (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (F:ℕ → ℂ) (n:ℕ) :
    ‖zaZ P F n‖ ≤ ‖F n‖ * zaj P n:=by
  unfold zaZ
  rw [zif P hP F n,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P,if p^2 ∣ n then ‖F n‖ else 0:=by
      apply sum_le_sum
      intro p hp
      by_cases hpn:p ∣ n
      · simp only [hpn,ite_true,Nat.mul_div_cancel' hpn]
        have he:p ∣ n/p ↔ p^2 ∣ n:=by
          simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hpn:p ∣ n/p ↔ p*p ∣ n)
        simpa only [he] using zie P hp (F n) (m:=n/p)
      · have hs : ¬p^2 ∣ n:=by
          intro hn
          apply hpn
          exact dvd_trans (by simpa only [pow_two] using (dvd_mul_right p p)) hn
        simp only [hpn,hs,ite_false,sub_self,norm_zero,le_refl]
    _ = _:=by
      unfold zaj
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> simp
theorem zid (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (F:ℕ → ℂ) (hF:zad F)
    {n:ℕ} (hn:0 < n) :
    ‖zaZ P F n‖ ≤ zaj P n:=by
  apply (zib P hP F n).trans
  exact (mul_le_mul_of_nonneg_right (hF n hn) (zbZ P n)).trans_eq
    (one_mul _)
theorem zic (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (F:ℕ → ℂ) (hF:zad F)
    {N:ℕ} (hN:0 < N) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zax (zaZ P F) N t‖ ^ 2) ≤
      32*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  apply zhU P hP _ hN _ hT
  intro n hn
  exact zid P hP F hF (hN.trans (mem_Ioc.mp hn).1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def zbi (P:Finset ℕ) (F:ℕ → ℂ)
    (n:ℕ):ℂ:=F n*((∑ p ∈ P,zau P n p:ℝ):ℂ)
noncomputable def zaW (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (F:ℕ → ℂ) (t:ℝ):ℂ:=
  zaa (Ioc 0 (4*N))
    (fun n => F n*(zbc P L N n:ℂ)/(n:ℂ))
    (fun n => -Real.log (n:ℝ)) t
noncomputable def zbp (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (δ:ℝ) (F:ℕ → ℂ) (t:ℝ):ℂ:=
  zaa (zaC N δ)
    (fun n => F n*(zaV P L N n:ℂ)/(n:ℂ))
    (fun n => -Real.log (n:ℝ)) t
lemma zhs (b:ℕ → ℂ) (N:ℕ) (t:ℝ) :
    zax b N t =
      zaa (Ioc 0 (4*N))
        (fun n => (if N < n ∧ n≤2*N then b n else 0)/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
  unfold zax zaa
  calc
    _ = ∑ n ∈ Ioc N (2*N),
        ((if N < n ∧ n≤2*N then b n else 0)/(n:ℂ)) *
          Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
      apply sum_congr rfl
      intro n hn
      rw [if_pos (mem_Ioc.mp hn)]
    _ = _:=by
      apply sum_subset
      · intro n hn
        have hn':=mem_Ioc.mp hn
        exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro n _ hn
        simp only [mem_Ioc] at hn
        rw [if_neg hn,zero_div,zero_mul]
theorem zhc (P:Finset ℕ) (L:ℕ → ℝ)
    {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (F:ℕ → ℂ) (t:ℝ) :
    zax (zbi P F) N t -
        zaW P L N F t =
      zbp P L N δ F t:=by
  rw [zhs]
  unfold zaW zbp zaa
  rw [← sum_sub_distrib]
  calc
    _ = ∑ n ∈ Ioc 0 (4*N),
        (F n*(zaV P L N n:ℂ)/(n:ℂ)) *
          Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
      apply sum_congr rfl
      intro n _
      unfold zbi zaV
      by_cases hn:N < n ∧ n≤2*N
      · simp only [if_pos hn,Complex.ofReal_sub]
        ring
      · simp only [if_neg hn,Complex.ofReal_sub,Complex.ofReal_zero]
        ring
    _ = _:=by
      symm
      apply sum_subset
      · intro n hn
        obtain ⟨hn1,hn2⟩:=zbF hN hδ2 hn
        exact mem_Ioc.mpr ⟨by omega,hn2⟩
      · intro n _ hn
        dsimp only
        rw [zhe P L N n hδ hL hn,
          Complex.ofReal_zero,mul_zero,zero_div,zero_mul]
lemma zhb (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) (N:ℕ)
    (F:ℕ → ℂ) (hF:zad F) {n:ℕ} (hn:0 < n) :
    ‖F n*(zaV P L N n:ℂ)‖ ≤ 1:=by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul (hF n hn) (zha P hP L N n)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
theorem zhd (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (F:ℕ → ℂ) (hF:zad F) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zbp P L N δ F t‖ ^ 2) ≤
      96*Real.exp 1*(T/(N:ℝ)+1)*(δ - 1):=by
  apply zgZ
    (fun n => F n*(zaV P L N n:ℂ)) hN hδ hδ2 _ hT
  intro n hn
  exact zhb P hP L N F hF
    (hN.trans (zbF hN hδ2 hn).1)
lemma zio (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ) :
    (∑ p ∈ P,if p ∣ n then
      F n/((zac P (n/p)+1:ℕ):ℂ) else 0) =
      zbi P F n:=by
  unfold zbi
  rw [Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro p _
  unfold zau
  by_cases hp:p ∣ n
  · simp only [hp,ite_true,Complex.ofReal_div,Complex.ofReal_one,
      Complex.ofReal_natCast]
    ring
  · simp only [hp,ite_false,Complex.ofReal_zero,mul_zero]
noncomputable def zbh (P:Finset ℕ) (F:ℕ → ℂ)
    (n:ℕ):ℂ:=if zac P n=0 then 0 else F n
lemma zik (P:Finset ℕ) (F:ℕ → ℂ) (n:ℕ) :
    zbh P F n =
      zaZ P F n+zbi P F n:=by
  unfold zbh zaZ
  rw [zio]
  ring
lemma zhr (a b:ℕ → ℂ) (N:ℕ) (t:ℝ) :
    zax (fun n => a n+b n) N t =
      zax a N t+zax b N t:=by
  unfold zax zaa
  simp only [add_div,add_mul,sum_add_distrib]
theorem zhf (P:Finset ℕ) (L:ℕ → ℝ)
    {N:ℕ} (hN:0 < N) {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (F:ℕ → ℂ) (t:ℝ) :
    zax (zbh P F) N t -
        zaW P L N F t =
      zax (zaZ P F) N t +
        zbp P L N δ F t:=by
  have hs:zbh P F =
      fun n => zaZ P F n+zbi P F n:=
    funext (zik P F)
  rw [hs,zhr]
  rw [← zhc P L hN hδ hδ2 hL F t]
  ring
theorem zhg (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (F:ℕ → ℂ) (hF:zad F) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zax (zbh P F) N t -
      zaW P L N F t‖ ^ 2) ≤
      192*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2) +
          (∑ p ∈ P,1/(p:ℝ)^2)^2+(δ - 1)):=by
  let A:=zax (zaZ P F) N
  let B:=zbp P L N δ F
  have hA:Continuous A:=zaX _ _ _
  have hB:Continuous B:=zaX _ _ _
  have ha:IntervalIntegrable (fun t => ‖A t‖ ^ 2) volume (-T) T:=
    (hA.norm.pow 2).intervalIntegrable _ _
  have hb:IntervalIntegrable (fun t => ‖B t‖ ^ 2) volume (-T) T:=
    (hB.norm.pow 2).intervalIntegrable _ _
  have hab:IntervalIntegrable (fun t => ‖A t+B t‖ ^ 2) volume (-T) T:=
    ((hA.add hB).norm.pow 2).intervalIntegrable _ _
  have hmajor:(∫ t in -T..T,‖A t+B t‖ ^ 2) ≤
      2*(∫ t in -T..T,‖A t‖ ^ 2)+2*(∫ t in -T..T,‖B t‖ ^ 2):=by
    calc
      _ ≤ ∫ t in -T..T,(2 * ‖A t‖ ^ 2+2 * ‖B t‖ ^ 2):=by
        apply intervalIntegral.integral_mono_on (by linarith : -T≤T) hab
          ((ha.const_mul 2).add (hb.const_mul 2))
        intro t _
        have hh:=norm_add_le (A t) (B t)
        nlinarith [sq_nonneg (‖A t‖ - ‖B t‖),norm_nonneg (A t+B t),
          norm_nonneg (A t),norm_nonneg (B t)]
      _ = _:=by
        rw [intervalIntegral.integral_add (ha.const_mul 2) (hb.const_mul 2),
          intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp_rw [zhf P L hN hδ hδ2 hL F]
  change (∫ t in -T..T,‖A t+B t‖ ^ 2) ≤ _
  apply hmajor.trans
  have hma:=zic P hP F hF hN hT
  have hmb:=zhd P hP L hN hδ hδ2 F hF hT
  change (∫ t in -T..T,‖A t‖ ^ 2) ≤ _ at hma
  change (∫ t in -T..T,‖B t‖ ^ 2) ≤ _ at hmb
  have hc:0≤Real.exp 1*(T/(N:ℝ)+1):=by positivity
  have hs:0≤(∑ p ∈ P,1/(p:ℝ)^2) +
      (∑ p ∈ P,1/(p:ℝ)^2)^2:=by positivity
  nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def zal (F:ℕ → ℂ) (n:ℕ) (t:ℝ):ℂ:=
  F n/(n:ℂ)*Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)
noncomputable def zaf (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) (a t:ℝ):ℂ:=
  ∑ m ∈ Icc 1 (4*N),
    if (N:ℝ) < a*m ∧ a*m≤2*N then
      zal F m t/((zac P m+1:ℕ):ℂ)
    else 0
lemma zho (F A B:ℕ → ℂ)
    {p m:ℕ} (hp:0 < p) (hm:0 < m)
    (hF:F (p*m)=A p*B m) (t:ℝ) :
    zal F (p*m) t =
      zal A p t*zal B m t:=by
  have hpR:(0:ℝ) < p:=by exact_mod_cast hp
  have hmR:(0:ℝ) < m:=by exact_mod_cast hm
  have he:Complex.exp (((-Real.log ((p*m:ℕ):ℝ))*t:ℝ)*Complex.I) =
      Complex.exp (((-Real.log (p:ℝ))*t:ℝ)*Complex.I) *
        Complex.exp (((-Real.log (m:ℝ))*t:ℝ)*Complex.I):=by
    rw [Nat.cast_mul,Real.log_mul hpR.ne' hmR.ne',neg_add,add_mul,
      Complex.ofReal_add,add_mul,Complex.exp_add]
  unfold zal
  rw [hF,Nat.cast_mul,he]
  ring
lemma zhh (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (F:ℕ → ℂ) (t:ℝ) :
    zaW P L N F t =
      ∑ p ∈ P,∑ n ∈ Icc 1 (4*N),
        if p ∣ n then
          if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N then
            zal F n t /
              ((zac P (n/p)+1:ℕ):ℂ)
          else 0
        else 0:=by
  unfold zaW zaa zbc
  simp only [Complex.ofReal_sum,mul_sum,sum_div,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [show Ioc 0 (4*N)=Icc 1 (4*N) by ext n; simp only [mem_Ioc,mem_Icc]; omega]
  apply sum_congr rfl
  intro n _
  unfold zau zal
  by_cases hp:p ∣ n
  · by_cases hw:(N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N
    · simp only [if_pos hp,if_pos hw,Complex.ofReal_mul,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
      ring
    · simp only [if_pos hp,if_neg hw,mul_zero,Complex.ofReal_zero,
        zero_mul,zero_div]
  · simp only [if_neg hp,zero_mul,Complex.ofReal_zero,mul_zero,zero_div]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
def zay (P:Finset ℕ) (n:ℕ):Prop:=∀ p ∈ P,¬ p ∣ n
def zaI {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ) (n:ℕ):Prop:=
  ∀ j ∈ J,∃ p ∈ P j,p ∣ n
theorem zgV {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime) {d:ℕ}
    (hd:zay (J.biUnion P) d) (n:ℕ) :
    zaI J P (d*n) ↔ zaI J P n:=by
  constructor
  · intro h j hj
    obtain ⟨p,hp,hpdn⟩:=h j hj
    refine ⟨p,hp,?_⟩
    exact ((hP j hj p hp).dvd_mul.mp hpdn).resolve_left
      (hd p (mem_biUnion.mpr ⟨j,hj,hp⟩))
  · intro h j hj
    obtain ⟨p,hp,hpn⟩:=h j hj
    exact ⟨p,hp,dvd_mul_of_dvd_right hpn d⟩
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical BigOperators
lemma zgU {ι:Type*} {J:Finset ι} {P:ι → Finset ℕ}
    {j:ι} (hj:j ∈ J) {n:ℕ} (hn:zaI J P n) :
    0 < zac (P j) n:=by
  obtain ⟨p,hp,hpn⟩:=hn j hj
  exact zby hp hpn
lemma zgW {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    {p:ℕ} (hp:p ∈ P j) (m:ℕ) :
    zaI J P (p*m) ↔ zaI (J.erase j) P m:=by
  have hnot (i:ι) (hi:i ∈ J.erase j):p ∉ P i:=by
    intro hpi
    exact Finset.disjoint_left.mp (hdis (mem_erase.mp hi).2 hj (mem_erase.mp hi).1)
      hpi hp
  have hd:zay ((J.erase j).biUnion P) p:=by
    intro q hq hqp
    obtain ⟨i,hi,hqi⟩:=mem_biUnion.mp hq
    have he:q=p:=(Nat.prime_dvd_prime_iff_eq
      (hP i (mem_erase.mp hi).2 q hqi) (hP j hj p hp)).mp hqp
    exact hnot i hi (he ▸ hqi)
  have hmul:=zgV (J.erase j) P
    (fun i hi => hP i (mem_erase.mp hi).2) hd m
  constructor
  · intro h
    apply hmul.mp
    exact fun i hi => h i (mem_erase.mp hi).2
  · intro h i hi
    by_cases hij:i=j
    · subst i
      exact ⟨p,hp,dvd_mul_right p m⟩
    · exact hmul.mpr h i (mem_erase.mpr ⟨hij,hi⟩)
lemma zgX {ι:Type*} (J:Finset ι) (P:ι → Finset ℕ)
    {j:ι} (hj:j ∈ J) (F:ℕ → ℂ) (n:ℕ) :
    (if zac (P j) n=0 then 0 else
      if zaI J P n then F n else 0) =
      if zaI J P n then F n else 0:=by
  by_cases ht:zaI J P n
  · have hpos:=zgU hj ht
    simp only [ht,ite_true,ne_of_gt hpos,ite_false]
  · simp only [ht,ite_false,ite_self]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def zat {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) (F:ℕ → ℂ) (n:ℕ):ℂ:=
  if zaI J P n then F n else 0
lemma zcc {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) (F:ℕ → ℂ) (hF:zad F) :
    zad (zat J P F):=by
  intro n hn
  unfold zat
  split_ifs
  · exact hF n hn
  · simp
lemma zgT {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) {j:ι} (hj:j ∈ J) (F:ℕ → ℂ) :
    zbh (P j) (zat J P F) =
      zat J P F:=by
  funext n
  exact zgX J P hj F n
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma zgS {ι:Type*} (J:Finset ι)
    (P:ι → Finset ℕ) (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    (F:ℕ → ℂ) (hF:zbd F)
    {p:ℕ} (hp:p ∈ P j) {m:ℕ} (hm:0 < m) (hpm : ¬p ∣ m) :
    zat J P F (p*m) =
      F p*zat (J.erase j) P F m:=by
  unfold zat
  rw [zgW J P hP hdis hj hp]
  split_ifs
  · exact hF p m (hP j hj p hp).pos hm ((hP j hj p hp).coprime_iff_not_dvd.mpr hpm)
  · simp
noncomputable def zbs (P:Finset ℕ)
    (active:ℕ → ℕ → Prop) (C A B:ℕ → ℂ) (n:ℕ):ℂ:=
  ∑ p ∈ P,if p ∣ n ∧ active p n then
    (C n - A p*B (n/p))/((zac P (n/p)+1:ℕ):ℂ)
  else 0
theorem zhO (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (active:ℕ → ℕ → Prop) (C A B:ℕ → ℂ)
    (hC:zad C) (hA:zad A) (hB:zad B)
    (hproduct : ∀ p ∈ P,∀ m,0 < m → ¬p ∣ m → C (p*m)=A p*B m)
    {n:ℕ} (hn:0 < n) :
    ‖zbs P active C A B n‖ ≤ 2*zaj P n:=by
  unfold zbs
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ p ∈ P,if p^2 ∣ n then (2:ℝ) else 0:=by
      apply sum_le_sum
      intro p hp
      by_cases hgate:p ∣ n ∧ active p n
      · rw [if_pos hgate]
        have hm:0 < n/p:=Nat.div_pos (Nat.le_of_dvd hn hgate.1) (hP p hp).pos
        by_cases hsquare:p^2 ∣ n
        · rw [if_pos hsquare,norm_div,Complex.norm_natCast]
          have hc : ‖C n - A p*B (n/p)‖ ≤ 2:=by
            apply (norm_sub_le _ _).trans
            rw [norm_mul]
            have hab:=mul_le_mul (hA p (hP p hp).pos) (hB (n/p) hm)
              (norm_nonneg _) zero_le_one
            nlinarith [hC n hn]
          calc
            _≤2/((zac P (n/p)+1:ℕ):ℝ):=
              div_le_div_of_nonneg_right hc (by positivity)
            _≤2:=div_le_self (by norm_num) (by norm_num)
        · have hnot : ¬p ∣ n/p:=by
            intro hd
            apply hsquare
            simpa only [pow_two] using (Nat.dvd_div_iff_mul_dvd hgate.1).mp hd
          have he:C n=A p*B (n/p):=by
            calc
              C n=C (p*(n/p)):=congrArg C (Nat.mul_div_cancel' hgate.1).symm
              _ = _:=hproduct p hp (n/p) hm hnot
          rw [he,sub_self,zero_div,norm_zero,if_neg hsquare]
      · rw [if_neg hgate,norm_zero]
        split_ifs <;> norm_num
    _ = _:=by
      unfold zaj
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      split_ifs <;> norm_num
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
theorem zhR (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (4*N),‖b n‖ ≤ 2*zaj P n) :
    (∑ n ∈ Ioc N (4*N),‖b n/(n:ℂ)‖ ^ 2) ≤
      (16/(N:ℝ))*((∑ p ∈ P,1/(p:ℝ)^2) +
        (∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ Ioc N (4*N),((2*zaj P n)/(N:ℝ))^2:=by
      apply sum_le_sum
      intro n hn
      rw [norm_div,Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div₀ (mul_nonneg (by norm_num) (zbZ P n))
        (hb n hn) hNr
        (by exact_mod_cast (mem_Ioc.mp hn).1.le)
    _=(4*(N:ℝ)⁻¹^2) * ∑ n ∈ Ioc N (4*N),(zaj P n)^2:=by
      have he (n:ℕ):((2*zaj P n)/(N:ℝ))^2 =
          (4*(N:ℝ)⁻¹^2)*(zaj P n)^2:=by ring
      simp_rw [he]
      rw [← mul_sum]
    _≤(4*(N:ℝ)⁻¹^2) * ∑ n ∈ Icc 1 (4*N),(zaj P n)^2:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩
      · exact fun _ _ _ => sq_nonneg _
    _≤(4*(N:ℝ)⁻¹^2)*((4*N:ℕ) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (zdd P hP (4*N))
        (by positivity)
    _ = _:=by
      push_cast
      field_simp
      ring
theorem zhS (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (b:ℕ → ℂ) {N:ℕ} (hN:0 < N)
    (hb : ∀ n ∈ Ioc N (4*N),‖b n‖ ≤ 2*zaj P n)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zaa (Ioc N (4*N))
      (fun n => b n/(n:ℂ)) (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  have hNr:(0:ℝ) < N:=by exact_mod_cast hN
  have hm:=zbH (Ioc N (4*N)) (N:=4*N)
    (by intro n hn; exact mem_Ioc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,
      (mem_Ioc.mp hn).2⟩) (fun n => b n/(n:ℂ)) hT
  apply hm.trans
  calc
    _≤8*Real.exp 1*(T+(4*N:ℕ))*((16/(N:ℝ)) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2)):=
      mul_le_mul_of_nonneg_left (zhR P hP b hN hb)
        (by positivity)
    _=128*Real.exp 1*(T/(N:ℝ)+4) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
      push_cast
      field_simp
      ring
    _ ≤ _:=by
      have hc:0≤(∑ p ∈ P,1/(p:ℝ)^2) +
          (∑ p ∈ P,1/(p:ℝ)^2)^2:=by positivity
      nlinarith [mul_nonneg (Real.exp_pos 1).le hc,
        mul_nonneg (div_nonneg hT.le hNr.le) (mul_nonneg (Real.exp_pos 1).le hc)]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma zhF (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) {δ:ℝ} (hδ:1 ≤ δ)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (hδ2:δ≤2) {p:ℕ} (hp:p ∈ P) (hp0:0 < p)
    (A B:ℕ → ℂ) (t:ℝ) :
    zal A p t*zaf P B N (L p) t =
      ∑ n ∈ Icc 1 (4*N),if p ∣ n then
        if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N then
          ((A p*B (n/p))/(n:ℂ) *
            Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)) /
              ((zac P (n/p)+1:ℕ):ℂ)
        else 0
      else 0:=by
  let F:ℕ → ℂ:=fun n => A p*B (n/p)
  let G:ℕ → ℂ:=fun n =>
    if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N then
      zal F n t/((zac P (n/p)+1:ℕ):ℂ)
    else 0
  have he:=zco G p (4*N) hp0
  simp only [zbL,zbI,ite_mul,one_mul,zero_mul] at he
  change _ = ∑ n ∈ Icc 1 (4*N),if p ∣ n then G n else 0
  rw [he]
  have hrange:Icc 1 (4*N/p) ⊆ Icc 1 (4*N):=by
    intro m hm
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩
  have hf (m:ℕ):F (p*m)=A p*B m:=by
    dsimp [F]
    rw [Nat.mul_div_cancel_left m hp0]
  have hexpand:(∑ m ∈ Icc 1 (4*N/p),G (p*m)) =
      ∑ m ∈ Icc 1 (4*N),G (p*m):=by
    apply sum_subset hrange
    intro m hm hout
    dsimp only [G]
    rw [Nat.mul_div_cancel_left m hp0]
    apply if_neg
    intro hw
    have hpm:=(zcR hδ (show (0:ℝ) ≤ m by positivity)
      (hL p hp).1 (hL p hp).2 rfl hw).2
    have hmul:(p:ℝ)*m≤(4*N:ℕ):=by
      have hN0:(0:ℝ)≤N:=Nat.cast_nonneg N
      push_cast
      nlinarith
    have hnat:p*m≤4*N:=by exact_mod_cast hmul
    exact hout (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
      (Nat.le_div_iff_mul_le hp0).mpr (by simpa only [Nat.mul_comm] using hnat)⟩)
  rw [hexpand]
  unfold zaf
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  dsimp only [G]
  rw [Nat.mul_div_cancel_left m hp0]
  by_cases hw:(N:ℝ) < L p*m ∧ L p*m≤2*N
  · rw [if_pos hw,if_pos hw,
      zho F A B hp0 (mem_Icc.mp hm).1 (hf m)]
    ring
  · simp only [if_neg hw,mul_zero]
noncomputable def zbr (P:Finset ℕ) (L:ℕ → ℝ)
    (N:ℕ) (C A B:ℕ → ℂ):ℕ → ℂ:=
  zbs P
    (fun p n => (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N)
    C A B
lemma zhG (P:Finset ℕ) (L:ℕ → ℝ)
    (hL : ∀ p ∈ P,L p≤p) (N:ℕ) (C A B:ℕ → ℂ)
    {n:ℕ} (hn:n≤N):zbr P L N C A B n=0:=by
  unfold zbr zbs
  apply sum_eq_zero
  intro p hp
  apply if_neg
  rintro ⟨hd,hlo,_⟩
  have hprod:L p*(n/p:ℕ)≤(n:ℝ):=by
    have hh:=mul_le_mul_of_nonneg_right (hL p hp) (show (0:ℝ)≤(n/p:ℕ) by positivity)
    simpa only [← Nat.cast_mul,Nat.mul_div_cancel' hd] using hh
  have hnR:(n:ℝ)≤N:=by exact_mod_cast hn
  linarith
theorem zhv (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) (N:ℕ)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (C A B:ℕ → ℂ) (t:ℝ) :
    zaW P L N C t -
      (∑ p ∈ P,zal A p t*zaf P B N (L p) t) =
      zaa (Ioc N (4*N))
        (fun n => zbr P L N C A B n/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
  have hex:(∑ p ∈ P,zal A p t*zaf P B N (L p) t) =
      ∑ p ∈ P,∑ n ∈ Icc 1 (4*N),if p ∣ n then
        if (N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N then
          ((A p*B (n/p))/(n:ℂ) *
            Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I)) /
              ((zac P (n/p)+1:ℕ):ℂ)
        else 0
      else 0:=by
    apply sum_congr rfl
    intro p hp
    exact zhF P L N hδ hL hδ2 hp (hP p hp).pos A B t
  rw [zhh,hex,← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  rw [sum_comm]
  unfold zaa
  calc
    _ = ∑ n ∈ Icc 1 (4*N),
        (zbr P L N C A B n/(n:ℂ)) *
          Complex.exp (((-Real.log (n:ℝ))*t:ℝ)*Complex.I):=by
      apply sum_congr rfl
      intro n _
      unfold zbr zbs
      rw [sum_div,sum_mul]
      apply sum_congr rfl
      intro p _
      by_cases hd:p ∣ n
      · by_cases hw:(N:ℝ) < L p*(n/p:ℕ) ∧ L p*(n/p:ℕ)≤2*N
        · simp only [hd,hw,ite_true,and_self,zal]
          ring
        · simp only [hd,hw,ite_true,ite_false,and_false,sub_self,zero_div,zero_mul]
      · simp only [hd,false_and,ite_false,sub_self,zero_div,zero_mul]
    _ = _:=by
      symm
      apply sum_subset
      · intro n hn
        exact mem_Icc.mpr ⟨by have:=(mem_Ioc.mp hn).1; omega,(mem_Ioc.mp hn).2⟩
      · intro n hn hnot
        have hnN:n≤N:=by
          by_contra h
          exact hnot (mem_Ioc.mpr ⟨by omega,(mem_Icc.mp hn).2⟩)
        dsimp only
        rw [zhG P L (fun p hp => (hL p hp).1) N C A B hnN]
        simp
theorem zhw (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime) (L:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P,L p≤p ∧ (p:ℝ) ≤ δ*L p)
    (C A B:ℕ → ℂ) (hC:zad C) (hA:zad A) (hB:zad B)
    (hproduct : ∀ p ∈ P,∀ m,0 < m → ¬p ∣ m → C (p*m)=A p*B m)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zaW P L N C t -
      (∑ p ∈ P,zal A p t*zaf P B N (L p) t)‖ ^ 2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2):=by
  simp_rw [zhv P hP L N hδ hδ2 hL C A B]
  apply zhS P hP _ hN _ hT
  intro n hn
  exact zhO P hP _ C A B hC hA hB hproduct
    (hN.trans (mem_Ioc.mp hn).1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
lemma zhX {r:ℕ} (v w:Fin r → ℕ)
    (hv : ∀ i,(v i).Prime) (hw : ∀ i,(w i).Prime)
    (hprod:(∏ i,v i) = ∏ i,w i):List.Perm (List.ofFn v) (List.ofFn w):=by
  have hpv:=Nat.primeFactorsList_unique (List.prod_ofFn (f:=v)) (by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hv i)
  have hpw:=Nat.primeFactorsList_unique (List.prod_ofFn (f:=w)) (by
    intro p hp
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hp
    exact hw i)
  rw [hprod] at hpv
  exact hpv.trans hpw.symm
lemma zhY {r:ℕ} (v w:Fin r → ℕ)
    (hv : ∀ i,(v i).Prime) (hw : ∀ i,(w i).Prime)
    (hprod:(∏ i,v i) = ∏ i,w i) :
    v ∘ Tuple.sort v=w ∘ Tuple.sort w:=by
  have hp:=((Tuple.sort v).ofFn_comp_perm v).trans
    ((zhX v w hv hw hprod).trans ((Tuple.sort w).ofFn_comp_perm w).symm)
  exact List.ofFn_injective (hp.eq_of_pairwise'
    (Tuple.monotone_sort v).sortedLE_ofFn.pairwise
    (Tuple.monotone_sort w).sortedLE_ofFn.pairwise)
theorem zhP {r:ℕ} (S:Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S,∀ i,(v i).Prime) (n:ℕ) :
    (S.filter (fun v => (∏ i,v i)=n)).card≤r.factorial:=by
  let T:=S.filter (fun v => (∏ i,v i)=n)
  have hcard:T.card≤(univ:Finset (Equiv.Perm (Fin r))).card:=by
    apply card_le_card_of_injOn Tuple.sort (fun _ _ => mem_univ _)
    intro v hv w hw he
    have hv':=mem_filter.mp hv
    have hw':=mem_filter.mp hw
    have hs:=zhY v w (hS v hv'.1) (hS w hw'.1)
      (hv'.2.trans hw'.2.symm)
    funext i
    have hi:=congrFun hs ((Tuple.sort v).symm i)
    rw [← he] at hi
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using hi
  simpa only [card_univ,Fintype.card_perm,Fintype.card_fin] using hcard
lemma zcY {α:Type*} (S:Finset α) (a:α → ℂ) :
    ‖∑ i ∈ S,a i‖ ^ 2≤(S.card:ℝ) * ∑ i ∈ S,‖a i‖ ^ 2:=by
  calc
    _≤(∑ i ∈ S,‖a i‖)^2:=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _:=by
      simpa using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖a i‖)
theorem zhN {r:ℕ} (S:Finset (Fin r → ℕ))
    (hS : ∀ v ∈ S,∀ i,(v i).Prime) (a:(Fin r → ℕ) → ℂ) (n:ℕ) :
    ‖∑ v ∈ S.filter (fun v => (∏ i,v i)=n),a v‖ ^ 2 ≤
      (r.factorial:ℝ) * ∑ v ∈ S.filter (fun v => (∏ i,v i)=n),‖a v‖ ^ 2:=by
  apply (zcY _ a).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  exact_mod_cast zhP S hS n
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma zbG {F:ℝ → ℂ} (hF:Continuous F)
    {T:ℝ} (hT:0≤T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    IntegrableOn (fun t => ‖F t‖ ^ 2) E:=by
  have hi:IntegrableOn (fun t => ‖F t‖ ^ 2) (Set.Ioc (-T) T):=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
      ((hF.norm.pow 2).intervalIntegrable _ _)
  exact hi.mono_set hE
lemma zii {F:ℝ → ℂ} (hF:Continuous F)
    {T:ℝ} (hT:0≤T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖F t‖ ^ 2) ≤ ∫ t in -T..T,‖F t‖ ^ 2:=by
  rw [intervalIntegral.integral_of_le (by linarith : -T≤T)]
  exact setIntegral_mono_set
    (zbG hF hT (Set.Subset.refl _))
    (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
    (Filter.Eventually.of_forall hE)
theorem zce (F G:ℝ → ℂ)
    (hF:Continuous F) (hG:Continuous G)
    {T:ℝ} (hT:0≤T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖F t‖ ^ 2) ≤
      2*(∫ t in -T..T,‖F t - G t‖ ^ 2)+2*(∫ t in E,‖G t‖ ^ 2):=by
  have hiG:=zbG hG hT hE
  have hiD:IntegrableOn (fun t => ‖F t - G t‖ ^ 2) E:=
    zbG (hF.sub hG) hT hE
  calc
    _ ≤ ∫ t in E,(2 * ‖F t - G t‖ ^ 2+2 * ‖G t‖ ^ 2):=by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((hiD.const_mul 2).add (hiG.const_mul 2))
      intro t _
      change ‖F t‖ ^ 2≤2 * ‖F t - G t‖ ^ 2+2 * ‖G t‖ ^ 2
      have ht:=norm_add_le (F t - G t) (G t)
      rw [sub_add_cancel] at ht
      nlinarith [sq_nonneg (‖F t - G t‖ - ‖G t‖),norm_nonneg (F t),
        norm_nonneg (F t - G t),norm_nonneg (G t)]
    _=2*(∫ t in E,‖F t - G t‖ ^ 2)+2*(∫ t in E,‖G t‖ ^ 2):=by
      rw [integral_add (hiD.const_mul 2) (hiG.const_mul 2),
        integral_const_mul,integral_const_mul]
    _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left
      (zii (hF.sub hG) hT hE) (by norm_num)) le_rfl
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma zbX (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) (a:ℝ):Continuous (zaf P F N a):=by
  unfold zaf
  apply continuous_finsetSum
  intro m _
  by_cases hw:(N:ℝ) < a*m ∧ a*m≤2*N
  · simp only [if_pos hw]
    unfold zal
    fun_prop
  · simp only [if_neg hw]
    exact continuous_const
lemma zhu {κ:Type*} [DecidableEq κ]
    (K:Finset κ) (P:Finset ℕ) (bin:ℕ → κ)
    (hbin : ∀ p ∈ P,bin p ∈ K) (lower:κ → ℝ) (N:ℕ)
    (A B:ℕ → ℂ) (t:ℝ) :
    (∑ p ∈ P,zal A p t*zaf P B N (lower (bin p)) t) =
      ∑ k ∈ K,
        zaa (P.filter (fun p => bin p=k))
          (fun p => A p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t *
        zaf P B N (lower k) t:=by
  rw [← sum_fiberwise_of_maps_to hbin]
  apply sum_congr rfl
  intro k _
  unfold zaa
  rw [sum_mul]
  apply sum_congr rfl
  intro p hp
  have hbp:=(mem_filter.mp hp).2
  simp only [zal,hbp]
theorem zil {ι:Type*}
    (J:Finset ι) (P:ι → Finset ℕ)
    (hP : ∀ j ∈ J,∀ p ∈ P j,p.Prime)
    (hdis:Set.PairwiseDisjoint (J:Set ι) P) {j:ι} (hj:j ∈ J)
    (lower:ℕ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P j,lower p≤p ∧ (p:ℝ) ≤ δ*lower p)
    (F:ℕ → ℂ) (hF:zbd F) (hFb:zad F)
    {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,
      ‖zax (zat J P F) N t -
        ∑ p ∈ P j,zal F p t *
          zaf (P j) (zat (J.erase j) P F) N (lower p) t‖ ^ 2) ≤
      1408*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P j,1/(p:ℝ)^2) +
          (∑ p ∈ P j,1/(p:ℝ)^2)^2+(δ - 1)):=by
  let C:=zat J P F
  let B:=zat (J.erase j) P F
  let D:=zax C N
  let G:=zaW (P j) lower N C
  let H:ℝ → ℂ:=fun t => ∑ p ∈ P j,zal F p t *
    zaf (P j) B N (lower p) t
  have hD:Continuous D:=zaX _ _ _
  have hG:Continuous G:=zaX _ _ _
  have hR (p:ℕ):Continuous (fun t => zaf (P j) B N (lower p) t):=
    zbX (P j) B N (lower p)
  have hH:Continuous H:=by
    apply continuous_finsetSum
    intro p _
    apply Continuous.mul _ (hR p)
    unfold zal
    fun_prop
  have hboundary:=zhg (P j) (hP j hj) lower
    hN hδ hδ2 hL C (zcc J P F hFb) hT
  rw [zgT J P hj F] at hboundary
  change (∫ t in -T..T,‖D t - G t‖ ^ 2) ≤ _ at hboundary
  have hproduct:=zhw (P j) (hP j hj) lower hN hδ hδ2 hL
    C F B (zcc J P F hFb) hFb
    (zcc (J.erase j) P F hFb)
    (fun p hp m hm hpm => zgS J P hP hdis hj F hF hp hm hpm)
    hT
  change (∫ t in -T..T,‖G t - H t‖ ^ 2) ≤ _ at hproduct
  have hproduct' : (∫ t in -T..T,‖G t - H t‖ ^ 2) ≤
      512*Real.exp 1*(T/(N:ℝ)+1) *
        ((∑ p ∈ P j,1/(p:ℝ)^2) +
          (∑ p ∈ P j,1/(p:ℝ)^2)^2+(δ - 1)):=by
    apply hproduct.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_add_of_nonneg_right (by linarith)
  have hs:=zce (fun t => D t - H t) (fun t => G t - H t)
    (hD.sub hH) (hG.sub hH) hT.le (Set.Subset.refl (Set.Ioc (-T) T))
  have he (t:ℝ):(D t - H t) - (G t - H t)=D t - G t:=by ring
  simp only [he,← intervalIntegral.integral_of_le (show -T≤T by linarith)] at hs
  apply hs.trans
  have hh:=add_le_add
    (mul_le_mul_of_nonneg_left hboundary (by norm_num:(0:ℝ)≤2))
    (mul_le_mul_of_nonneg_left hproduct' (by norm_num:(0:ℝ)≤2))
  exact hh.trans_eq (by ring)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def zbM (y:ℝ):Finset ℕ:=(Iic ⌊y⌋₊).filter Nat.Prime
lemma zjf (y:ℝ) (p:ℕ) (hp:p ∈ zbM y) :
    Nat.Prime p:=(mem_filter.mp hp).2
lemma zje (y:ℝ) (hy:0≤y) (p:ℕ)
    (hp:p ∈ zbM y):(p:ℝ)≤y:=by
  exact (Nat.le_floor_iff hy).mp (mem_Iic.mp (mem_filter.mp hp).1)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def zaY (P Q:ℝ):Finset ℕ:=
  zbM Q \ zbM P
lemma zbD {P Q:ℝ} {p:ℕ} (hp:p ∈ zaY P Q):p.Prime:=
  zjf Q p (Finset.mem_sdiff.mp hp).1
lemma zcO {P Q:ℝ} (hP:0≤P) (hQ:0≤Q)
    {p:ℕ} (hp:p ∈ zaY P Q):P < p ∧ (p:ℝ)≤Q:=by
  have hpQ:=(Finset.mem_sdiff.mp hp).1
  have hpP:=(Finset.mem_sdiff.mp hp).2
  refine ⟨?_,zje Q hQ p hpQ⟩
  by_contra hnot
  have hple:(p:ℝ)≤P:=le_of_not_gt hnot
  exact hpP (mem_filter.mpr ⟨mem_Iic.mpr ((Nat.le_floor_iff hP).mpr hple),
    zbD hp⟩)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical ComplexConjugate
lemma zhn (N:ℕ) {a:ℝ} (ha:1≤a) :
    ((Icc 1 (4*N)).filter (fun m:ℕ => (N:ℝ) < a*(m:ℝ) ∧ a*(m:ℝ)≤2*N)) =
      Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊:=by
  have ha0:0 < a:=by linarith
  have hN0:(0:ℝ)≤N:=Nat.cast_nonneg N
  have hfloor : ⌊(2*N:ℝ)/a⌋₊ ≤ 4*N:=by
    apply Nat.floor_le_of_le
    have hdiv:(2*N:ℝ)/a≤2*N:=div_le_self (by positivity) ha
    push_cast
    linarith
  ext m
  constructor
  · intro hm
    obtain ⟨hm,hlo,hhi⟩:=mem_filter.mp hm
    apply mem_Ioc.mpr
    constructor
    · apply (Nat.floor_lt (div_nonneg hN0 ha0.le)).mpr
      apply (div_lt_iff₀ ha0).mpr
      simpa only [mul_comm] using hlo
    · apply Nat.le_floor
      apply (le_div_iff₀ ha0).mpr
      simpa only [mul_comm] using hhi
  · intro hm
    obtain ⟨hlo,hhi⟩:=mem_Ioc.mp hm
    have hloR:=(Nat.floor_lt (div_nonneg hN0 ha0.le)).mp hlo
    have hhiR:(m:ℝ)≤(2*N:ℝ)/a:=
      (Nat.le_floor_iff (by positivity)).mp hhi
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by omega,hhi.trans hfloor⟩,?_⟩
    constructor
    · simpa only [mul_comm] using (div_lt_iff₀ ha0).mp hloR
    · simpa only [mul_comm] using (le_div_iff₀ ha0).mp hhiR
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma zhm (P:Finset ℕ) (F:ℕ → ℂ)
    (N:ℕ) {a:ℝ} (ha:1≤a) (t:ℝ) :
    zaf P F N a t =
      zaa (Ioc ⌊(N:ℝ)/a⌋₊ ⌊(2*N:ℝ)/a⌋₊)
        (fun n => (F n/((zac P n+1:ℕ):ℂ))/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
  unfold zaf
  rw [← sum_filter,zhn N ha]
  unfold zaa
  apply sum_congr rfl
  intro n _
  unfold zal
  ring
lemma zih (P:Finset ℕ) (F:ℕ → ℂ)
    (hF:zad F) :
    zad (fun n => F n/((zac P n+1:ℕ):ℂ)):=by
  intro n hn
  rw [norm_div,Complex.norm_natCast]
  apply (div_le_one (by positivity:(0:ℝ) < (zac P n+1:ℕ))).mpr
  exact (hF n hn).trans (by norm_num)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped BigOperators Classical
noncomputable def zbE (P:Finset ℕ) (a:ℕ → ℂ)
    (r n:ℕ):ℂ:=
  ∑ v ∈ (Fintype.piFinset fun _:Fin r => P).filter
    (fun v => (∏ i,v i)=n),∏ i,a (v i)
lemma zde (P:Finset ℕ) (N r:ℕ)
    (hP : ∀ p ∈ P,p.Prime) (hN : ∀ p ∈ P,p≤N)
    (v:Fin r → ℕ) (hv:v ∈ Fintype.piFinset fun _:Fin r => P) :
    (∏ i,v i) ∈ Ioc 0 (N^r):=by
  have hm : ∀ i,v i ∈ P:=Fintype.mem_piFinset.mp hv
  refine mem_Ioc.mpr ⟨prod_pos fun i _ => (hP _ (hm i)).pos,?_⟩
  calc
    _ ≤ ∏ _i:Fin r,N:=Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i _ => hN _ (hm i)
    _ = _:=by simp
theorem zhM (P:Finset ℕ) (a:ℕ → ℂ)
    (N r:ℕ) (hP : ∀ p ∈ P,p.Prime) (hN : ∀ p ∈ P,p≤N) :
    (∑ n ∈ Ioc 0 (N^r),‖zbE P a r n‖ ^ 2) ≤
      (r.factorial:ℝ)*(∑ p ∈ P,‖a p‖ ^ 2)^r:=by
  let S:=Fintype.piFinset fun _:Fin r => P
  have hs : ∀ v ∈ S,∀ i,(v i).Prime:=by
    intro v hv i
    exact hP _ (Fintype.mem_piFinset.mp hv i)
  calc
    _ ≤ ∑ n ∈ Ioc 0 (N^r),(r.factorial:ℝ) *
        ∑ v ∈ S.filter (fun v => (∏ i,v i)=n),‖∏ i,a (v i)‖ ^ 2:=by
      apply sum_le_sum
      intro n _
      exact zhN S hs (fun v => ∏ i,a (v i)) n
    _=(r.factorial:ℝ) * ∑ v ∈ S,‖∏ i,a (v i)‖ ^ 2:=by
      rw [← mul_sum]
      congr 1
      exact sum_fiberwise_of_maps_to (fun v hv => zde P N r hP hN v hv) _
    _ = _:=by
      congr 1
      simp only [norm_prod,← prod_pow]
      exact (sum_pow' P (fun p => ‖a p‖ ^ 2) r).symm
lemma zhW {r:ℕ} (v:Fin r → ℕ)
    (hv : ∀ i,0 < v i) (t:ℝ) :
    (∏ i,Complex.exp (((-Real.log (v i:ℝ)*t:ℝ):ℂ)*Complex.I)) =
      Complex.exp (((-Real.log ((∏ i,v i:ℕ):ℝ)*t:ℝ):ℂ)*Complex.I):=by
  rw [← Complex.exp_sum]
  have hl:Real.log ((∏ i,v i:ℕ):ℝ) = ∑ i,Real.log (v i:ℝ):=by
    push_cast
    exact Real.log_prod fun i _ => by exact_mod_cast (hv i).ne'
  rw [hl]
  congr 1
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_neg]
  rw [← sum_mul,← sum_mul,sum_neg_distrib]
theorem zhL (P:Finset ℕ) (a:ℕ → ℂ)
    (N r:ℕ) (hP : ∀ p ∈ P,p.Prime) (hN : ∀ p ∈ P,p≤N) (t:ℝ) :
    (zaa P a (fun p => -Real.log (p:ℝ)) t)^r =
      zaa (Ioc 0 (N^r)) (zbE P a r)
        (fun n => -Real.log (n:ℝ)) t:=by
  unfold zaa
  rw [sum_pow']
  symm
  calc
    _ = ∑ n ∈ Ioc 0 (N^r),∑ v ∈ (Fintype.piFinset fun _:Fin r => P).filter
        (fun v => (∏ i,v i)=n),
          (∏ i,a (v i))*Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I):=by
      apply sum_congr rfl
      intro n _
      exact sum_mul _ _ _
    _ = ∑ v ∈ Fintype.piFinset fun _:Fin r => P,
        (∏ i,a (v i)) *
          Complex.exp (((-Real.log ((∏ i,v i:ℕ):ℝ)*t:ℝ):ℂ)*Complex.I):=by
      calc
        _ = ∑ n ∈ Ioc 0 (N^r),∑ v ∈ (Fintype.piFinset fun _:Fin r => P).filter
            (fun v => (∏ i,v i)=n),(∏ i,a (v i)) *
              Complex.exp (((-Real.log ((∏ i,v i:ℕ):ℝ)*t:ℝ):ℂ)*Complex.I):=by
          apply sum_congr rfl
          intro n _
          apply sum_congr rfl
          intro v hv
          rw [(mem_filter.mp hv).2]
        _ = _:=sum_fiberwise_of_maps_to
          (fun v hv => zde P N r hP hN v hv) _
    _ = _:=by
      apply sum_congr rfl
      intro v hv
      rw [prod_mul_distrib,zhW v
        (fun i => (hP _ (Fintype.mem_piFinset.mp hv i)).pos) t]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
noncomputable def zcb {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (j:ℕ):Set ℝ:=
  {t | ∀ k ∈ K j,‖Q j k t‖ ≤ A j k}
noncomputable def zbC {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) (J:ℕ):Set ℝ:=
  (⋃ j ∈ range J,zcb K Q A j)ᶜ
theorem zhE {κ:Type*} (K:ℕ → Finset κ)
    (Q:ℕ → κ → ℝ → ℂ) (A:ℕ → κ → ℝ) {J j:ℕ} (hj:j < J)
    {t:ℝ} (ht:t ∈ zbC K Q A J) :
    ∃ k ∈ K j,A j k < ‖Q j k t‖:=by
  have hn:t ∉ zcb K Q A j:=by
    intro hsmall
    exact ht (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨mem_range.mpr hj,hsmall⟩⟩)
  simp only [zcb,Set.mem_ofPred_eq,not_forall,not_le,exists_prop] at hn
  exact hn
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open TwoPointCorrelations
structure MellinPrimeBands where
  primes:ℕ → Finset ℕ
  bins:ℕ → Finset ℕ
  bin:ℕ → ℕ → ℕ
  lower:ℕ → ℕ → ℝ
  resolution:ℕ → ℝ
  threshold:ℕ → ℕ → ℝ
namespace MellinPrimeBands
noncomputable def polynomial (D:MellinPrimeBands) (f:ℕ → ℂ)
    (j k:ℕ) (t:ℝ):ℂ:=
  zaa ((D.primes j).filter (fun p => D.bin j p=k))
    (fun p => f p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t
end MellinPrimeBands
end JointDickman
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset Filter
open scoped Classical
noncomputable def zao (P Q:ℝ) (j:ℕ):ℝ:=
  Real.exp ((j:ℝ)^(4*j)*(Real.log Q)^(j - 1)*Real.log P)
noncomputable def zah (Q:ℝ) (j:ℕ):ℝ:=
  Real.exp ((j:ℝ)^(4*j+2)*(Real.log Q)^j)
lemma zcP (Q:ℝ) (j:ℕ) (hj:1≤j)
    (hlogQ:1≤Real.log Q):(j:ℝ)≤Real.log (zah Q j):=by
  have hj1:(1:ℝ)≤j:=by exact_mod_cast hj
  simp only [zah,Real.log_exp]
  calc
    (j:ℝ)≤(j:ℝ)^(4*j+2):=by
      simpa using pow_le_pow_right₀ hj1 (show 1≤4*j+2 by omega)
    _≤(j:ℝ)^(4*j+2)*Real.log Q^j:=by
      have hh:=one_le_pow₀ (n:=j) hlogQ
      nlinarith [pow_nonneg (by positivity:(0:ℝ)≤j) (4*j+2)]
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
noncomputable def zbq (η:ℝ) (j:ℕ):ℝ:=
  1/4 - η*(1+1/(2*((j:ℝ)+1)))
lemma zgQ {η:ℝ} (hη:0 ≤ η) (j:ℕ) :
    1/4 - 3*η/2≤zbq η j ∧
      zbq η j≤1/4 - η:=by
  have hj0:(0:ℝ)≤j:=Nat.cast_nonneg j
  have hi:(1:ℝ)/(2*((j:ℝ)+1))≤1/2:=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi0:(0:ℝ)≤1/(2*((j:ℝ)+1)):=by positivity
  unfold zbq
  constructor
  · have hh:=mul_le_mul_of_nonneg_left hi hη
    nlinarith
  · have hh:=mul_nonneg hη hi0
    nlinarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def zaG (H:ℝ) (p:ℕ):ℕ:=
  ⌊H*Real.log (p:ℝ)⌋₊
noncomputable def zas (H:ℝ) (k:ℕ):ℝ:=
  Real.exp ((k:ℝ)/H)
lemma zhK {H:ℝ} (hH:0 < H) (k:ℕ) :
    1≤zas H k:=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg k) hH.le)
lemma zdb {H:ℝ} (hH:0 < H) {p:ℕ} (hp:1≤p) :
    zas H (zaG H p)≤(p:ℝ) ∧
      (p:ℝ)≤Real.exp (1/H)*zas H (zaG H p):=by
  have hp1:(1:ℝ)≤p:=by exact_mod_cast hp
  have hp0:(0:ℝ) < p:=zero_lt_one.trans_le hp1
  have hlo:(zaG H p:ℝ)≤H*Real.log p:=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hp1))
  have hhi:H*Real.log p < (zaG H p:ℝ)+1:=Nat.lt_floor_add_one _
  constructor
  · calc
      _≤Real.exp (Real.log p):=Real.exp_le_exp.mpr
        ((div_le_iff₀ hH).mpr (by nlinarith))
      _ = _:=Real.exp_log hp0
  · calc
      (p:ℝ)=Real.exp (Real.log p):=(Real.exp_log hp0).symm
      _≤Real.exp (1/H+(zaG H p:ℝ)/H):=by
        apply Real.exp_le_exp.mpr
        rw [← add_div]
        apply (le_div_iff₀ hH).mpr
        nlinarith
      _ = _:=by rw [Real.exp_add]; rfl
lemma zhI {H P Q:ℝ} (hH:0≤H)
    (hP:0 < P) {p:ℕ} (hp:P≤p) (hq:(p:ℝ)≤Q) :
    zaG H p ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊:=by
  have hp0:(0:ℝ) < p:=hP.trans_le hp
  apply mem_Icc.mpr
  constructor
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hP hp) hH)
  · exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hq) hH)
lemma zdc {H:ℝ} (hH:2≤H) :
    1≤Real.exp (1/H) ∧ Real.exp (1/H)≤2 ∧
      Real.exp (1/H) - 1≤2/H:=by
  have hH0:0 < H:=by linarith
  have hi0:(0:ℝ)≤1/H:=by positivity
  have hi:(1:ℝ)/H≤1/2:=one_div_le_one_div_of_le (by norm_num) hH
  have he:=Real.exp_bound' hi0 (show (1:ℝ)/H≤1 by linarith) (n:=1) (by norm_num)
  norm_num at he
  have he' : Real.exp (1/H)≤1+(1/H)*2:=by simpa only [one_div] using he
  refine ⟨Real.one_le_exp hi0,?_,?_⟩
  · nlinarith [he']
  · simpa only [div_eq_mul_inv,one_mul] using
      (show Real.exp (1/H) - 1≤2*(1/H) by linarith [he'])
lemma zhJ {H Q:ℝ} (hH:0 < H) (hQ:1≤Q)
    {k:ℕ} (hk:k ≤ ⌊H*Real.log Q⌋₊):zas H k≤Q:=by
  have hQ0:0 < Q:=zero_lt_one.trans_le hQ
  have hf:(⌊H*Real.log Q⌋₊ : ℝ)≤H*Real.log Q:=
    Nat.floor_le (mul_nonneg hH.le (Real.log_nonneg hQ))
  have hkR:(k:ℝ) ≤ ⌊H*Real.log Q⌋₊:=by exact_mod_cast hk
  calc
    _≤Real.exp (Real.log Q):=Real.exp_le_exp.mpr
      ((div_le_iff₀ hH).mpr (by nlinarith))
    _ = _:=Real.exp_log hQ0
lemma zcU {H Q P:ℝ} (hH:0≤H) (hQ:1≤Q) :
    ((Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊).card:ℝ)≤H*Real.log Q+1:=by
  have hc:(Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊).card ≤ ⌊H*Real.log Q⌋₊ + 1:=by
    rw [Nat.card_Icc]
    omega
  have hf:(⌊H*Real.log Q⌋₊ : ℝ)≤H*Real.log Q:=
    Nat.floor_le (mul_nonneg hH (Real.log_nonneg hQ))
  have hcR:((Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊).card:ℝ) ≤
      (⌊H*Real.log Q⌋₊ : ℝ)+1:=by exact_mod_cast hc
  linarith
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
lemma zhz {H P:ℝ} (hH:1≤H) (hP:0 < P)
    {k:ℕ} (hk : ⌊H*Real.log P⌋₊ ≤ k) :
    Real.exp (-1)*P≤zas H k:=by
  have hH0:0 < H:=by linarith
  have hkR:(⌊H*Real.log P⌋₊ : ℝ)≤k:=by exact_mod_cast hk
  have hf:H*Real.log P < (k:ℝ)+1:=
    (Nat.lt_floor_add_one (H*Real.log P)).trans_le (by linarith)
  have hi:(1:ℝ)/H≤1:=(div_le_one hH0).mpr hH
  have hl:Real.log P - 1≤(k:ℝ)/H:=by
    have hh:Real.log P < ((k:ℝ)+1)/H:=
      (lt_div_iff₀ hH0).mpr (by nlinarith)
    rw [add_div] at hh
    linarith
  calc
    _=Real.exp (Real.log P - 1):=by
      rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hP]
      ring
    _ ≤ _:=Real.exp_le_exp.mpr hl
lemma zcV {H P Q:ℝ} (hH:1≤H) (hP:0 < P) (hQ:1≤Q)
    {k:ℕ} (hk:k ∈ Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊) :
    Real.exp (-1)*P≤zas H k ∧ zas H k≤Q:=
  ⟨zhz hH hP (mem_Icc.mp hk).1,
    zhJ (by linarith) hQ (mem_Icc.mp hk).2⟩
lemma zhA {H:ℝ} (hH:2≤H) {p:ℕ} (hp:1≤p) :
    zas H (zaG H p)≤(p:ℝ) ∧
      (p:ℝ)≤2*zas H (zaG H p):=by
  have hb:=zdb (by linarith:0 < H) hp
  refine ⟨hb.1,hb.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (zdc hH).2.1
    (Real.exp_pos _).le
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
open scoped Classical
noncomputable def zbY (H P Q:ℝ):Finset ℕ:=
  Icc ⌊H*Real.log P⌋₊ ⌊H*Real.log Q⌋₊
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset
noncomputable def zar (P Q η:ℝ):ℝ:=
  Real.exp ((1/6 - η)*Real.log P - (1/3)*Real.log (Real.log Q))
noncomputable def zaH (P Q η:ℝ) (j:ℕ):ℝ:=
  (j:ℝ)^2*zar P Q η
lemma zbo (P Q η:ℝ):0 < zar P Q η:=
  Real.exp_pos _
lemma zgR (P Q η:ℝ) {j:ℕ} (hj:1≤j) :
    0 < zaH P Q η j:=by
  have hj0:(0:ℝ) < j:=by exact_mod_cast (show 0 < j by omega)
  exact mul_pos (sq_pos_of_pos hj0) (zbo P Q η)
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
lemma zhy {Q:ℝ} (hQ:1≤Real.log Q)
    {i k:ℕ} (hi:1≤ i) (hik:i≤k) :
    Real.log (zah Q i)≤Real.log (zah Q k):=by
  have hi0:(0:ℝ)≤ i:=Nat.cast_nonneg _
  have hk1:(1:ℝ)≤k:=by exact_mod_cast (hi.trans hik)
  have hik' : (i:ℝ)≤k:=by exact_mod_cast hik
  simp only [zah,Real.log_exp]
  apply mul_le_mul
  · exact (pow_le_pow_left₀ hi0 hik' _).trans
      (pow_le_pow_right₀ hk1 (by omega))
  · exact pow_le_pow_right₀ hQ hik
  · positivity
  · positivity
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
noncomputable def zaJ (P Q η:ℝ):MellinPrimeBands where
  primes j:=zaY (zao P Q (j+1)) (zah Q (j+1))
  bins j:=zbY (zaH P Q η (j+1))
    (zao P Q (j+1)) (zah Q (j+1))
  bin j:=zaG (zaH P Q η (j+1))
  lower j:=zas (zaH P Q η (j+1))
  resolution j:=Real.exp (1/zaH P Q η (j+1))
  threshold j k:=Real.exp (-zbq η j *
    Real.log (zas (zaH P Q η (j+1)) k))
lemma zeO {P Q η:ℝ}
    (hH:2≤zar P Q η) (j:ℕ) :
    2≤zaH P Q η (j+1):=by
  have hj:(1:ℝ)≤(j+1:ℕ):=by exact_mod_cast (show 1≤j+1 by omega)
  have hp:=one_le_pow₀ (n:=2) hj
  unfold zaH
  nlinarith [zbo P Q η]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
lemma ziA {L U:ℝ} (hL:2≤L) (hLU:L≤U) :
    (∑ p ∈ zaY L U,1/(p:ℝ)^2)≤2/L:=by
  have hL0:0 < L:=by linarith
  have hM:0 < ⌊L⌋₊:=Nat.floor_pos.mpr (by linarith)
  have hMN : ⌊L⌋₊ ≤ ⌊U⌋₊:=Nat.floor_mono hLU
  have hsub:zaY L U ⊆ Ioc ⌊L⌋₊ ⌊U⌋₊:=by
    intro p hp
    have hh:=zcO hL0.le (hL0.le.trans hLU) hp
    exact mem_Ioc.mpr ⟨(Nat.floor_lt hL0.le).mpr hh.1,
      (Nat.le_floor_iff (hL0.le.trans hLU)).mpr hh.2⟩
  have hs:(∑ p ∈ zaY L U,1/(p:ℝ)^2)≤(⌊L⌋₊ : ℝ)⁻¹:=by
    calc
      _ ≤ ∑ p ∈ Ioc ⌊L⌋₊ ⌊U⌋₊,1/(p:ℝ)^2:=
        sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
      _≤(⌊L⌋₊ : ℝ)⁻¹ - (⌊U⌋₊ : ℝ)⁻¹:=by
        simpa only [one_div] using sum_Ioc_inv_sq_le_sub (α:=ℝ) hM.ne' hMN
      _ ≤ _:=sub_le_self _ (by positivity)
  apply hs.trans
  rw [← one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast hM) hL0).mpr
  have hh:=Nat.lt_floor_add_one L
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory
open scoped Topology
lemma zbO (S:Finset ℕ) (a:ℕ → ℂ) :
    Continuous (zak S a):=by
  unfold zak
  fun_prop
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped Classical
lemma zdG (S:Finset ℕ) (a b:ℕ → ℂ) (t:ℝ) :
    zak S (fun n => a n-b n) t =
      zak S a t-zak S b t:=by
  unfold zak
  simp_rw [sub_div,sub_mul]
  rw [Finset.sum_sub_distrib]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem zdI (E:ℕ → Prop) (f:ℕ → ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {N:ℕ} (hN:0 < N) {T:ℝ} (hT:0 < T) :
    (∫ t in -T..T,‖zak (Ioc N (2*N))
      (fun n => (if E n then f n else 0)-f n) t‖^2) ≤
      8*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N:=by
  classical
  have hNr:0 < (N:ℝ):=by exact_mod_cast hN
  have hs:(∑ n ∈ Ioc N (2*N),
      ‖((if E n then f n else 0)-f n)/(n:ℂ)‖^2) ≤
      (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2:=by
    calc
      _ ≤ ∑ n ∈ Ioc N (2*N),if ¬E n then (1/(N:ℝ))^2 else 0:=by
        apply sum_le_sum
        intro n hn
        have hnr:0 < (n:ℝ):=by exact_mod_cast hN.trans (mem_Ioc.mp hn).1
        by_cases he:E n
        · simp [he]
        · simp only [he,ite_false,not_false_eq_true,ite_true,zero_sub,norm_div,
            norm_neg,Complex.norm_natCast]
          apply pow_le_pow_left₀ (by positivity)
          exact (div_le_div_of_nonneg_right (hf n) hnr.le).trans
            (one_div_le_one_div_of_le hNr (by exact_mod_cast (mem_Ioc.mp hn).1.le))
      _ = _:=by
        rw [← sum_filter,sum_const,nsmul_eq_mul,div_pow]
        ring
  have hb:=zbH (Ioc N (2*N)) (N:=2*N) (by
    intro n hn
    exact mem_Ioc.mpr ⟨hN.trans (mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2⟩)
    (fun n => ((if E n then f n else 0)-f n)/(n:ℂ)) hT
  change (∫ t in -T..T,‖zak (Ioc N (2*N))
    (fun n => (if E n then f n else 0)-f n) t‖^2) ≤ _ at hb
  apply hb.trans
  calc
    _≤8*Real.exp 1*(T+((2*N:ℕ):ℝ))*
        ((((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/(N:ℝ)^2):=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _:=by push_cast; field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
theorem zdH (E:ℕ → Prop) (f:ℕ → ℂ)
    (hf : ∀ n,‖f n‖ ≤ 1) {N:ℕ} (hN:0 < N) {T:ℝ} (hT:0 < T)
    {S:Set ℝ} (hS:S ⊆ Set.Ioc (-T) T) :
    (∫ t in S,‖zak (Ioc N (2*N)) f t‖^2) ≤
      2*(∫ t in S,‖zak (Ioc N (2*N))
        (fun n => if E n then f n else 0) t‖^2)+
      16*Real.exp 1*(T/N+2)*(((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N:=by
  classical
  have hs:=zce
    (zak (Ioc N (2*N)) f)
    (zak (Ioc N (2*N)) (fun n => if E n then f n else 0))
    (zbO _ _) (zbO _ _) hT.le hS
  have he:=zdI E f hf hN hT
  simp_rw [zdG,norm_sub_rev] at he
  calc
    _ ≤ _:=hs
    _≤2*(8*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (fun n => ¬E n)).card:ℝ)/N)+
        2*(∫ t in S,‖zak (Ioc N (2*N))
          (fun n => if E n then f n else 0) t‖^2):=by gcongr
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
lemma zbR (Q Y:ℝ) (hQ:1≤Real.log Q) :
    ∃ j:ℕ,Y < Real.log (zah Q (j+1)):=by
  obtain ⟨j,hj⟩:=exists_nat_gt Y
  refine ⟨j,hj.trans_le ?_⟩
  have hjs:(j:ℝ)≤(j+1:ℕ):=by exact_mod_cast (show j≤j+1 by omega)
  exact hjs.trans (zcP Q (j+1) (by omega) hQ)
noncomputable def zaB (Q Y:ℝ) (hQ:1≤Real.log Q):ℕ:=
  Nat.find (zbR Q Y hQ)
lemma zcy (Q Y:ℝ) (hQ:1≤Real.log Q) :
    Y < Real.log (zah Q (zaB Q Y hQ+1)):=
  Nat.find_spec (zbR Q Y hQ)
lemma zcx (Q Y:ℝ) (hQ:1≤Real.log Q)
    {j:ℕ} (hj:j < zaB Q Y hQ) :
    zah Q (j+1)≤Real.exp Y:=by
  have hh : ¬Y < Real.log (zah Q (j+1)):=
    Nat.find_min (zbR Q Y hQ) hj
  have hl:=le_of_not_gt hh
  have hup:0 < zah Q (j+1):=Real.exp_pos _
  calc
    _=Real.exp (Real.log (zah Q (j+1))):=(Real.exp_log hup).symm
    _ ≤ _:=Real.exp_le_exp.mpr hl
lemma zcz (Q:ℝ) (hQ:1≤Real.log Q) :
    Tendsto (fun Y => zaB Q Y hQ) atTop atTop:=by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (Real.log (zah Q (b+1)))] with Y hY
  by_contra hnot
  have hb:zaB Q Y hQ+1≤b+1:=by omega
  have hh:=zhy hQ (by omega) hb
  linarith [zcy Q Y hQ]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped Classical
lemma zfu {ι:Type*} (K:Finset ι) (F:ι → ℝ → ℂ)
    (hF : ∀ k ∈ K,Continuous (F k)) {T:ℝ} (hT:0≤T)
    {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖∑ k ∈ K,F k t‖^2) ≤
      (K.card:ℝ)*∑ k ∈ K,∫ t in E,‖F k t‖^2:=by
  have hi k hk:=zbG (hF k hk) hT hE
  calc
    _ ≤ ∫ t in E,(K.card:ℝ)*∑ k ∈ K,‖F k t‖^2:=by
      apply setIntegral_mono_of_nonneg (fun _ _ => sq_nonneg _) _
        ((integrable_finsetSum K hi).const_mul _)
      intro t _
      exact zcY K (fun k => F k t)
    _ = _:=by rw [integral_const_mul,integral_finsetSum K hi]
theorem zdN {κ:Type*} [DecidableEq κ]
    (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (K:Finset κ) (bin:ℕ → κ) (hbin : ∀ p ∈ P,bin p ∈ K)
    (lower:κ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P,lower (bin p)≤p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F:ℕ → ℂ) (hF:zbd F) (hFb:zad F)
    {T:ℝ} (hT:0 < T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖zak (Ioc N (2*N))
      (zat ({()} : Finset Unit) (fun _ => P) F) t‖^2) ≤
      2816*Real.exp 1*(T/N+1)*
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
      2*(K.card:ℝ)*∑ k ∈ K,∫ t in E,
        ‖zaa (P.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
          zaf P F N (lower k) t‖^2:=by
  let G:κ → ℝ → ℂ:=fun k t =>
    zaa (P.filter (fun p => bin p=k))
      (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
      zaf P F N (lower k) t
  have hG k:Continuous (G k):=
    (zaX _ _ _).mul (zbX _ _ _ _)
  have herr:=zil ({()} : Finset Unit) (fun _ => P)
    (fun _ _ => hP) (by simpa only [coe_singleton] using Set.pairwiseDisjoint_singleton () (fun _:Unit => P))
    (mem_singleton_self ()) (fun p => lower (bin p)) hN hδ hδ2 hL F hF hFb hT
  have hempty:zat (∅ : Finset Unit) (fun _ => P) F=F:=by
    funext n
    simp [zat,zaI]
  simp only [Finset.erase_singleton] at herr
  rw [hempty] at herr
  simp_rw [zhu K P bin hbin lower N F F] at herr
  have hs:=zce
    (zak (Ioc N (2*N))
      (zat ({()} : Finset Unit) (fun _ => P) F))
    (fun t => ∑ k ∈ K,G k t) (zbO _ _)
    (continuous_finsetSum K (fun k _ => hG k)) hT.le hE
  have hsum:=zfu K G (fun k _ => hG k) hT.le hE
  change (∫ t in -T..T,‖zak (Ioc N (2*N))
    (zat ({()} : Finset Unit) (fun _ => P) F) t-
    ∑ k ∈ K,G k t‖^2) ≤ _ at herr
  change _ ≤ _+2*(K.card:ℝ)*∑ k ∈ K,∫ t in E,‖G k t‖^2
  linarith
theorem zdO {κ:Type*} [DecidableEq κ]
    (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (K:Finset κ) (bin:ℕ → κ) (hbin : ∀ p ∈ P,bin p ∈ K)
    (lower:κ → ℝ) {N:ℕ} (hN:0 < N)
    {δ:ℝ} (hδ:1 ≤ δ) (hδ2:δ≤2)
    (hL : ∀ p ∈ P,lower (bin p)≤p ∧ (p:ℝ) ≤ δ*lower (bin p))
    (F:ℕ → ℂ) (hF:zbd F) (hFb : ∀ n,‖F n‖ ≤ 1)
    {T:ℝ} (hT:0 < T) {E:Set ℝ} (hE:E ⊆ Set.Ioc (-T) T) :
    (∫ t in E,‖zak (Ioc N (2*N)) F t‖^2) ≤
      5632*Real.exp 1*(T/N+1)*
        ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
      4*(K.card:ℝ)*(∑ k ∈ K,∫ t in E,
        ‖zaa (P.filter (fun p => bin p=k))
          (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
          zaf P F N (lower k) t‖^2)+
      16*Real.exp 1*(T/N+2)*
        (((Ioc N (2*N)).filter (zay P)).card:ℝ)/N:=by
  classical
  have heq:(fun n => @ite ℂ (¬zay P n) (Classical.propDecidable _) (F n) 0) =
      zat ({()} : Finset Unit) (fun _ => P) F:=by
    funext n
    have hh:zaI ({()} : Finset Unit) (fun _ => P) n ↔ ¬zay P n:=by
      simp [zaI,zay]
    by_cases h:zay P n <;> simp [zat,hh,h]
  have hrestore:=zdH (fun n => ¬zay P n)
    F hFb hN hT hE
  rw [heq] at hrestore
  simp only [not_not] at hrestore
  have haux:=zdN P hP K bin hbin lower hN hδ hδ2 hL
    F hF (fun n _ => hFb n) hT hE
  linarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
lemma zir {P Q:ℝ} (hP:1≤Real.log P)
    (hQ:1≤Real.log Q) {j:ℕ} (hj:8≤j) :
    Real.log (zah Q (j+1))≤(Real.log (zao P Q j))^2:=by
  have hj4:(4:ℝ)≤j:=by exact_mod_cast (show 4≤j by omega)
  have hj0:0≤(j:ℝ):=Nat.cast_nonneg j
  have hstep:((j+1:ℕ):ℝ)≤2*(j:ℝ):=by push_cast; linarith
  have htwo:(2:ℝ)^(4*j+6)≤(j:ℝ)^(4*j-6):=by
    calc
      _≤(2:ℝ)^(2*(4*j-6)):=pow_le_pow_right₀ (by norm_num) (by omega)
      _=(4:ℝ)^(4*j-6):=by rw [pow_mul]; norm_num
      _ ≤ _:=pow_le_pow_left₀ (by norm_num) hj4 _
  have hp:((j+1:ℕ):ℝ)^(4*(j+1)+2)≤(j:ℝ)^(8*j):=by
    calc
      _=((j+1:ℕ):ℝ)^(4*j+6):=by congr 1
      _≤(2*(j:ℝ))^(4*j+6):=pow_le_pow_left₀ (by positivity) hstep _
      _=(2:ℝ)^(4*j+6)*(j:ℝ)^(4*j+6):=mul_pow _ _ _
      _≤(j:ℝ)^(4*j-6)*(j:ℝ)^(4*j+6):=
        mul_le_mul_of_nonneg_right htwo (by positivity)
      _=(j:ℝ)^(8*j):=by rw [← pow_add]; congr 1; omega
  have hqpow:(Real.log Q)^(j+1)≤(Real.log Q)^(2*(j-1)):=
    pow_le_pow_right₀ hQ (by omega)
  have hpp:1≤(Real.log P)^2:=one_le_pow₀ hP
  simp only [zah,zao,Real.log_exp]
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul]
  have hprod:=mul_le_mul hp hqpow (by positivity) (by positivity)
  have he1:4*j*2=8*j:=by omega
  rw [he1]
  simpa only [Nat.mul_comm] using hprod.trans
    (le_mul_of_one_le_right
      (show 0≤(j:ℝ)^(8*j)*(Real.log Q)^(2*(j-1)) by positivity) hpp)
theorem zfC (P Q:ℝ) (hP:1≤Real.log P)
    (hQ:1≤Real.log Q) :
    ∀ᶠ X:ℝ in atTop,let J:=zaB Q (Real.sqrt (Real.log X)) hQ
      8≤J ∧ (Real.log X)^(1/4:ℝ)≤Real.log (zao P Q J):=by
  have hJ:=(zcz Q hQ).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hJ.eventually (eventually_ge_atTop 8),eventually_ge_atTop 1]
    with X hXJ hX
  dsimp only
  let J:=zaB Q (Real.sqrt (Real.log X)) hQ
  refine ⟨hXJ,?_⟩
  have hl:=(zcy Q (Real.sqrt (Real.log X)) hQ).le.trans
    (zir hP hQ hXJ)
  have hL:0≤Real.log (zao P Q J):=by
    simp only [zao,Real.log_exp]
    positivity
  have hs:Real.sqrt (Real.sqrt (Real.log X))≤Real.log (zao P Q J):=
    (Real.sqrt_le_iff).mpr ⟨hL,hl⟩
  have he:Real.sqrt (Real.sqrt (Real.log X))=(Real.log X)^(1/4:ℝ):=by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul (Real.log_nonneg hX)]
    norm_num
  rwa [he] at hs
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zgq : ∀ᶠ X:ℝ in atTop,∀ L:ℝ,
    Real.exp ((Real.log X)^(1/4:ℝ)-1)≤L → L≤Real.exp (Real.sqrt (Real.log X)) →
    let M:=⌈2*L⌉₊
    2≤M ∧ 1≤Real.log (M:ℝ) ∧ (Real.log X)^100≤(M:ℝ) ∧
      (M:ℝ)≤X^(1/100:ℝ):=by
  have hpow:=(tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/4)).comp Real.tendsto_log_atTop
  have hlim:Tendsto (fun X:ℝ => 100*Real.log (Real.log X)/(Real.log X)^(1/4:ℝ))
      atTop (𝓝 0):=by
    have hh:=((zbz 1 (by norm_num:(0:ℝ)<1/4)).comp
      Real.tendsto_log_atTop).const_mul 100
    simpa only [Function.comp_def,Real.rpow_one,mul_zero,mul_div_assoc] using hh
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 100000),
    hpow.eventually (eventually_ge_atTop 2),
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ)<1/2)),
    eventually_gt_atTop (0:ℝ)] with X hlog hpowX hlimX hX
  change 2≤(Real.log X)^(1/4:ℝ) at hpowX
  intro L hLlo hLhi M
  have hlog0:0 < Real.log X:=by linarith
  have hp0:0 < (Real.log X)^(1/4:ℝ):=Real.rpow_pos_of_pos hlog0 _
  have hb:=(div_le_iff₀ hp0).mp hlimX
  have hlowlog:100*Real.log (Real.log X)≤(Real.log X)^(1/4:ℝ)-1:=by
    linarith
  have hLe:Real.exp 1≤L:=(Real.exp_le_exp.mpr (by linarith)).trans hLlo
  have hL1:1≤L:=(Real.one_le_exp (by norm_num:(0:ℝ)≤1)).trans hLe
  have hMlo:2*L≤(M:ℝ):=Nat.le_ceil _
  have hMhi:(M:ℝ)≤3*L:=by
    have hh:=Nat.ceil_lt_add_one (show 0≤2*L by positivity)
    dsimp [M]
    linarith
  have hM0:0 < (M:ℝ):=by linarith
  refine ⟨by exact_mod_cast (show (2:ℝ)≤ M by linarith),?_,?_,?_⟩
  · have hh:=Real.log_le_log (Real.exp_pos 1) (hLe.trans (by linarith:L≤(M:ℝ)))
    simpa only [Real.log_exp] using hh
  · have he:(Real.log X)^100=Real.exp (100*Real.log (Real.log X)):=by
      rw [show Real.exp (100*Real.log (Real.log X)) =
        (Real.exp (Real.log (Real.log X)))^100 by
          simpa using Real.exp_nat_mul (Real.log (Real.log X)) 100,
        Real.exp_log hlog0]
    rw [he]
    exact ((Real.exp_le_exp.mpr hlowlog).trans hLlo).trans (by linarith)
  · have hs:Real.sqrt (Real.log X)≤Real.log X/200:=by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · have hm:=mul_nonneg (show 0≤ Real.log X-40000 by linarith) hlog0.le
        nlinarith
    have hlog3:Real.log 3≤2:=by
      have hh:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3)
      linarith
    have he:3*Real.exp (Real.sqrt (Real.log X))≤X^(1/100:ℝ):=by
      rw [Real.rpow_def_of_pos hX,show (3:ℝ)=Real.exp (Real.log 3) by
        rw [Real.exp_log (by norm_num:(0:ℝ)<3)],← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    exact hMhi.trans ((mul_le_mul_of_nonneg_left hLhi (by norm_num)).trans he)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
theorem zdt : ∃ D:ℝ,0 < D ∧
    ∀ (N:ℝ),2≤N → ∀ Q:Finset ℕ,
      (∀ p ∈ Q,p.Prime ∧ N≤(p:ℝ) ∧ (p:ℝ)≤2*N) →
      (∑ p ∈ Q,1/(p:ℝ)^2)≤D/(N*Real.log N):=by
  obtain ⟨C,hC,hcount⟩:=zeQ
  refine ⟨2*(C+1),by positivity,?_⟩
  intro N hN Q hQ
  have hN0:0 < N:=by linarith
  have hlog:0 < Real.log N:=Real.log_pos (by linarith)
  have hlog2:Real.log N≤Real.log (2*N):=
    Real.log_le_log hN0 (by linarith)
  have hcard:(Q.card:ℝ)≤C*(2*N)/Real.log (2*N):=by
    apply le_trans (b:=(Nat.primeCounting ⌊2*N⌋₊:ℝ))
    · rw [← Nat.primesLE_card_eq_primeCounting]
      exact_mod_cast card_le_card (show Q ⊆ Nat.primesLE ⌊2*N⌋₊ by
        intro p hp
        exact Nat.mem_primesLE.mpr ⟨Nat.le_floor (hQ p hp).2.2,(hQ p hp).1⟩)
    · exact hcount (2*N) (by linarith)
  have hcard' : (Q.card:ℝ)≤2*C*N/Real.log N:=by
    exact hcard.trans (by
      rw [show C*(2*N)=2*C*N by ring]
      exact div_le_div_of_nonneg_left (by positivity) hlog hlog2)
  calc
    _ ≤ ∑ _p ∈ Q,1/N^2:=by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le (sq_pos_of_pos hN0)
        (pow_le_pow_left₀ hN0.le (hQ p hp).2.1 2)
    _=(Q.card:ℝ)/N^2:=by simp [div_eq_mul_inv]
    _≤(2*C*N/Real.log N)/N^2:=div_le_div_of_nonneg_right hcard' (sq_nonneg N)
    _=2*C/(N*Real.log N):=by field_simp
    _ ≤ _:=div_le_div_of_nonneg_right (by linarith) (by positivity)
end JointDickman
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory Set
open scoped RealInnerProductSpace
lemma zdi (F F' B:ℝ → ℝ)
    (hF:Continuous F) (hF' : ∀ t,HasDerivAt F (F' t) t)
    (hB:Continuous B) (hB0 : ∀ t,0≤B t)
    (hd : ∀ t,|F' t| ≤ B t) (a:ℝ) :
    F a ≤ ∫ t in a..(a+1),F t+B t:=by
  have hiB:IntervalIntegrable B volume a (a+1):=hB.intervalIntegrable a (a+1)
  have hp (y:ℝ) (hy:y ∈ Icc a (a+1)) :
      F a≤F y + ∫ t in a..(a+1),B t:=by
    have hdiff : ‖F y - F a‖ ≤ ∫ t in a..y,B t:=by
      apply norm_sub_le_integral_of_norm_deriv_le_of_le hy.1 hF.continuousOn
        (fun t _ => (hF' t).differentiableAt.differentiableWithinAt)
      · exact Filter.Eventually.of_forall fun t _ => by
          rw [(hF' t).deriv,Real.norm_eq_abs]
          exact hd t
      · exact hB.intervalIntegrable a y
    have hm:(∫ t in a..y,B t) ≤ ∫ t in a..(a+1),B t:=
      intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2
        (Filter.Eventually.of_forall hB0) hiB
    have he:F a - F y ≤ ‖F y - F a‖:=by
      rw [Real.norm_eq_abs,abs_sub_comm]
      exact le_abs_self _
    linarith
  have hi:=intervalIntegral.integral_mono_on (μ:=volume) (by linarith:a≤a+1)
    (continuous_const.intervalIntegrable a (a+1))
    ((hF.add continuous_const).intervalIntegrable a (a+1)) hp
  change (∫ t in a..(a+1),F a) ≤
    ∫ t in a..(a+1),F t+(∫ u in a..(a+1),B u) at hi
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add
    (hF.intervalIntegrable a (a+1))
    (continuous_const.intervalIntegrable a (a+1)),intervalIntegral.integral_const] at hi
  have hlen:a+1 - a=1:=by ring
  simp only [hlen,one_smul] at hi
  rw [intervalIntegral.integral_add (hF.intervalIntegrable a (a+1)) hiB]
  exact hi
lemma zim (S:Finset ℝ)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x - y|) :
    Set.Pairwise (S:Set ℝ) (fun x y => Disjoint (Set.Ioc x (x+1))
      (Set.Ioc y (y+1))):=by
  intro x hx y hy hne
  have h:=hsep x hx y hy hne
  by_cases hxy:x≤y
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at h
    exact Ioc_disjoint_Ioc_of_le (by linarith)
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hxy))] at h
    exact (Ioc_disjoint_Ioc_of_le (by linarith:y+1≤x)).symm
lemma zdg (S:Finset ℝ) (G:ℝ → ℝ)
    (hG:Continuous G) (hG0 : ∀ t,0≤G t)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x - y|)
    (a b:ℝ) (hab:a≤b)
    (hS : ∀ x ∈ S,a≤x ∧ x+1≤b) :
    (∑ x ∈ S,∫ t in x..(x+1),G t) ≤ ∫ t in a..b,G t:=by
  have hint (x:ℝ):(∫ t in x..(x+1),G t) = ∫ t in Ioc x (x+1),G t:=
    intervalIntegral.integral_of_le (by linarith)
  simp_rw [hint]
  rw [← integral_biUnion_finset S (fun _ _ => measurableSet_Ioc)
    (zim S hsep)
    (fun x _ => (hG.intervalIntegrable x (x+1)).1),
    intervalIntegral.integral_of_le hab]
  apply setIntegral_mono_set (hG.intervalIntegrable a b).1
    (Filter.Eventually.of_forall hG0)
  exact Filter.Eventually.of_forall fun t ht => by
    obtain ⟨x,hx,ht⟩:=mem_iUnion₂.mp ht
    exact ⟨lt_of_le_of_lt (hS x hx).1 ht.1,ht.2.trans (hS x hx).2⟩
theorem zij (S:Finset ℝ) (q q' : ℝ → ℂ)
    (hq:Continuous q) (hq' : Continuous q')
    (hd : ∀ t,HasDerivAt q (q' t) t)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x - y|)
    (a b:ℝ) (hab:a≤b) (hS : ∀ x ∈ S,a≤x ∧ x+1≤b) :
    (∑ x ∈ S,‖q x‖ ^ 2) ≤ ∫ t in a..b,2 * ‖q t‖ ^ 2 + ‖q' t‖ ^ 2:=by
  let F:=fun t => ‖q t‖ ^ 2
  let B:=fun t => ‖q t‖ ^ 2 + ‖q' t‖ ^ 2
  have hB:Continuous B:=(hq.norm.pow 2).add (hq'.norm.pow 2)
  have hder (t:ℝ) : |2*inner ℝ (q t) (q' t)| ≤ B t:=by
    rw [abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
    have hi:=abs_real_inner_le_norm (q t) (q' t)
    dsimp only [B]
    nlinarith [sq_nonneg (‖q t‖ - ‖q' t‖)]
  calc
    _ ≤ ∑ x ∈ S,∫ t in x..(x+1),F t+B t:=by
      apply sum_le_sum
      intro x _
      exact zdi F (fun t => 2*inner ℝ (q t) (q' t)) B
        (hq.norm.pow 2) (fun t => (hd t).norm_sq) hB
        (fun t => by dsimp only [B]; positivity) hder x
    _ ≤ ∫ t in a..b,F t+B t:=
      zdg S (fun t => F t+B t) ((hq.norm.pow 2).add hB)
        (fun t => by dsimp only [F,B]; positivity)
        hsep a b hab hS
    _ = _:=by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [F,B]
      ring
lemma zht {ι:Type*} (S:Finset ι)
    (a:ι → ℂ) (freq:ι → ℝ) (t:ℝ) :
    HasDerivAt (zaa S a freq)
      (zaa S (fun i => a i*((freq i:ℂ)*Complex.I)) freq t) t:=by
  unfold zaa
  apply HasDerivAt.fun_sum
  intro i _
  have h:=(((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (freq i:ℂ)).mul_const
    Complex.I).cexp.const_mul (a i)
  convert! h using 1
  · funext y
    simp only [Complex.ofReal_mul,Complex.ofRealCLM_apply]
  · simp only [Complex.ofReal_mul,Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one]
    ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace TwoPointCorrelations
open Finset MeasureTheory
open scoped Classical
lemma zhp (N:ℕ) (a:ℕ → ℂ) :
    (∑ n ∈ Ioc 0 N,‖a n*(((-Real.log (n:ℝ)):ℂ)*Complex.I)‖ ^ 2) ≤
      (Real.log (N:ℝ))^2 * ∑ n ∈ Ioc 0 N,‖a n‖ ^ 2:=by
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hn0:0 < n:=(mem_Ioc.mp hn).1
  have hn1:(1:ℝ)≤n:=by exact_mod_cast hn0
  have hnN:(n:ℝ)≤N:=by exact_mod_cast (mem_Ioc.mp hn).2
  have hlog0:=Real.log_nonneg hn1
  have hlogN:=Real.log_le_log (by positivity:(0:ℝ) < n) hnN
  simp only [norm_mul,Complex.norm_I,mul_one,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hlog0,mul_pow]
  calc
    _ ≤ ‖a n‖ ^ 2*(Real.log (N:ℝ))^2:=by gcongr
    _ = _:=mul_comm _ _
theorem zhq (N:ℕ) (a:ℕ → ℂ)
    (S:Finset ℝ) {T:ℝ} (hT:0≤T)
    (hS : ∀ t ∈ S,|t| ≤ T)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x - y|) :
    (∑ t ∈ S,‖zaa (Ioc 0 N) a
      (fun n => -Real.log (n:ℝ)) t‖ ^ 2) ≤
      8*Real.exp 1*(T+1+N)*(2+(Real.log (N:ℝ))^2) *
        ∑ n ∈ Ioc 0 N,‖a n‖ ^ 2:=by
  let q:=zaa (Ioc 0 N) a (fun n => -Real.log (n:ℝ))
  let q':=zaa (Ioc 0 N)
    (fun n => a n*(((-Real.log (n:ℝ)):ℂ)*Complex.I))
    (fun n => -Real.log (n:ℝ))
  have hq:=zaX (Ioc 0 N) a
    (fun n => -Real.log (n:ℝ))
  have hq':=zaX (Ioc 0 N)
    (fun n => a n*(((-Real.log (n:ℝ)):ℂ)*Complex.I))
    (fun n => -Real.log (n:ℝ))
  have hder (t:ℝ):HasDerivAt q (q' t) t:=by
    simpa only [q,q',Complex.ofReal_neg] using
      zht (Ioc 0 N) a (fun n => -Real.log (n:ℝ)) t
  have hs:=zij S q q' hq hq' hder hsep (-(T+1)) (T+1)
    (by linarith) (fun t ht => by
      have hh:=abs_le.mp (hS t ht)
      constructor <;> linarith)
  have hm:=zcT N a (show 0 < T+1 by linarith)
  have hm':=zcT N
    (fun n => a n*(((-Real.log (n:ℝ)):ℂ)*Complex.I))
    (show 0 < T+1 by linarith)
  have hd:=zhp N a
  have hp:0≤8*Real.exp 1*(T+1+N):=by positivity
  calc
    _ ≤ ∫ t in -(T+1)..(T+1),2 * ‖q t‖ ^ 2 + ‖q' t‖ ^ 2:=hs
    _=2*(∫ t in -(T+1)..(T+1),‖q t‖ ^ 2) +
        ∫ t in -(T+1)..(T+1),‖q' t‖ ^ 2:=by
      have hiq:IntervalIntegrable (fun t => 2 * ‖q t‖ ^ 2) volume (-(T+1)) (T+1):=
        (continuous_const.mul (hq.norm.pow 2)).intervalIntegrable _ _
      have hiq' : IntervalIntegrable (fun t => ‖q' t‖ ^ 2) volume (-(T+1)) (T+1):=
        (hq'.norm.pow 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hiq hiq',intervalIntegral.integral_const_mul]
    _≤2*(8*Real.exp 1*(T+1+N) * ∑ n ∈ Ioc 0 N,‖a n‖ ^ 2) +
        8*Real.exp 1*(T+1+N) *
          ((Real.log (N:ℝ))^2 * ∑ n ∈ Ioc 0 N,‖a n‖ ^ 2):=by
      exact add_le_add (mul_le_mul_of_nonneg_left hm (by norm_num))
        (hm'.trans (mul_le_mul_of_nonneg_left hd hp))
    _ = _:=by ring
theorem zhQ (P:Finset ℕ) (a:ℕ → ℂ)
    (N r:ℕ) (hP : ∀ p ∈ P,p.Prime) (hN : ∀ p ∈ P,p≤N)
    (S:Finset ℝ) {T:ℝ} (hT:0≤T)
    (hS : ∀ t ∈ S,|t| ≤ T)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x - y|) :
    (∑ t ∈ S,‖zaa P a (fun p => -Real.log (p:ℝ)) t‖ ^
      (2*r)) ≤
      8*Real.exp 1*(T+1+(N^r:ℕ)) *
        (2+(Real.log (N^r:ℕ))^2) *
        (r.factorial:ℝ)*(∑ p ∈ P,‖a p‖ ^ 2)^r:=by
  have he (t:ℝ) : ‖zaa P a
      (fun p => -Real.log (p:ℝ)) t‖ ^ (2*r) =
      ‖zaa (Ioc 0 (N^r)) (zbE P a r)
        (fun n => -Real.log (n:ℝ)) t‖ ^ 2:=by
    rw [← zhL P a N r hP hN t,norm_pow,← pow_mul]
    rw [Nat.mul_comm]
  simp_rw [he]
  apply (zhq (N^r) (zbE P a r)
    S hT hS hsep).trans
  calc
    _≤(8*Real.exp 1*(T+1+(N^r:ℕ)) *
        (2+(Real.log (N^r:ℕ))^2)) *
        ((r.factorial:ℝ)*(∑ p ∈ P,‖a p‖ ^ 2)^r):=by
      apply mul_le_mul_of_nonneg_left (zhM P a N r hP hN)
      positivity
    _ = _:=by ring
theorem zda (P:Finset ℕ) (a:ℕ → ℂ)
    (N r:ℕ) (hP : ∀ p ∈ P,p.Prime) (hN : ∀ p ∈ P,p≤N)
    (S:Finset ℝ) {T V:ℝ} (hT:0≤T) (hV:0 < V)
    (hS : ∀ t ∈ S,|t| ≤ T)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x - y|)
    (hlarge : ∀ t ∈ S,
      V ≤ ‖zaa P a (fun p => -Real.log (p:ℝ)) t‖) :
    (S.card:ℝ) ≤
      (8*Real.exp 1*(T+1+(N^r:ℕ)) *
        (2+(Real.log (N^r:ℕ))^2) *
        (r.factorial:ℝ)*(∑ p ∈ P,‖a p‖ ^ 2)^r)/V^(2*r):=by
  apply (le_div_iff₀ (pow_pos hV _)).mpr
  calc
    _ = ∑ _t ∈ S,V^(2*r):=by simp
    _ ≤ ∑ t ∈ S,‖zaa P a
        (fun p => -Real.log (p:ℝ)) t‖ ^ (2*r):=by
      apply sum_le_sum
      intro t ht
      exact pow_le_pow_left₀ hV.le (hlarge t ht) _
    _ ≤ _:=zhQ P a N r hP hN S hT hS hsep
theorem zhH (P:Finset ℕ) (a:ℕ → ℂ)
    (N r:ℕ) (hP : ∀ p ∈ P,p.Prime) (hN : ∀ p ∈ P,p≤N)
    (S:Finset ℝ) {T V ρ:ℝ} (hT:0≤T) (hV:0 < V)
    (hmass:(r:ℝ)*(∑ p ∈ P,‖a p‖ ^ 2) ≤ ρ*V^2)
    (hS : ∀ t ∈ S,|t| ≤ T)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x - y|)
    (hlarge : ∀ t ∈ S,
      V ≤ ‖zaa P a (fun p => -Real.log (p:ℝ)) t‖) :
    (S.card:ℝ) ≤
      (8*Real.exp 1*(T+1+(N^r:ℕ)) *
        (2+(Real.log (N^r:ℕ))^2))*ρ^r:=by
  have hf:(r.factorial:ℝ)≤(r:ℝ)^r:=by
    exact_mod_cast Nat.factorial_le_pow r
  have hmass0:0 ≤ ∑ p ∈ P,‖a p‖ ^ 2:=sum_nonneg fun _ _ => sq_nonneg _
  have hpow:(r.factorial:ℝ)*(∑ p ∈ P,‖a p‖ ^ 2)^r ≤
      ρ^r*V^(2*r):=by
    calc
      _≤(r:ℝ)^r*(∑ p ∈ P,‖a p‖ ^ 2)^r:=
        mul_le_mul_of_nonneg_right hf (pow_nonneg hmass0 _)
      _=((r:ℝ)*(∑ p ∈ P,‖a p‖ ^ 2))^r:=(mul_pow _ _ _).symm
      _≤(ρ*V^2)^r:=pow_le_pow_left₀ (by positivity) hmass _
      _ = _:=by rw [mul_pow,← pow_mul]
  have hconst:0≤8*Real.exp 1*(T+1+(N^r:ℕ)) *
      (2+(Real.log (N^r:ℕ))^2):=by positivity
  apply (zda P a N r hP hN S hT hV hS hsep hlarge).trans
  apply (div_le_iff₀ (pow_pos hV _)).mpr
  have hh:=mul_le_mul_of_nonneg_left hpow hconst
  convert! hh using 1 <;> ring
end TwoPointCorrelations
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
theorem zfg (r:ℕ) : ∃ C:ℝ,0 < C ∧
    ∀ a:ℝ,Real.exp 1≤a → ∀ Q:Finset ℕ,
      (∀ p ∈ Q,p.Prime ∧ a≤(p:ℝ) ∧ (p:ℝ)≤2*a) →
      ∀ f:ℕ → ℂ,zad f → ∀ U:Finset ℝ,
      (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U,|t| ≤ a^r) → ∀ V:ℝ,0 < V →
      (∀ t ∈ U,V ≤ ‖zaa Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) →
      (U.card:ℝ)≤C*(Real.log a)^2/V^(2*r):=by
  obtain ⟨D,hD,hmass⟩:=zdt
  let C:=8*Real.exp 1*(2+(3:ℝ)^r)*(2+9*(r:ℝ)^2)*(r.factorial:ℝ)*D^r
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a ha Q hQ f hf U hsep hU V hV hlarge
  have ha1:1≤a:=(Real.one_le_exp (by norm_num:(0:ℝ)≤1)).trans ha
  have ha0:0 < a:=by linarith
  have ha2:2≤a:=by linarith [Real.add_one_le_exp (1:ℝ)]
  have hlog:1≤Real.log a:=by simpa using Real.log_le_log (Real.exp_pos 1) ha
  let M:=⌈2*a⌉₊
  have hMlo:2*a≤(M:ℝ):=Nat.le_ceil _
  have hMhi:(M:ℝ)≤3*a:=by
    have hh:=Nat.ceil_lt_add_one (show 0≤2*a by positivity)
    dsimp [M]
    linarith
  have hM0:0 < (M:ℝ):=by linarith
  have hcoeff:(∑ p ∈ Q,‖f p/(p:ℂ)‖^2)≤D/a:=by
    calc
      _ ≤ ∑ p ∈ Q,1/(p:ℝ)^2:=by
        apply sum_le_sum
        intro p hp
        rw [norm_div,Complex.norm_natCast,div_pow]
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        nlinarith [hf p (hQ p hp).1.pos,norm_nonneg (f p)]
      _≤D/(a*Real.log a):=hmass a ha2 Q hQ
      _≤D/a:=div_le_div_of_nonneg_left hD.le ha0 (by nlinarith)
  have hbound:=zda Q (fun p => f p/(p:ℂ)) M r
    (fun p hp => (hQ p hp).1)
    (fun p hp => by exact_mod_cast (hQ p hp).2.2.trans hMlo) U
    (show 0≤a^r by positivity) hV hU hsep hlarge
  have hpow:((M^r:ℕ):ℝ)≤(3:ℝ)^r*a^r:=by
    simpa only [Nat.cast_pow,mul_pow] using pow_le_pow_left₀ hM0.le hMhi r
  have hfirst:a^r+1+((M^r:ℕ):ℝ)≤(2+(3:ℝ)^r)*a^r:=by
    have hh:1≤a^r:=one_le_pow₀ ha1
    nlinarith
  have hlogM:0≤Real.log (M:ℝ):=Real.log_nonneg (by linarith)
  have hlogMu:Real.log (M:ℝ)≤3*Real.log a:=by
    have hh:=Real.log_le_log hM0 hMhi
    rw [Real.log_mul (by norm_num:(3:ℝ)≠0) ha0.ne'] at hh
    have h3:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3)
    linarith
  have hsecond:2+(Real.log ((M^r:ℕ):ℝ))^2≤(2+9*(r:ℝ)^2)*(Real.log a)^2:=by
    rw [Nat.cast_pow,Real.log_pow]
    have hp:=pow_le_pow_left₀ hlogM hlogMu 2
    have hm:=mul_le_mul_of_nonneg_left hp (sq_nonneg (r:ℝ))
    nlinarith [sq_nonneg (Real.log a-1),sq_nonneg (r:ℝ)]
  apply hbound.trans
  apply div_le_div_of_nonneg_right _ (pow_nonneg hV.le _)
  calc
    _≤(8*Real.exp 1*((2+(3:ℝ)^r)*a^r)*
        ((2+9*(r:ℝ)^2)*(Real.log a)^2)*(r.factorial:ℝ))*(D/a)^r:=by
      gcongr
    _=C*(Real.log a)^2:=by
      dsimp [C]
      rw [div_pow]
      field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem zjq : ∀ᶠ X:ℝ in atTop,
    ∀ (M r:ℕ),2≤M → (M:ℝ)^r≤X → X≤(M:ℝ)^(r+1) →
      (M:ℝ)≤X^(1/100:ℝ) →
      ∀ (P:Finset ℕ) (a:ℕ → ℂ),(∀ p ∈ P,p.Prime) → (∀ p ∈ P,p≤M) →
      ∀ (T V:ℝ),0≤T → T≤X → 0 < V →
      (r:ℝ)*(∑ p ∈ P,‖a p‖^2)≤(M:ℝ)^(-5/8:ℝ)*V^2 →
      ∀ U:Finset ℝ,(∀ t ∈ U,|t| ≤ T) →
      (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U,V ≤ ‖zaa P a (fun p => -Real.log (p:ℝ)) t‖) →
      (U.card:ℝ)≤X^(5/12:ℝ):=by
  have hlim:Tendsto (fun X:ℝ => 72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ))
      atTop (𝓝 0):=by
    have hh:=(zbz 2 (by norm_num:(0:ℝ)<17/480)).const_mul
      (72*Real.exp 1)
    simpa only [Real.rpow_ofNat,mul_zero,mul_div_assoc] using hh
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ)<1))] with X hX hbudget
  intro M r hM hMX hXM hscale P a hP ha T V hT hTX hV hmass U hU hsep hlarge
  have hX0:0 < X:=(Real.exp_pos 1).trans_le hX
  have hX1:1≤X:=(Real.one_le_exp (by norm_num:(0:ℝ)≤1)).trans hX
  have hlog:1≤Real.log X:=by simpa using Real.log_le_log (Real.exp_pos 1) hX
  have hM0:0 < (M:ℝ):=by exact_mod_cast (show 0< M by omega)
  have hM1:1≤(M:ℝ):=by exact_mod_cast (show 1≤ M by omega)
  have hp1:1≤(M:ℝ)^r:=one_le_pow₀ hM1
  have hlogM:0≤Real.log ((M:ℝ)^r):=Real.log_nonneg hp1
  have hlogMX:Real.log ((M:ℝ)^r)≤Real.log X:=
    Real.log_le_log (by positivity) hMX
  have hs:2+(Real.log ((M:ℝ)^r))^2≤3*(Real.log X)^2:=by
    nlinarith [pow_le_pow_left₀ hlogM hlogMX 2]
  have hquot:X/(M:ℝ)≤(M:ℝ)^r:=by
    apply (div_le_iff₀ hM0).mpr
    simpa only [pow_succ] using hXM
  have hdecay:((M:ℝ)^(-5/8:ℝ))^r≤X^(-99/160:ℝ):=by
    rw [Real.rpow_pow_comm hM0.le]
    calc
      _≤(X/(M:ℝ))^(-5/8:ℝ):=
        Real.rpow_le_rpow_of_nonpos (by positivity) hquot (by norm_num)
      _=X^(-5/8:ℝ)*(M:ℝ)^(5/8:ℝ):=by
        rw [Real.div_rpow hX0.le hM0.le,div_eq_mul_inv,← Real.rpow_neg hM0.le]
        norm_num
      _≤X^(-5/8:ℝ)*(X^(1/100:ℝ))^(5/8:ℝ):=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hM0.le hscale (by norm_num)) (by positivity)
      _ = _:=by rw [← Real.rpow_mul hX0.le,← Real.rpow_add hX0]; norm_num
  have hh:=zhH P a M r hP ha U hT hV hmass hU hsep hlarge
  simp only [Nat.cast_pow] at hh
  apply hh.trans
  calc
    _≤(8*Real.exp 1*(3*X)*(3*(Real.log X)^2))*X^(-99/160:ℝ):=by
      gcongr
      linarith
    _=(72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ))*X^(5/12:ℝ):=by
      have hd:(72*Real.exp 1*(Real.log X)^2/X^(17/480:ℝ)) =
          (72*Real.exp 1*(Real.log X)^2)*X^(-17/480:ℝ):=by
        rw [show (-17/480:ℝ)= -(17/480:ℝ) by ring,Real.rpow_neg hX0.le]
        rfl
      rw [hd]
      have he:X*X^(-99/160:ℝ)=X^(-17/480:ℝ)*X^(5/12:ℝ):=by
        conv_lhs => lhs; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hX0,← Real.rpow_add hX0]
        norm_num
      linear_combination (norm:=ring_nf) (72*Real.exp 1*(Real.log X)^2)*he
    _≤X^(5/12:ℝ):=mul_le_of_le_one_left (by positivity) hbudget
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
noncomputable def zbg (X M:ℝ):ℕ:=⌊Real.log X/Real.log M⌋₊
lemma zfk {X M:ℝ} (hX:1≤X) (hM:1≤Real.log M)
    (hM0:0 < M) :
    M^(zbg X M)≤X ∧
      X≤M^(zbg X M+1) ∧
      (zbg X M:ℝ)≤Real.log X:=by
  have hlogX:0≤Real.log X:=Real.log_nonneg hX
  have hlogM:0 < Real.log M:=by linarith
  have hX0:0 < X:=by linarith
  have hfloor:=Nat.floor_le (div_nonneg hlogX hlogM.le)
  have hceil:=Nat.lt_floor_add_one (Real.log X/Real.log M)
  refine ⟨?_,?_,?_⟩
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hM0]
    calc
      _≤Real.exp (Real.log X):=Real.exp_le_exp.mpr (by
        have hh:=(le_div_iff₀ hlogM).mp hfloor
        dsimp [zbg]
        nlinarith)
      _=X:=Real.exp_log hX0
  · rw [← Real.rpow_natCast,Real.rpow_def_of_pos hM0]
    calc
      X=Real.exp (Real.log X):=(Real.exp_log hX0).symm
      _ ≤ _:=Real.exp_le_exp.mpr (by
        have hh:=(div_lt_iff₀ hlogM).mp hceil
        dsimp [zbg]
        push_cast
        linarith)
  · exact hfloor.trans (div_le_self hlogX hM)
lemma zfl {X M V:ℝ} {r:ℕ}
    (hlog:3≤Real.log X) (hM:0 < M) (hlarge:(Real.log X)^100≤M)
    (hr:(r:ℝ)≤Real.log X) (hV:M^(-1/6:ℝ)≤V)
    {A:ℝ} (hA:A≤9/M) :
    (r:ℝ)*A≤M^(-5/8:ℝ)*V^2:=by
  have hl0:0 < Real.log X:=by linarith
  have hroot:(Real.log X)^(25/6:ℝ)≤M^(1/24:ℝ):=by
    have hh:=Real.rpow_le_rpow (pow_nonneg hl0.le 100) hlarge (by norm_num:(0:ℝ)≤1/24)
    rw [← Real.rpow_natCast,← Real.rpow_mul hl0.le] at hh
    norm_num at hh
    exact hh
  have hcube:(Real.log X)^3≤(Real.log X)^(25/6:ℝ):=by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlow:9*Real.log X≤M^(1/24:ℝ):=by
    have hp:0≤(Real.log X)*((Real.log X)-3)*((Real.log X)+3):=by positivity
    have hh:9*Real.log X≤(Real.log X)^3:=by nlinarith
    exact hh.trans (hcube.trans hroot)
  have hnum:(r:ℝ)*9≤M^(1/24:ℝ):=by linarith
  have hpow:M^(-1/3:ℝ)≤V^2:=by
    have hh:=pow_le_pow_left₀ (Real.rpow_nonneg hM.le (-1/6:ℝ)) hV 2
    rw [← Real.rpow_mul_natCast hM.le] at hh
    norm_num at hh
    simpa only [neg_div] using hh
  calc
    (r:ℝ)*A≤(r:ℝ)*(9/M):=mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg r)
    _≤M^(1/24:ℝ)/M:=by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hnum hM.le
    _=M^(-5/8:ℝ)*M^(-1/3:ℝ):=by
      rw [← Real.rpow_sub_one hM.ne',← Real.rpow_add hM]
      norm_num
    _≤M^(-5/8:ℝ)*V^2:=mul_le_mul_of_nonneg_left hpow (by positivity)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
lemma ziI (M:ℕ) (hM:0 < M) (P:Finset ℕ)
    (hP : ∀ p ∈ P,p.Prime ∧ (M:ℝ)/3≤(p:ℝ) ∧ p≤M)
    (f:ℕ → ℂ) (hf:zad f) :
    (∑ p ∈ P,‖f p/(p:ℂ)‖^2)≤9/(M:ℝ):=by
  have hMr:0 < (M:ℝ):=by exact_mod_cast hM
  have hcard:(P.card:ℝ)≤M:=by
    have hs:P ⊆ Icc 1 M:=fun p hp => mem_Icc.mpr ⟨(hP p hp).1.pos,(hP p hp).2.2⟩
    have hh:=card_le_card hs
    simpa using (show (P.card:ℝ)≤((Icc 1 M).card:ℝ) by exact_mod_cast hh)
  calc
    _ ≤ ∑ _p ∈ P,(3/(M:ℝ))^2:=by
      apply sum_le_sum
      intro p hp
      have hpr:0 < (p:ℝ):=by exact_mod_cast (hP p hp).1.pos
      rw [norm_div,Complex.norm_natCast]
      apply pow_le_pow_left₀ (by positivity)
      apply (div_le_div_of_nonneg_right (hf p (hP p hp).1.pos) hpr.le).trans
      apply (div_le_div_iff₀ hpr hMr).mpr
      linarith [(hP p hp).2.1]
    _=(P.card:ℝ)*(3/(M:ℝ))^2:=by simp
    _≤(M:ℝ)*(3/(M:ℝ))^2:=mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _=9/(M:ℝ):=by field_simp; norm_num
theorem zfm : ∀ᶠ X:ℝ in atTop,
    ∀ M:ℕ,2≤M → 1≤Real.log (M:ℝ) →
      (Real.log X)^100≤(M:ℝ) → (M:ℝ)≤X^(1/100:ℝ) →
      ∀ P:Finset ℕ,(∀ p ∈ P,p.Prime ∧ (M:ℝ)/3≤(p:ℝ) ∧ p≤M) →
      ∀ f:ℕ → ℂ,zad f → ∀ V:ℝ,0 < V → (M:ℝ)^(-1/6:ℝ)≤V →
      ∀ U:Finset ℝ,(∀ t ∈ U,|t| ≤ X) →
      (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U,V ≤ ‖zaa P (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t‖) → (U.card:ℝ)≤X^(5/12:ℝ):=by
  filter_upwards [zjq,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 3),eventually_ge_atTop 1]
    with X hX hlogX hX1
  intro M hM hlogM hlarge hscale P hP f hf V hV hMV U hU hsep hlargeU
  have hM0:0 < (M:ℝ):=by exact_mod_cast (show 0< M by omega)
  obtain ⟨hlo,hhi,hr⟩:=zfk hX1 hlogM hM0
  apply hX M (zbg X M) hM hlo hhi hscale P
    (fun p => f p/(p:ℂ)) (fun p hp => (hP p hp).1) (fun p hp => (hP p hp).2.2)
    X V (by linarith) le_rfl hV _ U hU hsep hlargeU
  exact zfl hlogX hM0 hlarge hr hMV
    (ziI M (by omega) P hP f hf)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem zfB (P Q:ℝ) (_hP:2*Real.exp 1≤P)
    (_hPQ:P≤Q) (hlogP:1≤Real.log P) (hQ:1≤Real.log Q)
    (hH:2≤zar P Q (1/12)) :
    ∀ᶠ X:ℝ in atTop,let J:=zaB Q (Real.sqrt (Real.log X)) hQ
      let D:=zaJ P Q (1/12)
      0 < J ∧ ∀ k ∈ D.bins (J-1),∀ f:ℕ → ℂ,zad f →
        ∀ U:Finset ℝ,(∀ t ∈ U,|t| ≤ X) →
        (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) →
        (∀ t ∈ U,D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖) →
        (U.card:ℝ)≤X^(5/12:ℝ):=by
  filter_upwards [zfC P Q hlogP hQ,zgq,
    zfm,eventually_ge_atTop 1] with X hlast hscale hsamples hX1
  let J:=zaB Q (Real.sqrt (Real.log X)) hQ
  let D:=zaJ P Q (1/12)
  change 8≤J ∧ (Real.log X)^(1/4:ℝ)≤Real.log (zao P Q J) at hlast
  have hJ:0 < J:=by omega
  have hJid:J-1+1=J:=by omega
  refine ⟨hJ,?_⟩
  intro k hk f hf U hU hsep hlarge
  change k ∈ D.bins (J-1) at hk
  change ∀ t ∈ U,D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖ at hlarge
  let H:=zaH P Q (1/12) J
  let L:=zas H k
  let M:=⌈2*L⌉₊
  have hH2:2≤H:=by
    simpa only [hJid] using zeO hH (J-1)
  have hH0:0 < H:=by linarith
  have hk' : k ∈ zbY H (zao P Q J) (zah Q J):=by
    change k ∈ zbY (zaH P Q (1/12) (J-1+1))
      (zao P Q (J-1+1)) (zah Q (J-1+1)) at hk
    simpa only [hJid] using hk
  have hp0:0 < zao P Q J:=Real.exp_pos _
  have hu1:1≤zah Q J:=by
    unfold zah
    apply Real.one_le_exp
    positivity
  have hends:=zcV (show 1≤ H by linarith) hp0 hu1 hk'
  change Real.exp (-1)*zao P Q J≤L ∧ L≤zah Q J at hends
  have hLl:Real.exp ((Real.log X)^(1/4:ℝ)-1)≤L:=by
    apply le_trans (b:=Real.exp (Real.log (zao P Q J)-1))
    · exact Real.exp_le_exp.mpr (by linarith [hlast.2])
    · have he:Real.exp (Real.log (zao P Q J)-1) =
          Real.exp (-1)*zao P Q J:=by
        rw [sub_eq_add_neg,Real.exp_add,Real.exp_log hp0,mul_comm]
      rw [he]
      exact hends.1
  have hLu:L≤Real.exp (Real.sqrt (Real.log X)):=hends.2.trans
    (by simpa only [hJid] using zcx Q _ hQ (show J-1< J by omega))
  obtain ⟨hM2,hlogM,hMlarge,hMsmall⟩:=hscale L hLl hLu
  have hMlo:2*L≤(M:ℝ):=Nat.le_ceil _
  have hL1:1≤L:=zhK hH0 k
  have hMhi:(M:ℝ)≤3*L:=by
    have hh:=Nat.ceil_lt_add_one (show 0≤2*L by positivity)
    dsimp [M]
    linarith
  have hV:(M:ℝ)^(-1/6:ℝ)≤D.threshold (J-1) k:=by
    have hM0:0 < (M:ℝ):=by exact_mod_cast (show 0< M by omega)
    have hl0:0≤Real.log L:=Real.log_nonneg hL1
    have hlM:Real.log L≤Real.log (M:ℝ):=Real.log_le_log (by linarith) (by linarith)
    have he:=(zgQ (by norm_num:(0:ℝ)≤1/12) (J-1)).2
    dsimp only [D,zaJ]
    rw [hJid]
    change (M:ℝ)^(-1/6:ℝ)≤Real.exp (-zbq (1/12) (J-1)*Real.log L)
    rw [Real.rpow_def_of_pos hM0]
    apply Real.exp_le_exp.mpr
    nlinarith
  apply hsamples M hM2 hlogM hMlarge hMsmall
    ((D.primes (J-1)).filter (fun p => D.bin (J-1) p=k)) _ f hf
    (D.threshold (J-1) k) (Real.exp_pos _) hV U hU hsep hlarge
  intro p hp
  obtain ⟨hp,hpk⟩:=mem_filter.mp hp
  have hpprime:p.Prime:=zbD hp
  have hb:=zhA hH2 hpprime.one_le
  have hpk' : zaG H p=k:=by simpa only [D,zaJ,hJid,H] using hpk
  rw [hpk'] at hb
  change L≤(p:ℝ) ∧ (p:ℝ)≤2*L at hb
  refine ⟨hpprime,by linarith,?_⟩
  exact_mod_cast hb.2.trans hMlo
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
lemma zfD (P Q η:ℝ) (hQ:1≤Real.log Q) :
    ∀ᶠ X:ℝ in atTop,let J:=zaB Q (Real.sqrt (Real.log X)) hQ
      ((zaJ P Q η).bins (J-1)).card ≤
        zar P Q η*(Real.log X)^2+1:=by
  have hJ:=(zcz Q hQ).comp
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
  filter_upwards [hJ.eventually (eventually_ge_atTop 1),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hJX hlogX
  let J:=zaB Q (Real.sqrt (Real.log X)) hQ
  have hJ1:1≤J:=hJX
  have hJid:J-1+1=J:=by omega
  let U:=zah Q J
  let H:=zaH P Q η J
  have hH0:0≤H:=(zgR P Q η hJ1).le
  have hU1:1≤U:=by
    dsimp [U,zah]
    apply Real.one_le_exp
    positivity
  have hsmallU:U≤Real.exp (Real.sqrt (Real.log X)):=by
    simpa only [hJid] using zcx Q _ hQ (show J-1< J by omega)
  have hlogU:Real.log U≤Real.sqrt (Real.log X):=by
    have hh:=Real.log_le_log (by linarith:0< U) hsmallU
    simpa only [Real.log_exp] using hh
  have hJs:(J:ℝ)≤Real.sqrt (Real.log X):=
    (zcP Q J hJ1 hQ).trans hlogU
  have hJsq:(J:ℝ)^2≤Real.log X:=by
    have hh:=pow_le_pow_left₀ (Nat.cast_nonneg J) hJs 2
    simpa only [Real.sq_sqrt (by linarith:0≤ Real.log X)] using hh
  have hsqrt:Real.sqrt (Real.log X)≤Real.log X:=by
    apply (Real.sqrt_le_iff).mpr
    constructor
    · linarith
    · nlinarith
  have hHle:H≤zar P Q η*Real.log X:=by
    dsimp [H,zaH]
    nlinarith [zbo P Q η]
  have hc:=zcU (P:=zao P Q J) hH0 hU1
  change ((Icc ⌊H*Real.log (zao P Q J)⌋₊ ⌊H*Real.log U⌋₊).card:ℝ) ≤
    H*Real.log U+1 at hc
  change (((zaJ P Q η).bins (J-1)).card:ℝ) ≤ _
  simp only [zaJ,hJid]
  change ((Icc ⌊H*Real.log (zao P Q J)⌋₊ ⌊H*Real.log U⌋₊).card:ℝ) ≤ _
  apply hc.trans
  have hb:=mul_le_mul hHle (hlogU.trans hsqrt) (Real.log_nonneg hU1)
    (mul_nonneg (zbo P Q η).le (by linarith:0≤ Real.log X))
  nlinarith
theorem zeN (P Q:ℝ) (hP:2*Real.exp 1≤P)
    (hPQ:P≤Q) (hlogP:1≤Real.log P) (hQ:1≤Real.log Q)
    (hH:2≤zar P Q (1/12)) :
    ∀ᶠ X:ℝ in atTop,let J:=zaB Q (Real.sqrt (Real.log X)) hQ
      let D:=zaJ P Q (1/12)
      ∀ f:ℕ → ℂ,zad f → ∀ S:Finset ℝ,
      (∀ t ∈ S,|t| ≤ X) →
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ S,t ∈ zbC D.bins (D.polynomial f) D.threshold J) →
      (S.card:ℝ)≤(zar P Q (1/12)*(Real.log X)^2+1)*X^(5/12:ℝ):=by
  filter_upwards [zfB P Q hP hPQ hlogP hQ hH,
    zfD P Q (1/12) hQ,eventually_ge_atTop (1:ℝ)] with X hbin hcount hX
  let J:=zaB Q (Real.sqrt (Real.log X)) hQ
  let D:=zaJ P Q (1/12)
  change 0< J ∧ _ at hbin
  dsimp only
  intro f hf S hS hsep hres
  let E:=fun k => S.filter (fun t => D.threshold (J-1) k ≤ ‖D.polynomial f (J-1) k t‖)
  have hcover:S ⊆ (D.bins (J-1)).biUnion E:=by
    intro t ht
    obtain ⟨k,hk,hkt⟩:=zhE D.bins (D.polynomial f) D.threshold
      (show J-1< J by omega) (hres t ht)
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨ht,hkt.le⟩⟩
  have hbound (k:ℕ) (hk:k ∈ D.bins (J-1)):((E k).card:ℝ)≤X^(5/12:ℝ):=by
    apply hbin.2 k hk f hf (E k)
    · intro t ht
      exact hS t (mem_filter.mp ht).1
    · intro x hx y hy hxy
      exact hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
    · intro t ht
      exact (mem_filter.mp ht).2
  calc
    (S.card:ℝ)≤(((D.bins (J-1)).biUnion E).card:ℝ):=by exact_mod_cast card_le_card hcover
    _ ≤ ∑ k ∈ D.bins (J-1),((E k).card:ℝ):=by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _k ∈ D.bins (J-1),X^(5/12:ℝ):=sum_le_sum hbound
    _=((D.bins (J-1)).card:ℝ)*X^(5/12:ℝ):=by simp
    _ ≤ _:=mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg (by linarith) _)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
open scoped Classical
lemma zjy {E:Set ℝ} (F:ℝ → ℝ)
    (hF:IntegrableOn F E) (hF0 : ∀ x ∈ E,0≤F x)
    (hE:volume E ≠ 0) (hEf:volume E ≠ ⊤) (hE1:volume.real E≤1) :
    ∃ x ∈ E,(∫ t in E,F t)≤F x:=by
  obtain ⟨x,hx,havg⟩:=exists_setAverage_le hE hEf hF
  have hr:0 < volume.real E:=ENNReal.toReal_pos hE hEf
  rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul] at havg
  exact ⟨x,hx,((div_le_iff₀ hr).mp havg).trans
    (mul_le_of_le_one_right (hF0 x hx) hE1)⟩
theorem ziZ (I:Finset ℕ) (E:ℕ → Set ℝ)
    (S:Set ℝ) (F:ℝ → ℝ) (B:ℝ)
    (hF : ∀ i ∈ I,IntegrableOn F (E i)) (hF0 : ∀ x ∈ S,0≤F x)
    (hES : ∀ i ∈ I,E i ⊆ S)
    (hEf : ∀ i ∈ I,volume (E i) ≠ ⊤)
    (hE1 : ∀ i ∈ I,volume.real (E i)≤1)
    (hsep : ∀ i ∈ I,∀ j ∈ I,i ≠ j → ∀ x ∈ E i,∀ y ∈ E j,1 ≤ |x-y|)
    (hsample : ∀ U:Finset ℝ,(∀ x ∈ U,x ∈ S) →
      (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) → (∑ x ∈ U,F x)≤B) :
    (∑ i ∈ I,∫ t in E i,F t)≤B:=by
  let J:=I.filter (fun i => volume (E i) ≠ 0)
  have hex : ∀ i ∈ J,∃ x ∈ E i,(∫ t in E i,F t)≤F x:=by
    intro i hi
    obtain ⟨hi,hz⟩:=mem_filter.mp hi
    exact zjy F (hF i hi) (fun x hx => hF0 x (hES i hi hx))
      hz (hEf i hi) (hE1 i hi)
  let pick:ℕ → ℝ:=fun i => if hi:i ∈ J then (hex i hi).choose else 0
  have hpick : ∀ i ∈ J,pick i ∈ E i ∧ (∫ t in E i,F t)≤F (pick i):=by
    intro i hi
    dsimp only [pick]
    rw [dif_pos hi]
    exact (hex i hi).choose_spec
  have hinj:Set.InjOn pick J:=by
    intro i hi j hj hij
    by_contra hne
    have hh:=hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne
      (pick i) (hpick i hi).1 (pick j) (hpick j hj).1
    rw [hij,sub_self,abs_zero] at hh
    norm_num at hh
  have hsum:(∑ i ∈ I,∫ t in E i,F t) = ∑ i ∈ J,∫ t in E i,F t:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro i hi hij
    have hz:volume (E i)=0:=by
      by_contra hz
      exact hij (mem_filter.mpr ⟨hi,hz⟩)
    rw [Measure.restrict_eq_zero.mpr hz]
    simp
  rw [hsum]
  calc
    _ ≤ ∑ i ∈ J,F (pick i):=sum_le_sum (fun i hi => (hpick i hi).2)
    _ = ∑ x ∈ J.image pick,F x:=(sum_image hinj).symm
    _≤B:=hsample _ (by
      intro x hx
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      exact hES i (mem_filter.mp hi).1 (hpick i hi).1) (by
      intro x hx y hy hxy
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hx
      obtain ⟨j,hj,rfl⟩:=mem_image.mp hy
      exact hsep i (mem_filter.mp hi).1 j (mem_filter.mp hj).1
        (fun hij => hxy (congrArg pick hij)) (pick i) (hpick i hi).1 (pick j) (hpick j hj).1)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory Function
open scoped Classical
lemma zjw {a:ℝ} {M:ℕ} {S:Set ℝ}
    (hS:S ⊆ Set.Ico a (a+M)) :
    S = ⋃ j ∈ range M,S ∩ Set.Ico (a+j) (a+(j+1:ℕ)):=by
  ext t
  constructor
  · intro ht
    have hs:=hS ht
    let j:=⌊t-a⌋₊
    have hta:0≤t-a:=by linarith [hs.1]
    have hj:j < M:=(Nat.floor_lt hta).mpr (by linarith [hs.2])
    have hlo:=Nat.floor_le hta
    have hhi:=Nat.lt_floor_add_one (t-a)
    refine Set.mem_iUnion₂.mpr ⟨j,mem_range.mpr hj,ht,?_,?_⟩
    · dsimp [j]
      linarith
    · change t < a+(j+1:ℕ)
      push_cast
      dsimp [j]
      linarith
  · intro ht
    obtain ⟨j,_,ht⟩:=Set.mem_iUnion₂.mp ht
    exact ht.1
lemma zjx (a:ℝ) {i j:ℕ}
    (hp:i%2=j%2) (hne:i≠j) {x y:ℝ}
    (hx:x ∈ Set.Ico (a+i) (a+(i+1:ℕ)))
    (hy:y ∈ Set.Ico (a+j) (a+(j+1:ℕ))):1 ≤ |x-y|:=by
  rcases lt_or_gt_of_ne hne with hij | hji
  · have hgap:i+2≤j:=by omega
    have hgr:(i:ℝ)+2≤j:=by exact_mod_cast hgap
    have hxi:x < a+(i:ℝ)+1:=by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hx.2
    have hyl:a+(j:ℝ)≤y:=hy.1
    have hh:1≤y-x:=by linarith
    exact hh.trans (by simpa only [abs_sub_comm] using le_abs_self (y-x))
  · have hgap:j+2≤ i:=by omega
    have hgr:(j:ℝ)+2≤ i:=by exact_mod_cast hgap
    have hyj:y < a+(j:ℝ)+1:=by simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hy.2
    have hxl:a+(i:ℝ)≤x:=hx.1
    exact (show 1≤x-y by linarith).trans (le_abs_self _)
theorem zfr (S:Set ℝ) (hSm:MeasurableSet S)
    (F:ℝ → ℝ) (hF0 : ∀ x ∈ S,0≤F x) (a:ℝ) (M:ℕ)
    (hS:S ⊆ Set.Ico a (a+M)) (hF:IntegrableOn F (Set.Ico a (a+M))) (B:ℝ)
    (hsample : ∀ U:Finset ℝ,(∀ x ∈ U,x ∈ S) →
      (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) → (∑ x ∈ U,F x)≤B) :
    (∫ x in S,F x)≤2*B:=by
  let E:=fun j:ℕ => S ∩ Set.Ico (a+j) (a+(j+1:ℕ))
  have hEi : ∀ j ∈ range M,IntegrableOn F (E j):=
    fun j _ => hF.mono_set (fun x hx => hS hx.1)
  have hEm : ∀ j ∈ range M,MeasurableSet (E j):=fun _ _ => hSm.inter measurableSet_Ico
  have hEf : ∀ j ∈ range M,volume (E j) ≠ ⊤:=by
    intro j _
    exact ne_top_of_le_ne_top (measure_Ico_lt_top (μ:=volume)).ne
      (measure_mono Set.inter_subset_right)
  have hE1 : ∀ j ∈ range M,volume.real (E j)≤1:=by
    intro j _
    have hh:=measureReal_mono (μ:=volume)
      (show E j ⊆ Set.Ico (a+j) (a+(j+1:ℕ)) from Set.inter_subset_right)
      (measure_Ico_lt_top (μ:=volume)).ne
    rw [Real.volume_real_Ico] at hh
    have he:a+((j+1:ℕ):ℝ)-(a+(j:ℝ))=1:=by push_cast; ring
    simpa only [he,max_eq_left (by norm_num:(0:ℝ)≤1)] using hh
  have hdis:Set.Pairwise (↑(range M)) (Disjoint on E):=by
    intro i hi j hj hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hxL:=hx.2.1
    have hxU:=hx.2.2
    have hyL:=hy.2.1
    have hyU:=hy.2.2
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hh:(i:ℝ)+1≤j:=by exact_mod_cast hij
      push_cast at hxU
      linarith
    · have hh:(j:ℝ)+1≤ i:=by exact_mod_cast hji
      push_cast at hyU
      linarith
  have hI:(∫ x in S,F x) = ∑ j ∈ range M,∫ x in E j,F x:=by
    calc
      _ = ∫ x in ⋃ j ∈ range M,E j,F x:=by
        rw [← zjw hS]
      _ = _:=integral_biUnion_finset (range M) hEm hdis hEi
  let I₀:=(range M).filter (fun j => j%2=0)
  let I₁:=(range M).filter (fun j => ¬j%2=0)
  have hclass (I:Finset ℕ) (hI:I ⊆ range M)
      (hp : ∀ i ∈ I,∀ j ∈ I,i%2=j%2):(∑ j ∈ I,∫ x in E j,F x)≤B:=by
    apply ziZ I E S F B (fun j hj => hEi j (hI hj)) hF0
      (fun _ _ => Set.inter_subset_left) (fun j hj => hEf j (hI hj))
      (fun j hj => hE1 j (hI hj)) _ hsample
    intro i hi j hj hne x hx y hy
    exact zjx a (hp i hi j hj) hne hx.2 hy.2
  have h₀:=hclass I₀ (filter_subset _ _) (by
    intro i hi j hj
    exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have h₁:=hclass I₁ (filter_subset _ _) (by
    intro i hi j hj
    have hi:=(mem_filter.mp hi).2
    have hj:=(mem_filter.mp hj).2
    omega)
  rw [hI,← sum_filter_add_sum_filter_not (range M) (fun j => j%2=0)]
  change (∑ j ∈ I₀,∫ x in E j,F x)+(∑ j ∈ I₁,∫ x in E j,F x)≤2*B
  linarith
theorem zei (S:Set ℝ) (hSm:MeasurableSet S)
    (F:ℝ → ℝ) (hF:Continuous F) (hF0 : ∀ x ∈ S,0≤F x)
    {T:ℝ} (_hT:0≤T) (hS:S ⊆ Set.Ioc (-T) T) (B:ℝ)
    (hsample : ∀ U:Finset ℝ,(∀ x ∈ U,x ∈ S) →
      (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) → (∑ x ∈ U,F x)≤B) :
    (∫ x in S,F x)≤2*B:=by
  let a:=-T-1
  let M:=⌈2*T+2⌉₊
  have hcover:S ⊆ Set.Ico a (a+M):=by
    intro x hx
    obtain ⟨hslo,hshi⟩:=hS hx
    have hc:=Nat.le_ceil (2*T+2)
    dsimp [a,M]
    constructor <;> linarith
  exact zfr S hSm F hF0 a M hcover
    (hF.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self) B hsample
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma zgO (g:ℕ → ℂ) (w:ℕ → ℝ)
    {N:ℕ} {D:ℝ} (hD:0≤D) (hw : ∀ i,0≤w i)
    (hanti:Antitone w)
    (hpartial : ∀ k≤N,‖∑ i ∈ range k,g i‖ ≤ D) :
    ‖∑ i ∈ range N,w i • g i‖ ≤ D*w 0:=by
  have htel (M:ℕ):(∑ i ∈ range M,(w i-w (i+1)))=w 0-w M:=by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ,ih]; ring
  cases N with
  | zero => simpa using mul_nonneg hD (hw 0)
  | succ N =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hterm : ‖w N • (∑ i ∈ range (N+1),g i)‖ ≤ w N*D:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw N)]
      exact mul_le_mul_of_nonneg_left (hpartial _ le_rfl) (hw N)
    have hsum : ‖∑ i ∈ range N,(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖ ≤
        (∑ i ∈ range N,(w i-w (i+1)))*D:=by
      calc
        _ ≤ ∑ i ∈ range N,‖(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖:=norm_sum_le _ _
        _ ≤ ∑ i ∈ range N,(w i-w (i+1))*D:=by
          apply sum_le_sum
          intro i hi
          rw [norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hanti (by omega)))]
          have hiN:i < N:=mem_range.mp hi
          nlinarith [hpartial (i+1) (by omega),hanti (show i≤ i+1 by omega)]
        _ = _:=(sum_mul ..).symm
    calc
      _ ≤ ‖w N • (∑ i ∈ range (N+1),g i)‖ +
          ‖∑ i ∈ range N,(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖:=norm_sub_le _ _
      _≤w N*D+(∑ i ∈ range N,(w i-w (i+1)))*D:=add_le_add hterm hsum
      _=D*w 0:=by rw [htel]; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma zbN {E:Type*} [AddCommMonoid E] (g:ℤ → E)
    (L:ℤ) (N:ℕ) :
    ∑ n ∈ Icc L (L+(N:ℤ)-1),g n = ∑ i ∈ range N,g (L+i):=by
  rw [Int.Icc_eq_finset_map,sum_map]
  simp only [sub_add_cancel,add_sub_cancel_left,Int.toNat_natCast]
  rfl
lemma zgN (g:ℤ → ℂ) (w:ℤ → ℝ)
    (L R:ℤ) {D:ℝ} (hD:0≤D)
    (hw : ∀ n,L≤n → 0≤w n)
    (hanti:AntitoneOn w (Set.Ici L))
    (hpartial : ∀ V,L≤V → V≤R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,w n • g n‖ ≤ D*w L:=by
  by_cases hLR:L≤R
  · let N:=(R+1-L).toNat
    have hN:(N:ℤ)=R+1-L:=Int.toNat_of_nonneg (by omega)
    have hR:R=L+(N:ℤ)-1:=by omega
    rw [hR,zbN]
    have hh:=zgO (fun i => g (L+i))
      (fun i => w (L+i)) hD (fun i => hw _ (by omega))
      (fun i j hij => hanti (by simp) (by simp) (by omega))
      (N:=N) (by
        intro k hk
        by_cases hk0:k=0
        · simpa [hk0] using hD
        · rw [←zbN]
          exact hpartial _ (by omega) (by omega))
    simpa only [Nat.cast_zero,add_zero] using hh
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR),sum_empty,norm_zero]
    exact mul_nonneg hD (hw L le_rfl)
lemma ziR (g:ℤ → ℂ) (L R:ℤ)
    {D σ:ℝ} (hL:0 < L) (hD:0≤D) (hσ:0 ≤ σ)
    (hpartial : ∀ V,L≤V → V≤R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,(((n:ℝ)^(-σ):ℝ):ℂ)*g n‖ ≤ D*(L:ℝ)^(-σ):=by
  have hh:=zgN g (fun n => (n:ℝ)^(-σ)) L R hD
    (fun n hn => Real.rpow_nonneg (by exact_mod_cast (hL.le.trans hn)) _)
    (by
      intro i hi j hj hij
      apply Real.rpow_le_rpow_of_nonpos
      · exact_mod_cast hL.trans_le hi
      · exact_mod_cast hij
      · linarith) hpartial
  simpa only [Complex.real_smul] using hh
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
lemma zfp (g:ℕ → ℂ) (w:ℕ → ℝ)
    {N:ℕ} {D:ℝ} (hD:0≤D) (hw : ∀ i,0≤w i)
    (hmono:Monotone w)
    (hpartial : ∀ k≤N,‖∑ i ∈ range k,g i‖ ≤ D) :
    ‖∑ i ∈ range N,w i • g i‖ ≤ 2*D*w N:=by
  have htel (M:ℕ):(∑ i ∈ range M,(w (i+1)-w i))=w M-w 0:=by
    induction M with
    | zero => simp
    | succ M ih => rw [sum_range_succ,ih]; ring
  cases N with
  | zero => simpa only [range_zero,sum_empty,norm_zero] using
      mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤2) hD) (hw 0)
  | succ N =>
    rw [sum_range_by_parts]
    simp only [Nat.add_sub_cancel]
    have hterm : ‖w N • (∑ i ∈ range (N+1),g i)‖ ≤ w N*D:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hw N)]
      exact mul_le_mul_of_nonneg_left (hpartial _ le_rfl) (hw N)
    have hsum : ‖∑ i ∈ range N,(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖ ≤
        (∑ i ∈ range N,(w (i+1)-w i))*D:=by
      apply (norm_sum_le _ _).trans
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hii:w i≤w (i+1):=hmono (by omega)
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hii)]
      exact mul_le_mul_of_nonneg_left (hpartial _ (by have:=mem_range.mp hi; omega))
        (sub_nonneg.mpr hii)
    calc
      _ ≤ ‖w N • (∑ i ∈ range (N+1),g i)‖ +
          ‖∑ i ∈ range N,(w (i+1)-w i) • (∑ j ∈ range (i+1),g j)‖:=norm_sub_le _ _
      _≤w N*D+(∑ i ∈ range N,(w (i+1)-w i))*D:=add_le_add hterm hsum
      _≤2*D*w (N+1):=by
        rw [htel]
        nlinarith [hw 0,hmono (show N≤N+1 by omega)]
lemma zfo (g:ℤ → ℂ) (w:ℤ → ℝ)
    (L R:ℤ) (hLR:L≤R) {D:ℝ} (hD:0≤D)
    (hw : ∀ n,L≤n → 0≤w n)
    (hmono:MonotoneOn w (Set.Ici L))
    (hpartial : ∀ V,L≤V → V≤R → ‖∑ n ∈ Icc L V,g n‖ ≤ D) :
    ‖∑ n ∈ Icc L R,w n • g n‖ ≤ 2*D*w (R+1):=by
  let N:=(R+1-L).toNat
  have hN:(N:ℤ)=R+1-L:=Int.toNat_of_nonneg (by omega)
  have hR:R=L+(N:ℤ)-1:=by omega
  rw [hR,zbN]
  have hh:=zfp (fun i => g (L+i))
    (fun i => w (L+i)) hD (fun i => hw _ (by omega))
    (fun i j hij => hmono (by simp) (by simp) (by omega)) (N:=N) (by
      intro k hk
      by_cases hk0:k=0
      · simpa [hk0] using hD
      · rw [← zbN]
        exact hpartial _ (by omega) (by omega))
  convert! hh using 1
  congr 2
  omega
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory TwoPointCorrelations
noncomputable def zan (N x:ℝ):ℝ:=
  (N/x)*Real.exp (-2*|Real.log x-Real.log N|)
noncomputable def zbm (N t x:ℝ):ℂ:=
  (zan N x:ℂ)*
    Complex.exp (((-t*(Real.log x-Real.log N):ℝ):ℂ)*Complex.I)
lemma zbA {N x:ℝ} (hN:0≤N) (hx:0≤x) :
    0≤zan N x:=by
  unfold zan
  positivity
lemma zcH {N x:ℝ} (hN:0 < N) (hx:0 < x) (hxN:x≤N) :
    zan N x=x/N:=by
  have hl:=Real.log_le_log hx hxN
  have he:Real.exp (2*(Real.log x-Real.log N))=(x/N)^2:=by
    rw [← Real.log_div hx.ne' hN.ne',show Real.exp (2*Real.log (x/N))=(Real.exp (Real.log (x/N)))^2 by simpa using Real.exp_nat_mul (Real.log (x/N)) 2,Real.exp_log (div_pos hx hN)]
  unfold zan
  rw [abs_of_nonpos (sub_nonpos.mpr hl),show -2* -(Real.log x-Real.log N) =
    2*(Real.log x-Real.log N) by ring,he]
  field_simp
lemma zbn {N x:ℝ} (hN:0 < N) (hxN:N≤x) :
    zan N x=(N/x)^3:=by
  have hx:0 < x:=hN.trans_le hxN
  have hl:=Real.log_le_log hN hxN
  have he:Real.exp (-2*(Real.log x-Real.log N))=(N/x)^2:=by
    rw [show -2*(Real.log x-Real.log N)=2*(Real.log N-Real.log x) by ring,
      ← Real.log_div hN.ne' hx.ne',show Real.exp (2*Real.log (N/x))=(Real.exp (Real.log (N/x)))^2 by simpa using Real.exp_nat_mul (Real.log (N/x)) 2,Real.exp_log (div_pos hN hx)]
  unfold zan
  rw [abs_of_nonneg (sub_nonneg.mpr hl),he]
  ring
lemma zgg {N x:ℝ} (hN:0 < N) (hx:N≤x) (hx2:x≤2*N) :
    (1/8:ℝ)≤zan N x:=by
  rw [zbn hN hx]
  have hxp:0 < x:=hN.trans_le hx
  have hr:(1/2:ℝ)≤N/x:=(le_div_iff₀ hxp).mpr (by linarith)
  have hh:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2) hr 3
  norm_num at hh ⊢
  exact hh
lemma zfT (N t x:ℝ) :
    zbm N t x=x⁻¹ •
      ((N:ℂ)*zap (1/2) (-t) (Real.log x-Real.log N)):=by
  change _=((x⁻¹:ℝ):ℂ)*_
  unfold zbm zan zap
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_inv]
  norm_num
  ring_nf
private lemma zfq (f:ℝ → ℂ) :
    (∫ x in Set.Ioi (0:ℝ),x⁻¹ • f (Real.log x)) = ∫ y,f y:=by
  have hi:Set.InjOn Real.log (Set.Ioi (0:ℝ)):=by
    intro x hx y hy h
    simpa only [Real.exp_log (show 0 < x from hx),Real.exp_log (show 0 < y from hy)]
      using congrArg Real.exp h
  have he:Real.log '' Set.Ioi (0:ℝ)=Set.univ:=by
    ext x
    exact ⟨fun _ => Set.mem_univ x,fun _ => ⟨Real.exp x,Real.exp_pos x,Real.log_exp x⟩⟩
  have hj:=integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun t (ht:t ∈ Set.Ioi (0:ℝ)) =>
      (Real.hasDerivAt_log (ne_of_gt (show 0 < t from ht))).hasDerivWithinAt) hi f
  rw [he,setIntegral_univ] at hj
  rw [hj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change x⁻¹ • f (Real.log x) = |x⁻¹| • f (Real.log x)
  rw [abs_of_pos (inv_pos.mpr (show 0 < x from hx))]
theorem zfs (N t:ℝ) :
    (∫ x in Set.Ioi (0:ℝ),zbm N t x) =
      ((4*N/(4+t^2):ℝ):ℂ):=by
  simp_rw [zfT]
  rw [zfq (fun v =>
    (N:ℂ)*zap (1/2) (-t) (v-Real.log N)),integral_const_mul]
  have he:=integral_add_right_eq_self (μ:=volume)
    (fun v:ℝ => zap (1/2) (-t) v) (-Real.log N)
  change (∫ v:ℝ,zap (1/2) (-t) (v-Real.log N)) = _ at he
  rw [he,zcs (by norm_num:(0:ℝ) < 1/2)]
  push_cast
  field_simp
  ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex
noncomputable def zab (N t x:ℝ):ℂ:=
  (zan N x:ℂ)*Complex.exp (((-Real.log x*t:ℝ):ℂ)*I)
lemma zcJ {x:ℝ} (hx:0 < x) (r t:ℝ) :
    (x:ℂ)^((r:ℂ)-(t:ℂ)*I) =
      ((x^r:ℝ):ℂ)*Complex.exp (((-Real.log x*t:ℝ):ℂ)*I):=by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le]
  rw [show (Real.log x:ℂ)*((r:ℂ)-(t:ℂ)*I) =
    ((Real.log x*r:ℝ):ℂ)+(((-Real.log x*t:ℝ):ℂ)*I) by push_cast; ring,
    Complex.exp_add,← Complex.ofReal_exp,Real.rpow_def_of_pos hx]
lemma zbU {N x:ℝ} (hN:0 < N) (hx:0 < x)
    (hxN:x≤N) (t:ℝ) :
    zab N t x=(1/(N:ℂ))*(x:ℂ)^((1:ℂ)-(t:ℂ)*I):=by
  rw [zab,zcH hN hx hxN,
    (show (x:ℂ)^((1:ℂ)-(t:ℂ)*I) = _ from
      by simpa only [Complex.ofReal_one] using zcJ hx 1 t),Real.rpow_one]
  push_cast
  ring
lemma zbV {N x:ℝ} (hN:0 < N) (hxN:N≤x) (t:ℝ) :
    zab N t x=(N:ℂ)^3*(x:ℂ)^((-3:ℂ)-(t:ℂ)*I):=by
  have hx:=hN.trans_le hxN
  rw [zab,zbn hN hxN,
    show ((-3:ℂ)-(t:ℂ)*I)=(((-3:ℝ):ℂ)-(t:ℂ)*I) by norm_num,
    zcJ hx,Real.rpow_neg hx.le]
  simp only [Real.rpow_ofNat,Complex.ofReal_inv,Complex.ofReal_pow]
  push_cast
  ring
lemma zdo (r t:ℝ) :
    ‖(r:ℂ)-(t:ℂ)*I‖ ≤ |r|+|t|:=by
  simpa only [norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs] using
    norm_sub_le (r:ℂ) ((t:ℂ)*I)
lemma zcB {N a b:ℝ} (hN:0 < N)
    (ha:0 < a) (hab:a≤b) (hbN:b≤N) (t:ℝ) :
    ‖zab N t b-zab N t a‖ ≤
      ((3+|t|)/N)*(b-a):=by
  let s:ℂ:=1-(t:ℂ)*I
  have hs:s.re=1:=by simp [s]
  have hs0:s ≠ 0:=by intro he; rw [he] at hs; simp at hs
  have hder (x:ℝ) (hx:x ∈ Set.Icc a b) :
      HasDerivAt (fun x:ℝ => (1/(N:ℂ))*(x:ℂ)^s)
        ((1/(N:ℂ))*(s*(x:ℂ)^(s-1))) x:=by
    exact (hasDerivAt_ofReal_cpow_const (ha.trans_le hx.1).ne' hs0).const_mul _
  have hbound (x:ℝ) (hx:x ∈ Set.Icc a b) :
      ‖(1/(N:ℂ))*(s*(x:ℂ)^(s-1))‖ ≤ (3+|t|)/N:=by
    rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos (ha.trans_le hx.1)]
    simp only [Complex.sub_re,hs,one_re,sub_self,Real.rpow_zero,mul_one,
      norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
    have hh:=zdo 1 t
    norm_num at hh
    dsimp [s]
    apply (show (1/N)*‖(1:ℂ)-(t:ℂ)*I‖ = ‖(1:ℂ)-(t:ℂ)*I‖/N by ring).trans_le
    exact div_le_div_of_nonneg_right (hh.trans (by linarith)) hN.le
  have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbound (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  rw [zbU hN (ha.trans_le hab) hbN,
    zbU hN ha (hab.trans hbN)]
  exact hh
lemma zcD {N a b:ℝ} (hN:0 < N)
    (hNa:N≤a) (hab:a≤b) (t:ℝ) :
    ‖zab N t b-zab N t a‖ ≤
      ((3+|t|)/N)*(b-a):=by
  let s:ℂ:=-3-(t:ℂ)*I
  have hs:s.re = -3:=by simp [s]
  have hs0:s ≠ 0:=by intro he; rw [he] at hs; norm_num at hs
  have hder (x:ℝ) (hx:x ∈ Set.Icc a b) :
      HasDerivAt (fun x:ℝ => (N:ℂ)^3*(x:ℂ)^s)
        ((N:ℂ)^3*(s*(x:ℂ)^(s-1))) x:=by
    exact (hasDerivAt_ofReal_cpow_const (hN.trans_le (hNa.trans hx.1)).ne' hs0).const_mul _
  have hbound (x:ℝ) (hx:x ∈ Set.Icc a b) :
      ‖(N:ℂ)^3*(s*(x:ℂ)^(s-1))‖ ≤ (3+|t|)/N:=by
    have hxN:N≤x:=hNa.trans hx.1
    have hx0:0 < x:=hN.trans_le hxN
    rw [norm_mul,norm_mul,norm_cpow_eq_rpow_re_of_pos hx0]
    simp only [Complex.sub_re,hs,one_re,show (-3:ℝ)-1 = -4 by norm_num,
      norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
    rw [Real.rpow_neg hx0.le,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    have hh : ‖s‖ ≤ 3+|t|:=by simpa [s] using zdo (-3) t
    have hp:N^4≤x^4:=pow_le_pow_left₀ hN.le hxN 4
    have hfrac:N^3*(x^4)⁻¹≤1/N:=by
      rw [← div_eq_mul_inv,div_le_div_iff₀ (pow_pos hx0 4) hN]
      nlinarith
    calc
      _=(N^3*(x^4)⁻¹)*‖s‖:=by ring
      _≤(1/N)*(3+|t|):=mul_le_mul hfrac hh (norm_nonneg _) (by positivity)
      _ = _:=by ring
  have hh:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hder x hx).hasDerivWithinAt) hbound (convex_Icc a b)
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hh
  rw [zbV hN (hNa.trans hab),zbV hN hNa]
  exact hh
lemma zcg (N t x:ℝ) :
    ‖zab N t x‖ = |zan N x|:=by
  rw [zab,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
lemma zgb (N t:ℝ):zab N t 0=0:=by
  simp [zab,zan]
lemma zdm {N x:ℝ} (hN:0 < N) (hx:0≤x) (t:ℝ) :
    ‖zab N t x‖ ≤ x/N:=by
  rw [zcg,abs_of_nonneg (zbA hN.le hx)]
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [zan]
  by_cases hxN:x≤N
  · exact (zcH hN hx hxN).le
  · have hNx:N≤x:=le_of_not_ge hxN
    rw [zbn hN hNx]
    have hr:N/x≤1:=(div_le_one hx).mpr hNx
    exact (pow_le_one₀ (by positivity) hr).trans ((one_le_div hN).mpr hNx)
lemma zcF {N a b:ℝ} (hN:0 < N)
    (ha:0≤a) (hb:0≤b) (t:ℝ) :
    ‖zab N t b-zab N t a‖ ≤
      ((3+|t|)/N)*|b-a|:=by
  suffices hh : ∀ a b:ℝ,0≤a → a≤b →
      ‖zab N t b-zab N t a‖ ≤
        ((3+|t|)/N)*(b-a) by
    rcases le_total a b with hab | hba
    · simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using hh a b ha hab
    · rw [norm_sub_rev,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hh b a hb hba
  intro a b ha hab
  rcases eq_or_lt_of_le ha with rfl | ha
  · rw [zgb,sub_zero,sub_zero]
    apply (zdm hN hab t).trans
    have hc:1/N≤(3+|t|)/N:=
      div_le_div_of_nonneg_right (by linarith [abs_nonneg t]) hN.le
    simpa only [one_mul,div_mul_eq_mul_div] using mul_le_mul_of_nonneg_right hc hab
  · by_cases hbN:b≤N
    · exact zcB hN ha hab hbN t
    · by_cases hNa:N≤a
      · exact zcD hN hNa hab t
      · have haN:a≤N:=le_of_not_ge hNa
        have hNb:N≤b:=le_of_not_ge hbN
        calc
          _ ≤ ‖zab N t b-zab N t N‖ +
              ‖zab N t N-zab N t a‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
          _≤((3+|t|)/N)*(b-N)+((3+|t|)/N)*(N-a):=add_le_add
            (zcD hN le_rfl hNb t)
            (zcB hN ha haN le_rfl t)
          _ = _:=by ring
lemma zcA {N:ℝ} (hN:0 < N) (t:ℝ) :
    ContinuousOn (zab N t) (Set.Ici 0):=by
  exact (LipschitzOnWith.of_dist_le' (fun a ha b hb => by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using zcF hN hb ha t)).continuousOn
end JointDickman
end OAI

namespace OAI
noncomputable section
namespace Problem337
theorem ziQ (k:ℕ) (Z x:ℝ) :
    iteratedDeriv k (fun y:ℝ => Z/y) x =
      (-1:ℝ)^k*(k.factorial:ℝ)*Z/x^(k+1):=by
  simp only [div_eq_mul_inv]
  rw [iteratedDeriv_const_mul_field,iteratedDeriv_eq_iterate,iter_deriv_inv]
  rw [show (-1 - (k:ℤ)) = -((k+1:ℕ):ℤ) by omega,zpow_neg,zpow_natCast]
  ring
end Problem337
end
end OAI

namespace OAI
noncomputable section
open Set
open scoped ContDiff Topology
namespace Problem337
def zae:List ℝ → (ℝ → ℝ) → ℝ → ℝ
  | [],f => f
  | h :: hs,f => fun x => zae hs f (x+h) - zae hs f x
theorem zbT (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0≤h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (zae hs f) (Ioi 0):=by
  induction hs with
  | nil => exact hf
  | cons h hs ih =>
      have hh:0≤h:=hhs h (by simp)
      have ih':=ih (fun d hd => hhs d (by simp [hd]))
      change ContDiffOn ℝ ∞ (fun x => zae hs f (x+h) - zae hs f x) (Ioi 0)
      apply ContDiffOn.sub _ ih'
      apply ih'.comp (contDiffOn_id.add contDiffOn_const)
      intro x hx
      change 0 < x+h
      change 0 < x at hx
      linarith
theorem zcn (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0≤h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    deriv (zae hs f) x=zae hs (deriv f) x:=by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
      have hh:0≤h:=hhs h (by simp)
      have htail : ∀ d ∈ hs,0≤d:=fun d hd => hhs d (by simp [hd])
      have hcont:=zbT hs htail hf
      have hx' : 0 < x+h:=by linarith
      have hdiff:DifferentiableAt ℝ (zae hs f) x:=
        (hcont.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp)
      have hdiff' : DifferentiableAt ℝ (fun y => zae hs f (y+h)) x:=by
        exact ((hcont.contDiffAt (isOpen_Ioi.mem_nhds hx')).differentiableAt (by simp)).comp x
          (differentiableAt_id.add_const h)
      change deriv (fun y => zae hs f (y+h) - zae hs f y) x = _
      rw [deriv_fun_sub hdiff' hdiff,deriv_comp_add_const]
      change deriv (zae hs f) (x+h) - deriv (zae hs f) x = _
      rw [ih htail,ih htail]
      rfl
      all_goals assumption
theorem zfj (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    ∃ ξ:ℝ,x ≤ ξ ∧ ξ≤x+hs.sum ∧
      zae hs f x=hs.prod*iteratedDeriv hs.length f ξ:=by
  induction hs generalizing f x with
  | nil => exact ⟨x,le_rfl,by simp,by simp [zae]⟩
  | cons h hs ih =>
      have hh:0 < h:=hhs h (by simp)
      have htail : ∀ d ∈ hs,0 < d:=fun d hd => hhs d (by simp [hd])
      have hnonneg : ∀ d ∈ hs,0≤d:=fun d hd => (htail d hd).le
      have hcont:=zbT hs hnonneg hf
      have hcc:Icc x (x+h) ⊆ Ioi 0:=by intro y hy; exact hx.trans_le hy.1
      have hco:Ioo x (x+h) ⊆ Ioi 0:=Ioo_subset_Icc_self.trans hcc
      obtain ⟨c,hc,hderiv⟩:=exists_deriv_eq_slope (zae hs f)
        (by linarith:x < x+h) (hcont.continuousOn.mono hcc)
        ((hcont.differentiableOn (by simp)).mono hco)
      have hc0:0 < c:=hx.trans hc.1
      rw [zcn hs hnonneg hf hc0] at hderiv
      have hden:x+h - x=h:=by ring
      rw [hden] at hderiv
      have hmul:zae (h :: hs) f x=h*zae hs (deriv f) c:=by
        have heq:=(eq_div_iff hh.ne').1 hderiv
        dsimp [zae]
        nlinarith
      have hf' : ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=
        hf.deriv_of_isOpen isOpen_Ioi (by simp)
      obtain ⟨ξ,hcξ,hξ,heq⟩:=ih htail hf' hc0
      refine ⟨ξ,hc.1.le.trans hcξ,?_,?_⟩
      · simp only [List.sum_cons]
        linarith [hc.2]
      · rw [hmul,heq]
        simp only [List.prod_cons,List.length_cons,iteratedDeriv_succ']
        ring
theorem zfw (k:ℕ) (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0≤h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    iteratedDeriv k (zae hs f) x=zae hs (iteratedDeriv k f) x:=by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
      have heq:deriv (zae hs f) =ᶠ[𝓝 x] zae hs (deriv f):=by
        filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
        exact zcn hs hhs hf hy
      rw [iteratedDeriv_succ',heq.iteratedDeriv_eq k]
      rw [ih (hf.deriv_of_isOpen isOpen_Ioi (by simp))]
      rw [iteratedDeriv_succ']
private theorem zjj (k:ℕ) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)):ContDiffOn ℝ ∞ (iteratedDeriv k f) (Ioi 0):=by
  induction k with
  | zero => exact hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by simp)
private theorem zfy (r k:ℕ) (f:ℝ → ℝ) :
    iteratedDeriv r (iteratedDeriv k f)=iteratedDeriv (r+k) f:=by
  induction r with
  | zero => simp
  | succ r ih => simp only [iteratedDeriv_succ,ih,Nat.succ_add]
theorem zfx (k:ℕ) (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) {f:ℝ → ℝ}
    (hf:ContDiffOn ℝ ∞ f (Ioi 0)) {x:ℝ} (hx:0 < x) :
    ∃ ξ:ℝ,x ≤ ξ ∧ ξ≤x+hs.sum ∧
      iteratedDeriv k (zae hs f) x =
        hs.prod*iteratedDeriv (hs.length+k) f ξ:=by
  rw [zfw k hs (fun h hh => (hhs h hh).le) hf hx]
  obtain ⟨ξ,hxξ,hξ,heq⟩:=zfj hs hhs
    (zjj k hf) hx
  refine ⟨ξ,hxξ,hξ,?_⟩
  simpa only [zfy] using heq
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Set Filter Problem337
open scoped Topology ContDiff
lemma zcv (Z:ℝ) :
    ContDiffOn ℝ ∞ (fun y:ℝ => Z*Real.log y) (Ioi 0):=
  contDiffOn_const.mul (Real.contDiffOn_log.mono (fun _ hx => ne_of_gt hx))
lemma zfQ (k:ℕ) (Z:ℝ) {x:ℝ} (hx:0 < x) :
    iteratedDeriv (k+1) (fun y:ℝ => Z*Real.log y) x =
      (-1:ℝ)^k*(k.factorial:ℝ)*Z/x^(k+1):=by
  have he:deriv (fun y:ℝ => Z*Real.log y) =ᶠ[𝓝 x] (fun y => Z/y):=by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    have hd:=(Real.hasDerivAt_log (ne_of_gt hy)).const_mul Z
    simpa only [div_eq_mul_inv] using hd.deriv
  rw [iteratedDeriv_succ',he.iteratedDeriv_eq k]
  exact ziQ k Z x
lemma zcu (a Z:ℝ) :
    ContDiffOn ℝ ∞ (fun y:ℝ => a*y+Z*Real.log y) (Ioi 0):=
  (contDiffOn_const.mul contDiffOn_id).add (zcv Z)
lemma zfP (k:ℕ) (a Z:ℝ)
    {x:ℝ} (hx:0 < x) :
    iteratedDeriv (k+2) (fun y:ℝ => a*y+Z*Real.log y) x =
      (-1:ℝ)^(k+1)*((k+1).factorial:ℝ)*Z/x^(k+2):=by
  have hlin:ContDiffAt ℝ (k+2) (fun y:ℝ => a*y) x:=
    (contDiff_const.mul contDiff_id).contDiffAt
  have hlog:ContDiffAt ℝ (k+2) (fun y:ℝ => Z*Real.log y) x:=
    ((zcv Z).contDiffAt (isOpen_Ioi.mem_nhds hx)).of_le (by
      change (↑((k:ℕ∞)+2):WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)
  rw [iteratedDeriv_fun_add hlin hlog,iteratedDeriv_const_mul_field]
  simp only [iteratedDeriv_fun_id,show k+2 ≠ 0 by omega,show k+2 ≠ 1 by omega,
    ite_false,mul_zero,zero_add]
  exact zfQ (k+1) Z hx
lemma zdB (k:ℕ) (a Z:ℝ)
    {x:ℝ} (hx:0 < x) :
    |iteratedDeriv (k+2) (fun y:ℝ => a*y+Z*Real.log y) x| =
      ((k+1).factorial:ℝ)*|Z|/x^(k+2):=by
  rw [zfP k a Z hx]
  simp [abs_div,abs_mul,abs_pow,abs_of_pos hx]
lemma zfO (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) (a Z:ℝ) {U V x:ℝ}
    (hU:0 < U) (hx:U≤x) (hxV:x+hs.sum≤V) :
    hs.prod*((hs.length+1).factorial:ℝ)*|Z|/V^(hs.length+2) ≤
      |iteratedDeriv 2 (zae hs (fun y => a*y+Z*Real.log y)) x| ∧
    |iteratedDeriv 2 (zae hs (fun y => a*y+Z*Real.log y)) x| ≤
      hs.prod*((hs.length+1).factorial:ℝ)*|Z|/U^(hs.length+2):=by
  obtain ⟨ξ,hxξ,hξ,he⟩:=zfx 2 hs hhs
    (zcu a Z) (hU.trans_le hx)
  have hξ0:0 < ξ:=hU.trans_le (hx.trans hxξ)
  have hp:0≤hs.prod:=List.prod_nonneg (fun h hh => (hhs h hh).le)
  rw [he,abs_mul,abs_of_nonneg hp,
    zdB hs.length a Z hξ0]
  constructor
  · have hpow:=pow_le_pow_left₀ hξ0.le (hξ.trans hxV) (hs.length+2)
    have hd:=div_le_div_of_nonneg_left (by positivity:0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hξ0 _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp
  · have hpow:=pow_le_pow_left₀ hU.le (hx.trans hxξ) (hs.length+2)
    have hd:=div_le_div_of_nonneg_left (by positivity:0≤((hs.length+1).factorial:ℝ)*|Z|)
      (pow_pos hU _) hpow
    simpa only [mul_div_assoc,mul_assoc] using mul_le_mul_of_nonneg_left hd hp
end JointDickman
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337.ExponentialSum
noncomputable def phase (x:ℝ):ℂ:=Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
noncomputable def zaD (x:ℝ):ℂ:=
  -(1:ℂ)/2 - (Real.cot (Real.pi*x):ℂ)*Complex.I/2
lemma phase_norm (x:ℝ) : ‖phase x‖ = 1:=
  Complex.norm_exp_ofReal_mul_I _
lemma phase_add (x y:ℝ):phase (x+y)=phase x*phase y:=by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma zeS {x y:ℝ} (hx:0 < x) (hxy:x≤y) (hy:y < 1) :
    Real.cot (Real.pi*y)≤Real.cot (Real.pi*x):=by
  have hpi:=Real.pi_pos
  have hxpi:0 < Real.pi*x:=mul_pos hpi hx
  have hypi:0 < Real.pi*y:=by nlinarith
  have hxpi' : Real.pi*x < Real.pi:=by nlinarith
  have hypi' : Real.pi*y < Real.pi:=by nlinarith
  have hsx:=Real.sin_pos_of_pos_of_lt_pi hxpi hxpi'
  have hsy:=Real.sin_pos_of_pos_of_lt_pi hypi hypi'
  rw [Real.cot_eq_cos_div_sin,Real.cot_eq_cos_div_sin]
  apply (div_le_div_iff₀ hsy hsx).2
  have hs:0≤Real.sin (Real.pi*y - Real.pi*x):=by
    apply Real.sin_nonneg_of_mem_Icc
    constructor <;> nlinarith
  rw [Real.sin_sub] at hs
  nlinarith
lemma zji {β x:ℝ} (hβ:0 < β) (hlo:β≤x) (hhi:x≤1 - β) :
    2*β≤Real.sin (Real.pi*x):=by
  have hp:=Real.pi_pos
  by_cases hx:x≤1/2
  · have h:=Real.mul_le_sin (x:=Real.pi*x) (by nlinarith) (by nlinarith)
    have heq:2/Real.pi*(Real.pi*x)=2*x:=by field_simp
    rw [heq] at h
    linarith
  · have h:=Real.mul_le_sin (x:=Real.pi*(1 - x)) (by nlinarith) (by nlinarith)
    have heq:2/Real.pi*(Real.pi*(1 - x))=2*(1 - x):=by field_simp
    rw [heq] at h
    have harg:Real.pi*(1 - x)=Real.pi - Real.pi*x:=by ring
    rw [harg,Real.sin_pi_sub] at h
    linarith
lemma zbj {β x:ℝ} (hβ:0 < β) (hlo:β≤x) (hhi:x≤1 - β) :
    |Real.cot (Real.pi*x)| ≤ 1/(2*β):=by
  have hs:=zji hβ hlo hhi
  have hsp:0 < Real.sin (Real.pi*x):=by linarith
  rw [Real.cot_eq_cos_div_sin,abs_div,abs_of_pos hsp]
  exact (div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsp.le).trans
    (one_div_le_one_div_of_le (by positivity) hs)
lemma ziy {x:ℝ} (hx:0 < x) (hx' : x < 1) :
    (phase x - 1)*zaD x=1:=by
  have hs:Real.sin (Real.pi*x) ≠ 0:=ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  unfold phase zaD
  rw [Complex.exp_ofReal_mul_I]
  rw [show 2*Real.pi*x=2*(Real.pi*x) by ring]
  rw [Real.sin_two_mul,Real.cos_two_mul,Real.cot_eq_cos_div_sin]
  simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_ofNat,Complex.ofReal_div]
  have hsc:(Real.sin (Real.pi*x):ℂ)^2+(Real.cos (Real.pi*x):ℂ)^2=1:=by
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi*x)
  have hsC:(Real.sin (Real.pi*x):ℂ) ≠ 0:=by exact_mod_cast hs
  field_simp
  ring_nf
  norm_num only [Complex.ofReal_one,Complex.I_sq]
  linear_combination -2*(Real.cos (Real.pi*x):ℂ)*Complex.I*hsc
lemma zbJ {β x:ℝ} (hβ:0 < β) (hlo:β≤x) (hhi:x≤1 - β) :
    ‖zaD x‖ ≤ 1/2+1/(4*β):=by
  have hc:=zbj hβ hlo hhi
  have hn2 : ‖(2:ℂ)‖ = (2:ℝ):=by norm_num
  calc
    ‖zaD x‖ ≤ ‖-(1:ℂ)/2‖ + ‖(Real.cot (Real.pi*x):ℂ)*Complex.I/2‖:=
      norm_sub_le _ _
    _=1/2 + |Real.cot (Real.pi*x)| / 2:=by
      simp only [norm_div,norm_neg,norm_one,norm_mul,Complex.norm_I,
        Complex.norm_real,Real.norm_eq_abs,hn2,mul_one]
    _≤1/2+(1/(2*β))/2:=by gcongr
    _=1/2+1/(4*β):=by ring
lemma zdp {x y:ℝ} (hx:0 < x) (hxy:x≤y) (hy:y < 1) :
    ‖zaD x - zaD y‖ =
      (Real.cot (Real.pi*x) - Real.cot (Real.pi*y))/2:=by
  have hc:=zeS hx hxy hy
  have heq:zaD x - zaD y =
      (((Real.cot (Real.pi*x) - Real.cot (Real.pi*y))/2:ℝ):ℂ)*(-Complex.I):=by
    unfold zaD
    push_cast
    ring
  rw [heq,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by linarith)]
lemma zdq (f:ℕ → ℝ) (i:ℕ)
    (hlo:0 < f (i+1) - f i) (hhi:f (i+1) - f i < 1) :
    (phase (f (i+1)) - phase (f i))*zaD (f (i+1) - f i)=phase (f i):=by
  have heq:phase (f (i+1))=phase (f i)*phase (f (i+1) - f i):=by
    rw [← phase_add]
    congr 1
    ring
  rw [heq]
  calc
    (phase (f i)*phase (f (i+1) - f i) - phase (f i)) *
        zaD (f (i+1) - f i) =
      phase (f i)*((phase (f (i+1) - f i) - 1)*zaD (f (i+1) - f i)):=by ring
    _=phase (f i):=by rw [ziy hlo hhi,mul_one]
lemma zdA (z w:ℕ → ℂ) (N:ℕ)
    (hstep : ∀ i < N,(z (i+1) - z i)*w i=z i) :
    (∑ i ∈ Finset.range N,z i)=z N*w N - z 0*w 0 +
      ∑ i ∈ Finset.range N,z (i+1)*(w i - w (i+1)):=by
  calc
    (∑ i ∈ Finset.range N,z i) =
        ∑ i ∈ Finset.range N,
          ((z (i+1)*w (i+1) - z i*w i)+z (i+1)*(w i - w (i+1))):=by
      apply Finset.sum_congr rfl
      intro i hi
      have h:=hstep i (Finset.mem_range.mp hi)
      linear_combination -h
    _ = _:=by rw [Finset.sum_add_distrib,Finset.sum_range_sub (fun i => z i*w i)]
lemma zjz (z w:ℕ → ℂ) (N:ℕ)
    (hstep : ∀ i≤N,(z (i+1) - z i)*w i=z i) :
    (∑ i ∈ Finset.range (N+1),z i)=z (N+1)*w N - z 0*w 0 +
      ∑ i ∈ Finset.range N,z (i+1)*(w i - w (i+1)):=by
  rw [Finset.sum_range_succ,zdA z w N (fun i hi => hstep i hi.le)]
  have h:=hstep N le_rfl
  linear_combination -h
theorem zfc (f:ℕ → ℝ) (N:ℕ) (β:ℝ) (hβ:0 < β)
    (hlo : ∀ i≤N,β≤f (i+1) - f i)
    (hhi : ∀ i≤N,f (i+1) - f i≤1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range N,phase (f i)‖ ≤ 2/β:=by
  let d:ℕ → ℝ:=fun i => f (i+1) - f i
  let w:ℕ → ℂ:=fun i => zaD (d i)
  have hdlo : ∀ i≤N,0 < d i:=fun i hi => lt_of_lt_of_le hβ (hlo i hi)
  have hdhi : ∀ i≤N,d i < 1:=by intro i hi; have:=hhi i hi; dsimp [d]; linarith
  have htel:=zdA (fun i => phase (f i)) w N (by
    intro i hi
    exact zdq f i (hdlo i hi.le) (hdhi i hi.le))
  have hvariation:(∑ i ∈ Finset.range N,‖w i - w (i+1)‖) =
      (Real.cot (Real.pi*d 0) - Real.cot (Real.pi*d N))/2:=by
    calc
      (∑ i ∈ Finset.range N,‖w i - w (i+1)‖) =
          ∑ i ∈ Finset.range N,
            (Real.cot (Real.pi*d i) - Real.cot (Real.pi*d (i+1)))/2:=by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN:i < N:=Finset.mem_range.mp hi
        exact zdp (hdlo i hiN.le)
          (hmono (show i≤N from hiN.le) (show i+1≤N by omega) (by omega)) (hdhi (i+1) (by omega))
      _ = _:=by rw [← Finset.sum_div,Finset.sum_range_sub']
  have hc0:=zbj hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hcN:=zbj hβ (hlo N le_rfl) (hhi N le_rfl)
  have hvbound:(∑ i ∈ Finset.range N,‖w i - w (i+1)‖)≤1/(2*β):=by
    rw [hvariation]
    have h0:=(abs_le.mp hc0).2
    have hN:=(abs_le.mp hcN).1
    change Real.cot (Real.pi*d 0) ≤ _ at h0
    change _≤Real.cot (Real.pi*d N) at hN
    linarith
  have hw0:=zbJ hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hwN:=zbJ hβ (hlo N le_rfl) (hhi N le_rfl)
  have hsum : ‖∑ i ∈ Finset.range N,phase (f (i+1))*(w i - w (i+1))‖ ≤
      ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=by
    calc
      _ ≤ ∑ i ∈ Finset.range N,‖phase (f (i+1))*(w i - w (i+1))‖:=norm_sum_le _ _
      _ = _:=by simp only [norm_mul,phase_norm,one_mul]
  have hβle:β≤1:=by have:=hlo 0 (Nat.zero_le N); have:=hhi 0 (Nat.zero_le N); linarith
  have hinv:1≤1/β:=(le_div_iff₀ hβ).2 (by simpa using hβle)
  rw [htel]
  calc
    _ ≤ ‖phase (f N)*w N - phase (f 0)*w 0‖ +
        ‖∑ i ∈ Finset.range N,phase (f (i+1))*(w i - w (i+1))‖:=norm_add_le _ _
    _≤(‖phase (f N)*w N‖ + ‖phase (f 0)*w 0‖) +
        ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=add_le_add (norm_sub_le _ _) hsum
    _=(‖w N‖ + ‖w 0‖) + ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=by
      simp only [norm_mul,phase_norm,one_mul]
    _≤(1/2+1/(4*β))+(1/2+1/(4*β))+1/(2*β):=by
      exact add_le_add (add_le_add hwN hw0) hvbound
    _=1+1/β:=by ring
    _≤1/β+1/β:=by simpa [add_comm] using add_le_add_right hinv (1/β)
    _=2/β:=by ring
theorem zff (f:ℕ → ℝ) (N:ℕ) (β:ℝ) (hβ:0 < β)
    (hlo : ∀ i≤N,β≤f (i+1) - f i)
    (hhi : ∀ i≤N,f (i+1) - f i≤1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range (N+1),phase (f i)‖ ≤ 2/β:=by
  let d:ℕ → ℝ:=fun i => f (i+1) - f i
  let w:ℕ → ℂ:=fun i => zaD (d i)
  have hdlo : ∀ i≤N,0 < d i:=fun i hi => lt_of_lt_of_le hβ (hlo i hi)
  have hdhi : ∀ i≤N,d i < 1:=by intro i hi; have:=hhi i hi; dsimp [d]; linarith
  have htel:=zjz (fun i => phase (f i)) w N (by
    intro i hi
    exact zdq f i (hdlo i hi) (hdhi i hi))
  have hvariation:(∑ i ∈ Finset.range N,‖w i - w (i+1)‖) =
      (Real.cot (Real.pi*d 0) - Real.cot (Real.pi*d N))/2:=by
    calc
      (∑ i ∈ Finset.range N,‖w i - w (i+1)‖) =
          ∑ i ∈ Finset.range N,
            (Real.cot (Real.pi*d i) - Real.cot (Real.pi*d (i+1)))/2:=by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN:i < N:=Finset.mem_range.mp hi
        exact zdp (hdlo i hiN.le)
          (hmono (show i≤N from hiN.le) (show i+1≤N by omega) (by omega)) (hdhi (i+1) (by omega))
      _ = _:=by rw [← Finset.sum_div,Finset.sum_range_sub']
  have hc0:=zbj hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hcN:=zbj hβ (hlo N le_rfl) (hhi N le_rfl)
  have hvbound:(∑ i ∈ Finset.range N,‖w i - w (i+1)‖)≤1/(2*β):=by
    rw [hvariation]
    have h0:=(abs_le.mp hc0).2
    have hN:=(abs_le.mp hcN).1
    change Real.cot (Real.pi*d 0) ≤ _ at h0
    change _≤Real.cot (Real.pi*d N) at hN
    linarith
  have hw0:=zbJ hβ (hlo 0 (Nat.zero_le N)) (hhi 0 (Nat.zero_le N))
  have hwN:=zbJ hβ (hlo N le_rfl) (hhi N le_rfl)
  have hsum : ‖∑ i ∈ Finset.range N,phase (f (i+1))*(w i - w (i+1))‖ ≤
      ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=by
    calc
      _ ≤ ∑ i ∈ Finset.range N,‖phase (f (i+1))*(w i - w (i+1))‖:=norm_sum_le _ _
      _ = _:=by simp only [norm_mul,phase_norm,one_mul]
  have hβle:β≤1:=by have:=hlo 0 (Nat.zero_le N); have:=hhi 0 (Nat.zero_le N); linarith
  have hinv:1≤1/β:=(le_div_iff₀ hβ).2 (by simpa using hβle)
  rw [htel]
  calc
    _ ≤ ‖phase (f (N+1))*w N - phase (f 0)*w 0‖ +
        ‖∑ i ∈ Finset.range N,phase (f (i+1))*(w i - w (i+1))‖:=norm_add_le _ _
    _≤(‖phase (f (N+1))*w N‖ + ‖phase (f 0)*w 0‖) +
        ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=add_le_add (norm_sub_le _ _) hsum
    _=(‖w N‖ + ‖w 0‖) + ∑ i ∈ Finset.range N,‖w i - w (i+1)‖:=by
      simp only [norm_mul,phase_norm,one_mul]
    _≤(1/2+1/(4*β))+(1/2+1/(4*β))+1/(2*β):=by
      exact add_le_add (add_le_add hwN hw0) hvbound
    _=1+1/β:=by ring
    _≤1/β+1/β:=by simpa [add_comm] using add_le_add_right hinv (1/β)
    _=2/β:=by ring
lemma phase_int (q:ℤ):phase (q:ℝ)=1:=by
  unfold phase
  convert! Complex.exp_int_mul_two_pi_mul_I q using 2
  push_cast
  ring
lemma phase_neg (x:ℝ):phase (-x)=(starRingEnd ℂ) (phase x):=by
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring
lemma zdr (x:ℝ) (q:ℤ) (n:ℕ) :
    phase (x - (q:ℝ)*n)=phase x:=by
  have heq:x - (q:ℝ)*n=x+((-(q*(n:ℤ)):ℤ):ℝ):=by
    push_cast
    ring
  rw [heq,phase_add,phase_int,mul_one]
theorem zfe (f:ℕ → ℝ) (N:ℕ) (β:ℝ) (q:ℤ)
    (hβ:0 < β)
    (hlo : ∀ i≤N,(q:ℝ)+β≤f (i+1) - f i)
    (hhi : ∀ i≤N,f (i+1) - f i≤(q:ℝ)+1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range N,phase (f i)‖ ≤ 2/β:=by
  let g:ℕ → ℝ:=fun i => f i - (q:ℝ)*i
  have hg : ∀ i,g (i+1) - g i=(f (i+1) - f i) - q:=by
    intro i
    dsimp [g]
    push_cast
    ring
  have H:=zfc g N β hβ
    (by intro i hi; rw [hg]; have:=hlo i hi; linarith)
    (by intro i hi; rw [hg]; have:=hhi i hi; linarith)
    (by
      intro i hi j hj hij
      dsimp only
      rw [hg,hg]
      exact sub_le_sub_right (hmono hi hj hij) _)
  simpa only [g,zdr] using H
theorem zcq (f:ℕ → ℝ) (N:ℕ) (β:ℝ) (q:ℤ)
    (hβ:0 < β)
    (hlo : ∀ i≤N,(q:ℝ)+β≤f (i+1) - f i)
    (hhi : ∀ i≤N,f (i+1) - f i≤(q:ℝ)+1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range (N+1),phase (f i)‖ ≤ 2/β:=by
  let g:ℕ → ℝ:=fun i => f i - (q:ℝ)*i
  have hg : ∀ i,g (i+1) - g i=(f (i+1) - f i) - q:=by
    intro i
    dsimp [g]
    push_cast
    ring
  have H:=zff g N β hβ
    (by intro i hi; rw [hg]; have:=hlo i hi; linarith)
    (by intro i hi; rw [hg]; have:=hhi i hi; linarith)
    (by
      intro i hi j hj hij
      dsimp only
      rw [hg,hg]
      exact sub_le_sub_right (hmono hi hj hij) _)
  simpa only [g,zdr] using H
theorem zfd (f:ℕ → ℝ) (N:ℕ) (β:ℝ) (q:ℤ)
    (hβ:0 < β)
    (hlo : ∀ i≤N,(q:ℝ)+β≤f (i+1) - f i)
    (hhi : ∀ i≤N,f (i+1) - f i≤(q:ℝ)+1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Iic N) ∨
      AntitoneOn (fun i => f (i+1) - f i) (Set.Iic N)) :
    ‖∑ i ∈ Finset.range (N+1),phase (f i)‖ ≤ 2/β:=by
  rcases hmono with hmono | hanti
  · exact zcq f N β q hβ hlo hhi hmono
  · have H:=zcq (fun i => -f i) N β (-q - 1) hβ
      (by intro i hi; push_cast; have:=hhi i hi; linarith)
      (by intro i hi; push_cast; have:=hlo i hi; linarith)
      (by
        intro i hi j hj hij
        have:=hanti hi hj hij
        dsimp only
        linarith)
    simpa only [phase_neg,← map_sum,Complex.norm_conj] using H
theorem first_derivative_sum_bound_Icc (f:ℕ → ℝ) (a b:ℕ) (β:ℝ) (q:ℤ)
    (hβ:0 < β)
    (hlo : ∀ i,a≤ i → i≤b → (q:ℝ)+β≤f (i+1) - f i)
    (hhi : ∀ i,a≤ i → i≤b → f (i+1) - f i≤(q:ℝ)+1 - β)
    (hmono:MonotoneOn (fun i => f (i+1) - f i) (Set.Icc a b) ∨
      AntitoneOn (fun i => f (i+1) - f i) (Set.Icc a b)) :
    ‖∑ i ∈ Finset.Icc a b,phase (f i)‖ ≤ 2/β:=by
  by_cases hab:a≤b
  · have H:=zfd (fun i => f (a+i)) (b - a) β q hβ
      (by
        intro i hi
        simpa only [Nat.add_assoc] using hlo (a+i) (by omega) (by omega))
      (by
        intro i hi
        simpa only [Nat.add_assoc] using hhi (a+i) (by omega) (by omega))
      (by
        rcases hmono with hm | hm
        · left
          intro i hi j hj hij
          dsimp only
          simpa only [Nat.add_assoc] using hm
            (show a+i ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a+j ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a+i≤a+j by omega)
        · right
          intro i hi j hj hij
          dsimp only
          simpa only [Nat.add_assoc] using hm
            (show a+i ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a+j ∈ Set.Icc a b by constructor <;> simp only [Set.mem_Iic] at hi hj <;> omega)
            (show a+i≤a+j by omega))
    have hset:Finset.Icc a b=Finset.Ico a (b+1):=by
      ext i
      simp only [Finset.mem_Icc,Finset.mem_Ico]
      omega
    rw [hset,Finset.sum_Ico_eq_sum_range]
    have hlen:b+1 - a=b - a+1:=by omega
    rw [hlen]
    exact H
  · have he:Finset.Icc a b = ∅:=Finset.Icc_eq_empty (by omega)
    rw [he]
    simp only [Finset.sum_empty,norm_zero]
    positivity
end Problem337.ExponentialSum
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open Classical
namespace Problem337
theorem zdx (s:Finset ℤ) (f:ℤ → ℝ)
    (lam u v:ℝ) (hlam:0 < lam) (huv:u≤v)
    (hsep : ∀ i ∈ s,∀ j ∈ s,i≤j → lam*((j:ℝ) - i)≤f j - f i)
    (hrange : ∀ i ∈ s,u≤f i ∧ f i≤v) :
    (s.card:ℝ)≤(v - u)/lam+1:=by
  classical
  by_cases hs:s.Nonempty
  · let a:=s.min' hs
    let b:=s.max' hs
    have ha:a ∈ s:=s.min'_mem hs
    have hb:b ∈ s:=s.max'_mem hs
    have hab:a≤b:=s.min'_le b hb
    have hsub:s ⊆ Finset.Icc a b:=by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
    have hcard:(s.card:ℝ)≤(b:ℝ) - a+1:=by
      calc
        (s.card:ℝ)≤((Finset.Icc a b).card:ℝ):=by
          exact_mod_cast Finset.card_le_card hsub
        _=(b:ℝ) - a+1:=by
          have h:=Int.card_Icc_of_le a b (by omega)
          exact_mod_cast (show ((Finset.Icc a b).card:ℤ)=b - a+1 by omega)
    have hg:=hsep a ha b hb hab
    have ha':=(hrange a ha).1
    have hb':=(hrange b hb).2
    have hdiff:(b:ℝ) - a≤(v - u)/lam:=by
      apply (le_div_iff₀ hlam).mpr
      nlinarith
    linarith
  · have hempty:s = ∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    simp only [hempty,Finset.card_empty,Nat.cast_zero]
    positivity
theorem zjc (s:Finset ℤ) (f:ℤ → ℝ)
    (lam β L U:ℝ) (hlam:0 < lam) (hβ:0 ≤ β) (hLU:L≤U)
    (hsep : ∀ i ∈ s,∀ j ∈ s,i≤j → lam*((j:ℝ) - i)≤f j - f i)
    (hrange : ∀ i ∈ s,L≤f i ∧ f i≤U) :
    ((s.filter fun i => ∃ q:ℤ,|f i - q| ≤ β).card:ℝ) ≤
      (U - L+2*β+1)*(2*β/lam+1):=by
  classical
  let centers:Finset ℤ:=Finset.Icc ⌈L - β⌉ ⌊U+β⌋
  let fiber (q:ℤ):Finset ℤ:=s.filter fun i => |f i - q| ≤ β
  have hcover:(s.filter fun i => ∃ q:ℤ,|f i - q| ≤ β) ⊆ centers.biUnion fiber:=by
    intro i hi
    obtain ⟨his,q,hq⟩:=Finset.mem_filter.mp hi
    have hq':=abs_le.mp hq
    have hi':=hrange i his
    apply Finset.mem_biUnion.mpr
    refine ⟨q,?_,Finset.mem_filter.mpr ⟨his,hq⟩⟩
    apply Finset.mem_Icc.mpr
    constructor
    · apply Int.ceil_le.mpr
      linarith
    · apply Int.le_floor.mpr
      linarith
  have hfiber (q:ℤ):((fiber q).card:ℝ)≤2*β/lam+1:=by
    have h:=zdx (fiber q) f lam ((q:ℝ) - β) ((q:ℝ)+β)
      hlam (by linarith)
      (fun i hi j hj hij => hsep i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij)
      (fun i hi => by
        have h:=abs_le.mp (Finset.mem_filter.mp hi).2
        constructor <;> linarith)
    convert! h using 1; ring
  have hcenters:(centers.card:ℝ)≤U - L+2*β+1:=by
    have h:=zdx centers (fun q => (q:ℝ)) 1 (L - β) (U+β)
      (by norm_num) (by linarith) (fun i _ j _ _ => by ring_nf; exact le_rfl)
      (fun q hq => by
        have hq':=Finset.mem_Icc.mp hq
        exact ⟨Int.ceil_le.mp hq'.1,Int.le_floor.mp hq'.2⟩)
    convert! h using 1; ring
  calc
    ((s.filter fun i => ∃ q:ℤ,|f i - q| ≤ β).card:ℝ) ≤
        ((centers.biUnion fiber).card:ℝ):=by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ q ∈ centers,((fiber q).card:ℝ):=by
      exact_mod_cast (Finset.card_biUnion_le (s:=centers) (t:=fiber))
    _ ≤ ∑ _q ∈ centers,(2*β/lam+1):=
      Finset.sum_le_sum (fun q _ => hfiber q)
    _=(centers.card:ℝ)*(2*β/lam+1):=by
      simp
      ring
    _≤(U - L+2*β+1)*(2*β/lam+1):=
      mul_le_mul_of_nonneg_right hcenters (by positivity)
end Problem337
end
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337
theorem zgM {α:Type*} [LinearOrder α]
    (d:ℕ → α) (hd:Monotone d) (N:ℕ) (L R:α) :
    ∃ a b:ℕ,a≤b ∧ b≤N ∧
      (Finset.range N).filter (fun j => L≤d j ∧ d j≤R)=Finset.Ico a b:=by
  classical
  let s:=(Finset.range N).filter (fun j => L≤d j ∧ d j≤R)
  by_cases hs:s.Nonempty
  · let a:=s.min' hs
    let b:=s.max' hs
    have ha:a ∈ s:=Finset.min'_mem _ hs
    have hb:b ∈ s:=Finset.max'_mem _ hs
    have hab:a≤b:=Finset.min'_le _ _ hb
    have hbN:b < N:=Finset.mem_range.mp (Finset.mem_filter.mp hb).1
    refine ⟨a,b+1,by omega,by omega,?_⟩
    change s=Finset.Ico a (b+1)
    ext j
    constructor
    · intro hj
      exact Finset.mem_Ico.mpr ⟨Finset.min'_le _ _ hj,Nat.lt_succ_iff.mpr (Finset.le_max' _ _ hj)⟩
    · intro hj
      rcases Finset.mem_Ico.mp hj with ⟨haj,hjb⟩
      have hjb' : j≤b:=Nat.lt_succ_iff.mp hjb
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (lt_of_le_of_lt hjb' hbN),?_⟩
      exact ⟨(Finset.mem_filter.mp ha).2.1.trans (hd haj),
        (hd hjb').trans (Finset.mem_filter.mp hb).2.2⟩
  · refine ⟨0,0,le_rfl,Nat.zero_le _,?_⟩
    simpa only [Finset.Ico_self] using Finset.not_nonempty_iff_eq_empty.mp hs
theorem ziw {α:Type*} [LinearOrder α]
    (d:ℕ → α) (hd:Monotone d) (N:ℕ) (L R:α)
    (z:ℕ → ℂ) (C:ℝ)
    (hcancel : ∀ a b:ℕ,a≤b → b≤N →
      (∀ j ∈ Finset.Ico a b,L≤d j ∧ d j≤R) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ (Finset.range N).filter (fun j => L≤d j ∧ d j≤R),z j‖ ≤ C:=by
  classical
  obtain ⟨a,b,hab,hbN,heq⟩:=zgM d hd N L R
  rw [heq]
  apply hcancel a b hab hbN
  intro j hj
  rw [← heq] at hj
  exact (Finset.mem_filter.mp hj).2
noncomputable def zaQ (d:ℕ → ℝ) (N:ℕ) (β:ℝ) (k:ℤ):Finset ℕ:=by
  classical
  exact (Finset.range N).filter (fun j => (k:ℝ)+β≤d j ∧ d j≤(k:ℝ)+1 - β)
lemma zix (d:ℕ → ℝ) (N:ℕ)
    (β:ℝ) (hβ:0 < β):Pairwise (fun k l:ℤ =>
      Disjoint (zaQ d N β k) (zaQ d N β l)):=by
  classical
  intro k l hkl
  apply Finset.disjoint_left.mpr
  intro j hjk hjl
  have hk:=(Finset.mem_filter.mp hjk).2
  have hl:=(Finset.mem_filter.mp hjl).2
  rcases lt_or_gt_of_ne hkl with hlt | hgt
  · have hgap:(k:ℝ)+1≤(l:ℝ):=by
      exact_mod_cast (show k+1≤l by omega)
    linarith
  · have hgap:(l:ℝ)+1≤(k:ℝ):=by
      exact_mod_cast (show l+1≤k by omega)
    linarith
theorem zit
    (d:ℕ → ℝ) (hd:Monotone d) (N:ℕ) (β:ℝ) (hβ:0 < β)
    (K:Finset ℤ) (z:ℕ → ℂ) (C:ℝ)
    (hz : ∀ j < N,‖z j‖ ≤ 1)
    (hcancel : ∀ k ∈ K,∀ a b:ℕ,a≤b → b≤N →
      (∀ j ∈ Finset.Ico a b,(k:ℝ)+β≤d j ∧ d j≤(k:ℝ)+1 - β) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N,z j‖ ≤
      ((Finset.range N \ K.biUnion (zaQ d N β)).card:ℝ) +
        (K.card:ℝ)*C:=by
  classical
  let G:=K.biUnion (zaQ d N β)
  have hsub:G ⊆ Finset.range N:=by
    intro j hj
    obtain ⟨k,hk,hjk⟩:=Finset.mem_biUnion.mp hj
    exact (Finset.mem_filter.mp hjk).1
  have hdisj:(K:Set ℤ).PairwiseDisjoint (zaQ d N β):=by
    intro k hk l hl hkl
    exact zix d N β hβ hkl
  have hgood : ‖∑ j ∈ G,z j‖ ≤ (K.card:ℝ)*C:=by
    change ‖∑ j ∈ K.biUnion (zaQ d N β),z j‖ ≤ _
    rw [Finset.sum_biUnion hdisj]
    calc
      _ ≤ ∑ k ∈ K,‖∑ j ∈ zaQ d N β k,z j‖:=norm_sum_le _ _
      _ ≤ ∑ _k ∈ K,C:=by
        apply Finset.sum_le_sum
        intro k hk
        exact ziw d hd N ((k:ℝ)+β) ((k:ℝ)+1 - β)
          z C (hcancel k hk)
      _ = _:=by simp
  have hbad : ‖∑ j ∈ Finset.range N \ G,z j‖ ≤ ((Finset.range N \ G).card:ℝ):=by
    calc
      _ ≤ ∑ j ∈ Finset.range N \ G,‖z j‖:=norm_sum_le _ _
      _ ≤ ∑ _j ∈ Finset.range N \ G,(1:ℝ):=by
        apply Finset.sum_le_sum
        intro j hj
        exact hz j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)
      _ = _:=by simp
  rw [← Finset.sum_sdiff hsub]
  exact (norm_add_le _ _).trans (add_le_add hbad hgood)
theorem zfh (L U:ℝ) (hLU:L≤U) :
    ((Finset.Icc ⌊L⌋ ⌊U⌋).card:ℝ)≤U - L+2:=by
  have hfloor : ⌊L⌋ ≤ ⌊U⌋:=Int.floor_le_floor hLU
  have hcardZ:=Int.card_Icc_of_le ⌊L⌋ ⌊U⌋ (show ⌊L⌋ ≤ ⌊U⌋ + 1 by omega)
  have hcard:((Finset.Icc ⌊L⌋ ⌊U⌋).card:ℝ)=(⌊U⌋ : ℝ)+1 - (⌊L⌋ : ℝ):=by
    exact_mod_cast hcardZ
  rw [hcard]
  have hU:=Int.floor_le U
  have hL:=Int.lt_floor_add_one L
  linarith
theorem ziz (d:ℕ → ℝ) (N:ℕ) (β L U:ℝ)
    (hrange : ∀ j < N,L≤d j ∧ d j≤U) (j:ℕ)
    (hj:j ∈ Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (zaQ d N β)) :
    ∃ k:ℤ,|d j - (k:ℝ)| < β:=by
  classical
  have hjN:j < N:=Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1
  have hnotmem:=(Finset.mem_sdiff.mp hj).2
  let k:ℤ:=⌊d j⌋
  have hk:k ∈ Finset.Icc ⌊L⌋ ⌊U⌋:=
    Finset.mem_Icc.mpr ⟨Int.floor_le_floor (hrange j hjN).1,
      Int.floor_le_floor (hrange j hjN).2⟩
  have hnot : ¬((k:ℝ)+β≤d j ∧ d j≤(k:ℝ)+1 - β):=by
    intro hgood
    apply hnotmem
    exact Finset.mem_biUnion.mpr ⟨k,hk,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN,hgood⟩⟩
  have hklo:(k:ℝ)≤d j:=Int.floor_le _
  have hkhi:d j < (k:ℝ)+1:=Int.lt_floor_add_one _
  by_cases hleft:d j - (k:ℝ) < β
  · refine ⟨k,?_⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr hklo)]
  · have hleft' : β≤d j - (k:ℝ):=le_of_not_gt hleft
    have hright:(k:ℝ)+1 - β < d j:=by
      apply lt_of_not_ge
      intro hupper
      exact hnot ⟨by linarith,hupper⟩
    refine ⟨k+1,?_⟩
    simp only [Int.cast_add,Int.cast_one]
    rw [abs_of_nonpos (by linarith:d j - ((k:ℝ)+1)≤0)]
    linarith
noncomputable def zaP (d:ℕ → ℝ) (N:ℕ) (β:ℝ):Finset ℕ:=by
  classical
  exact (Finset.range N).filter (fun j => ∃ k:ℤ,|d j - (k:ℝ)| < β)
theorem ziu
    (d:ℕ → ℝ) (hd:Monotone d) (N:ℕ) (β L U:ℝ) (hβ:0 < β)
    (hLU:L≤U) (hrange : ∀ j < N,L≤d j ∧ d j≤U)
    (z:ℕ → ℂ) (B C:ℝ) (hC:0≤C)
    (hz : ∀ j < N,‖z j‖ ≤ 1)
    (hbad:((zaP d N β).card:ℝ)≤B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋,∀ a b:ℕ,a≤b → b≤N →
      (∀ j ∈ Finset.Ico a b,(k:ℝ)+β≤d j ∧ d j≤(k:ℝ)+1 - β) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N,z j‖ ≤ B+(U - L+2)*C:=by
  classical
  have hsub:Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (zaQ d N β) ⊆
      (Finset.range N).filter (fun j => ∃ k:ℤ,|d j - (k:ℝ)| < β):=by
    intro j hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hj).1,
      ziz d N β L U hrange j hj⟩
  have hcard:((Finset.range N \ (Finset.Icc ⌊L⌋ ⌊U⌋).biUnion (zaQ d N β)).card:ℝ) ≤
      ((zaP d N β).card:ℝ):=by
    exact_mod_cast Finset.card_le_card hsub
  have hbad':=hcard.trans hbad
  have hmain:=zit d hd N β hβ
    (Finset.Icc ⌊L⌋ ⌊U⌋) z C hz hcancel
  exact hmain.trans (add_le_add hbad' (mul_le_mul_of_nonneg_right (zfh L U hLU) hC))
theorem ziv
    (d:ℕ → ℝ) (N:ℕ) (hd:MonotoneOn d (Set.Iio N))
    (β L U:ℝ) (hβ:0 < β) (hLU:L≤U)
    (hrange : ∀ j < N,L≤d j ∧ d j≤U)
    (z:ℕ → ℂ) (B C:ℝ) (hC:0≤C)
    (hz : ∀ j < N,‖z j‖ ≤ 1)
    (hbad:((zaP d N β).card:ℝ)≤B)
    (hcancel : ∀ k ∈ Finset.Icc ⌊L⌋ ⌊U⌋,∀ a b:ℕ,a≤b → b≤N →
      (∀ j ∈ Finset.Ico a b,(k:ℝ)+β≤d j ∧ d j≤(k:ℝ)+1 - β) →
      ‖∑ j ∈ Finset.Ico a b,z j‖ ≤ C) :
    ‖∑ j ∈ Finset.range N,z j‖ ≤ B+(U - L+2)*C:=by
  classical
  let e:ℕ → ℝ:=fun j => d (min j (N - 1))
  have heq (j:ℕ) (hj:j < N):e j=d j:=by
    dsimp [e]
    rw [min_eq_left (by omega)]
  have hem:Monotone e:=by
    intro i j hij
    by_cases hN:N=0
    · simp [e,hN]
    · apply hd
      · change min i (N - 1) < N
        have:=min_le_right i (N - 1)
        omega
      · change min j (N - 1) < N
        have:=min_le_right j (N - 1)
        omega
      · exact min_le_min_right _ hij
  have hindices:zaP e N β=zaP d N β:=by
    ext j
    by_cases hj:j < N
    · simp only [zaP,Finset.mem_filter,Finset.mem_range,hj,true_and,heq j hj]
    · simp only [zaP,Finset.mem_filter,Finset.mem_range,hj,false_and]
  apply ziu e hem N β L U hβ hLU
    (fun j hj => by simpa only [heq j hj] using hrange j hj) z B C hC hz
  · simpa only [hindices] using hbad
  · intro k hk a b hab hbN hstrip
    apply hcancel k hk a b hab hbN
    intro j hj
    have hjN:j < N:=lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbN
    simpa only [heq j hjN] using hstrip j hj
end Problem337
end OAI

namespace OAI
namespace Problem337
theorem ziT (A T lam:ℝ)
    (hA:0≤A) (hT:0≤T) (hlam:0 < lam) (hlamone:lam≤1) :
    (A*lam*T+2*Real.sqrt lam+1)*(2*Real.sqrt lam/lam+1) +
      (A*lam*T+2)*(2/Real.sqrt lam+1) ≤
        6*A*T*Real.sqrt lam+6/Real.sqrt lam+9:=by
  have hs:0 < Real.sqrt lam:=Real.sqrt_pos.mpr hlam
  have hsq:(Real.sqrt lam)^2=lam:=Real.sq_sqrt hlam.le
  have hsone:Real.sqrt lam≤1:=by
    nlinarith
  have hlams:lam≤Real.sqrt lam:=by nlinarith
  have hat:0≤A*T:=mul_nonneg hA hT
  have hprod:A*T*lam≤A*T*Real.sqrt lam:=mul_le_mul_of_nonneg_left hlams hat
  have hratio:Real.sqrt lam/lam=1/Real.sqrt lam:=by
    apply (div_eq_div_iff hlam.ne' hs.ne').mpr
    nlinarith
  rw [mul_div_assoc,hratio]
  have heq :
      (A*lam*T+2*Real.sqrt lam+1)*(2*(1/Real.sqrt lam)+1) +
        (A*lam*T+2)*(2/Real.sqrt lam+1) =
      4*A*T*Real.sqrt lam+2*A*T*lam +
        2*Real.sqrt lam+6/Real.sqrt lam+7:=by
    field_simp
    nlinarith [mul_nonneg hat (sq_nonneg (Real.sqrt lam))]
  convert! heq.le.trans (show 4*A*T*Real.sqrt lam+2*A*T*lam +
      2*Real.sqrt lam+6/Real.sqrt lam+7 ≤
      6*A*T*Real.sqrt lam+6/Real.sqrt lam+9 by nlinarith) using 1
end Problem337
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337
theorem ziq (d:ℕ → ℝ) (N:ℕ)
    (lam β L U:ℝ) (hlam:0 < lam) (hβ:0 ≤ β) (hLU:L≤U)
    (hsep : ∀ i < N,∀ j < N,i≤j → lam*((j:ℝ) - i)≤d j - d i)
    (hrange : ∀ i < N,L≤d i ∧ d i≤U) :
    ((zaP d N β).card:ℝ) ≤
      (U - L+2*β+1)*(2*β/lam+1):=by
  classical
  have h:=zjc ((Finset.range N).image Int.ofNat)
    (fun i:ℤ => d i.toNat) lam β L U hlam hβ hLU
    (by
      intro i hi j hj hij
      rcases Finset.mem_image.mp hi with ⟨ii,hii,rfl⟩
      rcases Finset.mem_image.mp hj with ⟨jj,hjj,rfl⟩
      simpa only [Int.ofNat_eq_natCast,Int.toNat_natCast,Int.cast_natCast] using
        hsep ii (Finset.mem_range.mp hii) jj (Finset.mem_range.mp hjj)
          (Int.ofNat_le.mp (by simpa only [Int.ofNat_eq_natCast] using hij)))
    (by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨ii,hii,rfl⟩
      exact hrange ii (Finset.mem_range.mp hii))
  simp only [Finset.filter_image,Int.ofNat_eq_natCast,Int.toNat_natCast] at h
  rw [Finset.card_image_of_injective _ Int.ofNat_injective] at h
  have hsub:zaP d N β ⊆
      (Finset.range N).filter (fun i => ∃ q:ℤ,|d i - (q:ℝ)| ≤ β):=by
    intro i hi
    obtain ⟨hiN,q,hq⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hiN,q,hq.le⟩
  exact (show ((zaP d N β).card:ℝ) ≤
      (((Finset.range N).filter (fun i => ∃ q:ℤ,|d i - (q:ℝ)| ≤ β)).card:ℝ) by
    exact_mod_cast Finset.card_le_card hsub).trans h
namespace ExponentialSum
theorem zfb (f:ℕ → ℝ) (a b:ℕ) (β:ℝ) (q:ℤ)
    (hab:a≤b) (hβ:0 < β)
    (hlo : ∀ j ∈ Finset.Ico a b,(q:ℝ)+β≤f (j+1) - f j)
    (hhi : ∀ j ∈ Finset.Ico a b,f (j+1) - f j≤(q:ℝ)+1 - β)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio b)) :
    ‖∑ j ∈ Finset.Ico a b,phase (f j)‖ ≤ 2/β+1:=by
  by_cases heq:a=b
  · subst b
    simp only [Finset.Ico_self,Finset.sum_empty,norm_zero]
    positivity
  have hab' : a < b:=lt_of_le_of_ne hab heq
  let n:=b - a - 1
  have hn:n+1=b - a:=by dsimp [n]; omega
  let g:ℕ → ℝ:=fun i => f (a+i)
  have hinc (i:ℕ):g (i+1) - g i=f (a+i+1) - f (a+i):=by
    simp only [g,Nat.add_assoc]
  have hbound:=zfe g n β q hβ
    (by
      intro i hi
      rw [hinc]
      apply hlo
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    (by
      intro i hi
      rw [hinc]
      apply hhi
      exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩)
    (by
      intro i hi j hj hij
      change g (i+1) - g i≤g (j+1) - g j
      rw [hinc,hinc]
      have hi' : i≤n:=hi
      have hj' : j≤n:=hj
      exact hmono (by change a+i < b; omega) (by change a+j < b; omega) (Nat.add_le_add_left hij a))
  rw [Finset.sum_Ico_eq_sum_range,← hn,Finset.sum_range_succ]
  exact (norm_add_le _ _).trans (add_le_add hbound (le_of_eq (phase_norm _)))
theorem zeU (f:ℕ → ℝ) (N:ℕ)
    (lam β L U:ℝ) (hlam:0 < lam) (hβ:0 < β) (hLU:L≤U)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N))
    (hsep : ∀ i < N,∀ j < N,i≤j →
      lam*((j:ℝ) - i)≤(f (j+1) - f j) - (f (i+1) - f i))
    (hrange : ∀ j < N,L≤f (j+1) - f j ∧ f (j+1) - f j≤U) :
    ‖∑ j ∈ Finset.range N,phase (f j)‖ ≤
      (U - L+2*β+1)*(2*β/lam+1)+(U - L+2)*(2/β+1):=by
  apply ziv (fun j => f (j+1) - f j) N hmono β L U hβ hLU hrange
    (fun j => phase (f j)) _ (2/β+1) (by positivity)
  · intro j hj
    exact le_of_eq (phase_norm _)
  · exact ziq _ N lam β L U hlam hβ.le hLU hsep hrange
  · intro q hq a b hab hbN hstrip
    exact zfb f a b β q hab hβ
      (fun j hj => (hstrip j hj).1) (fun j hj => (hstrip j hj).2)
      (by
        intro i hi j hj hij
        exact hmono (lt_of_lt_of_le hi hbN) (lt_of_lt_of_le hj hbN) hij)
theorem zeV (f:ℕ → ℝ) (N:ℕ)
    (lam A L:ℝ) (hlam:0 < lam) (hlam1:lam≤1) (hA:0≤A)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N))
    (hsep : ∀ i < N,∀ j < N,i≤j →
      lam*((j:ℝ) - i)≤(f (j+1) - f j) - (f (i+1) - f i))
    (hrange : ∀ j < N,L≤f (j+1) - f j ∧ f (j+1) - f j≤L+A*lam*N) :
    ‖∑ j ∈ Finset.range N,phase (f j)‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  have h:=zeU f N lam (Real.sqrt lam) L (L+A*lam*N)
    hlam (Real.sqrt_pos.mpr hlam) (le_add_of_nonneg_right (by positivity)) hmono hsep hrange
  have hb:=ziT A (N:ℝ) lam hA (Nat.cast_nonneg _) hlam hlam1
  exact h.trans (by simpa only [add_sub_cancel_left] using hb)
end ExponentialSum
end Problem337
end OAI

namespace OAI
open Set
namespace Problem337
theorem ziX (f f' f'' : ℝ → ℝ) (x h:ℝ) (hh:0 < h)
    (hf : ∀ y ∈ Icc x (x+2*h),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x+2*h),HasDerivAt f' (f'' y) y) :
    ∃ c ∈ Ioo x (x+2*h),
      f (x+2*h) - 2*f (x+h)+f x=h^2*f'' c:=by
  let g:ℝ → ℝ:=fun y => f (y+h) - f y
  let g' : ℝ → ℝ:=fun y => f' (y+h) - f' y
  have hg : ∀ y ∈ Icc x (x+h),HasDerivAt g (g' y) y:=by
    intro y hy
    have hy1:y ∈ Icc x (x+2*h):=⟨hy.1,by linarith [hy.2]⟩
    have hy2:y+h ∈ Icc x (x+2*h):=⟨by linarith [hy.1],by linarith [hy.2]⟩
    have htrans:=(hf (y+h) hy2).comp_add_const y h
    exact htrans.fun_sub (hf y hy1)
  obtain ⟨c,hc,heq⟩:=exists_hasDerivAt_eq_slope g g' (by linarith:x < x+h)
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy => hg y ⟨hy.1.le,hy.2.le⟩)
  have hinterval:Icc c (c+h) ⊆ Icc x (x+2*h):=by
    intro y hy
    constructor <;> linarith [hc.1,hc.2,hy.1,hy.2]
  obtain ⟨d,hd,hdeq⟩:=exists_hasDerivAt_eq_slope f' f'' (by linarith:c < c+h)
    (fun y hy => (hf' y (hinterval hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf' y (hinterval ⟨hy.1.le,hy.2.le⟩))
  refine ⟨d,⟨by linarith [hc.1,hd.1],by linarith [hc.2,hd.2]⟩,?_⟩
  have heq' : g (x+h) - g x=h*g' c:=by
    have:x+h - x=h:=by ring
    rw [this] at heq
    exact (eq_div_iff (ne_of_gt hh)).mp heq |> (fun H => by nlinarith [H])
  have hdeq' : f' (c+h) - f' c=h*f'' d:=by
    have:c+h - c=h:=by ring
    rw [this] at hdeq
    have:=(eq_div_iff (ne_of_gt hh)).mp hdeq
    nlinarith
  dsimp [g,g'] at heq'
  have hx:x+h+h=x+2*h:=by ring
  rw [hx,hdeq'] at heq'
  nlinarith
theorem ziW (f f' f'' : ℝ → ℝ) (x h L U:ℝ) (hh:0 < h)
    (hf : ∀ y ∈ Icc x (x+2*h),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc x (x+2*h),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc x (x+2*h),L≤f'' y ∧ f'' y≤U) :
    h^2*L≤f (x+2*h) - 2*f (x+h)+f x ∧
      f (x+2*h) - 2*f (x+h)+f x≤h^2*U:=by
  obtain ⟨c,hc,heq⟩:=ziX f f' f'' x h hh hf hf'
  rw [heq]
  have hb:=hbound c ⟨hc.1.le,hc.2.le⟩
  exact ⟨mul_le_mul_of_nonneg_left hb.1 (sq_nonneg h),
    mul_le_mul_of_nonneg_left hb.2 (sq_nonneg h)⟩
theorem zeT (d:ℕ → ℝ) (a b:ℕ) (L U:ℝ)
    (hab:a≤b)
    (hstep : ∀ j ∈ Finset.Ico a b,L≤d (j+1) - d j ∧ d (j+1) - d j≤U) :
    L*((b:ℝ) - a)≤d b - d a ∧ d b - d a≤U*((b:ℝ) - a):=by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have hprev : ∀ j ∈ Finset.Ico a b,L≤d (j+1) - d j ∧ d (j+1) - d j≤U:=by
      intro j hj
      exact hstep j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1,
        (Finset.mem_Ico.mp hj).2.trans (Nat.lt_succ_self b)⟩)
    have hlast:=hstep b (Finset.mem_Ico.mpr ⟨hab,by omega⟩)
    have hprior:=ih hprev
    push_cast
    constructor <;> nlinarith [hprior.1,hprior.2,hlast.1,hlast.2]
theorem ziS (f f' f'' : ℝ → ℝ) (a b:ℕ) (L U:ℝ)
    (hab:a≤b)
    (hf : ∀ y ∈ Icc (a:ℝ) ((b:ℝ)+1),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Icc (a:ℝ) ((b:ℝ)+1),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Icc (a:ℝ) ((b:ℝ)+1),L≤f'' y ∧ f'' y≤U) :
    L*((b:ℝ) - a) ≤
        (f ((b:ℝ)+1) - f b) - (f ((a:ℝ)+1) - f a) ∧
      (f ((b:ℝ)+1) - f b) - (f ((a:ℝ)+1) - f a)≤U*((b:ℝ) - a):=by
  apply zeT (fun n => f ((n:ℝ)+1) - f n) a b L U hab
  intro n hn
  have hna:(a:ℝ)≤n:=by exact_mod_cast (Finset.mem_Ico.mp hn).1
  have hnb:(n:ℝ)+1≤b:=by exact_mod_cast (Finset.mem_Ico.mp hn).2
  have hsub:Icc (n:ℝ) ((n:ℝ)+2*1) ⊆ Icc (a:ℝ) ((b:ℝ)+1):=by
    intro y hy
    constructor <;> linarith [hy.1,hy.2]
  have hh:=ziW f f' f'' (n:ℝ) 1 L U (by norm_num)
    (fun y hy => hf y (hsub hy)) (fun y hy => hf' y (hsub hy))
    (fun y hy => hbound y (hsub hy))
  norm_num only [one_pow,one_mul,mul_one] at hh
  push_cast
  have heq:(n:ℝ)+1+1=(n:ℝ)+2:=by ring
  rw [heq]
  constructor <;> linarith [hh.1,hh.2]
theorem ziU (f' f'' : ℝ → ℝ) (s:Set ℝ)
    (hs:Convex ℝ s) (L U:ℝ) (hL:0 < L)
    (hf' : ∀ x ∈ s,HasDerivAt f' (f'' x) x)
    (hbound : ∀ x ∈ s,L ≤ |f'' x| ∧ |f'' x| ≤ U) :
    (∀ x ∈ s,L≤f'' x ∧ f'' x≤U) ∨
      (∀ x ∈ s,-U≤f'' x ∧ f'' x ≤ -L):=by
  have hn : ∀ x ∈ s,f'' x ≠ 0:=by
    intro x hx heq
    have:=(hbound x hx).1
    rw [heq,abs_zero] at this
    linarith
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne hs
      (fun x hx => (hf' x hx).hasDerivWithinAt) hn with hneg | hpos
  · right
    intro x hx
    have hb:=hbound x hx
    rw [abs_of_neg (hneg x hx)] at hb
    constructor <;> linarith [hb.1,hb.2]
  · left
    intro x hx
    simpa only [abs_of_pos (hpos x hx)] using hbound x hx
end Problem337
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
namespace Problem337
def zaN (f:ℕ → ℝ) (N n:ℕ):ℝ:=
  f 0 + ∑ j ∈ Finset.range n,
    (f (min j (N - 1)+1) - f (min j (N - 1)))
theorem zbu (f:ℕ → ℝ) (N n:ℕ) :
    zaN f N (n+1) - zaN f N n =
      f (min n (N - 1)+1) - f (min n (N - 1)):=by
  simp only [zaN,Finset.sum_range_succ]
  ring
theorem zdD (f:ℕ → ℝ) (N:ℕ) :
    ∀ n:ℕ,n≤N → zaN f N n=f n:=by
  intro n
  induction n with
  | zero => simp [zaN]
  | succ n ih =>
    intro hn
    have hprev:=ih (by omega)
    have hmin:min n (N - 1)=n:=Nat.min_eq_left (by omega)
    have hinc:=zbu f N n
    rw [hmin] at hinc
    linarith
theorem zdF (f:ℕ → ℝ) (N:ℕ) (hN:0 < N)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N)) :
    Monotone (fun j => zaN f N (j+1) - zaN f N j):=by
  intro i j hij
  dsimp only
  rw [zbu,zbu]
  apply hmono
  · change min i (N - 1) < N
    omega
  · change min j (N - 1) < N
    omega
  · omega
theorem zdE (f:ℕ → ℝ) (N j:ℕ) (hj:j < N) :
    zaN f N (j+1) - zaN f N j=f (j+1) - f j:=by
  rw [zbu,Nat.min_eq_left (by omega:j≤N - 1)]
theorem zeZ (f:ℕ → ℝ) (N:ℕ) (hN:0 < N)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N)) :
    ∃ g:ℕ → ℝ,(∀ j,j≤N → g j=f j) ∧
      Monotone (fun j => g (j+1) - g j) ∧
      (∀ j,j < N → g (j+1) - g j=f (j+1) - f j):=by
  exact ⟨zaN f N,zdD f N,
    zdF f N hN hmono,
    zdE f N⟩
end Problem337
end
end OAI

namespace OAI
open scoped BigOperators
namespace Problem337.ExponentialSum
theorem zeW (f:ℕ → ℝ) (N:ℕ)
    (lam A L:ℝ) (hlam:0 < lam) (hlam1:lam≤1) (hA:0≤A)
    (hmono:MonotoneOn (fun j => f (j+1) - f j) (Set.Iio N))
    (hsep : ∀ i < N,∀ j < N,i≤j →
      lam*((j:ℝ) - i)≤(f (j+1) - f j) - (f (i+1) - f i))
    (hrange : ∀ j < N,L≤f (j+1) - f j ∧
      f (j+1) - f j≤L+A*lam*N) :
    ‖∑ j ∈ Finset.range N,phase (f j)‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  by_cases hN:N=0
  · subst N
    simp only [Finset.range_zero,Finset.sum_empty,norm_zero,Nat.cast_zero,mul_zero,
      zero_mul,zero_add]
    positivity
  obtain ⟨g,hgf,hgm,hgd⟩:=zeZ f N
    (Nat.pos_of_ne_zero hN) hmono
  have h:=zeV g N lam A L hlam hlam1 hA (hgm.monotoneOn _)
    (by
      intro i hi j hj hij
      rw [hgd i hi,hgd j hj]
      exact hsep i hi j hj hij)
    (by
      intro j hj
      rw [hgd j hj]
      exact hrange j hj)
  have heq:(∑ j ∈ Finset.range N,phase (g j)) =
      ∑ j ∈ Finset.range N,phase (f j):=by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hgf j (Finset.mem_range.mp hj).le]
  rwa [heq] at h
theorem zjv (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N i j:ℕ) (L U:ℝ) (_hi:i < N) (hj:j < N) (hij:i≤j)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),L≤f'' y ∧ f'' y≤U) :
    L*((j:ℝ) - i) ≤
        (f (((j+1:ℕ):ℝ)+x) - f ((j:ℝ)+x)) -
        (f (((i+1:ℕ):ℝ)+x) - f ((i:ℝ)+x)) ∧
      (f (((j+1:ℕ):ℝ)+x) - f ((j:ℝ)+x)) -
        (f (((i+1:ℕ):ℝ)+x) - f ((i:ℝ)+x))≤U*((j:ℝ) - i):=by
  have hsupport (y:ℝ) (hy:y ∈ Set.Icc (i:ℝ) ((j:ℝ)+1)) :
      y+x ∈ Set.Icc x (x+N):=by
    have hi0:(0:ℝ)≤ i:=Nat.cast_nonneg i
    have hjN:(j:ℝ)+1≤N:=by exact_mod_cast hj
    constructor <;> linarith [hy.1,hy.2]
  have h:=ziS
    (fun y => f (y+x)) (fun y => f' (y+x)) (fun y => f'' (y+x))
    i j L U hij
    (fun y hy => (hf (y+x) (hsupport y hy)).comp_add_const y x)
    (fun y hy => (hf' (y+x) (hsupport y hy)).comp_add_const y x)
    (fun y hy => hbound (y+x) (hsupport y hy))
  simpa only [Nat.cast_add,Nat.cast_one] using h
theorem zdw (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N:ℕ) (lam A:ℝ)
    (hlam:0 < lam) (hlam1:lam≤1) (hA:0≤A)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),lam≤f'' y ∧ f'' y≤A*lam) :
    ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  by_cases hN:N=0
  · subst N
    simp only [Finset.range_zero,Finset.sum_empty,norm_zero,Nat.cast_zero,mul_zero,
      zero_mul,zero_add]
    positivity
  have hNpos:0 < N:=Nat.pos_of_ne_zero hN
  let g:ℕ → ℝ:=fun j => f ((j:ℝ)+x)
  have hb (i:ℕ) (hi:i < N) (j:ℕ) (hj:j < N) (hij:i≤j):=
    zjv f f' f'' x N i j lam (A*lam)
      hi hj hij hf hf' hbound
  apply zeW g N lam A (g 1 - g 0)
    hlam hlam1 hA
  · intro i hi j hj hij
    have hh:=(hb i hi j hj hij).1
    have hd:(0:ℝ)≤(j:ℝ) - i:=sub_nonneg.mpr (by exact_mod_cast hij)
    have hp:0≤lam*((j:ℝ) - i):=mul_nonneg hlam.le hd
    dsimp [g]
    linarith
  · intro i hi j hj hij
    exact (hb i hi j hj hij).1
  · intro j hj
    have hh:=hb 0 hNpos j hj (Nat.zero_le j)
    have hjN:(j:ℝ)≤N:=by exact_mod_cast hj.le
    have hp:0≤A*lam:=mul_nonneg hA hlam.le
    have ht:=mul_le_mul_of_nonneg_left hjN hp
    have hj0:=Nat.cast_nonneg (α:=ℝ) j
    have hl:=mul_nonneg hlam.le hj0
    dsimp [g]
    norm_num only [Nat.cast_zero,Nat.cast_one,zero_add] at hh ⊢
    constructor <;> linarith [hh.1,hh.2]
theorem ziV (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N:ℕ) (lam A:ℝ)
    (hlam:0 < lam) (hlam1:lam≤1) (hA:0≤A)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),lam ≤ |f'' y| ∧ |f'' y| ≤ A*lam) :
    ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤
      6*A*N*Real.sqrt lam+6/Real.sqrt lam+9:=by
  rcases ziU f' f'' _ (convex_Icc _ _) lam (A*lam)
      hlam hf' hbound with hpos | hneg
  · exact zdw f f' f'' x N lam A
      hlam hlam1 hA hf hf' hpos
  · have h:=zdw
      (fun y => -f y) (fun y => -f' y) (fun y => -f'' y) x N lam A
      hlam hlam1 hA
      (fun y hy => (hf y hy).neg) (fun y hy => (hf' y hy).neg)
      (by
        intro y hy
        have hh:=hneg y hy
        constructor <;> linarith [hh.1,hh.2])
    simpa only [phase_neg,← map_sum,Complex.norm_conj] using h
theorem second_derivative_test (f f' f'' : ℝ → ℝ)
    (x:ℝ) (N:ℕ) (lam A:ℝ) (hlam:0 < lam) (hA:0≤A)
    (hf : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f (f' y) y)
    (hf' : ∀ y ∈ Set.Icc x (x+N),HasDerivAt f' (f'' y) y)
    (hbound : ∀ y ∈ Set.Icc x (x+N),lam ≤ |f'' y| ∧ |f'' y| ≤ A*lam) :
    ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤
      (6*A+15)*((N:ℝ)*Real.sqrt lam+1/Real.sqrt lam):=by
  have hs:0 < Real.sqrt lam:=Real.sqrt_pos.mpr hlam
  have hNs:0≤(N:ℝ)*Real.sqrt lam:=mul_nonneg (Nat.cast_nonneg _) hs.le
  have hinv:0≤1/Real.sqrt lam:=by positivity
  by_cases hl1:lam≤1
  · have h:=ziV f f' f'' x N lam A hlam hl1 hA hf hf' hbound
    have hs1:Real.sqrt lam≤1:=by nlinarith [Real.sq_sqrt hlam.le]
    have hi1:1≤1/Real.sqrt lam:=(le_div_iff₀ hs).2 (by simpa using hs1)
    have ha:=mul_nonneg hA hinv
    apply h.trans
    have heq:6*A*N*Real.sqrt lam=6*A*((N:ℝ)*Real.sqrt lam):=by ring
    rw [heq]
    simp only [div_eq_mul_inv,one_mul] at hi1 ha ⊢
    nlinarith
  · have hs1:1≤Real.sqrt lam:=by nlinarith [Real.sq_sqrt hlam.le]
    have hnorm : ‖∑ j ∈ Finset.range N,phase (f ((j:ℝ)+x))‖ ≤ (N:ℝ):=by
      calc
        _ ≤ ∑ j ∈ Finset.range N,‖phase (f ((j:ℝ)+x))‖:=norm_sum_le _ _
        _=(N:ℝ):=by simp only [phase_norm,Finset.sum_const,Finset.card_range,
                            nsmul_eq_mul,mul_one]
    apply hnorm.trans
    have hN:=mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg N:(0:ℝ)≤N)
    have ha:=mul_nonneg hA (add_nonneg hNs hinv)
    nlinarith
end Problem337.ExponentialSum
end OAI

namespace OAI
namespace JointDickman
open Set Problem337
open scoped ContDiff
theorem zfN (hs:List ℝ)
    (hhs : ∀ h ∈ hs,0 < h) (a Z U x:ℝ) (N:ℕ)
    (hZ:Z ≠ 0) (hU:0 < U) (hx:U≤x)
    (hend:x+(N:ℝ)+hs.sum≤4*U) :
    let lam:ℝ:=hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2)
    ‖∑ j ∈ Finset.range N,ExponentialSum.phase
      (zae hs (fun y => a*y+Z*Real.log y) ((j:ℝ)+x))‖ ≤
      (6*(4:ℝ)^(hs.length+2)+15)*((N:ℝ)*Real.sqrt lam+1/Real.sqrt lam):=by
  let g:ℝ → ℝ:=zae hs (fun y => a*y+Z*Real.log y)
  let lam:ℝ:=hs.prod*((hs.length+1).factorial:ℝ)*|Z|/(4*U)^(hs.length+2)
  have hlam:0 < lam:=by
    dsimp [lam]
    exact div_pos (mul_pos (mul_pos (List.prod_pos hhs)
      (by exact_mod_cast Nat.factorial_pos _)) (abs_pos.mpr hZ)) (by positivity)
  have hg:ContDiffOn ℝ ∞ g (Ioi 0):=
    zbT hs (fun h hh => (hhs h hh).le)
      (zcu a Z)
  have hg' : ContDiffOn ℝ ∞ (deriv g) (Ioi 0):=
    hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hy0 (y:ℝ) (hy:y ∈ Icc x (x+N)):0 < y:=hU.trans_le (hx.trans hy.1)
  have hf (y:ℝ) (hy:y ∈ Icc x (x+N)):HasDerivAt g (deriv g y) y:=
    ((hg.contDiffAt (isOpen_Ioi.mem_nhds (hy0 y hy))).differentiableAt (by simp)).hasDerivAt
  have hf' (y:ℝ) (hy:y ∈ Icc x (x+N)) :
      HasDerivAt (deriv g) (iteratedDeriv 2 g y) y:=by
    simpa only [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_zero] using
      ((hg'.contDiffAt (isOpen_Ioi.mem_nhds (hy0 y hy))).differentiableAt (by simp)).hasDerivAt
  have hb (y:ℝ) (hy:y ∈ Icc x (x+N)) :
      lam ≤ |iteratedDeriv 2 g y| ∧
      |iteratedDeriv 2 g y| ≤ (4:ℝ)^(hs.length+2)*lam:=by
    have hh:=zfO hs hhs a Z (V:=4*U) hU
      (hx.trans hy.1) (by linarith [hy.2])
    refine ⟨hh.1,hh.2.trans_eq ?_⟩
    dsimp [lam]
    rw [mul_pow]
    field_simp
  exact ExponentialSum.second_derivative_test g (deriv g) (iteratedDeriv 2 g)
    x N lam ((4:ℝ)^(hs.length+2)) hlam (by positivity) hf hf' hb
end JointDickman
end OAI

namespace OAI
noncomputable section
open scoped BigOperators
open ComplexConjugate
namespace Problem337
def zbx (x:ℝ):ℂ:=
  Complex.exp ((2*Real.pi*x:ℝ)*Complex.I)
end Problem337
end
end OAI

namespace OAI
namespace JointDickman
open Filter Problem337
open scoped Topology
theorem zfR [hGiven:Fact zai] (B:ℝ) (hB:1/2≤B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (a Z:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |Z| → |Z| ≤ U^B →
        U≤(L:ℝ) → (R:ℝ)≤2*U →
        ‖∑ n ∈ Finset.Icc L R,zbx (a*n+Z*Real.log n)‖ ≤
          A*U^(1-δ):=by
  exact hGiven.out.2.2 B hB
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Complex Filter Problem337
open scoped Topology
lemma zfn (t:ℝ) {n:ℤ} (hn:0 < n) :
    (n:ℂ)^(-((t:ℂ)*I)) =
      zbx ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
  have hn0:(0:ℝ) < n:=by exact_mod_cast hn
  have hnC:(n:ℂ) ≠ 0:=by exact_mod_cast (ne_of_gt hn)
  rw [Complex.cpow_def_of_ne_zero hnC]
  rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,←Complex.ofReal_log hn0.le]
  unfold zbx
  congr 1
  push_cast
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter Complex Problem337
open scoped Topology
lemma zfW {N d x:ℝ} (hN:0 < N) (hd:0 < d)
    (hx:0 < x) (t:ℝ) :
    zab N t (d*x) =
      Complex.exp (((-Real.log d*t:ℝ):ℂ)*I)*zab (N/d) t x:=by
  have hw:zan N (d*x)=zan (N/d) x:=by
    unfold zan
    rw [Real.log_mul hd.ne' hx.ne',Real.log_div hN.ne' hd.ne']
    rw [show Real.log d+Real.log x-Real.log N =
      Real.log x-(Real.log N-Real.log d) by ring]
    congr 1
    field_simp
  unfold zab
  rw [hw,Real.log_mul hd.ne' hx.ne',mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  ring
lemma zfE (t:ℝ) (L R:ℤ) (hL:0 < L) (hLR:L≤R)
    {D:ℝ} (hD:0≤D)
    (hpartial : ∀ V,L≤V → V≤R →
      ‖∑ n ∈ Icc L V,(n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R,(n:ℂ)*(n:ℂ)^(-((t:ℂ)*I))‖ ≤ 2*D*((R:ℝ)+1):=by
  have hh:=zfo
    (fun n => (n:ℂ)^(-((t:ℂ)*I))) (fun n => (n:ℝ)) L R hLR hD
    (fun n hn => by exact_mod_cast (hL.le.trans hn))
    (fun i _ j _ hij => by change (i:ℝ)≤(j:ℝ); exact_mod_cast hij) hpartial
  simpa only [Complex.real_smul,Complex.ofReal_intCast,Int.cast_add,Int.cast_one] using hh
lemma zcC {N:ℝ} (hN:0 < N) (t:ℝ)
    (L R:ℤ) (hL:0 < L) (hLR:L≤R) (hRN:(R:ℝ)≤N)
    {D:ℝ} (hD:0≤D)
    (hpartial : ∀ V,L≤V → V≤R →
      ‖∑ n ∈ Icc L V,(n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R,zab N t n‖ ≤ 2*D*((R:ℝ)+1)/N:=by
  have he:(∑ n ∈ Icc L R,zab N t n) =
      (1/(N:ℂ))*(∑ n ∈ Icc L R,(n:ℂ)*(n:ℂ)^(-((t:ℂ)*I))):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0:(0:ℝ) < n:=by exact_mod_cast hL.trans_le (mem_Icc.mp hn).1
    rw [zbU hN hn0 (le_trans (by exact_mod_cast (mem_Icc.mp hn).2) hRN),
      show (1:ℂ)-(t:ℂ)*I=1+(-((t:ℂ)*I)) by ring,
      cpow_add _ _ (by exact_mod_cast hn0.ne'),cpow_one]
    push_cast
    ring
  rw [he,norm_mul,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  have hh:=zfE t L R hL hLR hD hpartial
  have:=mul_le_mul_of_nonneg_left hh (show 0≤1/N by positivity)
  simpa only [one_div_mul_eq_div] using this
lemma zcE {N:ℝ} (hN:0 < N) (t:ℝ)
    (L R:ℤ) (hL:0 < L) (hNL:N≤(L:ℝ))
    {D:ℝ} (hD:0≤D)
    (hpartial : ∀ V,L≤V → V≤R →
      ‖∑ n ∈ Icc L V,(n:ℂ)^(-((t:ℂ)*I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R,zab N t n‖ ≤ N^3*D*(L:ℝ)^(-3:ℝ):=by
  have he:(∑ n ∈ Icc L R,zab N t n) =
      (N:ℂ)^3*(∑ n ∈ Icc L R,(((n:ℝ)^(-3:ℝ):ℝ):ℂ)*(n:ℂ)^(-((t:ℂ)*I))):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    have hn0:(0:ℝ) < n:=by exact_mod_cast hL.trans_le (mem_Icc.mp hn).1
    have hNn:N≤(n:ℝ):=hNL.trans (by exact_mod_cast (mem_Icc.mp hn).1)
    rw [zbV hN hNn,
      show (-3:ℂ)-(t:ℂ)*I=((-3:ℝ):ℂ)+(-((t:ℂ)*I)) by push_cast; ring,
      cpow_add _ _ (by exact_mod_cast hn0.ne')]
    rw [show (n:ℂ)=((n:ℝ):ℂ) by simp,← ofReal_cpow hn0.le]
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hN]
  have hh:=ziR
    (fun n => (n:ℂ)^(-((t:ℂ)*I))) L R (σ:=3) hL hD (by norm_num) hpartial
  have:=mul_le_mul_of_nonneg_left hh (show 0≤N^3 by positivity)
  simpa only [mul_assoc] using this
theorem zdJ [hGiven:Fact zai] (B:ℝ) (hB:1/2≤B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧
      ∀ᶠ U:ℝ in atTop,∀ (t:ℝ) (L R:ℤ),
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U≤(L:ℝ) → (R:ℝ)≤2*U →
        ‖∑ n ∈ Icc L R,(n:ℂ)^(-((t:ℂ)*I))‖ ≤ A*U^(1-δ):=by
  obtain ⟨A,δ,hA,hδ,hbound⟩:=zfR B hB
  refine ⟨A,δ,hA,hδ,?_⟩
  filter_upwards [hbound,eventually_gt_atTop (0:ℝ)] with U hbound hU
  intro t L R hlo hhi hL hR
  have he:(∑ n ∈ Icc L R,(n:ℂ)^(-((t:ℂ)*I))) =
      ∑ n ∈ Icc L R,zbx (0*n+(-t/(2*Real.pi))*Real.log (n:ℝ)):=by
    apply sum_congr rfl
    intro n hn
    have hn0:(0:ℝ) < n:=hU.trans_le (hL.trans (by exact_mod_cast (mem_Icc.mp hn).1))
    simpa only [zero_mul,zero_add] using zfn t (by exact_mod_cast hn0)
  rw [he]
  exact hbound 0 (-t/(2*Real.pi)) L R
    (by simpa only [neg_div,abs_neg] using hlo)
    (by simpa only [neg_div,abs_neg] using hhi) hL hR
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
lemma zgK (f:ℤ → ℂ) {L K R:ℤ} (hLK:L≤K) (hKR:K < R) :
    (∑ n ∈ Icc L R,f n)=(∑ n ∈ Icc L K,f n)+(∑ n ∈ Icc (K+1) R,f n):=by
  have he:Icc L R=Icc L K ∪ Icc (K+1) R:=by
    ext n
    simp only [mem_Icc,mem_union]
    omega
  rw [he,sum_union]
  apply disjoint_left.mpr
  intro n hn hn'
  simp only [mem_Icc] at hn hn'
  omega
lemma zgA {N:ℝ} (hN:1≤N) (t:ℝ) (L R:ℤ)
    (hL:0 < L) (hLN:(L:ℝ)≤N) (hNR:N < (R:ℝ))
    {D:ℝ} (hD:0≤D)
    (hpartial : ∀ A B:ℤ,L≤A → B≤R →
      ‖∑ n ∈ Icc A B,(n:ℂ)^(-((t:ℂ)*Complex.I))‖ ≤ D) :
    ‖∑ n ∈ Icc L R,zab N t n‖ ≤ 6*D:=by
  let K:ℤ:=⌊N⌋
  have hLK:L≤K:=Int.le_floor.mpr hLN
  have hKN:(K:ℝ)≤N:=Int.floor_le N
  have hNK:N < (K:ℝ)+1:=Int.lt_floor_add_one N
  have hKR:K < R:=by exact_mod_cast hKN.trans_lt hNR
  have hN0:0 < N:=lt_of_lt_of_le zero_lt_one hN
  have hl:=zcC hN0 t L K hL hLK hKN hD
    (fun V _ hVK => hpartial L V le_rfl (hVK.trans hKR.le))
  have hr:=zcE hN0 t (K+1) R (by omega)
    (by exact_mod_cast hNK.le) hD (fun V _ hVR => hpartial (K+1) V (by omega) hVR)
  have hlb:2*D*((K:ℝ)+1)/N≤4*D:=by
    apply (div_le_iff₀ hN0).mpr
    nlinarith
  have hrb:N^3*D*((K+1:ℤ):ℝ)^(-3:ℝ)≤D:=by
    have hK0:(0:ℝ) < (K+1:ℤ):=by exact_mod_cast (show 0 < K+1 by omega)
    have hK:N≤((K+1:ℤ):ℝ):=by exact_mod_cast hNK.le
    rw [Real.rpow_neg hK0.le,Real.rpow_ofNat]
    have hc:N^3*((((K+1:ℤ):ℝ)^3)⁻¹)≤1:=by
      rw [← div_eq_mul_inv,div_le_one (pow_pos hK0 3)]
      exact pow_le_pow_left₀ hN0.le hK 3
    nlinarith
  rw [zgK _ hLK hKR]
  exact (norm_add_le _ _).trans (by linarith [hl,hr])
lemma zgy {N U A δ:ℝ} (hN:1≤N) (hU:1≤U)
    (hA:0≤A) (hδ:0 < δ) (hδ1:δ≤1) (t:ℝ) (L R:ℤ)
    (hUL:U≤(L:ℝ)) (hRU:(R:ℝ)≤2*U)
    (hpartial : ∀ l r:ℤ,L≤l → r≤R →
      ‖∑ n ∈ Icc l r,(n:ℂ)^(-((t:ℂ)*Complex.I))‖ ≤ A*U^(1-δ)) :
    ‖∑ n ∈ Icc L R,zab N t n‖ ≤ 6*A*N^(1-δ):=by
  have hN0:0 < N:=lt_of_lt_of_le zero_lt_one hN
  have hU0:0 < U:=lt_of_lt_of_le zero_lt_one hU
  have hL:0 < L:=by exact_mod_cast (hU0.trans_le hUL)
  have hD:0≤A*U^(1-δ):=by positivity
  by_cases hLR:L≤R
  swap
  · simp only [Icc_eq_empty_of_lt (lt_of_not_ge hLR),sum_empty,norm_zero]
    positivity
  by_cases hRN:(R:ℝ)≤N
  · have hUN:U≤N:=hUL.trans ((by exact_mod_cast hLR:(L:ℝ)≤R).trans hRN)
    have hh:=zcC hN0 t L R hL hLR hRN hD
      (fun V _ hVR => hpartial L V le_rfl hVR)
    have hp:U^(1-δ)≤N^(1-δ):=Real.rpow_le_rpow hU0.le hUN (by linarith)
    apply hh.trans
    apply (div_le_iff₀ hN0).mpr
    have hR:(R:ℝ)+1≤3*U:=by linarith
    calc
      2*(A*U^(1-δ))*((R:ℝ)+1)≤6*A*U^(1-δ)*U:=by nlinarith [mul_nonneg hA (Real.rpow_nonneg hU0.le (1-δ))]
      _≤6*A*N^(1-δ)*N:=mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hUN hU0.le (by positivity)
  by_cases hNL:N≤(L:ℝ)
  · have hh:=zcE hN0 t L R hL hNL hD
      (fun V _ hVR => hpartial L V le_rfl hVR)
    have hL0:(0:ℝ) < L:=by exact_mod_cast hL
    have hc:N^3*(L:ℝ)^(-3:ℝ)≤1:=by
      rw [Real.rpow_neg hL0.le,Real.rpow_ofNat,← div_eq_mul_inv,
        div_le_one (pow_pos hL0 3)]
      exact pow_le_pow_left₀ hN0.le hNL 3
    have hcore:N^3*(U^(1-δ)*(L:ℝ)^(-3:ℝ))≤N^(1-δ):=by
      by_cases hUN:U≤N
      · have hp:=Real.rpow_le_rpow hU0.le hUN (show 0≤1-δ by linarith)
        calc
          _=(N^3*(L:ℝ)^(-3:ℝ))*U^(1-δ):=by ring
          _≤1*N^(1-δ):=mul_le_mul hc hp (Real.rpow_nonneg hU0.le _) (by norm_num)
          _ = _:=one_mul _
      · have hNU:N≤U:=le_of_not_ge hUN
        calc
          _≤N^3*(U^(1-δ)*U^(-3:ℝ)):=by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hN0.le 3)
            apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hU0.le _)
            exact Real.rpow_le_rpow_of_nonpos hU0 hUL (by norm_num)
          _=N^3*U^(-2-δ):=by rw [← Real.rpow_add hU0]; congr 2; ring
          _≤N^3*N^(-2-δ):=mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hN0 hNU (by linarith)) (by positivity)
          _=N^(1-δ):=by rw [← Real.rpow_natCast N 3,← Real.rpow_add hN0]; congr 1; norm_num; ring
    have hb:N^3*(A*U^(1-δ))*(L:ℝ)^(-3:ℝ)≤A*N^(1-δ):=by
      calc
        _=A*(N^3*(U^(1-δ)*(L:ℝ)^(-3:ℝ))):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hcore hA
    exact hh.trans (hb.trans (by nlinarith [mul_nonneg hA (Real.rpow_nonneg hN0.le (1-δ))]))
  · have hLN:(L:ℝ)≤N:=le_of_not_ge hNL
    have hUN:=hUL.trans hLN
    have hh:=zgA hN t L R hL hLN (lt_of_not_ge hRN) hD hpartial
    exact hh.trans (by
      have hp:=Real.rpow_le_rpow hU0.le hUN (show 0≤1-δ by linarith)
      calc
        6*(A*U^(1-δ))=(6*A)*U^(1-δ):=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hp (by positivity))
theorem zgz [hGiven:Fact zai] (B:ℝ) (hB:1/2≤B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧ δ≤1 ∧
      ∀ᶠ U:ℝ in atTop,∀ (N t:ℝ) (L R:ℤ),1≤N →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U≤(L:ℝ) → (R:ℝ)≤2*U →
        ‖∑ n ∈ Icc L R,zab N t n‖ ≤ A*N^(1-δ):=by
  obtain ⟨A,δ,hA,hδ,hbound⟩:=zdJ B hB
  let ε:ℝ:=min δ 1
  have hε:0 < ε:=lt_min hδ zero_lt_one
  have hεδ:ε ≤ δ:=min_le_left _ _
  have hε1:ε≤1:=min_le_right _ _
  refine ⟨6*A,ε,by positivity,hε,hε1,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with U hbound hU
  intro N t L R hN hlo hhi hL hR
  have hh:=zgy hN hU hA.le hε hε1 t L R hL hR (by
    intro l r hLl hrR
    apply (hbound t l r hlo hhi (hL.trans (by exact_mod_cast hLl))
      ((by exact_mod_cast hrR:(r:ℝ)≤R).trans hR)).trans
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hU (by linarith)) hA.le)
  simpa only [mul_assoc] using hh
theorem zgo [hGiven:Fact zai] (B:ℝ) (hB:1/2≤B) :
    ∃ A δ:ℝ,0 < A ∧ 0 < δ ∧ δ≤1 ∧
      ∀ᶠ U:ℝ in atTop,∀ (N d t:ℝ) (L R:ℤ),0 < d → d≤N →
        U^(1/2:ℝ) ≤ |t/(2*Real.pi)| → |t/(2*Real.pi)| ≤ U^B →
        U≤(L:ℝ) → (R:ℝ)≤2*U →
        ‖∑ n ∈ Icc L R,zab N t (d*n)‖ ≤ A*(N/d)^(1-δ):=by
  obtain ⟨A,δ,hA,hδ,hδ1,hbound⟩:=zgz B hB
  refine ⟨A,δ,hA,hδ,hδ1,?_⟩
  filter_upwards [hbound,eventually_ge_atTop (1:ℝ)] with U hbound hU
  intro N d t L R hd hdN hlo hhi hL hR
  have hN:0 < N:=hd.trans_le hdN
  have he:(∑ n ∈ Icc L R,zab N t (d*n)) =
      Complex.exp (((-Real.log d*t:ℝ):ℂ)*Complex.I)*
        ∑ n ∈ Icc L R,zab (N/d) t n:=by
    rw [mul_sum]
    apply sum_congr rfl
    intro n hn
    exact zfW hN hd
      (lt_of_lt_of_le zero_lt_one (hU.trans (hL.trans (by exact_mod_cast (mem_Icc.mp hn).1)))) t
  rw [he,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact hbound (N/d) t L R ((one_le_div hd).mpr hdN) hlo hhi hL hR
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
lemma zfF (f:ℝ → ℂ) (M:ℕ) {L:ℝ} (hL:0≤L)
    (hf : ∀ x ∈ Set.Icc (0:ℝ) M,∀ y ∈ Set.Icc (0:ℝ) M,
      ‖f y-f x‖ ≤ L*|y-x|) :
    ‖(∑ n ∈ range M,f (n+1)) - ∫ x in (0:ℝ)..M,f x‖ ≤ M*L:=by
  have hcont:ContinuousOn f (Set.Icc (0:ℝ) M):=
    (LipschitzOnWith.of_dist_le' (fun x hx y hy => by
      simpa only [dist_eq_norm,Real.norm_eq_abs] using hf y hy x hx)).continuousOn
  have hint (n:ℕ) (hn:n < M):IntervalIntegrable f volume n (n+1):=by
    apply ContinuousOn.intervalIntegrable
    apply hcont.mono
    intro x hx
    rw [Set.uIcc_of_le (by norm_num:(n:ℝ)≤n+1)] at hx
    exact ⟨(Nat.cast_nonneg n).trans hx.1,hx.2.trans (by exact_mod_cast hn)⟩
  have herror (n:ℕ) (hn:n < M) :
      ‖f (n+1) - ∫ x in (n:ℝ)..n+1,f x‖ ≤ L:=by
    have he:f (n+1) - (∫ x in (n:ℝ)..n+1,f x) =
        ∫ x in (n:ℝ)..n+1,(f (n+1)-f x):=by
      rw [intervalIntegral.integral_sub (intervalIntegrable_const) (hint n hn),
        intervalIntegral.integral_const]
      simp
    rw [he]
    have hh:=intervalIntegral.norm_integral_le_of_norm_le_const (C:=L)
      (a:=(n:ℝ)) (b:=n+1) (f:=fun x => f (n+1)-f x) (by
        intro x hx
        rw [Set.uIoc_of_le (by norm_num:(n:ℝ)≤n+1)] at hx
        have hxM:x ∈ Set.Icc (0:ℝ) M:=
          ⟨(Nat.cast_nonneg n).trans hx.1.le,hx.2.trans (by exact_mod_cast hn)⟩
        have hnM:(n:ℝ)+1 ∈ Set.Icc (0:ℝ) M:=
          ⟨by positivity,by exact_mod_cast hn⟩
        apply (hf x hxM (n+1) hnM).trans
        apply mul_le_of_le_one_right hL
        rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
        linarith [hx.1])
    simpa only [add_sub_cancel_left,abs_one,mul_one] using hh
  have hs:(∑ n ∈ range M,∫ x in (n:ℝ)..n+1,f x) = ∫ x in (0:ℝ)..M,f x:=by
    convert! intervalIntegral.sum_integral_adjacent_intervals
      (a:=fun n:ℕ => (n:ℝ)) (fun n hn => by simpa only [Nat.cast_add,Nat.cast_one] using hint n hn) using 1 <;> simp
  rw [← hs,← sum_sub_distrib]
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun n hn => herror n (mem_range.mp hn))).trans_eq (by simp))
lemma zdv {E:Type*} [AddCommMonoid E] (f:ℕ → E) (M:ℕ) :
    (∑ n ∈ range M,f (n+1)) = ∑ n ∈ Icc 1 M,f n:=by
  apply sum_bij (fun n _ => n+1)
  · intro n hn
    exact mem_Icc.mpr ⟨by omega,by have:=mem_range.mp hn; omega⟩
  · intro n hn m hm he
    omega
  · intro n hn
    refine ⟨n-1,mem_range.mpr ?_,?_⟩
    · have:=mem_Icc.mp hn
      omega
    · have:=mem_Icc.mp hn
      omega
  · intro n hn
    rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped ComplexConjugate
lemma zis {ι:Type*} (S:Finset ι) (a b:ι → ℂ) :
    ‖∑ n ∈ S,a n*b n‖^2 ≤
      (∑ n ∈ S,‖a n‖^2)*(∑ n ∈ S,‖b n‖^2):=by
  have h:=norm_sum_le S (fun n => a n*b n)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq S (fun n => ‖a n‖) (fun n => ‖b n‖))
theorem zcK (P:Finset ℕ) (S:Finset ℝ)
    (a:ℕ → ℂ) {C:ℝ} (hC:0≤C)
    (hdual : ∀ b:ℝ → ℂ,
      (∑ n ∈ P,‖∑ t ∈ S,b t *
        Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)‖^2) ≤
          C*∑ t ∈ S,‖b t‖^2) :
    (∑ t ∈ S,‖zaa P a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      C*∑ n ∈ P,‖a n‖^2:=by
  let q:=zaa P a (fun n => -Real.log (n:ℝ))
  let d:ℕ → ℂ:=fun n => ∑ t ∈ S,conj (q t)*
    Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)
  let E:ℝ:=∑ t ∈ S,‖q t‖^2
  let F:ℝ:=∑ n ∈ P,‖a n‖^2
  have hE:0≤E:=sum_nonneg fun _ _ => sq_nonneg _
  have hF:0≤F:=sum_nonneg fun _ _ => sq_nonneg _
  have hpair:(∑ n ∈ P,a n*d n)=(E:ℂ):=by
    dsimp only [d,E]
    simp only [mul_sum,Complex.ofReal_sum,Complex.ofReal_pow,← Complex.mul_conj']
    rw [sum_comm]
    apply sum_congr rfl
    intro t _
    dsimp only [q,zaa]
    rw [sum_mul]
    apply sum_congr rfl
    intro n _
    ring
  have hD:(∑ n ∈ P,‖d n‖^2)≤C*E:=by
    simpa only [d,E,Complex.norm_conj] using hdual (fun t => conj (q t))
  have hsq:=zis P a d
  rw [hpair,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hsq
  change E^2≤F*∑ n ∈ P,‖d n‖^2 at hsq
  have hh:=hsq.trans (mul_le_mul_of_nonneg_left hD hF)
  change E≤C*F
  by_cases hz:E=0
  · rw [hz]
    positivity
  · have hp:0 < E:=lt_of_le_of_ne hE (Ne.symm hz)
    nlinarith
noncomputable def zav (P:Finset ℕ) (w:ℕ → ℝ) (t:ℝ):ℂ:=
  ∑ n ∈ P,(w n:ℂ)*Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)
lemma zfS (P:Finset ℕ) (w:ℕ → ℝ) (t:ℝ) :
    zav P w (-t)=conj (zav P w t):=by
  unfold zav
  simp only [map_sum,map_mul,Complex.conj_ofReal,← Complex.exp_conj]
  apply sum_congr rfl
  intro n _
  congr 2
  simp only [Complex.conj_I,Complex.ofReal_mul,Complex.ofReal_neg]
  ring
lemma zcL (P:Finset ℕ) (S:Finset ℝ)
    (w:ℕ → ℝ) (b:ℝ → ℂ) :
    (∑ n ∈ P,w n*‖∑ t ∈ S,b t *
      Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)‖^2) =
      ∑ t ∈ S,∑ u ∈ S,
        ((b t*conj (b u))*zav P w (t-u)).re:=by
  have he:((∑ n ∈ P,w n*‖∑ t ∈ S,b t *
      Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)‖^2:ℝ):ℂ) =
      ∑ t ∈ S,∑ u ∈ S,
        (b t*conj (b u))*zav P w (t-u):=by
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,
      ← Complex.mul_conj',map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext t; rw [sum_comm]
    rw [sum_comm (s:=S) (t:=S)]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro u _
    unfold zav
    rw [mul_sum]
    apply sum_congr rfl
    intro n _
    have hh:=zcd (-Real.log (n:ℝ)*t) (-Real.log (n:ℝ)*u)
    rw [show -Real.log (n:ℝ)*t - -Real.log (n:ℝ)*u =
      -Real.log (n:ℝ)*(t-u) by ring] at hh
    rw [← hh]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,mul_assoc,mul_comm,mul_left_comm]
  simpa only [Complex.ofReal_re,Complex.re_sum] using congrArg Complex.re he
theorem zgL (P:Finset ℕ) (S:Finset ℝ)
    (w:ℕ → ℝ) {C:ℝ}
    (hrow : ∀ t ∈ S,∑ u ∈ S,‖zav P w (t-u)‖ ≤ C)
    (b:ℝ → ℂ) :
    (∑ n ∈ P,w n*‖∑ t ∈ S,b t *
      Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)‖^2) ≤
        C*∑ t ∈ S,‖b t‖^2:=by
  rw [zcL]
  apply le_trans (b:=∑ t ∈ S,∑ u ∈ S,
    ‖b t‖*‖b u‖*‖zav P w (t-u)‖)
  · apply sum_le_sum
    intro t _
    apply sum_le_sum
    intro u _
    simpa only [norm_mul,Complex.norm_conj] using Complex.re_le_norm
      ((b t*conj (b u))*zav P w (t-u))
  · apply zcf S _ (fun t => ‖b t‖) C
      (fun _ _ _ _ => norm_nonneg _) _ hrow
    intro t _ u _
    have hh:=zfS P w (t-u)
    rw [neg_sub] at hh
    rw [hh,Complex.norm_conj]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
lemma ziY (S:Finset ℝ)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) (t:ℝ) :
    (∑ u ∈ S,1/(1+(u-t)^2))≤8:=by
  let F:ℝ → ℝ:=fun x => 1/(1+(x-t)^2)
  let F' : ℝ → ℝ:=fun x => -2*(x-t)/(1+(x-t)^2)^2
  have hD (x:ℝ):0 < 1+(x-t)^2:=by positivity
  have hF:Continuous F:=continuous_const.div
    (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
    (fun x => (hD x).ne')
  have hder (x:ℝ):HasDerivAt F (F' x) x:=by
    have hh:=((hasDerivAt_id x).sub_const t).pow 2
    have hi:=(hh.const_add 1).inv (hD x).ne'
    convert! hi using 1
    · funext y
      simp [F,one_div]
    · dsimp [F']
      ring
  have hb (x:ℝ) : |F' x| ≤ F x:=by
    dsimp [F',F]
    rw [abs_div,abs_mul,abs_neg,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_pow,abs_of_pos (hD x)]
    apply (div_le_div_iff₀ (sq_pos_of_pos (hD x)) (hD x)).mpr
    have ha:=sq_nonneg (|x-t|-1)
    rw [sub_sq,sq_abs] at ha
    nlinarith [hD x]
  have hval (u:ℝ):F u ≤ ∫ x in u..(u+1),2*F x:=by
    have hh:=zdi F F' F hF hder hF
      (fun x => by dsimp [F]; positivity) hb u
    convert! hh using 1
    congr 1
    funext x
    ring
  let M:ℝ:=(∑ u ∈ S,|u|)+1
  have hM:0 < M:=by dsimp [M]; positivity
  have hrange : ∀ u ∈ S,-M≤u ∧ u+1≤M:=by
    intro u hu
    have hh : |u| ≤ ∑ v ∈ S,|v|:=single_le_sum (fun v _ => abs_nonneg v) hu
    have hh':=abs_le.mp hh
    dsimp [M]
    constructor <;> linarith
  have hs:=zdg S (fun x => 2*F x) (hF.const_mul 2)
    (fun x => by dsimp [F]; positivity) hsep (-M) M (by linarith) hrange
  have hint:(∫ x in -M..M,F x)≤Real.pi:=by
    change (∫ x in -M..M,(fun y:ℝ => 1/(1+y^2)) (x-t)) ≤ _
    rw [intervalIntegral.integral_comp_sub_right (fun y:ℝ => 1/(1+y^2)) t,integral_one_div_one_add_sq]
    linarith [Real.arctan_lt_pi_div_two (M-t),Real.neg_pi_div_two_lt_arctan (-M-t)]
  calc
    _ = ∑ u ∈ S,F u:=rfl
    _ ≤ ∑ u ∈ S,∫ x in u..(u+1),2*F x:=sum_le_sum fun u _ => hval u
    _ ≤ ∫ x in -M..M,2*F x:=hs
    _=2*(∫ x in -M..M,F x):=intervalIntegral.integral_const_mul _ _
    _≤2*Real.pi:=mul_le_mul_of_nonneg_left hint (by norm_num)
    _≤8:=by linarith [Real.pi_lt_four]
lemma zjb (S:Finset ℝ)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) {N:ℝ} (hN:0≤N) (t:ℝ) :
    (∑ u ∈ S,4*N/(4+(t-u)^2))≤32*N:=by
  calc
    _ ≤ ∑ u ∈ S,4*N*(1/(1+(u-t)^2)):=by
      apply sum_le_sum
      intro u _
      rw [mul_one_div,show (t-u)^2=(u-t)^2 by ring]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      linarith
    _=4*N*(∑ u ∈ S,1/(1+(u-t)^2)):=(mul_sum _ _ _).symm
    _≤4*N*8:=mul_le_mul_of_nonneg_left (ziY S hsep t)
      (by positivity)
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory TwoPointCorrelations
open scoped ComplexConjugate
noncomputable def zam (N t:ℝ):ℂ:=
  Complex.exp (((-Real.log N*t:ℝ):ℂ)*Complex.I)*((4*N/(4+t^2):ℝ):ℂ)
noncomputable def zaU (N:ℝ) (S:Finset ℝ) (b:ℝ → ℂ):ℝ:=
  N * ∫ v:ℝ,Real.exp (-|v|/(1/2)) *
    ‖zaa S (fun t => b t *
      Complex.exp (((-Real.log N*t:ℝ):ℂ)*Complex.I)) (fun t => -t) v‖^2
lemma zge {N:ℝ} (hN:0≤N) (S:Finset ℝ) (b:ℝ → ℂ) :
    0≤zaU N S b:=by
  unfold zaU
  apply mul_nonneg hN
  exact integral_nonneg (fun _ => by positivity)
lemma zdn {N:ℝ} (hN:0≤N) (t:ℝ) :
    ‖zam N t‖ = 4*N/(4+t^2):=by
  unfold zam
  rw [norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
lemma zcG (N:ℝ) (S:Finset ℝ) (b:ℝ → ℂ) :
    zaU N S b = ∑ t ∈ S,∑ u ∈ S,
      ((b t*conj (b u))*zam N (t-u)).re:=by
  unfold zaU
  rw [zdj S _ _ (by norm_num:(0:ℝ) < 1/2),mul_sum]
  apply sum_congr rfl
  intro t _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have hp:=zcd (-Real.log N*t) (-Real.log N*u)
  rw [show -Real.log N*t - -Real.log N*u = -Real.log N*(t-u) by ring] at hp
  have he:(b t*Complex.exp (((-Real.log N*t:ℝ):ℂ)*Complex.I))*
      conj (b u*Complex.exp (((-Real.log N*u:ℝ):ℂ)*Complex.I)) =
      (b t*conj (b u))*Complex.exp (((-Real.log N*(t-u):ℝ):ℂ)*Complex.I):=by
    rw [map_mul,← hp]
    ring
  rw [he]
  unfold zam
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  have hden:0 < 4+(t-u)^2:=by positivity
  field_simp
  ring
lemma zgc {N:ℝ} (hN:0≤N) (S:Finset ℝ)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) (b:ℝ → ℂ) :
    zaU N S b≤32*N*∑ t ∈ S,‖b t‖^2:=by
  rw [zcG]
  calc
    _ ≤ ∑ t ∈ S,∑ u ∈ S,‖b t‖*‖b u‖*(4*N/(4+(t-u)^2)):=by
      apply sum_le_sum
      intro t _
      apply sum_le_sum
      intro u _
      simpa only [norm_mul,Complex.norm_conj,zdn hN] using
        Complex.re_le_norm ((b t*conj (b u))*zam N (t-u))
    _ ≤ _:=by
      apply zcf S _ (fun t => ‖b t‖) (32*N)
        (fun _ _ _ _ => by positivity) _ (fun t _ => zjb S hsep hN t)
      intro t _ u _
      rw [show (t-u)^2=(u-t)^2 by ring]
lemma zgD (S:Finset ℝ) (b:ℝ → ℂ)
    (K L:ℝ → ℝ → ℂ) {δ:ℝ} (hδ:0 ≤ δ)
    (herror : ∀ t ∈ S,∀ u ∈ S,‖K t u-L t u‖ ≤ δ) :
    |(∑ t ∈ S,∑ u ∈ S,((b t*conj (b u))*K t u).re) -
      (∑ t ∈ S,∑ u ∈ S,((b t*conj (b u))*L t u).re)| ≤
        δ*S.card*∑ t ∈ S,‖b t‖^2:=by
  have he:(∑ t ∈ S,∑ u ∈ S,((b t*conj (b u))*K t u).re) -
      (∑ t ∈ S,∑ u ∈ S,((b t*conj (b u))*L t u).re) =
      (∑ t ∈ S,∑ u ∈ S,(b t*conj (b u))*(K t u-L t u)).re:=by
    simp only [Complex.re_sum,mul_sub,Complex.sub_re,sum_sub_distrib]
  rw [he]
  calc
    _ ≤ ‖∑ t ∈ S,∑ u ∈ S,(b t*conj (b u))*(K t u-L t u)‖:=Complex.abs_re_le_norm _
    _ ≤ ∑ t ∈ S,∑ u ∈ S,‖(b t*conj (b u))*(K t u-L t u)‖:=
      (norm_sum_le _ _).trans (sum_le_sum fun t _ => norm_sum_le _ _)
    _ ≤ ∑ t ∈ S,∑ u ∈ S,‖b t‖*‖b u‖*δ:=by
      apply sum_le_sum
      intro t ht
      apply sum_le_sum
      intro u hu
      simp only [norm_mul,Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (herror t ht u hu) (by positivity)
    _ = δ*(∑ t ∈ S,‖b t‖)^2:=by
      simp only [← sum_mul,← mul_sum]
      ring
    _ ≤ _:=by
      have hh:=sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun t => ‖b t‖)
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh hδ
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open MeasureTheory Complex
lemma zfV (N t x:ℝ) :
    zab N t x =
      Complex.exp (((-Real.log N*t:ℝ):ℂ)*I)*zbm N t x:=by
  unfold zab zbm
  rw [mul_left_comm,← Complex.exp_add]
  congr 2
  push_cast
  ring
lemma zft (N t:ℝ) :
    (∫ x in Set.Ioi (0:ℝ),zab N t x)=zam N t:=by
  simp_rw [zfV]
  rw [integral_const_mul,zfs]
  rfl
lemma zga {N B:ℝ} (hN:0 < N) (hNB:N≤B) (t:ℝ) :
    (∫ x in Set.Ioi B,‖zab N t x‖)=N^3/(2*B^2):=by
  have hB:0 < B:=hN.trans_le hNB
  have he (x:ℝ) (hx:x ∈ Set.Ioi B) :
      ‖zab N t x‖ = N^3*x^(-3:ℝ):=by
    have hNx:=hNB.trans hx.le
    rw [zcg,abs_of_nonneg (zbA hN.le
      (hN.le.trans hNx)),zbn hN hNx,
      Real.rpow_neg (hN.le.trans hNx),Real.rpow_ofNat]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num:(-3:ℝ) < -1) hB]
  norm_num only [neg_add_cancel_left,show (-3:ℝ)+1 = -2 by norm_num]
  rw [Real.rpow_neg hB.le,Real.rpow_two]
  ring
lemma zfZ {N B:ℝ} (hN:0 < N) (hNB:N≤B) (t:ℝ) :
    IntegrableOn (zab N t) (Set.Ioi B):=by
  have hB:0 < B:=hN.trans_le hNB
  have hm:AEStronglyMeasurable (zab N t) (volume.restrict (Set.Ioi B)):=
    ((zcA hN t).mono (by
      intro x hx
      exact (hB.trans hx).le)).aestronglyMeasurable measurableSet_Ioi
  apply (integrableOn_Ioi_rpow_of_lt (by norm_num:(-3:ℝ) < -1) hB).const_mul (N^3) |>.mono' hm
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [zcg,abs_of_nonneg (zbA hN.le
    (hB.trans hx).le),zbn hN (hNB.trans hx.le),
    Real.rpow_neg (hB.trans hx).le,Real.rpow_ofNat]
  exact le_of_eq (by ring)
lemma zfX {N:ℝ} (hN:0 < N) (t:ℝ) :
    IntegrableOn (zab N t) (Set.Ioi 0):=by
  have hleft:IntegrableOn (zab N t) (Set.Ioc 0 N):=
    ((zcA hN t).mono Set.Icc_subset_Ici_self).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hright:=zfZ hN le_rfl t
  have hu:Set.Ioc (0:ℝ) N ∪ Set.Ioi N=Set.Ioi 0:=by
    ext x
    simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith [hN]
    · intro hx
      by_cases hxN:x≤N
      · exact Or.inl ⟨hx,hxN⟩
      · exact Or.inr (lt_of_not_ge hxN)
  rw [← hu]
  exact hleft.union hright
theorem zfY {N B:ℝ} (hN:0 < N) (hNB:N≤B) (t:ℝ) :
    ‖(∫ x in (0:ℝ)..B,zab N t x) - zam N t‖ ≤
      N^3/(2*B^2):=by
  have hB:=hN.trans_le hNB
  have hi:=zfX hN t
  have hu:Set.Ioc (0:ℝ) B ∪ Set.Ioi B=Set.Ioi 0:=by
    ext x
    simp only [Set.mem_union,Set.mem_Ioc,Set.mem_Ioi]
    constructor
    · rintro (h | h) <;> linarith [hB]
    · intro hx
      by_cases hxB:x≤B
      · exact Or.inl ⟨hx,hxB⟩
      · exact Or.inr (lt_of_not_ge hxB)
  have he:=setIntegral_union (f:=zab N t)
    (s:=Set.Ioc 0 B) (t:=Set.Ioi B) (by
      apply Set.disjoint_left.mpr
      intro x hx hy
      exact (not_lt_of_ge hx.2) hy)
    measurableSet_Ioi (hi.mono_set Set.Ioc_subset_Ioi_self)
    (hi.mono_set (Set.Ioi_subset_Ioi hB.le))
  rw [hu,zft] at he
  rw [intervalIntegral.integral_of_le hB.le,he,
    show ((∫ x in Set.Ioc (0:ℝ) B,zab N t x) -
      ((∫ x in Set.Ioc (0:ℝ) B,zab N t x)+
        ∫ x in Set.Ioi B,zab N t x)) =
      -(∫ x in Set.Ioi B,zab N t x) by ring,norm_neg]
  exact (norm_integral_le_integral_norm _).trans_eq (zga hN hNB t)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped Classical
lemma zjg (P:Finset ℕ) (hP : ∀ p ∈ P,p.Prime) (Z:ℕ) :
    (P.powerset.filter (fun D => (∏ p ∈ D,p)≤Z)).card≤Z+1:=by
  rw [← card_range (Z+1)]
  apply card_le_card_of_injOn (fun D => ∏ p ∈ D,p)
  · intro D hD
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hD).2)
  · intro D hD E hE hDE
    exact ziG hP (mem_powerset.mp (mem_filter.mp hD).1)
      (mem_powerset.mp (mem_filter.mp hE).1) hDE
noncomputable def zaK (P:Finset ℕ) (n:ℕ):Finset ℕ:=
  P.filter (fun p => p ∣ n)
lemma ziC {P:Finset ℕ} {Z n:ℕ}
    (hP : ∀ p ∈ P,p.Prime ∧ p≤Z) (hn:n.Prime) (hZn:Z < n) :
    zaK P n = ∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hpP,hpn⟩:=mem_filter.mp hp
  have he:=(Nat.prime_dvd_prime_iff_eq (hP p hpP).1 hn).mp hpn
  have:=(hP p hpP).2
  omega
theorem ziL [hGiven:Fact zai] : ∃ C:ℝ,0 < C ∧
    ∀ (K Z:ℕ) (P Q:Finset ℕ) (w:ℕ → ℝ) (M R:ℝ),
      2≤Z → 0≤M → 0≤R →
      (∀ p ∈ P,p.Prime ∧ p≤Z) →
      Q ⊆ Icc 1 K → (∀ q ∈ Q,q.Prime ∧ Z < q) →
      (∀ n ∈ Icc 1 K,0≤w n) →
      (∀ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤Z),
        |zaL (fun n:Icc 1 K => zaK P n)
          (fun n => w n) M (fun p => 1/(p:ℝ)) D| ≤ R) →
      (∑ q ∈ Q,w q)≤C*M*(∏ p ∈ P,(1-1/(p:ℝ)))+(Z+1:ℕ)*R:=by
  obtain ⟨A,hA,hdim⟩:=zjd ziH
    (k:=1) (by norm_num)
  obtain ⟨C,hC,hbound⟩:=zfi 2 A (by norm_num) hA
  refine ⟨C,hC,?_⟩
  intro K Z P Q w M R hZ hM hR hP hQ hQprime hw herr
  have hg : ∀ p ∈ P,0≤1/(p:ℝ) ∧ 1/(p:ℝ)≤1/2 ∧
      1/(p:ℝ)≤1/(p:ℝ):=by
    intro p hp
    have hp2:(2:ℝ)≤p:=by exact_mod_cast (hP p hp).1.two_le
    exact ⟨by positivity,one_div_le_one_div_of_le (by norm_num) hp2,le_rfl⟩
  have hs:=hbound (Icc 1 K) P (fun n => zaK P n)
    (fun n => w n) M Z (fun p => 1/(p:ℝ)) (by exact_mod_cast hZ) hM
    (fun n => hw n n.property)
    (fun p hp => ⟨(hP p hp).1,by exact_mod_cast (hP p hp).2⟩)
    (fun p hp => ⟨(hg p hp).1,lt_of_le_of_lt (hg p hp).2.1 (by norm_num)⟩)
    (by simpa only [mul_one] using hdim P _ Z (fun p hp => (hP p hp).1) hg)
  simp only [Nat.cast_le] at hs
  have havoid (q:ℕ) (hq:q ∈ Q):zaw P (zaK P q)=1:=by
    rw [ziC hP (hQprime q hq).1 (hQprime q hq).2]
    simp [zaw]
  have hleft:(∑ q ∈ Q,w q) ≤
      ∑ n:Icc 1 K,w n*zaw P (zaK P n):=by
    rw [(Icc 1 K).sum_coe_sort (fun n:ℕ => w n*zaw P (zaK P n))]
    calc
      _ = ∑ q ∈ Q,w q*zaw P (zaK P q):=by
        apply sum_congr rfl
        intro q hq
        rw [havoid q hq,mul_one]
      _ ≤ _:=sum_le_sum_of_subset_of_nonneg hQ (by
        intro n hn _
        exact mul_nonneg (hw n hn) (by unfold zaw; split_ifs <;> norm_num))
  apply hleft.trans (hs.trans _)
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤Z),R:=
      sum_le_sum herr
    _=((P.powerset.filter (fun D => (∏ p ∈ D,p)≤Z)).card:ℝ)*R:=by simp
    _ ≤ _:=by
      have hh:((P.powerset.filter (fun D => (∏ p ∈ D,p)≤Z)).card:ℝ)≤(Z+1:ℕ):=by
        exact_mod_cast zjg P (fun p hp => (hP p hp).1) Z
      exact mul_le_mul_of_nonneg_right hh hR
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped Classical ComplexConjugate
lemma ziF (D:Finset ℕ) (hD : ∀ p ∈ D,p.Prime) (n:ℕ) :
    (∏ p ∈ D,p) ∣ n ↔ ∀ p ∈ D,p ∣ n:=by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert p D hp ih =>
    have hprime:p.Prime:=hD p (mem_insert_self _ _)
    have hD' : ∀ q ∈ D,q.Prime:=fun q hq => hD q (mem_insert_of_mem hq)
    have hcop:p.Coprime (∏ q ∈ D,q):=by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply (Nat.coprime_primes hprime (hD' q hq)).mpr
      intro he
      exact hp (he ▸ hq)
    rw [prod_insert hp]
    constructor
    · intro h q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact dvd_trans (dvd_mul_right _ _) h
      · exact ((ih hD').mp (dvd_trans (dvd_mul_left _ _) h)) q hq
    · intro h
      apply hcop.mul_dvd_of_dvd_of_dvd (h p (mem_insert_self _ _))
      exact (ih hD').mpr (fun q hq => h q (mem_insert_of_mem hq))
lemma ziD {P D:Finset ℕ}
    (hD:D ⊆ P) (hprime : ∀ p ∈ D,p.Prime) (n:ℕ) :
    D ⊆ zaK P n ↔ (∏ p ∈ D,p) ∣ n:=by
  rw [ziF D hprime]
  constructor
  · intro h p hp
    exact (mem_filter.mp (h hp)).2
  · intro h p hp
    exact mem_filter.mpr ⟨hD hp,h p hp⟩
noncomputable def zaF (K d:ℕ) (N t:ℝ):ℂ:=
  zav ((Icc 1 K).filter (fun n => d ∣ n)) (fun n => zan N n) t
noncomputable def zaO (N:ℝ) (S:Finset ℝ) (b:ℝ → ℂ) (n:ℕ):ℝ:=
  zan N n * ‖∑ t ∈ S,b t *
    Complex.exp (((-Real.log (n:ℝ)*t:ℝ):ℂ)*Complex.I)‖^2
lemma zgf {N:ℝ} (hN:0≤N)
    (S:Finset ℝ) (b:ℝ → ℂ) (n:ℕ):0≤zaO N S b n:=by
  exact mul_nonneg (zbA hN (Nat.cast_nonneg n)) (sq_nonneg _)
lemma zgd (N:ℝ) (S:Finset ℝ) (b:ℝ → ℂ) (d:ℕ) :
    zaU N S b/d = ∑ t ∈ S,∑ u ∈ S,
      ((b t*conj (b u))*(zam N (t-u)/(d:ℂ))).re:=by
  rw [zcG,sum_div]
  apply sum_congr rfl
  intro t _
  rw [sum_div]
  apply sum_congr rfl
  intro u _
  rw [← mul_div_assoc]
  simp only [div_eq_mul_inv,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
theorem zgH {P D:Finset ℕ}
    (hD:D ⊆ P) (hprime : ∀ p ∈ D,p.Prime)
    (K:ℕ) (N:ℝ) (S:Finset ℝ) (b:ℝ → ℂ)
    {δ:ℝ} (hδ:0 ≤ δ)
    (hkernel : ∀ t ∈ S,∀ u ∈ S,
      ‖zaF K (∏ p ∈ D,p) N (t-u) -
        zam N (t-u)/((∏ p ∈ D,p:ℕ):ℂ)‖ ≤ δ) :
    |zaL (fun n:Icc 1 K => zaK P n)
      (fun n => zaO N S b n) (zaU N S b)
      (fun p => 1/(p:ℝ)) D| ≤ δ*S.card*∑ t ∈ S,‖b t‖^2:=by
  have hcond (n:Icc 1 K):=ziD hD hprime n
  have hi:zbt (fun n:Icc 1 K => zaK P n)
      (fun n => zaO N S b n) D =
      ∑ n ∈ (Icc 1 K).filter (fun n => (∏ p ∈ D,p) ∣ n),zaO N S b n:=by
    unfold zbt
    simp_rw [hcond]
    rw [(Icc 1 K).sum_coe_sort (fun n:ℕ => if (∏ p ∈ D,p) ∣ n then
      zaO N S b n else 0),sum_filter]
  have hp:(∏ p ∈ D,1/(p:ℝ))=1/((∏ p ∈ D,p:ℕ):ℝ):=by
    rw [prod_div_distrib]
    simp
  unfold zaL
  rw [hi,hp,mul_one_div,zgd]
  rw [show (∑ n ∈ (Icc 1 K).filter (fun n => (∏ p ∈ D,p) ∣ n),
      zaO N S b n) = ∑ t ∈ S,∑ u ∈ S,
      ((b t*conj (b u))*zaF K (∏ p ∈ D,p) N (t-u)).re from
    zcL _ S (fun n => zan N n) b]
  exact zgD S b _ _ hδ hkernel
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset MeasureTheory
lemma zdz {E:Type*} [AddCommMonoid E] (f:ℕ → E)
    (K d:ℕ) (hd:0 < d) :
    (∑ m ∈ range (K/d),f (d*(m+1))) =
      ∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n),f n:=by
  rw [zdv (fun m => f (d*m))]
  apply sum_bij (fun m _ => d*m)
  · intro m hm
    obtain ⟨hm1,hmK⟩:=mem_Icc.mp hm
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨by nlinarith,?_⟩,dvd_mul_right _ _⟩
    have hh:=(Nat.le_div_iff_mul_le hd).mp hmK
    simpa only [Nat.mul_comm] using hh
  · intro m hm n hn he
    exact Nat.eq_of_mul_eq_mul_left hd he
  · intro n hn
    obtain ⟨hnK,hdn⟩:=mem_filter.mp hn
    obtain ⟨hn1,hnK⟩:=mem_Icc.mp hnK
    have he:d*(n/d)=n:=Nat.mul_div_cancel' hdn
    refine ⟨n/d,mem_Icc.mpr ⟨?_,Nat.div_le_div_right hnK⟩,he⟩
    have hdle:=Nat.le_of_dvd (by omega:0 < n) hdn
    exact Nat.div_pos hdle hd
  · intro m hm
    rfl
lemma zgj {N d:ℝ} (hN:0 < N) (hd:0 < d)
    (M:ℕ) (t:ℝ) :
    ‖(∑ m ∈ range M,zab N t (d*(m+1))) -
      (d⁻¹:ℂ)*(∫ x in (0:ℝ)..d*M,zab N t x)‖ ≤
        (M:ℝ)*d*((3+|t|)/N):=by
  have hh:=zfF
    (fun x => zab N t (d*x)) M
    (L:=d*((3+|t|)/N)) (by positivity) (by
      intro x hx y hy
      have hb:=zcF hN (mul_nonneg hd.le hx.1)
        (mul_nonneg hd.le hy.1) t
      rw [← mul_sub,abs_mul,abs_of_pos hd] at hb
      exact hb.trans_eq (by ring))
  rw [intervalIntegral.integral_comp_mul_left (f:=zab N t) hd.ne',mul_zero,
    Complex.real_smul] at hh
  simpa only [mul_assoc,Complex.ofReal_inv] using hh
theorem zgh {N:ℝ} (hN:0 < N) (K d:ℕ) (hd:0 < d)
    (hB:N≤(d:ℝ)*(K/d:ℕ)) (t:ℝ) :
    ‖zaF K d N t-zam N t/(d:ℂ)‖ ≤
      (K/d:ℕ)*(d:ℝ)*((3+|t|)/N)+N^3/((d:ℝ)*2*((d:ℝ)*(K/d:ℕ))^2):=by
  have hdR:(0:ℝ) < d:=by exact_mod_cast hd
  have he:zaF K d N t =
      ∑ m ∈ range (K/d),zab N t ((d:ℝ)*(m+1)):=by
    unfold zaF zav
    change (∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n),zab N t n) = _
    rw [← zdz (fun n => zab N t n) K d hd]
    apply sum_congr rfl
    intro m hm
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  rw [he]
  have hg:=zgj hN hdR (K/d) t
  have ht:=zfY hN hB t
  let I:ℂ:=∫ x in (0:ℝ)..(d:ℝ)*(K/d:ℕ),zab N t x
  calc
    _ ≤ ‖(∑ m ∈ range (K/d),zab N t ((d:ℝ)*(m+1))) - (d:ℂ)⁻¹*I‖ +
        ‖(d:ℂ)⁻¹*I-zam N t/(d:ℂ)‖:=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤(K/d:ℕ)*(d:ℝ)*((3+|t|)/N)+N^3/((d:ℝ)*2*((d:ℝ)*(K/d:ℕ))^2):=by
      apply add_le_add hg
      rw [div_eq_mul_inv,mul_comm (zam N t),← mul_sub,
        norm_mul,norm_inv,Complex.norm_natCast]
      have hh:=mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hdR.le)
      exact hh.trans_eq (by ring)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Topology
theorem zgB [hGiven:Fact zai] (B:ℝ) (hB:1/2≤B) :
    ∃ A δ V:ℝ,0 < A ∧ 0 < δ ∧ δ≤1 ∧
      ∀ (N d t:ℝ) (Z K J:ℕ),0 < d → d≤N → 0 < Z → V≤Z →
        K≤2^J*Z → ((2^J*Z:ℕ):ℝ)^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (Z:ℝ)^B →
        ‖∑ n ∈ Ioc Z K,zab N t (d*n)‖ ≤
          (J:ℝ)*A*(N/d)^(1-δ):=by
  obtain ⟨A,δ,hA,hδ,hδ1,hbound⟩:=zgo B hB
  obtain ⟨V,hV⟩:=eventually_atTop.mp hbound
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro N d t Z K J hd hdN hZ hVZ hK hlo hhi
  have hblocks:=zjs (Ioc Z K)
    (fun n => zab N t (d*n)) Z J (by
      intro n hn
      exact ⟨(mem_Ioc.mp hn).1,(mem_Ioc.mp hn).2.trans hK⟩)
  rw [hblocks]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _j ∈ range J,A*(N/d)^(1-δ):=by
      apply sum_le_sum
      intro j hj
      have hjJ:j≤J:=(mem_range.mp hj).le
      have hZU:Z≤2^j*Z:=by
        simpa only [one_mul] using Nat.mul_le_mul_right Z (Nat.one_le_pow j 2 (by norm_num))
      have hUU:2^j*Z≤2^J*Z:=Nat.mul_le_mul_right Z
        (Nat.pow_le_pow_right (by norm_num) hjJ)
      have he:((Ioc Z K).filter (fun n => 2^j*Z < n ∧ n≤2^(j+1)*Z)) =
          Icc (2^j*Z+1) (min K (2^(j+1)*Z)):=by
        ext n
        simp only [mem_filter,mem_Ioc,mem_Icc,le_min_iff]
        omega
      rw [he]
      have auxIntCast (f:ℤ → ℂ) (a b:ℕ) :
          (∑ n ∈ Icc a b,f (n:ℤ)) = ∑ n ∈ Icc (a:ℤ) (b:ℤ),f n:=by
        apply sum_bij (fun (n:ℕ) _ => (n:ℤ))
        · intro n hn
          exact mem_Icc.mpr ⟨by exact_mod_cast (mem_Icc.mp hn).1,
            by exact_mod_cast (mem_Icc.mp hn).2⟩
        · intro n _ m _ h
          exact_mod_cast h
        · intro m hm
          have hm0:0 ≤ m:=(Nat.cast_nonneg a).trans (mem_Icc.mp hm).1
          refine ⟨m.toNat,mem_Icc.mpr ⟨?_,?_⟩,Int.toNat_of_nonneg hm0⟩
          · exact_mod_cast (show (a:ℤ)≤(m.toNat:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).1)
          · exact_mod_cast (show (m.toNat:ℤ)≤(b:ℤ) by simpa [Int.toNat_of_nonneg hm0] using (mem_Icc.mp hm).2)
        · intro n hn
          rfl
      have hcast:=auxIntCast (fun n:ℤ => zab N t (d*n))
        (2^j*Z+1) (min K (2^(j+1)*Z))
      simp only [Int.cast_natCast] at hcast
      rw [hcast]
      apply hV ((2^j*Z:ℕ):ℝ) (hVZ.trans (by exact_mod_cast hZU)) N d t _ _ hd hdN
      · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hUU) (by norm_num)).trans hlo
      · exact hhi.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hZU) (by linarith))
      · push_cast
        linarith
      · have hh:min K (2^(j+1)*Z)≤2*(2^j*Z):=by
          have hm:=min_le_right K (2^(j+1)*Z)
          simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hm
        exact_mod_cast hh
    _ = _:=by simp; ring
lemma zgC {N d:ℝ} (hN:0 < N) (hd:0≤d)
    (t:ℝ) (M Z:ℕ) (hMZ:M≤Z) :
    ‖∑ m ∈ Icc 1 M,zab N t (d*m)‖ ≤ d*(Z:ℝ)^2/N:=by
  have hpoint (m:ℕ) (hm:m ∈ Icc 1 M) :
      ‖zab N t (d*m)‖ ≤ d*(Z:ℝ)/N:=by
    apply (zdm hN (mul_nonneg hd (Nat.cast_nonneg m)) t).trans
    apply div_le_div_of_nonneg_right _ hN.le
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (mem_Icc.mp hm).2.trans hMZ) hd
  calc
    _ ≤ ∑ m ∈ Icc 1 M,‖zab N t (d*m)‖:=norm_sum_le _ _
    _ ≤ ∑ _m ∈ Icc 1 M,d*(Z:ℝ)/N:=sum_le_sum hpoint
    _=(M:ℝ)*(d*(Z:ℝ)/N):=by simp
    _≤(Z:ℝ)*(d*(Z:ℝ)/N):=mul_le_mul_of_nonneg_right (by exact_mod_cast hMZ) (by positivity)
    _ = _:=by ring
lemma zfU (N t:ℝ) (K d:ℕ) (hd:0 < d) :
    zaF K d N t =
      ∑ m ∈ Icc 1 (K/d),zab N t ((d:ℝ)*m):=by
  unfold zaF zav
  change (∑ n ∈ (Icc 1 K).filter (fun n => d ∣ n),zab N t n) = _
  rw [← zdz (fun n => zab N t n) K d hd,
    zdv (fun m => zab N t ((d*m:ℕ):ℝ))]
  apply sum_congr rfl
  intro m hm
  simp only [Nat.cast_mul]
theorem zgk [hGiven:Fact zai] (B:ℝ) (hB:1/2≤B) :
    ∃ A δ V:ℝ,0 < A ∧ 0 < δ ∧ δ≤1 ∧
      ∀ (N t:ℝ) (d K Z J:ℕ),0 < d → (d:ℝ)≤N → 0 < Z → V≤Z →
        K/d≤2^J*Z → ((2^J*Z:ℕ):ℝ)^(1/2:ℝ) ≤ |t/(2*Real.pi)| →
        |t/(2*Real.pi)| ≤ (Z:ℝ)^B →
        ‖zaF K d N t-zam N t/(d:ℂ)‖ ≤
          (d:ℝ)*(Z:ℝ)^2/N+(J:ℝ)*A*(N/d)^(1-δ)+4*N/((d:ℝ)*(4+t^2)):=by
  obtain ⟨A,δ,V,hA,hδ,hδ1,hbound⟩:=zgB B hB
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro N t d K Z J hd hdN hZ hV hK hlo hhi
  have hdR:(0:ℝ) < d:=by exact_mod_cast hd
  have hN:0 < N:=hdR.trans_le hdN
  have hb:=hbound N d t Z (K/d) J hdR hdN hZ hV hK hlo hhi
  have he:(∑ m ∈ Icc 1 (K/d),zab N t ((d:ℝ)*m)) =
      (∑ m ∈ Icc 1 (min Z (K/d)),zab N t ((d:ℝ)*m)) +
        ∑ m ∈ Ioc Z (K/d),zab N t ((d:ℝ)*m):=by
    have hu:Icc 1 (K/d)=Icc 1 (min Z (K/d)) ∪ Ioc Z (K/d):=by
      ext m
      simp only [mem_Icc,mem_Ioc,mem_union,le_min_iff]
      omega
    rw [hu,sum_union]
    apply disjoint_left.mpr
    intro m hm hm'
    have:=(mem_Icc.mp hm).2
    have:=(mem_Ioc.mp hm').1
    omega
  rw [zfU N t K d hd,he]
  have hs:=zgC hN hdR.le t (min Z (K/d)) Z (min_le_left _ _)
  have hm : ‖zam N t/(d:ℂ)‖ = 4*N/((d:ℝ)*(4+t^2)):=by
    rw [norm_div,zdn hN.le,Complex.norm_natCast]
    field_simp
  calc
    _ ≤ ‖∑ m ∈ Icc 1 (min Z (K/d)),zab N t ((d:ℝ)*m)‖ +
        ‖∑ m ∈ Ioc Z (K/d),zab N t ((d:ℝ)*m)‖ +
          ‖zam N t/(d:ℂ)‖:=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _:=by rw [hm]; exact add_le_add (add_le_add hs hb) le_rfl
end JointDickman
end OAI

namespace OAI
namespace JointDickman
lemma zgi {N:ℝ} (hN:0 < N) (K d:ℕ) (hd:0 < d)
    (hNK:N≤(K:ℝ)/2) (hdK:(d:ℝ)≤(K:ℝ)/2) (t:ℝ) :
    ‖zaF K d N t-zam N t/(d:ℂ)‖ ≤
      (K:ℝ)*(3+|t|)/N+2*N^3/((d:ℝ)*(K:ℝ)^2):=by
  have hd0:(0:ℝ) < d:=by exact_mod_cast hd
  have hK0:(0:ℝ) < K:=by linarith
  let L:ℝ:=(d:ℝ)*(K/d:ℕ)
  have hL:(K:ℝ)/2≤L:=by
    have hmod:K % d < d:=Nat.mod_lt K hd
    have he:=Nat.mod_add_div K d
    have heR:(K:ℝ)=(K%d:ℕ)+(d:ℝ)*(K/d:ℕ):=by exact_mod_cast he.symm
    have hmR:((K%d:ℕ):ℝ) < d:=by exact_mod_cast hmod
    dsimp [L]
    linarith
  have hLK:L≤K:=by dsimp [L]; exact_mod_cast Nat.mul_div_le K d
  have hL0:0 < L:=(by linarith:0 < (K:ℝ)/2).trans_le hL
  have hh:=zgh hN K d hd (hNK.trans hL) t
  apply hh.trans
  apply add_le_add
  · have ht:0≤(3+|t|)/N:=by positivity
    calc
      _=L*((3+|t|)/N):=by dsimp [L]; ring
      _ ≤ _:=by simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_right hLK ht
  · change N^3/((d:ℝ)*2*L^2) ≤ _
    calc
      _≤N^3/((d:ℝ)*2*((K:ℝ)/2)^2):=by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL 2) (by positivity)
      _ = _:=by field_simp
theorem zgl (q d:ℕ) (hq:2≤q) (hd:0 < d) (hdq:d≤q)
    {N t:ℝ} (hNlo:(q:ℝ)^10≤N) (hNhi:N≤(q:ℝ)^11)
    (ht : |t| ≤ (q:ℝ)^7) :
    ‖zaF (q^12) d N t-zam N t/(d:ℂ)‖ ≤
      6*(q:ℝ)^9:=by
  have hqR:(2:ℝ)≤q:=by exact_mod_cast hq
  have hq0:(0:ℝ) < q:=by linarith
  have hq1:(1:ℝ)≤q:=by linarith
  have hN:0 < N:=(pow_pos hq0 10).trans_le hNlo
  have hNK:N≤((q^12:ℕ):ℝ)/2:=by
    push_cast
    apply hNhi.trans
    rw [le_div_iff₀ (by norm_num:(0:ℝ) < 2),pow_succ]
    nlinarith [pow_pos hq0 11]
  have hdK:(d:ℝ)≤((q^12:ℕ):ℝ)/2:=by
    have hdR:(d:ℝ)≤q:=by exact_mod_cast hdq
    have hp:(q:ℝ)^2≤(q:ℝ)^12:=pow_le_pow_right₀ hq1 (by norm_num)
    push_cast
    linarith [sq_nonneg ((q:ℝ)-2)]
  have hh:=zgi hN (q^12) d hd hNK hdK t
  have hfirst:((q^12:ℕ):ℝ)*(3+|t|)/N≤4*(q:ℝ)^9:=by
    calc
      _≤(q:ℝ)^12*(3+(q:ℝ)^7)/(q:ℝ)^10:=by push_cast; gcongr
      _=(q:ℝ)^2*(3+(q:ℝ)^7):=by field_simp
      _≤4*(q:ℝ)^9:=by
        have hp:=one_le_pow₀ hq1 (n:=7)
        nlinarith [mul_nonneg (sq_nonneg (q:ℝ)) (sub_nonneg.mpr hp)]
  have hsecond:2*N^3/((d:ℝ)*((q^12:ℕ):ℝ)^2)≤2*(q:ℝ)^9:=by
    have hdR:(1:ℝ)≤d:=by exact_mod_cast hd
    calc
      _≤2*((q:ℝ)^11)^3/(1*((q:ℝ)^12)^2):=by push_cast; gcongr
      _ = _:=by field_simp
  exact hh.trans (by linarith)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
lemma zcI (q:ℕ) (hq:0 < q) :
    q^12≤2^(Nat.log 2 (q^3)+1)*q^9 ∧
      2^(Nat.log 2 (q^3)+1)*q^9≤2*q^12:=by
  have hlo:=(Nat.lt_pow_succ_log_self (by norm_num:1 < 2) (q^3)).le
  have hhi:=Nat.pow_log_le_self 2 (pow_ne_zero 3 hq.ne')
  constructor
  · convert! Nat.mul_le_mul_right (q^9) hlo using 1; ring
  · rw [pow_succ]
    have hh:=Nat.mul_le_mul_right (2*q^9) hhi
    convert! hh using 1 <;> ring
lemma zgr (q:ℕ) (hq:16≤q) {t:ℝ}
    (ht:(q:ℝ)^7 ≤ |t|) :
    (((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ))^(1/2:ℝ) ≤ |t/(2*Real.pi)|:=by
  have hqR:(16:ℝ)≤q:=by exact_mod_cast hq
  have hq0:(0:ℝ) < q:=by linarith
  have hs:=(zcI q (by omega)).2
  have hsR:(((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ))≤2*(q:ℝ)^12:=by exact_mod_cast hs
  have hroot:(((2^(Nat.log 2 (q^3)+1)*q^9:ℕ):ℝ))^(1/2:ℝ)≤2*(q:ℝ)^6:=by
    rw [← Real.sqrt_eq_rpow,Real.sqrt_le_left (by positivity)]
    nlinarith [pow_nonneg hq0.le 12]
  apply hroot.trans
  rw [abs_div,abs_of_pos (by positivity:(0:ℝ) < 2*Real.pi),le_div_iff₀ (by positivity)]
  have hp:2*Real.pi≤8:=by linarith [Real.pi_lt_four]
  have h1:2*(q:ℝ)^6*(2*Real.pi)≤16*(q:ℝ)^6:=by nlinarith [pow_nonneg hq0.le 6]
  have h2:16*(q:ℝ)^6≤(q:ℝ)^7:=by
    calc
      16*(q:ℝ)^6≤(q:ℝ)*(q:ℝ)^6:=mul_le_mul_of_nonneg_right hqR (pow_nonneg hq0.le 6)
      _=(q:ℝ)^7:=by ring
  exact h1.trans (h2.trans ht)
theorem zgm [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ A δ V:ℝ,0 < A ∧ 0 < δ ∧ δ≤1 ∧
      ∀ (q d:ℕ),16≤q → 0 < d → d≤q → V≤(q:ℝ)^9 →
      ∀ (N t:ℝ),(q:ℝ)^10≤N → N≤(q:ℝ)^11 → |t| ≤ (q:ℝ)^B →
      ‖zaF (q^12) d N t-zam N t/(d:ℂ)‖ ≤
        6*(q:ℝ)^9+(Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ):=by
  obtain ⟨A,δ,V,hA,hδ,hδ1,hhigh⟩:=zgk B (by linarith)
  refine ⟨A,δ,V,hA,hδ,hδ1,?_⟩
  intro q d hq hd hdq hV N t hNlo hNhi ht
  have hqR:(16:ℝ)≤q:=by exact_mod_cast hq
  have hq0:(0:ℝ) < q:=by linarith
  have hq1:(1:ℝ)≤q:=by linarith
  have hN:0 < N:=(pow_pos hq0 10).trans_le hNlo
  have hd1:(1:ℝ)≤d:=by exact_mod_cast hd
  have hdR:(d:ℝ)≤q:=by exact_mod_cast hdq
  have hdN:(d:ℝ)≤N:=hdR.trans ((le_self_pow₀ hq1 (by norm_num:10 ≠ 0)).trans hNlo)
  have hrest:0≤(Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ):=by positivity
  by_cases htlow : |t| ≤ (q:ℝ)^7
  · exact (zgl q d (by omega) hd hdq hNlo hNhi htlow).trans (le_add_of_nonneg_right hrest)
  have htbig:(q:ℝ)^7 ≤ |t|:=le_of_not_ge htlow
  have hlo:=zgr q hq htbig
  have hhi : |t/(2*Real.pi)| ≤ (((q^9:ℕ):ℝ))^B:=by
    rw [abs_div,abs_of_pos (by positivity:(0:ℝ) < 2*Real.pi)]
    apply (div_le_self (abs_nonneg t) (by linarith [Real.pi_gt_three] : 1≤2*Real.pi)).trans
    apply ht.trans
    exact Real.rpow_le_rpow hq0.le (by
      simpa only [Nat.cast_pow] using le_self_pow₀ hq1 (by norm_num:9 ≠ 0)) (by linarith)
  have hk:q^12/d≤2^(Nat.log 2 (q^3)+1)*q^9:=
    (Nat.div_le_self _ _).trans (zcI q (by omega)).1
  have hh:=hhigh N t d (q^12) (q^9) (Nat.log 2 (q^3)+1) hd hdN
    (pow_pos (by omega:0 < q) 9) (by simpa only [Nat.cast_pow] using hV) hk hlo hhi
  have hs:(d:ℝ)*((q^9:ℕ):ℝ)^2/N≤(q:ℝ)^9:=by
    calc
      _≤(q:ℝ)*((q:ℝ)^9)^2/(q:ℝ)^10:=by push_cast; gcongr
      _ = _:=by field_simp
  have hm:4*N/((d:ℝ)*(4+t^2))≤(q:ℝ)^9:=by
    have ht2:(q:ℝ)^14≤t^2:=by
      have hp:=pow_le_pow_left₀ (pow_nonneg hq0.le 7) htbig 2
      simpa only [sq_abs,← pow_mul] using hp
    have hq3:(4:ℝ)≤(q:ℝ)^3:=by nlinarith [one_le_pow₀ hq1 (n:=2)]
    have hq14:4*(q:ℝ)^11≤(q:ℝ)^14:=by
      have hp:=mul_le_mul_of_nonneg_left hq3 (pow_nonneg hq0.le 11)
      convert! hp using 1 <;> ring
    have hx:4*N≤(d:ℝ)*(4+t^2):=by nlinarith [hNhi,hd1,sq_nonneg t]
    exact ((div_le_one (by positivity)).mpr hx).trans (one_le_pow₀ hq1)
  have hp:(N/(d:ℝ))^(1-δ)≤N^(1-δ):=
    Real.rpow_le_rpow (by positivity) (div_le_self hN.le hd1) (by linarith)
  have hj:(Nat.log 2 (q^3)+1:ℕ)*A*(N/d)^(1-δ) ≤
      (Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ):=mul_le_mul_of_nonneg_left hp (by positivity)
  exact hh.trans (by linarith [pow_nonneg hq0.le 9])
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
theorem zgv [hGiven:Fact zai] : ∃ C:ℝ,0 < C ∧
    ∀ (K Z:ℕ) (P Q:Finset ℕ) (N:ℝ) (S:Finset ℝ) (δ:ℝ),
      2≤Z → 0 < N → 0 ≤ δ →
      (∀ p ∈ P,p.Prime ∧ p≤Z) →
      Q ⊆ Icc 1 K → (∀ q ∈ Q,q.Prime ∧ Z < q) →
      (∀ q ∈ Q,N≤(q:ℝ) ∧ (q:ℝ)≤2*N) →
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) →
      (∀ D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤Z),
        ∀ t ∈ S,∀ u ∈ S,
          ‖zaF K (∏ p ∈ D,p) N (t-u) -
            zam N (t-u)/((∏ p ∈ D,p:ℕ):ℂ)‖ ≤ δ) →
      ∀ a:ℕ → ℂ,
      (∑ t ∈ S,‖zaa Q a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
        8*(32*C*N*(∏ p ∈ P,(1-1/(p:ℝ)))+(Z+1:ℕ)*δ*S.card)*
          ∑ q ∈ Q,‖a q‖^2:=by
  obtain ⟨C,hC,hsieve⟩:=ziL
  refine ⟨C,hC,?_⟩
  intro K Z P Q N S δ hZ hN hδ hP hQ hQprime hQN hsep hkernel a
  have hprod:0 ≤ ∏ p ∈ P,(1-1/(p:ℝ)):=by
    apply prod_nonneg
    intro p hp
    have hp1:(1:ℝ)≤p:=by exact_mod_cast (hP p hp).1.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith:(0:ℝ) < p)).mpr hp1)
  have hcost:0≤8*(32*C*N*(∏ p ∈ P,(1-1/(p:ℝ))) +
      (Z+1:ℕ)*δ*S.card):=by positivity
  apply zcK Q S a hcost
  intro b
  let B:ℝ:=∑ t ∈ S,‖b t‖^2
  have hB:0≤B:=sum_nonneg (fun _ _ => sq_nonneg _)
  have hR:0 ≤ δ*S.card*B:=by positivity
  have hrem (D:Finset ℕ)
      (hD:D ∈ P.powerset.filter (fun D => (∏ p ∈ D,p)≤Z)) :
      |zaL (fun n:Icc 1 K => zaK P n)
        (fun n => zaO N S b n) (zaU N S b)
        (fun p => 1/(p:ℝ)) D| ≤ δ*S.card*B:=by
    have hDP:=mem_powerset.mp (mem_filter.mp hD).1
    exact zgH hDP (fun p hp => (hP p (hDP hp)).1)
      K N S b hδ (hkernel D hD)
  have hs:=hsieve K Z P Q (zaO N S b)
    (zaU N S b) (δ*S.card*B) hZ
    (zge hN.le S b) hR hP hQ hQprime
    (fun n _ => zgf hN.le S b n) hrem
  have hmain:=zgc hN.le S hsep b
  have hupper:(∑ q ∈ Q,zaO N S b q) ≤
      (32*C*N*(∏ p ∈ P,(1-1/(p:ℝ)))+(Z+1:ℕ)*δ*S.card)*B:=by
    apply hs.trans
    calc
      _≤C*(32*N*B)*(∏ p ∈ P,(1-1/(p:ℝ)))+(Z+1:ℕ)*(δ*S.card*B):=by
        apply add_le_add _ le_rfl
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmain hC.le) hprod
      _ = _:=by ring
  have hlower:(1/8:ℝ)*(∑ q ∈ Q,‖∑ t ∈ S,b t *
      Complex.exp (((-Real.log (q:ℝ)*t:ℝ):ℂ)*Complex.I)‖^2) ≤
        ∑ q ∈ Q,zaO N S b q:=by
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    exact mul_le_mul_of_nonneg_right
      (zgg hN (hQN q hq).1 (hQN q hq).2) (sq_nonneg _)
  have hh:=hlower.trans hupper
  change _ ≤ _*B
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
theorem zgw [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ C A δ V:ℝ,0 < C ∧ 0 < A ∧ 0 < δ ∧ δ≤1 ∧
      ∀ (q Z:ℕ) (P Q:Finset ℕ) (N:ℝ) (S:Finset ℝ),
      16≤q → 2≤Z → Z≤q → V≤(q:ℝ)^9 →
      (q:ℝ)^10≤N → N≤(q:ℝ)^11 →
      (∀ p ∈ P,p.Prime ∧ p≤Z) →
      (∀ p ∈ Q,p.Prime ∧ Z < p ∧ N≤(p:ℝ) ∧ (p:ℝ)≤2*N) →
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S,∀ y ∈ S,|x-y| ≤ (q:ℝ)^B) →
      ∀ a:ℕ → ℂ,
      (∑ t ∈ S,‖zaa Q a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
        8*(32*C*N*(∏ p ∈ P,(1-1/(p:ℝ)))+(Z+1:ℕ)*
          (6*(q:ℝ)^9+(Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ))*S.card)*
            ∑ p ∈ Q,‖a p‖^2:=by
  obtain ⟨C,hC,hsample⟩:=zgv
  obtain ⟨A,δ,V,hA,hδ,hδ1,hkernel⟩:=zgm B hB
  refine ⟨C,A,δ,V,hC,hA,hδ,hδ1,?_⟩
  intro q Z P Q N S hq hZ hZq hV hNl hNu hP hQ hsep hdiam a
  have hq0:(0:ℝ) < q:=by exact_mod_cast (show 0 < q by omega)
  have hN:0 < N:=(pow_pos hq0 10).trans_le hNl
  have hQK:Q ⊆ Icc 1 (q^12):=by
    intro p hp
    apply mem_Icc.mpr
    refine ⟨(hQ p hp).1.one_le,?_⟩
    have hq2:(2:ℝ)≤q:=by exact_mod_cast (show 2≤q by omega)
    have hcut:2*N≤(q:ℝ)^12:=by
      apply (mul_le_mul_of_nonneg_left hNu (by norm_num:(0:ℝ)≤2)).trans
      calc
        2*(q:ℝ)^11≤(q:ℝ)*(q:ℝ)^11:=mul_le_mul_of_nonneg_right hq2 (pow_nonneg hq0.le 11)
        _ = _:=by ring
    exact_mod_cast (hQ p hp).2.2.2.trans hcut
  apply hsample (q^12) Z P Q N S _ hZ hN (by positivity) hP hQK
    (fun p hp => ⟨(hQ p hp).1,(hQ p hp).2.1⟩)
    (fun p hp => (hQ p hp).2.2) hsep _ a
  intro D hD x hx y hy
  have hDP:D ⊆ P:=mem_powerset.mp (mem_filter.mp hD).1
  have hd:0 < ∏ p ∈ D,p:=prod_pos (fun p hp => (hP p (hDP hp)).1.pos)
  have hdq:(∏ p ∈ D,p)≤q:=(mem_filter.mp hD).2.trans hZq
  exact hkernel q (∏ p ∈ D,p) hq hd hdq hV N (x-y) hNl hNu (hdiam x hx y hy)
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset
open scoped Topology
lemma ziK [hGiven:Fact zai] : ∃ C:ℝ,0 < C ∧
    ∀ᶠ x:ℝ in atTop,
      (∏ p ∈ (Icc 2 ⌊x⌋₊).filter Nat.Prime,(1-1/(p:ℝ)))≤C/Real.log x:=by
  let C:=Real.exp (-Real.eulerMascheroniConstant)+1
  have hC:0 < C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  have hh:=ziE.eventually
    (eventually_lt_nhds (lt_add_one (Real.exp (-Real.eulerMascheroniConstant))))
  filter_upwards [hh,eventually_gt_atTop (1:ℝ)] with x hx hx1
  rw [le_div_iff₀ (Real.log_pos hx1)]
  simpa only [mul_comm] using hx.le
lemma zcw (k:ℕ) {a:ℝ} (ha:0 < a) :
    Tendsto (fun x:ℝ => (Real.log x)^k*x^(-a)) atTop (𝓝 0):=by
  have hh:=(isLittleO_log_rpow_rpow_atTop (k:ℝ) ha).tendsto_div_nhds_zero
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  rw [Real.rpow_natCast,Real.rpow_neg hx.le,div_eq_mul_inv]
noncomputable def zbW (A δ κ q:ℝ):ℝ:=
  132*q^(2*κ-1)*Real.log q+176*A*q^(2*κ-10*δ)*(Real.log q)^2
lemma zgn (A:ℝ) {δ κ:ℝ} (hδ:0 < δ)
    (hκ:κ≤1/8) (hκδ:κ ≤ δ) :
    Tendsto (zbW A δ κ) atTop (𝓝 0):=by
  have h1:0 < 1-2*κ:=by linarith
  have h2:0 < 10*δ-2*κ:=by linarith
  have ha:=(zcw 1 h1).const_mul 132
  have hb:=(zcw 2 h2).const_mul (176*A)
  have hh:=ha.add hb
  simp only [mul_zero,add_zero] at hh
  apply hh.congr
  intro q
  dsimp [zbW]
  rw [show -(1-2*κ)=2*κ-1 by ring,show -(10*δ-2*κ)=2*κ-10*δ by ring]
  ring
lemma zgp {q:ℕ} (hq:2≤q) :
    ((Nat.log 2 (q^3)+1:ℕ):ℝ)≤8*Real.log q:=by
  have hqR:(2:ℝ)≤q:=by exact_mod_cast hq
  have hq0:(0:ℝ) < q:=by linarith
  have hlog2:(1/2:ℝ)≤Real.log 2:=by
    have hh:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ) < 2)
    norm_num at hh ⊢
    exact hh
  have hlog:(1/2:ℝ)≤Real.log q:=hlog2.trans
    (Real.log_le_log (by norm_num) hqR)
  have hh:=zeX (q^3)
  rw [Nat.cast_pow,Real.log_pow] at hh
  have hd:Real.log ((q:ℝ))*3/Real.log 2≤6*Real.log q:=by
    apply (div_le_iff₀ (by linarith:0 < Real.log 2)).mpr
    nlinarith
  have hd' : 3*Real.log (q:ℝ)/Real.log 2≤6*Real.log q:=by simpa only [mul_comm] using hd
  norm_num only [Nat.cast_ofNat] at hh
  linarith
lemma zgI {q N A δ κ z s j:ℝ}
    (hq:2≤q) (hA:0≤A) (hδ:0 < δ)
    (hNlo:q^10≤N) (hNhi:N≤q^11)
    (_hz:0≤z) (hzq:z≤2*q^κ) (hs:0 ≤ s) (hsq:s≤q^κ)
    (hj:0≤j) (hjq:j≤8*Real.log q) :
    z*(6*q^9+j*A*N^(1-δ))*s/N*Real.log N≤zbW A δ κ q:=by
  have hq0:0 < q:=by linarith
  have hN:0 < N:=(pow_pos hq0 10).trans_le hNlo
  have hlog:0≤Real.log q:=Real.log_nonneg (by linarith)
  have hlogN:0≤Real.log N:=Real.log_nonneg ((one_le_pow₀ (by linarith:1≤q)).trans hNlo)
  have hl:Real.log N≤11*Real.log q:=by
    have hh:=Real.log_le_log hN hNhi
    rwa [Real.log_pow] at hh
  have hf:q^9/N≤q^(-1:ℝ):=by
    calc
      _≤q^9/q^10:=div_le_div_of_nonneg_left (by positivity) (by positivity) hNlo
      _ = _:=by rw [← Real.rpow_natCast q 9,← Real.rpow_natCast q 10,← Real.rpow_sub hq0]; norm_num
  have hn:N^(1-δ)/N≤q^(-10*δ):=by
    have he:N^(1-δ)/N=N^(-δ):=by
      calc
        _=N^(1-δ)/N^(1:ℝ):=by rw [Real.rpow_one]
        _=N^((1-δ)-1):=(Real.rpow_sub hN _ _).symm
        _ = _:=by congr 1; ring
    rw [he]
    apply (Real.rpow_le_rpow_of_nonpos (pow_pos hq0 10) hNlo (by linarith)).trans_eq
    rw [← Real.rpow_natCast q 10,← Real.rpow_mul hq0.le]
    congr 1
    ring
  have he:(6*q^9+j*A*N^(1-δ))/N≤6*q^(-1:ℝ)+8*Real.log q*A*q^(-10*δ):=by
    calc
      _=6*(q^9/N)+(j*A)*(N^(1-δ)/N):=by ring
      _≤6*q^(-1:ℝ)+(8*Real.log q*A)*q^(-10*δ):=by
        apply add_le_add (mul_le_mul_of_nonneg_left hf (by norm_num))
        exact mul_le_mul (mul_le_mul_of_nonneg_right hjq hA) hn
          (by positivity) (by positivity)
      _ = _:=by ring
  have hzs:z*s≤2*q^(2*κ):=by
    calc
      _≤(2*q^κ)*q^κ:=mul_le_mul hzq hsq hs (by positivity)
      _ = _:=by rw [mul_assoc,← Real.rpow_add hq0]; congr 2; ring
  have hE:0≤(6*q^9+j*A*N^(1-δ))/N:=by positivity
  have hp1:q^(2*κ)*q^(-1:ℝ)=q^(2*κ-1):=by rw [← Real.rpow_add hq0]; congr 1
  have hp2:q^(2*κ)*q^(-10*δ)=q^(2*κ-10*δ):=by rw [← Real.rpow_add hq0]; congr 1; ring
  calc
    _=(z*s)*((6*q^9+j*A*N^(1-δ))/N)*Real.log N:=by ring
    _≤(2*q^(2*κ))*(6*q^(-1:ℝ)+8*Real.log q*A*q^(-10*δ))*(11*Real.log q):=
      mul_le_mul (mul_le_mul hzs he hE (by positivity)) hl hlogN (by positivity)
    _=132*(q^(2*κ)*q^(-1:ℝ))*Real.log q+
        176*A*(q^(2*κ)*q^(-10*δ))*(Real.log q)^2:=by ring
    _ = _:=by rw [hp1,hp2]; rfl
theorem zgG (A:ℝ) (hA:0≤A)
    {δ κ:ℝ} (hδ:0 < δ) (hκ:κ≤1/8) (hκδ:κ ≤ δ) :
    ∀ᶠ q:ℝ in atTop,∀ N z s j:ℝ,
      q^10≤N → N≤q^11 →
      0≤z → z≤2*q^κ → 0 ≤ s → s≤q^κ →
      0≤j → j≤8*Real.log q →
      z*(6*q^9+j*A*N^(1-δ))*s≤N/Real.log N:=by
  have hlim:=zgn A hδ hκ hκδ
  filter_upwards [eventually_ge_atTop (2:ℝ),hlim.eventually (eventually_lt_nhds zero_lt_one)] with q hq hb
  intro N z s j hNlo hNhi hz hzq hs hsq hj hjq
  have hN1:1 < N:=(one_lt_pow₀ (by linarith:1 < q) (by norm_num:10 ≠ 0)).trans_le hNlo
  have hratio:=(zgI hq hA hδ hNlo hNhi hz hzq hs hsq hj hjq).trans hb.le
  apply (le_div_iff₀ (Real.log_pos hN1)).mpr
  apply (div_le_one (by linarith:0 < N)).mp
  convert! hratio using 1; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
lemma zgJ {κ:ℝ} (hκ:0 < κ) (hκ1:κ≤1) :
    ∀ᶠ q:ℝ in atTop,
      2 ≤ ⌊q^κ⌋₊ ∧ (⌊q^κ⌋₊ : ℝ)≤q ∧
      ((⌊q^κ⌋₊+1:ℕ):ℝ)≤2*q^κ ∧
      (κ/2)*Real.log q≤Real.log (⌊q^κ⌋₊ : ℝ):=by
  have hp:=(tendsto_rpow_atTop (show 0 < κ/2 by positivity)).eventually_ge_atTop 2
  filter_upwards [eventually_gt_atTop (1:ℝ),hp] with q hq hpow
  have hq0:0 < q:=by linarith
  have he:(q^(κ/2))^2=q^κ:=by
    rw [← Real.rpow_natCast _ 2,← Real.rpow_mul hq0.le]
    congr 1
    ring
  have hfloor:q^(κ/2)≤(⌊q^κ⌋₊ : ℝ):=by
    have hh:=Nat.lt_floor_add_one (q^κ)
    nlinarith [sq_nonneg (q^(κ/2)-1)]
  have hfloor2:2 ≤ ⌊q^κ⌋₊:=by exact_mod_cast hpow.trans hfloor
  have hle:=Nat.floor_le (Real.rpow_nonneg hq0.le κ)
  refine ⟨hfloor2,hle.trans ?_,?_,?_⟩
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hq.le hκ1
  · push_cast
    have hp1:1≤q^κ:=by
      rw [← he]
      nlinarith
    linarith
  · have hh:=Real.log_le_log (Real.rpow_pos_of_pos hq0 _) hfloor
    rwa [Real.log_rpow hq0] at hh
lemma zgF {κ:ℝ} (hκ:0 < κ) :
    Tendsto (fun q:ℝ => (⌊q^κ⌋₊ : ℝ)) atTop atTop:=
  tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop hκ))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology Classical
theorem zjl [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ C κ:ℝ,0 < C ∧ 0 < κ ∧
      ∀ᶠ q:ℕ in atTop,∀ (N:ℝ) (Q:Finset ℕ) (S:Finset ℝ),
      (q:ℝ)^10≤N → N≤(q:ℝ)^11 →
      (∀ p ∈ Q,p.Prime ∧ N≤(p:ℝ) ∧ (p:ℝ)≤2*N) →
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S,∀ y ∈ S,|x-y| ≤ (q:ℝ)^B) →
      (S.card:ℝ)≤(q:ℝ)^κ →
      ∀ a:ℕ → ℂ,
      (∑ t ∈ S,‖zaa Q a (fun n => -Real.log (n:ℝ)) t‖^2) ≤
        C*N/Real.log N * ∑ p ∈ Q,‖a p‖^2:=by
  obtain ⟨C,A,δ,V,hC,hA,hδ,hδ1,hbound⟩:=zgw B hB
  obtain ⟨D,hD,hprod⟩:=ziK
  let κ:ℝ:=min (1/8) δ
  have hκ:0 < κ:=lt_min (by norm_num) hδ
  have hκ8:κ≤1/8:=min_le_left _ _
  have hκδ:κ ≤ δ:=min_le_right _ _
  have hκ1:κ≤1:=hκ8.trans (by norm_num)
  let E:ℝ:=8*(32*C*(22*D/κ)+1)
  have hE:0 < E:=by dsimp [E]; positivity
  refine ⟨E,κ,hE,hκ,?_⟩
  have hlevel:=tendsto_natCast_atTop_atTop.eventually (zgJ hκ hκ1)
  have herr:=tendsto_natCast_atTop_atTop.eventually
    (zgG A hA.le hδ hκ8 hκδ)
  have hp:=((zgF hκ).comp tendsto_natCast_atTop_atTop).eventually hprod
  have hv:=((tendsto_rpow_atTop (by norm_num:(0:ℝ) < 9)).comp
    tendsto_natCast_atTop_atTop).eventually_ge_atTop V
  filter_upwards [eventually_ge_atTop 16,hlevel,herr,hp,hv] with q hq hlevel herr hp hv
  simp only [Function.comp_apply,Real.rpow_ofNat] at hv
  simp only [Function.comp_apply,Nat.floor_natCast] at hp
  intro N Q S hNlo hNhi hQ hsep hdiam hcard a
  let Z:=⌊(q:ℝ)^κ⌋₊
  let P:=(Icc 2 Z).filter Nat.Prime
  have hqR:(2:ℝ)≤q:=by exact_mod_cast (show 2≤q by omega)
  have hq0:(0:ℝ) < q:=by linarith
  have hq1:(1:ℝ)≤q:=by linarith
  have hN1:1 < N:=(one_lt_pow₀ (by linarith:(1:ℝ) < q) (by norm_num:10 ≠ 0)).trans_le hNlo
  have hN0:0 < N:=by linarith
  have hZ:2≤Z:=hlevel.1
  have hZq:Z≤q:=by exact_mod_cast hlevel.2.1
  have hP : ∀ p ∈ P,p.Prime ∧ p≤Z:=by
    intro p hp
    exact ⟨(mem_filter.mp hp).2,(mem_Icc.mp (mem_filter.mp hp).1).2⟩
  have hQN : ∀ p ∈ Q,p.Prime ∧ Z < p ∧ N≤(p:ℝ) ∧ (p:ℝ)≤2*N:=by
    intro p hp
    have hpow:(q:ℝ) < (q:ℝ)^10:=by
      have hh:=pow_le_pow_right₀ hq1 (show 2≤10 by norm_num)
      nlinarith
    have hZp:(Z:ℝ) < p:=hlevel.2.1.trans_lt (hpow.trans_le (hNlo.trans (hQ p hp).2.1))
    exact ⟨(hQ p hp).1,by exact_mod_cast hZp,(hQ p hp).2⟩
  have hs:=hbound q Z P Q N S hq hZ hZq hv hNlo hNhi hP hQN hsep hdiam a
  have herror:=herr N (↑(Z+1)) S.card (↑(Nat.log 2 (q^3)+1)) hNlo hNhi
    (by positivity) hlevel.2.2.1 (by positivity) hcard (by positivity)
    (zgp (by omega))
  have hlogZ:(κ/22)*Real.log N≤Real.log (Z:ℝ):=by
    have hl:=Real.log_le_log hN0 hNhi
    rw [Real.log_pow] at hl
    have hzlog:(κ/2)*Real.log (q:ℝ)≤Real.log (Z:ℝ):=hlevel.2.2.2
    norm_num only [Nat.cast_ofNat] at hl
    nlinarith
  have hlogZ0:0 < Real.log (Z:ℝ):=Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogN0:=Real.log_pos hN1
  have hPbound:(∏ p ∈ P,(1-1/(p:ℝ)))≤(22*D/κ)/Real.log N:=by
    have hp' : (∏ p ∈ P,(1-1/(p:ℝ)))≤D/Real.log (Z:ℝ):=by
      simpa only [Nat.floor_natCast] using hp
    apply hp'.trans
    apply (div_le_div_iff₀ hlogZ0 hlogN0).mpr
    have hh:=mul_le_mul_of_nonneg_left hlogZ (show 0≤22*D/κ by positivity)
    have he:(22*D/κ)*((κ/22)*Real.log N)=D*Real.log N:=by field_simp
    rw [he] at hh
    exact hh
  apply hs.trans
  have hmain:32*C*N*(∏ p ∈ P,(1-1/(p:ℝ)))≤32*C*(22*D/κ)*(N/Real.log N):=by
    apply (mul_le_mul_of_nonneg_left hPbound (by positivity:0≤32*C*N)).trans_eq
    ring
  have htotal:8*(32*C*N*(∏ p ∈ P,(1-1/(p:ℝ)))+(Z+1:ℕ)*
      (6*(q:ℝ)^9+(Nat.log 2 (q^3)+1:ℕ)*A*N^(1-δ))*S.card)≤E*N/Real.log N:=by
    dsimp only [E]
    calc
      _≤8*(32*C*(22*D/κ)*(N/Real.log N)+N/Real.log N):=
        mul_le_mul_of_nonneg_left (add_le_add hmain herror) (by norm_num)
      _ = _:=by ring
  exact mul_le_mul_of_nonneg_right htotal (sum_nonneg (fun _ _ => sq_nonneg _))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Topology
theorem zjn [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ C κ:ℝ,0 < C ∧ 0 < κ ∧
      ∀ᶠ q:ℕ in atTop,∀ (N:ℝ) (Q:Finset ℕ) (S:Finset ℝ),
      (q:ℝ)^10≤N → N≤(q:ℝ)^11 →
      (∀ p ∈ Q,p.Prime ∧ N≤(p:ℝ) ∧ (p:ℝ)≤2*N) →
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S,∀ y ∈ S,|x-y| ≤ (q:ℝ)^B) →
      (S.card:ℝ)≤(q:ℝ)^κ →
      ∀ f:ℕ → ℂ,zad f →
      (∑ t ∈ S,‖zaa Q (fun p => f p/(p:ℂ))
        (fun n => -Real.log (n:ℝ)) t‖^2)≤C/(Real.log N)^2:=by
  obtain ⟨C,κ,hC,hκ,hbound⟩:=zjl B hB
  obtain ⟨D,hD,hmass⟩:=zdt
  refine ⟨C*D,κ,mul_pos hC hD,hκ,?_⟩
  filter_upwards [hbound,eventually_ge_atTop 2] with q hq hq2
  intro N Q S hNlo hNhi hQ hsep hdiam hcard f hf
  have hqr:(2:ℝ)≤q:=by exact_mod_cast hq2
  have hN2:2≤N:=by
    have hh:(q:ℝ)≤(q:ℝ)^10:=le_self_pow₀ (by linarith) (by norm_num)
    exact hqr.trans (hh.trans hNlo)
  have hN0:0 < N:=by linarith
  have hl:0 < Real.log N:=Real.log_pos (by linarith)
  have hm:(∑ p ∈ Q,‖f p/(p:ℂ)‖^2)≤D/(N*Real.log N):=by
    apply le_trans (b:=∑ p ∈ Q,1/(p:ℝ)^2)
    · apply sum_le_sum
      intro p hp
      rw [norm_div,Complex.norm_natCast,div_pow]
      exact div_le_div_of_nonneg_right
        (by nlinarith [hf p (hQ p hp).1.pos,norm_nonneg (f p)]) (sq_nonneg _)
    · exact hmass N hN2 Q hQ
  apply (hq N Q S hNlo hNhi hQ hsep hdiam hcard _).trans
  calc
    _≤C*N/Real.log N*(D/(N*Real.log N)):=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _:=by field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter Finset TwoPointCorrelations
open scoped Topology
lemma zcr {a b:ℝ} (ha:0 < a) (hab:a < b) :
    ∀ᶠ x:ℝ in atTop,x^a≤(⌊x^b⌋₊:ℝ):=by
  have hg:=(tendsto_rpow_atTop (sub_pos.mpr hab)).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1:ℝ),hg] with x hx hg
  have hx0:0 < x:=by linarith
  have ha1:1≤x^a:=Real.one_le_rpow hx ha.le
  have he:x^b=x^a*x^(b-a):=by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  have hf:=Nat.lt_floor_add_one (x^b)
  have hh:2*x^a≤x^b:=by rw [he]; nlinarith
  nlinarith
lemma zgE : ∀ᶠ x:ℝ in atTop,
    let q:=⌊x^((1:ℝ)/10)⌋₊
    2≤q ∧ (q:ℝ)^10≤x ∧ x≤(q:ℝ)^11 ∧ x^((1:ℝ)/20)≤(q:ℝ):=by
  have h11:=zcr (a:=(1:ℝ)/11) (b:=1/10)
    (by norm_num) (by norm_num)
  have h20:=zcr (a:=(1:ℝ)/20) (b:=1/10)
    (by norm_num) (by norm_num)
  have hg:=(tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/10))).eventually_ge_atTop 2
  filter_upwards [eventually_ge_atTop (1:ℝ),h11,h20,hg] with x hx h11 h20 hg
  dsimp only
  have hx0:0 < x:=by linarith
  refine ⟨hg,?_,?_,h20⟩
  · have hf:=Nat.floor_le (Real.rpow_nonneg hx0.le ((1:ℝ)/10))
    have hh:=pow_le_pow_left₀ (Nat.cast_nonneg ⌊x^((1:ℝ)/10)⌋₊) hf 10
    have he:(x^((1:ℝ)/10))^10=x:=by
      rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le]
      norm_num
    rwa [he] at hh
  · have hh:=pow_le_pow_left₀ (Real.rpow_nonneg hx0.le ((1:ℝ)/11)) h11 11
    have he:(x^((1:ℝ)/11))^11=x:=by
      rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le]
      norm_num
    rwa [he] at hh
theorem zjm [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ C γ:ℝ,0 < C ∧ 0 < γ ∧
      ∀ᶠ N:ℝ in atTop,∀ (Q:Finset ℕ) (S:Finset ℝ),
      (∀ p ∈ Q,p.Prime ∧ N≤(p:ℝ) ∧ (p:ℝ)≤2*N) →
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S,∀ y ∈ S,|x-y| ≤ N^B) →
      (S.card:ℝ)≤N^γ →
      ∀ f:ℕ → ℂ,zad f →
      (∑ t ∈ S,‖zaa Q (fun p => f p/(p:ℂ))
        (fun n => -Real.log (n:ℝ)) t‖^2)≤C/(Real.log N)^2:=by
  obtain ⟨C,κ,hC,hκ,hbound⟩:=zjn (20*B) (by linarith)
  refine ⟨C,κ/20,hC,by positivity,?_⟩
  have hscale:Tendsto (fun x:ℝ => ⌊x^((1:ℝ)/10)⌋₊) atTop atTop:=
    tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop (by norm_num))
  filter_upwards [zgE,hscale.eventually hbound,
    eventually_ge_atTop (1:ℝ)] with N hscale hbound hN
  let q:=⌊N^((1:ℝ)/10)⌋₊
  have hq0:(0:ℝ)≤q:=Nat.cast_nonneg _
  have hN0:0 < N:=by linarith
  intro Q S hQ hsep hdiam hcard f hf
  apply hbound N Q S hscale.2.1 hscale.2.2.1 hQ hsep _ _ f hf
  · intro x hx y hy
    apply (hdiam x hx y hy).trans
    calc
      N^B=(N^((1:ℝ)/20))^(20*B):=by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring
      _≤(q:ℝ)^(20*B):=Real.rpow_le_rpow (by positivity) hscale.2.2.2 (by linarith)
  · apply hcard.trans
    calc
      N^(κ/20)=(N^((1:ℝ)/20))^κ:=by
        rw [← Real.rpow_mul hN0.le]
        congr 1
        ring
      _≤(q:ℝ)^κ:=Real.rpow_le_rpow (by positivity) hscale.2.2.2 hκ.le
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Problem337
lemma zfM {x:ℝ} (hx:0 < x) :
    1/(x+1)≤Real.log (x+1)-Real.log x ∧
      Real.log (x+1)-Real.log x≤1/x:=by
  have hx1:0 < x+1:=by positivity
  rw [← Real.log_div hx1.ne' hx.ne']
  constructor
  · have h:=Real.one_sub_inv_le_log_of_pos (div_pos hx1 hx)
    convert! h using 1
    field_simp
    ring
  · have h:=Real.log_le_sub_one_of_pos (div_pos hx1 hx)
    convert! h using 1
    field_simp
    ring
lemma zfL {x y:ℝ} (hx:0 < x) (hxy:x≤y) :
    Real.log (y+1)-Real.log y≤Real.log (x+1)-Real.log x:=by
  have hy:0 < y:=hx.trans_le hxy
  rw [← Real.log_div (by positivity:x+1 ≠ 0) hx.ne',
    ← Real.log_div (by positivity:y+1 ≠ 0) hy.ne']
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hy hx).mpr
  nlinarith
theorem zds {U Z:ℝ} (hU:1≤U)
    (hZ:0 < Z) (hZU:Z≤U/4) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U) :
    ‖∑ n ∈ Icc L R,ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 8*U/Z:=by
  have hU0:0 < U:=by linarith
  have hβ:0 < Z/(4*U):=by positivity
  have hd (i:ℕ) (hiL:L≤ i) (hiR:i≤R) :
      Z/(4*U)≤Z*Real.log ((i+1:ℕ):ℝ)-Z*Real.log (i:ℝ) ∧
      Z*Real.log ((i+1:ℕ):ℝ)-Z*Real.log (i:ℝ)≤1-Z/(4*U):=by
    have hi:U≤(i:ℝ):=hL.trans (by exact_mod_cast hiL)
    have hi2:(i:ℝ)≤2*U:=(by exact_mod_cast hiR:(i:ℝ)≤R).trans hR
    have hi0:(0:ℝ) < i:=hU0.trans_le hi
    obtain ⟨hlo,hhi⟩:=zfM hi0
    push_cast
    rw [← mul_sub]
    constructor
    · apply (div_le_div_of_nonneg_left hZ.le (by positivity:(0:ℝ) < i+1)
        (by linarith:(i:ℝ)+1≤4*U)).trans
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hlo hZ.le
    · have hu:Z*((1:ℝ)/i)≤Z/U:=by
        rw [mul_one_div]
        exact div_le_div_of_nonneg_left hZ.le hU0 hi
      have hh:Z/U≤1/4:=(div_le_iff₀ hU0).mpr (by linarith)
      have hb:Z/(4*U)≤1/4:=(div_le_iff₀ (by positivity)).mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left hhi hZ.le]
  have hmono:AntitoneOn (fun i:ℕ => Z*Real.log ((i+1:ℕ):ℝ)-
      Z*Real.log (i:ℝ)) (Set.Icc L R):=by
    intro i hi j _ hij
    push_cast
    rw [← mul_sub,← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hZ.le
    exact zfL (hU0.trans_le (hL.trans (by exact_mod_cast hi.1)))
      (by exact_mod_cast hij)
  have hh:=ExponentialSum.first_derivative_sum_bound_Icc
    (fun n => Z*Real.log (n:ℝ)) L R (Z/(4*U)) 0 hβ
    (fun i hiL hiR => by simpa using (hd i hiL hiR).1)
    (fun i hiL hiR => by simpa using (hd i hiL hiR).2) (Or.inr hmono)
  convert! hh using 1
  field_simp
  norm_num
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Problem337
open scoped ComplexConjugate
lemma zfJ (Z:ℝ) (L R:ℕ) :
    (∑ n ∈ Icc L R,ExponentialSum.phase (-Z*Real.log (n:ℝ))) =
      conj (∑ n ∈ Icc L R,ExponentialSum.phase (Z*Real.log (n:ℝ))):=by
  simp only [map_sum,neg_mul,ExponentialSum.phase_neg]
lemma zfK {U:ℝ} (hU:1≤U) (Z:ℝ) (L R:ℕ)
    (hR:(R:ℝ)≤2*U) :
    ‖∑ n ∈ Icc L R,ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 3*U:=by
  calc
    _ ≤ ∑ n ∈ Icc L R,‖ExponentialSum.phase (Z*Real.log (n:ℝ))‖:=norm_sum_le _ _
    _=((Icc L R).card:ℝ):=by simp only [ExponentialSum.phase_norm,sum_const,nsmul_eq_mul,mul_one]
    _≤(R:ℝ)+1:=by
      exact_mod_cast (show (Icc L R).card≤R+1 by rw [Nat.card_Icc]; omega)
    _≤3*U:=by linarith
lemma zfH {U Z:ℝ} (hU:1≤U)
    (hZ:U/4 ≤ |Z|) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U) :
    ‖∑ n ∈ Icc L R,ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤
      2000*Real.sqrt |Z|:=by
  have hU0:0 < U:=by linarith
  have hZ0:0 < |Z|:=by linarith
  by_cases hLR:L≤R
  · let N:=R+1-L
    have hN:(L:ℝ)+(N:ℝ)=(R:ℝ)+1:=by
      exact_mod_cast (show L+N=R+1 by dsimp [N]; omega)
    have hNle:(N:ℝ)≤2*U:=by linarith
    have hh:=zfN [] (by simp) 0 Z U L N
      (abs_pos.mp hZ0) hU0 hL (by simp only [List.sum_nil,add_zero]; linarith)
    simp only [List.prod_nil,List.length_nil,zero_add,Nat.factorial_one,
      Nat.cast_one,one_mul,zae,zero_mul] at hh
    norm_num only [Nat.reduceAdd,Nat.cast_ofNat] at hh
    have hs:Real.sqrt (|Z|/(4*U)^2)=Real.sqrt |Z|/(4*U):=by
      rw [Real.sqrt_div (abs_nonneg _),Real.sqrt_sq (by positivity)]
    rw [hs] at hh
    have hsq:(Real.sqrt |Z|)^2 = |Z|:=Real.sq_sqrt hZ0.le
    have hsqrt:0 < Real.sqrt |Z|:=Real.sqrt_pos.mpr hZ0
    have hn:(N:ℝ)*(Real.sqrt |Z|/(4*U))≤Real.sqrt |Z|:=by
      calc
        _=((N:ℝ)/(4*U))*Real.sqrt |Z|:=by ring
        _≤1*Real.sqrt |Z|:=mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (Real.sqrt_nonneg |Z|)
        _ = _:=one_mul _
    have hi:1/(Real.sqrt |Z|/(4*U))≤16*Real.sqrt |Z|:=by
      rw [one_div_div]
      apply (div_le_iff₀ hsqrt).mpr
      nlinarith
    have hset:Icc L R=Ico L (R+1):=by ext n; simp
    rw [hset,sum_Ico_eq_sum_range]
    have he:(∑ k ∈ range (R+1-L),ExponentialSum.phase (Z*Real.log ((L+k:ℕ):ℝ))) =
        ∑ j ∈ range N,ExponentialSum.phase (Z*Real.log ((j:ℝ)+(L:ℝ))):=by
      apply sum_congr rfl
      intro j _
      simp only [Nat.cast_add,add_comm]
    rw [he]
    apply hh.trans
    nlinarith
  · rw [Icc_eq_empty (by omega),sum_empty,norm_zero]
    positivity
theorem zfI {U:ℝ} (hU:1≤U) (Z:ℝ) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U) :
    ‖∑ n ∈ Icc L R,ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤
      2000*(U/(1+|Z|)+Real.sqrt |Z|):=by
  have hU0:0 < U:=by linarith
  by_cases hz : |Z| ≤ 1
  · have hu:3*U≤2000*(U/(1+|Z|)+Real.sqrt |Z|):=by
      have hd:U/2≤U/(1+|Z|):=
        div_le_div_of_nonneg_left hU0.le (by positivity) (by linarith)
      nlinarith [Real.sqrt_nonneg |Z|]
    exact (zfK hU Z L R hR).trans hu
  · by_cases hhi:U/4 ≤ |Z|
    · apply (zfH hU hhi L R hL hR).trans
      have hd:0≤U/(1+|Z|):=by positivity
      nlinarith
    · have hpos:0 < |Z|:=lt_trans zero_lt_one (lt_of_not_ge hz)
      have hh : ‖∑ n ∈ Icc L R,ExponentialSum.phase (Z*Real.log (n:ℝ))‖ ≤ 8*U/|Z|:=by
        by_cases hp:0≤Z
        · simpa only [abs_of_nonneg hp] using
            zds hU (by simpa only [abs_of_nonneg hp] using hpos)
              (by simpa only [abs_of_nonneg hp] using le_of_not_ge hhi) L R hL hR
        · have hn : |Z| = -Z:=abs_of_neg (lt_of_not_ge hp)
          have hh:=zds hU hpos (le_of_not_ge hhi) L R hL hR
          rw [hn,zfJ,Complex.norm_conj] at hh
          simpa only [hn] using hh
      apply hh.trans
      have hd:U/|Z| ≤ 2*(U/(1+|Z|)):=by
        rw [show 2*(U/(1+|Z|))=(2*U)/(1+|Z|) by ring]
        apply (div_le_div_iff₀ hpos (by positivity)).mpr
        nlinarith [mul_le_mul_of_nonneg_left (show 1+|Z| ≤ 2*|Z| by linarith) hU0.le]
      have hd0:0≤U/(1+|Z|):=by positivity
      calc
        _=8*(U/|Z|):=by ring
        _≤8*(2*(U/(1+|Z|))):=mul_le_mul_of_nonneg_left hd (by norm_num)
        _ ≤ _:=by nlinarith [Real.sqrt_nonneg |Z|]
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset
open scoped Classical
private lemma zct (S:Finset ℝ) (x:ℝ → ℝ)
    (hsep : ∀ i ∈ S,∀ j ∈ S,i ≠ j → 1 ≤ |x i-x j|) (b:ℝ) :
    (S.filter (fun i => b≤x i ∧ x i < b+1)).card≤1:=by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨hiS,hi⟩:=mem_filter.mp hi
  obtain ⟨hjS,hj⟩:=mem_filter.mp hj
  by_contra hne
  have hh:=hsep i hiS j hjS hne
  have ht : |x i-x j| < 1:=abs_lt.mpr ⟨by linarith,by linarith⟩
  linarith
private lemma zdC (S:Finset ℝ) (x:ℝ → ℝ)
    (hsep : ∀ i ∈ S,∀ j ∈ S,i ≠ j → 1 ≤ |x i-x j|) (b:ℝ) :
    (S.filter (fun i => b ≤ |x i| ∧ |x i| < b+1)).card≤2:=by
  let P:=S.filter (fun i => b≤x i ∧ x i < b+1)
  let Q:=S.filter (fun i => b ≤ -x i ∧ -x i < b+1)
  have hp:P.card≤1:=zct S x hsep b
  have hq:Q.card≤1:=zct S (fun i => -x i)
    (by intro i hi j hj hne; simpa only [neg_sub_neg,abs_sub_comm] using hsep i hi j hj hne) b
  have hsub:S.filter (fun i => b ≤ |x i| ∧ |x i| < b+1) ⊆ P ∪ Q:=by
    intro i hi
    obtain ⟨hiS,hi⟩:=mem_filter.mp hi
    by_cases hx:0≤x i
    · exact mem_union_left Q (mem_filter.mpr ⟨hiS,by simpa only [abs_of_nonneg hx] using hi⟩)
    · exact mem_union_right P (mem_filter.mpr ⟨hiS,by simpa only [abs_of_neg (lt_of_not_ge hx)] using hi⟩)
  have hu:=(card_le_card hsub).trans (card_union_le P Q)
  omega
theorem zja (S:Finset ℝ)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|)
    (t T:ℝ) (hT:0≤T) (hdiam : ∀ u ∈ S,|t-u| ≤ T) :
    (∑ u ∈ S,1/(1+|t-u|))≤2*(1+Real.log (T+1)):=by
  let b:ℝ → ℕ:=fun u => ⌊|t-u|⌋₊
  let K:=⌊T⌋₊
  let F:ℕ → Finset ℝ:=fun j => S.filter (fun u => b u=j)
  have hpart:(∑ u ∈ S,1/(1+|t-u|)) =
      ∑ j ∈ range (K+1),∑ u ∈ F j,1/(1+|t-u|):=by
    symm
    apply sum_fiberwise_of_maps_to
    intro u hu
    apply mem_range.mpr
    have hh:b u≤K:=Nat.floor_le_floor (hdiam u hu)
    omega
  have hband (j:ℕ) (u:ℝ) (hu:u ∈ F j) :
      (j:ℝ) ≤ |t-u| ∧ |t-u| < (j:ℝ)+1:=by
    have he:=(mem_filter.mp hu).2
    have hl:=Nat.floor_le (abs_nonneg (t-u))
    have hh:=Nat.lt_floor_add_one |t-u|
    change (b u:ℝ) ≤ |t-u| at hl
    change |t-u| < (b u:ℝ)+1 at hh
    rw [he] at hl hh
    exact ⟨hl,hh⟩
  have hc (j:ℕ):(F j).card≤2:=by
    apply (card_le_card (s:=F j) (t:=S.filter
      (fun u => (j:ℝ) ≤ |t-u| ∧ |t-u| < (j:ℝ)+1)) ?_).trans
      (zdC S (fun u => t-u)
        (by intro u hu v hv hne; simpa only [sub_sub_sub_cancel_left,abs_sub_comm] using hsep u hu v hv hne) j)
    intro u hu
    exact mem_filter.mpr ⟨(mem_filter.mp hu).1,hband j u hu⟩
  have hj (j:ℕ):(∑ u ∈ F j,1/(1+|t-u|))≤2/(1+(j:ℝ)):=by
    calc
      _ ≤ ∑ _u ∈ F j,1/(1+(j:ℝ)):=sum_le_sum fun u hu =>
        one_div_le_one_div_of_le (by positivity) (by linarith [(hband j u hu).1])
      _=((F j).card:ℝ)/(1+(j:ℝ)):=by simp [div_eq_mul_inv]
      _ ≤ _:=div_le_div_of_nonneg_right (by exact_mod_cast hc j) (by positivity)
  rw [hpart]
  apply (sum_le_sum fun j _ => hj j).trans
  have he:(∑ j ∈ range (K+1),2/(1+(j:ℝ)))=2*(harmonic (K+1):ℝ):=by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,
      Rat.cast_natCast,Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [add_comm]
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (harmonic_le_one_add_log (K+1)).trans
  have hk:((K+1:ℕ):ℝ)≤T+1:=by
    push_cast
    exact add_le_add (Nat.floor_le hT) le_rfl
  gcongr
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Problem337 TwoPointCorrelations
lemma zgt (L R:ℕ) (t:ℝ) :
    zav (Icc L R) (fun _ => 1) t =
      ∑ n ∈ Icc L R,ExponentialSum.phase ((-t/(2*Real.pi))*Real.log (n:ℝ)):=by
  unfold zav ExponentialSum.phase
  apply sum_congr rfl
  intro n _
  simp only [Complex.ofReal_one,one_mul]
  congr 2
  push_cast
  field_simp
theorem zgs {U:ℝ} (hU:1≤U) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U) (t:ℝ) :
    ‖zav (Icc L R) (fun _ => 1) t‖ ≤
      16000*(U/(1+|t|)+Real.sqrt |t|):=by
  have hp:1≤2*Real.pi:=by linarith [Real.pi_gt_three]
  have hp8:2*Real.pi≤8:=by linarith [Real.pi_lt_four]
  have hp0:0 < 2*Real.pi:=by positivity
  have habs : |-t/(2*Real.pi)| = |t|/(2*Real.pi):=by
    rw [abs_div,abs_neg,abs_of_pos hp0]
  have hd:U/(1+|t|/(2*Real.pi))≤(2*Real.pi)*(U/(1+|t|)):=by
    rw [show (2*Real.pi)*(U/(1+|t|))=((2*Real.pi)*U)/(1+|t|) by ring]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have he:(2*Real.pi)*U*(1+|t|/(2*Real.pi))=U*(2*Real.pi+|t|):=by field_simp
    rw [he]
    nlinarith
  have hs:Real.sqrt (|t|/(2*Real.pi))≤Real.sqrt |t|:=by
    apply Real.sqrt_le_sqrt
    exact div_le_self (abs_nonneg t) hp
  rw [zgt]
  have hh:=zfI hU (-t/(2*Real.pi)) L R hL hR
  rw [habs] at hh
  apply hh.trans
  have hd0:0≤U/(1+|t|):=by positivity
  have hsq0:=Real.sqrt_nonneg |t|
  nlinarith
theorem zgu {U:ℝ} (hU:1≤U) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U)
    (S:Finset ℝ) (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|)
    {T:ℝ} (hT:0≤T)
    (hdiam : ∀ x ∈ S,∀ y ∈ S,|x-y| ≤ T) (t:ℝ) (ht:t ∈ S) :
    (∑ u ∈ S,‖zav (Icc L R) (fun _ => 1) (t-u)‖) ≤
      16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T):=by
  calc
    _ ≤ ∑ u ∈ S,16000*(U/(1+|t-u|)+Real.sqrt T):=by
      apply sum_le_sum
      intro u hu
      apply (zgs hU L R hL hR (t-u)).trans
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
        (Real.sqrt_le_sqrt (hdiam t ht u hu))) (by norm_num)
    _=16000*(U*(∑ u ∈ S,1/(1+|t-u|))+(S.card:ℝ)*Real.sqrt T):=by
      simp only [div_eq_mul_inv,mul_add,mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      ring_nf
    _ ≤ _:=by
      have hh:=zja S hsep t T hT (hdiam t ht)
      nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem zjk {U:ℝ} (hU:1≤U) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U)
    (S:Finset ℝ) (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|)
    {T:ℝ} (hT:0≤T) (hdiam : ∀ x ∈ S,∀ y ∈ S,|x-y| ≤ T)
    (a:ℕ → ℂ) :
    (∑ t ∈ S,‖zaa (Icc L R) a
      (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T)*
        ∑ n ∈ Icc L R,‖a n‖^2:=by
  have hlog:0≤Real.log (T+1):=Real.log_nonneg (by linarith)
  apply zcK _ S a (by positivity)
  intro b
  simpa only [one_mul] using zgL (Icc L R) S (fun _ => 1)
    (zgu hU L R hL hR S hsep hT hdiam) b
lemma ziP {U:ℝ} (hU:1≤U) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U)
    (a:ℕ → ℂ) (ha : ∀ n ∈ Icc L R,‖a n‖ ≤ 1/(n:ℝ)) :
    (∑ n ∈ Icc L R,‖a n‖^2)≤3/U:=by
  have hU0:0 < U:=by linarith
  have hm:(∑ n ∈ Icc L R,‖a n‖^2)≤((Icc L R).card:ℝ)/U^2:=by
    calc
      _ ≤ ∑ _n ∈ Icc L R,(1/U)^2:=by
        apply sum_le_sum
        intro n hn
        have hnU:U≤(n:ℝ):=hL.trans (by exact_mod_cast (mem_Icc.mp hn).1)
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (ha n hn).trans (one_div_le_one_div_of_le hU0 hnU)
      _ = _:=by simp only [sum_const,nsmul_eq_mul]; ring
  have hc:((Icc L R).card:ℝ)≤3*U:=by
    have hh:((Icc L R).card:ℝ)≤(R:ℝ)+1:=by
      exact_mod_cast (show (Icc L R).card≤R+1 by rw [Nat.card_Icc]; omega)
    linarith
  calc
    _≤((Icc L R).card:ℝ)/U^2:=hm
    _≤3*U/U^2:=div_le_div_of_nonneg_right hc (sq_nonneg _)
    _ = _:=by field_simp
theorem zjp {U:ℝ} (hU:1≤U) (L R:ℕ)
    (hL:U≤(L:ℝ)) (hR:(R:ℝ)≤2*U)
    (S:Finset ℝ) (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|)
    {T:ℝ} (hT:0≤T) (hdiam : ∀ x ∈ S,∀ y ∈ S,|x-y| ≤ T)
    (a:ℕ → ℂ) (ha : ∀ n ∈ Icc L R,‖a n‖ ≤ 1/(n:ℝ)) :
    (∑ t ∈ S,‖zaa (Icc L R) a
      (fun n => -Real.log (n:ℝ)) t‖^2) ≤
      48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T/U):=by
  have hlog:0≤Real.log (T+1):=Real.log_nonneg (by linarith)
  have hh:=zjk hU L R hL hR S hsep hT hdiam a
  apply hh.trans
  calc
    _≤16000*(2*U*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T)*(3/U):=
      mul_le_mul_of_nonneg_left (ziP hU L R hL hR a ha) (by positivity)
    _ = _:=by field_simp; ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
theorem zjo (P:Finset ℕ) (F:ℕ → ℂ)
    (hF:zad F) (N:ℕ) {a:ℝ} (ha:1≤a)
    (hx:2≤(N:ℝ)/a) (S:Finset ℝ)
    (hsep : ∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|)
    {T:ℝ} (hT:0≤T) (hdiam : ∀ x ∈ S,∀ y ∈ S,|x-y| ≤ T) :
    (∑ t ∈ S,‖zaf P F N a t‖^2) ≤
      48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T*a/N):=by
  let L:=⌊(N:ℝ)/a⌋₊+1
  let R:=⌊(2*N:ℝ)/a⌋₊
  have ha0:0 < a:=by linarith
  have hU0:0 < (N:ℝ)/a:=by linarith
  have hL:(N:ℝ)/a≤(L:ℝ):=by
    simpa only [L,Nat.cast_add,Nat.cast_one] using (Nat.lt_floor_add_one ((N:ℝ)/a)).le
  have hR:(R:ℝ)≤2*((N:ℝ)/a):=by
    change (⌊(2*N:ℝ)/a⌋₊:ℝ) ≤ _
    exact (Nat.floor_le (by positivity)).trans_eq (by ring)
  have hcoeff:=zih P F hF
  have hh:=zjp (U:=(N:ℝ)/a) (by linarith)
    L R hL hR S hsep hT hdiam
    (fun n => (F n/((zac P n+1:ℕ):ℂ))/(n:ℂ)) (by
      intro n hn
      have hn0:0 < n:=by
        have hl:0 < L:=by dsimp [L]; omega
        exact hl.trans_le (mem_Icc.mp hn).1
      rw [norm_div,Complex.norm_natCast]
      exact div_le_div_of_nonneg_right (hcoeff n hn0) (Nat.cast_nonneg n))
  have he (t:ℝ):zaf P F N a t =
      zaa (Icc L R)
        (fun n => (F n/((zac P n+1:ℕ):ℂ))/(n:ℂ))
        (fun n => -Real.log (n:ℝ)) t:=by
    rw [zhm P F N ha]
    congr 1
    ext n
    simp only [mem_Ioc,mem_Icc,L,R]
    omega
  simp_rw [he]
  convert! hh using 1
  congr 2
  field_simp
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
lemma zgx (S:Finset ℝ) (Q R:ℝ → ℂ)
    {τ b:ℝ} (_hτ:0 ≤ τ)
    (hR : ∀ t ∈ S,τ < ‖Q t‖ → ‖R t‖ ≤ b) :
    (∑ t ∈ S,‖Q t*R t‖^2) ≤
      τ^2*(∑ t ∈ S,‖R t‖^2)+
        b^2*(∑ t ∈ S.filter (fun t => τ < ‖Q t‖),‖Q t‖^2):=by
  let E:=S.filter (fun t => τ < ‖Q t‖)
  have he:(∑ t ∈ S,‖Q t*R t‖^2) =
      (∑ t ∈ E,‖Q t*R t‖^2)+
        (∑ t ∈ S.filter (fun t => ¬τ < ‖Q t‖),‖Q t*R t‖^2):=by
    exact (sum_filter_add_sum_filter_not S (fun t => τ < ‖Q t‖) _).symm
  have hlarge:(∑ t ∈ E,‖Q t*R t‖^2)≤b^2*∑ t ∈ E,‖Q t‖^2:=by
    rw [mul_sum]
    apply sum_le_sum
    intro t ht
    rw [norm_mul,mul_pow,mul_comm (b^2)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hR t (mem_filter.mp ht).1 (mem_filter.mp ht).2) 2)
      (sq_nonneg _)
  have hsmall:(∑ t ∈ S.filter (fun t => ¬τ < ‖Q t‖),‖Q t*R t‖^2) ≤
      τ^2*∑ t ∈ S,‖R t‖^2:=by
    apply le_trans (b:=τ^2*∑ t ∈ S.filter (fun t => ¬τ < ‖Q t‖),‖R t‖^2)
    · rw [mul_sum]
      apply sum_le_sum
      intro t ht
      rw [norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (le_of_not_gt (mem_filter.mp ht).2) 2)
        (sq_nonneg _)
    · exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)) (sq_nonneg τ)
  rw [he]
  linarith
theorem ziO [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ C γ:ℝ,0 < C ∧ 0 < γ ∧
      ∀ᶠ a:ℝ in atTop,∀ (N:ℕ) (P Q:Finset ℕ) (F f:ℕ → ℂ),
      1≤a → 2≤(N:ℝ)/a → zad F → zad f →
      (∀ p ∈ Q,p.Prime ∧ a≤(p:ℝ) ∧ (p:ℝ)≤2*a) →
      ∀ (S:Finset ℝ) (T τ b:ℝ),0≤T → 0 ≤ τ →
      (∀ x ∈ S,∀ y ∈ S,x ≠ y → 1 ≤ |x-y|) →
      (∀ x ∈ S,∀ y ∈ S,|x-y| ≤ T) → T≤a^B →
      let Qf:=zaa Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ))
      ((S.filter (fun t => τ < ‖Qf t‖)).card:ℝ)≤a^γ →
      (∀ t ∈ S,τ < ‖Qf t‖ → ‖zaf P F N a t‖ ≤ b) →
      (∑ t ∈ S,‖Qf t*zaf P F N a t‖^2) ≤
        τ^2*(48000*(2*(1+Real.log (T+1))+(S.card:ℝ)*Real.sqrt T*a/N))+
          b^2*(C/(Real.log a)^2):=by
  obtain ⟨C,γ,hC,hγ,hprime⟩:=zjm B hB
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [hprime] with a haPrime
  intro N P Q F f ha hx hF hf hQ S T τ b hT hτ hsep hdiam hTB Qf hcard hb
  have hsmall:=zjo P F hF N ha hx S hsep hT hdiam
  have hlarge:=haPrime Q (S.filter (fun t => τ < ‖Qf t‖)) hQ
    (fun x hx y hy hxy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy)
    (fun x hx y hy => (hdiam x (mem_filter.mp hx).1 y (mem_filter.mp hy).1).trans hTB)
    hcard f hf
  apply (zgx S Qf (zaf P F N a) hτ hb).trans
  exact add_le_add (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hlarge (sq_nonneg _))
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem ziN [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ C γ:ℝ,0 < C ∧ 0 < γ ∧
      ∀ᶠ a:ℝ in atTop,∀ (N:ℕ) (P Q:Finset ℕ) (F f:ℕ → ℂ),
      1≤a → 2≤(N:ℝ)/a → zad F → zad f →
      (∀ p ∈ Q,p.Prime ∧ a≤(p:ℝ) ∧ (p:ℝ)≤2*a) →
      ∀ (E:Set ℝ) (T τ b K:ℝ),MeasurableSet E → 0≤T → 0 ≤ τ →
      E ⊆ Set.Ioc (-T) T → 2*T≤a^B →
      let Qf:=zaa Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ))
      (∀ U:Finset ℝ,(∀ t ∈ U,t ∈ E) →
        (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) →
        (U.card:ℝ)≤K ∧ ((U.filter (fun t => τ < ‖Qf t‖)).card:ℝ)≤a^γ) →
      (∀ t ∈ E,τ < ‖Qf t‖ → ‖zaf P F N a t‖ ≤ b) →
      (∫ t in E,‖Qf t*zaf P F N a t‖^2) ≤
        2*(τ^2*(48000*(2*(1+Real.log (2*T+1))+K*Real.sqrt (2*T)*a/N))+
          b^2*(C/(Real.log a)^2)):=by
  obtain ⟨C,γ,hC,hγ,hsample⟩:=ziO B hB
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [hsample] with a haSample
  intro N P Q F f ha hx hF hf hQ E T τ b K hEm hT hτ hET hTB Qf hcard hb
  apply zei E hEm _
    (((zaX _ _ _).mul
      (zbX P F N a)).norm.pow 2)
    (fun _ _ => sq_nonneg _) hT hET
  intro U hUE hsep
  obtain ⟨hK,hγU⟩:=hcard U hUE hsep
  have hdiam : ∀ x ∈ U,∀ y ∈ U,|x-y| ≤ 2*T:=by
    intro x hx y hy
    obtain ⟨hxlo,hxhi⟩:=hET (hUE x hx)
    obtain ⟨hylo,hyhi⟩:=hET (hUE y hy)
    apply abs_le.mpr
    constructor <;> linarith
  have hh:=haSample N P Q F f ha hx hF hf hQ U (2*T) τ b
    (by positivity) hτ hsep hdiam hTB hγU
    (fun t ht hqt => hb t (hUE t ht) hqt)
  apply hh.trans
  gcongr
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter TwoPointCorrelations
open scoped Classical Topology
theorem zdX (B:ℝ) (_hB:1≤B) {γ:ℝ} (hγ:0 < γ) :
    ∀ᶠ a:ℝ in atTop,∀ Q:Finset ℕ,
      (∀ p ∈ Q,p.Prime ∧ a≤(p:ℝ) ∧ (p:ℝ)≤2*a) →
      ∀ f:ℕ → ℂ,zad f → ∀ U:Finset ℝ,
      (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) →
      (∀ t ∈ U,|t| ≤ a^B) →
      (((U.filter (fun t => ((Real.log a)^10)⁻¹ <
        ‖zaa Q (fun p => f p/(p:ℂ))
          (fun p => -Real.log (p:ℝ)) t‖)).card):ℝ)≤a^γ:=by
  let r:=⌈B⌉₊
  obtain ⟨C,hC,hbound⟩:=zfg r
  let k:ℕ:=2+10*(2*r)
  have hlim:Tendsto (fun a:ℝ => C*(Real.log a)^k/a^γ) atTop (𝓝 0):=by
    have hh:=(zbz (k:ℝ) hγ).const_mul C
    simpa only [Real.rpow_natCast,mul_zero,mul_div_assoc] using hh
  filter_upwards [eventually_ge_atTop (Real.exp 1),
    hlim.eventually (eventually_le_nhds (by norm_num:(0:ℝ)<1))] with a ha hsmall
  intro Q hQ f hf U hsep hU
  have ha1:1≤a:=(Real.one_le_exp (by norm_num:(0:ℝ)≤1)).trans ha
  have hlog:0 < Real.log a:=lt_of_lt_of_le (by norm_num:(0:ℝ)<1)
    (by simpa using Real.log_le_log (Real.exp_pos 1) ha)
  have hheight:a^B≤a^r:=by
    have hh:=Real.rpow_le_rpow_of_exponent_le ha1 (Nat.le_ceil B)
    simpa only [Real.rpow_natCast] using hh
  let V:=((Real.log a)^10)⁻¹
  let S:=U.filter (fun t => V < ‖zaa Q (fun p => f p/(p:ℂ))
    (fun p => -Real.log (p:ℝ)) t‖)
  have hh:=hbound a ha Q hQ f hf S
    (fun x hx y hy hxy => hsep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy)
    (fun t ht => (hU t (mem_filter.mp ht).1).trans hheight) V (by dsimp [V]; positivity)
    (fun t ht => (mem_filter.mp ht).2.le)
  have he:C*(Real.log a)^2/V^(2*r)=C*(Real.log a)^k:=by
    dsimp [V,k]
    rw [inv_pow,div_inv_eq_mul,mul_assoc,← pow_mul,← pow_add]
  apply hh.trans
  rw [he]
  exact (div_le_one (Real.rpow_pos_of_pos (by linarith:0< a) γ)).mp hsmall
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
theorem ziM [hGiven:Fact zai] (B:ℝ) (hB:1≤B) :
    ∃ C:ℝ,0 < C ∧ ∀ᶠ a:ℝ in atTop,
      ∀ (N:ℕ) (P Q:Finset ℕ) (F f:ℕ → ℂ),
      1≤a → 2≤(N:ℝ)/a → zad F → zad f →
      (∀ p ∈ Q,p.Prime ∧ a≤(p:ℝ) ∧ (p:ℝ)≤2*a) →
      ∀ (E:Set ℝ) (T b K:ℝ),MeasurableSet E → 0≤T →
      E ⊆ Set.Ioc (-T) T → 2*T≤a^B →
      (∀ U:Finset ℝ,(∀ t ∈ U,t ∈ E) →
        (∀ x ∈ U,∀ y ∈ U,x ≠ y → 1 ≤ |x-y|) → (U.card:ℝ)≤K) →
      (∀ t ∈ E,‖zaf P F N a t‖ ≤ b) →
      (∫ t in E,‖zaa Q (fun p => f p/(p:ℂ))
        (fun p => -Real.log (p:ℝ)) t*zaf P F N a t‖^2) ≤
        2*((((Real.log a)^10)⁻¹)^2*
          (48000*(2*(1+Real.log (2*T+1))+K*Real.sqrt (2*T)*a/N))+
          b^2*(C/(Real.log a)^2)):=by
  obtain ⟨C,γ,hC,hγ,hbound⟩:=ziN B hB
  refine ⟨C,hC,?_⟩
  filter_upwards [hbound,zdX B hB hγ] with a haBound haLarge
  intro N P Q F f ha hx hF hf hQ E T b K hEm hT hET hTB hcard hb
  apply haBound N P Q F f ha hx hF hf hQ E T (((Real.log a)^10)⁻¹) b K
    hEm hT (by positivity) hET hTB
  · intro U hUE hsep
    refine ⟨hcard U hUE hsep,?_⟩
    apply haLarge Q hQ f hf U hsep
    intro t ht
    obtain ⟨hlo,hhi⟩:=hET (hUE t ht)
    have htT : |t| ≤ T:=abs_le.mpr ⟨by linarith,by linarith⟩
    exact htT.trans (by linarith)
  · intro t ht _
    exact hb t ht
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
noncomputable def zbf (C H₀ X:ℝ) (N:ℕ) (T a b:ℝ):ℝ:=
  (((Real.log a)^10)⁻¹)^2*
    (48000*(2*(1+Real.log (2*T+1))+
      ((H₀*(Real.log X)^2+1)*X^(5/12:ℝ))*Real.sqrt (2*T)*a/N))+
    b^2*(C/(Real.log a)^2)
theorem zdU [hGiven:Fact zai] (P₀ Q₀ B:ℝ)
    (hP₀:2*Real.exp 1≤P₀) (hPQ:P₀≤Q₀)
    (hlogP:1≤Real.log P₀) (hQ₀:1≤Real.log Q₀)
    (hH:2≤zar P₀ Q₀ (1/12)) (hB:1≤B) :
    ∃ C A:ℝ,0 < C ∧ 1≤A ∧ ∀ᶠ X:ℝ in atTop,
      let J:=zaB Q₀ (Real.sqrt (Real.log X)) hQ₀
      let D:=zaJ P₀ Q₀ (1/12)
      ∀ (N:ℕ) (P K:Finset ℕ) (bin:ℕ → ℕ) (lower:ℕ → ℝ) (δ:ℝ),
      0 < N → (∀ p ∈ P,p.Prime) → (∀ p ∈ P,bin p ∈ K) →
      1 ≤ δ → δ≤2 →
      (∀ p ∈ P,lower (bin p)≤p ∧ (p:ℝ) ≤ δ*lower (bin p)) →
      (∀ k ∈ K,A≤lower k ∧ 2≤(N:ℝ)/lower k) →
      ∀ (F:ℕ → ℂ),zbd F → (∀ n,‖F n‖ ≤ 1) →
      ∀ (E:Set ℝ) (T b:ℝ),MeasurableSet E → 0 < T → T≤X →
      E ⊆ Set.Ioc (-T) T → E ⊆ zbC D.bins (D.polynomial F) D.threshold J →
      (∀ k ∈ K,2*T≤(lower k)^B) →
      (∀ k ∈ K,∀ t ∈ E,‖zaf P F N (lower k) t‖ ≤ b) →
      (∫ t in E,‖zak (Ioc N (2*N)) F t‖^2) ≤
        5632*Real.exp 1*(T/N+1)*
          ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(δ-1))+
        8*(K.card:ℝ)*(∑ k ∈ K,
          zbf C (zar P₀ Q₀ (1/12)) X N T (lower k) b)+
        16*Real.exp 1*(T/N+2)*
          (((Ioc N (2*N)).filter (zay P)).card:ℝ)/N:=by
  obtain ⟨C,hC,hbound⟩:=ziM B hB
  obtain ⟨A,hA⟩:=eventually_atTop.mp hbound
  refine ⟨C,max 1 A,hC,le_max_left _ _,?_⟩
  filter_upwards [zeN P₀ Q₀ hP₀ hPQ hlogP hQ₀ hH] with X hX
  dsimp only at hX ⊢
  intro N P K bin lower δ hN hP hbin hδ hδ2 hL hlow F hF hFb E T b
    hEm hT hTX hET hEres hTB hb
  have hfull:=zdO P hP K bin hbin lower hN hδ hδ2 hL
    F hF hFb hT hET
  have hsum:=sum_le_sum (s:=K) (fun k hk => show
      (∫ t in E,‖zaa (P.filter (fun p => bin p=k))
        (fun p => F p/(p:ℂ)) (fun p => -Real.log (p:ℝ)) t*
        zaf P F N (lower k) t‖^2) ≤
      2*zbf C (zar P₀ Q₀ (1/12)) X N T (lower k) b from by
    apply hA (lower k) ((le_max_right 1 A).trans (hlow k hk).1)
      N P (P.filter (fun p => bin p=k)) F F
      ((le_max_left 1 A).trans (hlow k hk).1) (hlow k hk).2
      (fun n _ => hFb n) (fun n _ => hFb n) ?_ E T b
      ((zar P₀ Q₀ (1/12)*(Real.log X)^2+1)*X^(5/12:ℝ))
      hEm hT.le hET (hTB k hk) ?_ (hb k hk)
    · intro p hp
      obtain ⟨hp,hpk⟩:=mem_filter.mp hp
      have hl:=hL p hp
      rw [hpk] at hl
      exact ⟨hP p hp,hl.1,hl.2.trans
        (mul_le_mul_of_nonneg_right hδ2 (by linarith [(hlow k hk).1,le_max_left 1 A]))⟩
    · intro U hUE hsep
      refine hX F (fun n _ => hFb n) U ?_ hsep ?_
      · intro t ht
        obtain ⟨hlo,hhi⟩:=hET (hUE t ht)
        exact (abs_le.mpr ⟨by linarith,by linarith⟩).trans hTX
      · intro t ht
        exact hEres (hUE t ht))
  rw [← mul_sum] at hsum
  have hc:(0:ℝ)≤K.card:=Nat.cast_nonneg _
  nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
lemma zci {v:ℝ} (hv:1≤v) :
    ((v^10)⁻¹)^2≤1 ∧ ((v^10)⁻¹)^2≤1/v^4:=by
  have hv0:0 < v:=by linarith
  have hp:v^2≤v^10:=pow_le_pow_right₀ hv (by norm_num)
  have hi:(v^10)⁻¹≤(v^2)⁻¹:=(inv_le_inv₀ (by positivity) (by positivity)).mpr hp
  constructor
  · have h10:1≤v^10:=one_le_pow₀ hv
    have h1:(v^10)⁻¹≤1:=(inv_le_one₀ (by positivity)).mpr h10
    nlinarith [inv_nonneg.mpr (pow_nonneg hv0.le 10)]
  · have hh:=pow_le_pow_left₀ (by positivity:0≤(v^10)⁻¹) hi 2
    simpa only [← inv_pow,← pow_mul,one_div] using hh
lemma zdW {X T:ℝ} (hX:1≤Real.log X)
    (hX0:0 < X) (hT:0≤T) (hTX:T≤X) :
    2*(1+Real.log (2*T+1))≤8*Real.log X:=by
  have hX1:1≤X:=by
    have hh:=Real.log_le_sub_one_of_pos hX0
    linarith
  have hl:=Real.log_le_log (by linarith:0<2*T+1)
    (show 2*T+1≤3*X by linarith)
  rw [Real.log_mul (by norm_num:(3:ℝ)≠0) hX0.ne'] at hl
  have h3:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<3)
  nlinarith
lemma zdV {X a β:ℝ} (hX:0 < X) (ha:0≤a)
    (hab:a≤X^β) :
    X^(5/12:ℝ)*Real.sqrt (2*X)*a/X≤2*X^(β-1/12):=by
  have hs:Real.sqrt (2*X)≤2*X^(1/2:ℝ):=by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_iff).mpr
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hX.le]
  have hb:=mul_le_mul
    (mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hX.le _)) hab ha
    (by positivity:0≤X^(5/12:ℝ)*(2*X^(1/2:ℝ)))
  apply (div_le_div_of_nonneg_right hb hX.le).trans_eq
  calc
    _=2*(X^(5/12:ℝ)*X^(1/2:ℝ)*X^β/X):=by ring
    _=2*X^(β-1/12):=by
      rw [← Real.rpow_add hX,← Real.rpow_add hX,← Real.rpow_sub_one hX.ne']
      congr 2
      ring
lemma zcp {α:ℝ} (hα:0 < α) :
    ∀ᶠ X:ℝ in atTop,∀ a:ℝ,Real.exp (-1)*X^α≤a →
      1≤Real.log a ∧ (α/2)*Real.log X≤Real.log a:=by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4/α)),
    eventually_gt_atTop (0:ℝ)] with X hlog hX a ha
  have hprod:0 < Real.exp (-1)*X^α:=by positivity
  have hh:=Real.log_le_log hprod ha
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.rpow_pos_of_pos hX _).ne',
    Real.log_exp,Real.log_rpow hX] at hh
  have hlarge:=(div_le_iff₀ hα).mp hlog
  constructor <;> nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
lemma zed {k L c u v:ℝ}
    (hk0:0≤k) (hk:k≤L*u) (hc:0 < c) (hu:1≤u)
    (hv:1≤v) (hcv:c*u≤v) :
    k^2*((v^10)⁻¹)^2*u≤L^2/c^4/u:=by
  have hu0:0 < u:=by linarith
  have hcu:0 < c*u:=mul_pos hc hu0
  have ht:=(zci hv).2.trans
    (one_div_le_one_div_of_le (pow_pos hcu 4)
      (pow_le_pow_left₀ hcu.le hcv 4))
  calc
    _≤(L*u)^2*(1/(c*u)^4)*u:=by gcongr
    _ = _:=by field_simp
lemma zdP {k L c u v:ℝ}
    (hk0:0≤k) (hk:k≤L*u) (hc:0 < c) (hu:1≤u)
    (hcv:c*u≤v):k^2/v^2≤L^2/c^2:=by
  have hu0:0 < u:=by linarith
  have hcu:0 < c*u:=mul_pos hc hu0
  calc
    _≤(L*u)^2/(c*u)^2:=by gcongr
    _ = _:=by field_simp
lemma zdT {k L u v H:ℝ}
    (hk0:0≤k) (hk:k≤L*u) (hu:1≤u) (hv:1≤v) (hH:0≤H) :
    k^2*((v^10)⁻¹)^2*(H*u^2+1)≤L^2*(H+1)*u^4:=by
  have hhu:H*u^2+1≤(H+1)*u^2:=by nlinarith
  calc
    _≤(L*u)^2*1*((H+1)*u^2):=by
      gcongr
      exact (zci hv).1
    _ = _:=by ring
end JointDickman
end OAI

namespace OAI
namespace JointDickman
theorem zdQ {N:ℕ} {T a b C H L c β k:ℝ}
    (hN:0 < (N:ℝ)) (hlog:1≤Real.log (N:ℝ))
    (hT:0≤T) (hTN:T≤N) (ha:0≤a) (haβ:a≤(N:ℝ)^β)
    (hC:0≤C) (hH:0≤H) (hc:0 < c)
    (hv:1≤Real.log a) (hcv:c*Real.log (N:ℝ)≤Real.log a)
    (hk0:0≤k) (hk:k≤L*Real.log (N:ℝ)) :
    k^2*zbf C H N N T a b ≤
      48000*(8*L^2/c^4/Real.log (N:ℝ)+
        2*L^2*(H+1)*(Real.log (N:ℝ))^4*(N:ℝ)^(β-1/12))+
      L^2*b^2*C/c^2:=by
  let u:=Real.log (N:ℝ)
  let v:=Real.log a
  let τ:=((v^10)⁻¹)^2
  have hu:1≤u:=hlog
  have ht0:0 ≤ τ:=by dsimp [τ]; positivity
  have hfreq:=zdW hlog hN hT hTN
  have hfirst:k^2*τ*(2*(1+Real.log (2*T+1)))≤8*L^2/c^4/u:=by
    calc
      _≤k^2*τ*(8*u):=mul_le_mul_of_nonneg_left hfreq (by positivity)
      _=8*(k^2*τ*u):=by ring
      _≤8*(L^2/c^4/u):=mul_le_mul_of_nonneg_left
        (zed hk0 hk hc hu hv hcv) (by norm_num)
      _ = _:=by ring
  have hscale:(N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N≤2*(N:ℝ)^(β-1/12):=by
    apply le_trans _ (zdV hN ha haβ)
    gcongr
  have hsecond:k^2*τ*((H*u^2+1)*(N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N) ≤
      2*L^2*(H+1)*u^4*(N:ℝ)^(β-1/12):=by
    calc
      _=(k^2*τ*(H*u^2+1))*((N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N):=by ring
      _≤(L^2*(H+1)*u^4)*(2*(N:ℝ)^(β-1/12)):=by
        apply mul_le_mul (zdT hk0 hk hu hv hH) hscale
        · positivity
        · positivity
      _ = _:=by ring
  have hthird:k^2*(b^2*(C/v^2))≤L^2*b^2*C/c^2:=by
    calc
      _=b^2*C*(k^2/v^2):=by ring
      _≤b^2*C*(L^2/c^2):=mul_le_mul_of_nonneg_left
        (zdP hk0 hk hc hu hcv) (by positivity)
      _ = _:=by ring
  calc
    _=48000*(k^2*τ*(2*(1+Real.log (2*T+1)))+
      k^2*τ*((H*u^2+1)*(N:ℝ)^(5/12:ℝ)*Real.sqrt (2*T)*a/N))+
      k^2*(b^2*(C/v^2)):=by dsimp [zbf,u,v,τ]; ring
    _ ≤ _:=add_le_add (mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond)
      (by norm_num)) hthird
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
noncomputable def zaS (H L c β X:ℝ):ℝ:=
  48000*(8*L^2/c^4/Real.log X+
    2*L^2*(H+1)*(Real.log X)^4*X^(β-1/12))
lemma zdL {H L c β X:ℝ} (hH:0≤H)
    (hX:1≤X):0≤zaS H L c β X:=by
  unfold zaS
  have hl:=Real.log_nonneg hX
  positivity
theorem zdM (H L c:ℝ) {β:ℝ} (hβ:β < 1/12) :
    Tendsto (zaS H L c β) atTop (𝓝 0):=by
  have hlog:=tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have hp:=zbz 4 (show 0 < 1/12-β by linarith)
  have hp' : Tendsto (fun X:ℝ => (Real.log X)^4*X^(β-1/12)) atTop (𝓝 0):=by
    apply hp.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
    rw [show β-1/12=-(1/12-β) by ring,Real.rpow_neg hX.le]
    norm_num [div_eq_mul_inv]
  have h1:=hlog.const_mul (8*L^2/c^4)
  have h2:=hp'.const_mul (2*L^2*(H+1))
  have hh:=(h1.add h2).const_mul 48000
  unfold zaS
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_assoc,mul_zero,add_zero] using hh
theorem zdR (C H L:ℝ) (hC:0≤C) (hH:0≤H)
    {α β:ℝ} (hα:0 < α) :
    ∀ᶠ N:ℕ in atTop,∀ T a b k:ℝ,
      0≤T → T≤N → Real.exp (-1)*(N:ℝ)^α≤a → a≤(N:ℝ)^β →
      0≤k → k≤L*Real.log (N:ℝ) →
      k^2*zbf C H N N T a b ≤
        zaS H L (α/2) β N+L^2*b^2*C/(α/2)^2:=by
  have hlow:=(zcp hα).filter_mono tendsto_natCast_atTop_atTop
  have hlog:=(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  filter_upwards [hlow,hlog,eventually_gt_atTop (0:ℕ)] with N hlow hlog hN
  intro T a b k hT hTN ha haβ hk0 hk
  have hn:(0:ℝ)< N:=by exact_mod_cast hN
  have hh:=hlow a ha
  have ha0:0≤a:=le_trans (by positivity:0≤Real.exp (-1)*(N:ℝ)^α) ha
  exact zdQ hn hlog hT hTN ha0 haβ hC hH
    (by positivity:0<α/2) hh.1 hh.2 hk0 hk
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter
open scoped Classical Topology
lemma zeP {ι:Type*} (K:Finset ι) (F:ι → ℝ)
    {R:ℝ} (hR:0≤R) (hF : ∀ k ∈ K,(K.card:ℝ)^2*F k≤R) :
    (K.card:ℝ)*(∑ k ∈ K,F k)≤R:=by
  by_cases hK:K.Nonempty
  · have hc:(0:ℝ)< K.card:=by exact_mod_cast hK.card_pos
    apply (mul_le_mul_iff_right₀ hc).mp
    calc
      _ = ∑ k ∈ K,(K.card:ℝ)^2*F k:=by rw [← mul_sum]; ring
      _ ≤ ∑ _k ∈ K,R:=sum_le_sum hF
      _ = _:=by simp
  · have he:K=∅:=not_nonempty_iff_eq_empty.mp hK
    simpa only [he,card_empty,Nat.cast_zero,zero_mul] using hR
theorem zdS (C H L:ℝ) (hC:0≤C) (hH:0≤H)
    {α β:ℝ} (hα:0 < α) :
    ∀ᶠ N:ℕ in atTop,∀ (K:Finset ℕ) (a:ℕ → ℝ) (T b:ℝ),
      (K.card:ℝ)≤L*Real.log (N:ℝ) → 0≤T → T≤N →
      (∀ k ∈ K,Real.exp (-1)*(N:ℝ)^α≤a k ∧ a k≤(N:ℝ)^β) →
      (K.card:ℝ)*(∑ k ∈ K,zbf C H N N T (a k) b) ≤
        zaS H L (α/2) β N+L^2*b^2*C/(α/2)^2:=by
  filter_upwards [zdR C H L hC hH hα,
    eventually_ge_atTop (1:ℕ)] with N hN hN1
  intro K a T b hK hT hTN ha
  apply zeP K _
  · exact add_nonneg (zdL hH (by exact_mod_cast hN1))
      (by positivity)
  · intro k hk
    exact hN T (a k) b K.card hT hTN (ha k hk).1 (ha k hk).2 (by positivity) hK
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset TwoPointCorrelations
open scoped Classical
noncomputable def zbe (H α β X:ℝ):Finset ℕ:=
  Icc ⌊H*Real.log (X^α)⌋₊ ⌊H*Real.log (X^β)⌋₊
lemma zdY {H α β X:ℝ} (hH:0≤H)
    (hβ:0 ≤ β) (hX:0 < X) (hlog:1≤Real.log X) :
    ((zbe H α β X).card:ℝ)≤(H*β+1)*Real.log X:=by
  have hX1:1≤X:=by linarith [Real.log_le_sub_one_of_pos hX]
  have hQ:1≤X^β:=Real.one_le_rpow hX1 hβ
  have hh:=zcU (P:=X^α) hH hQ
  change ((zbe H α β X).card:ℝ) ≤ _ at hh
  rw [Real.log_rpow hX] at hh
  nlinarith
lemma zdZ {H α β X:ℝ} (hH:1≤H)
    (hβ:0 ≤ β) (hX:1≤X) {k:ℕ} (hk:k ∈ zbe H α β X) :
    Real.exp (-1)*X^α≤zas H k ∧ zas H k≤X^β:=by
  exact zcV hH (Real.rpow_pos_of_pos (by linarith) _)
    (Real.one_le_rpow hX hβ) hk
lemma zea {H α β X:ℝ} (hH:0≤H) (hX:0 < X)
    {p:ℕ} (hp:p ∈ zaY (X^α) (X^β)) :
    zaG H p ∈ zbe H α β X:=by
  have ha:=Real.rpow_pos_of_pos hX α
  have hb:=Real.rpow_pos_of_pos hX β
  have hh:=zcO ha.le hb.le hp
  exact zhI hH ha hh.1.le hh.2
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Filter
open scoped Topology
theorem zec (A:ℝ) {α β:ℝ} (hα:0 < α) (hβ:β < 1) :
    ∀ᶠ N:ℕ in atTop,∀ a:ℝ,
      Real.exp (-1)*(N:ℝ)^α≤a → a≤(N:ℝ)^β →
      A≤a ∧ 1≤a ∧ 2≤(N:ℝ)/a ∧ 2*(N:ℝ)≤a^(4/α):=by
  have hgrow:=((tendsto_rpow_atTop hα).const_mul_atTop (Real.exp_pos (-1))).comp
    tendsto_natCast_atTop_atTop
  have hratio:=(tendsto_rpow_atTop (show 0<1-β by linarith)).comp
    tendsto_natCast_atTop_atTop
  have hlog:=(zcp hα).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hgrow.eventually (eventually_ge_atTop (max A 1)),
    hratio.eventually (eventually_ge_atTop 2),hlog,eventually_ge_atTop (2:ℕ)] with
    N hA hr hlog hN a ha haβ
  have hn:(0:ℝ)< N:=by exact_mod_cast lt_of_lt_of_le (by norm_num:0<2) hN
  have ha1:1≤a:=(le_max_right A 1).trans (hA.trans ha)
  have ha0:0 < a:=by linarith
  have htwo:2*(N:ℝ)^β≤N:=by
    calc
      _≤(N:ℝ)^(1-β)*(N:ℝ)^β:=mul_le_mul_of_nonneg_right hr (by positivity)
      _ = _:=by rw [← Real.rpow_add hn]; norm_num
  have hlogA:=(hlog a ha).2
  have hpow:(N:ℝ)^2≤a^(4/α):=by
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hn,Real.rpow_def_of_pos ha0]
    apply Real.exp_le_exp.mpr
    calc
      _=(4/α)*((α/2)*Real.log (N:ℝ)):=by field_simp; ring
      _≤(4/α)*Real.log a:=mul_le_mul_of_nonneg_left hlogA (by positivity)
      _ = _:=mul_comm _ _
  refine ⟨(le_max_left A 1).trans (hA.trans ha),ha1,?_,?_⟩
  · apply (le_div_iff₀ ha0).mpr
    linarith
  · apply le_trans _ hpow
    have hn2:(2:ℝ)≤ N:=by exact_mod_cast hN
    nlinarith
end JointDickman
end OAI

namespace OAI
namespace JointDickman
open Finset Filter MeasureTheory TwoPointCorrelations
open scoped Classical Topology
noncomputable def zbb (α X:ℝ):ℝ:=
  11264*Real.exp 1*(2/X^α+(2/X^α)^2)
lemma zdK {α:ℝ} (hα:0 < α) :
    Tendsto (zbb α) atTop (𝓝 0):=by
  have h:=(tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop hα)).const_mul 2
  have hh:=(h.add (h.pow 2)).const_mul (11264*Real.exp 1)
  unfold zbb
  simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero,
    zero_pow (by omega:(2:ℕ)≠0),add_zero] using hh
theorem zeb [hGiven:Fact zai] (P₀ Q₀ H:ℝ)
    (hP₀:2*Real.exp 1≤P₀) (hPQ:P₀≤Q₀)
    (hlogP:1≤Real.log P₀) (hQ₀:1≤Real.log Q₀)
    (hH₀:2≤zar P₀ Q₀ (1/12)) (hH:2≤H)
    {α β:ℝ} (hα:0 < α) (hαβ:α ≤ β) (hβ:β < 1/12) :
    ∃ D:ℝ,0 < D ∧ ∀ ε:ℝ,0 < ε → ∀ᶠ N:ℕ in atTop,
      let P:=zaY ((N:ℝ)^α) ((N:ℝ)^β)
      let K:=zbe H α β N
      let J:=zaB Q₀ (Real.sqrt (Real.log (N:ℝ))) hQ₀
      let B:=zaJ P₀ Q₀ (1/12)
      ∀ (F:ℕ → ℂ),zbd F → (∀ n,‖F n‖ ≤ 1) →
      ∀ (E:Set ℝ) (T b:ℝ),MeasurableSet E → 0 < T → T≤N →
      E ⊆ Set.Ioc (-T) T → E ⊆ zbC B.bins (B.polynomial F) B.threshold J →
      (∀ k ∈ K,∀ t ∈ E,‖zaf P F N (zas H k) t‖ ≤ b) →
      (∫ t in E,‖zak (Ioc N (2*N)) F t‖^2) ≤
        ε+22528*Real.exp 1/H+D*b^2+
        48*Real.exp 1*(((Ioc N (2*N)).filter (zay P)).card:ℝ)/N:=by
  have hB:1≤4/α:=(le_div_iff₀ hα).mpr (by linarith)
  obtain ⟨C,A,hC,hA,henergy⟩:=zdU P₀ Q₀ (4/α)
    hP₀ hPQ hlogP hQ₀ hH₀ hB
  let L:=H*β+1
  have hL:0 < L:=by dsimp [L]; nlinarith
  let D:=8*L^2*C/(α/2)^2
  refine ⟨D,by dsimp [D]; positivity,?_⟩
  intro ε hε
  have herr:=(zdK hα).add
    ((zdM (zar P₀ Q₀ (1/12)) L (α/2) hβ).const_mul 8)
  simp only [mul_zero,add_zero] at herr
  have hevent:=henergy.filter_mono tendsto_natCast_atTop_atTop
  have hlog:=(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)
  have hprime:=((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 2)
  have hsmall:=(herr.eventually (eventually_lt_nhds hε)).filter_mono tendsto_natCast_atTop_atTop
  filter_upwards [hevent,zec A hα (show β<1 by linarith),
    zdS C (zar P₀ Q₀ (1/12)) L hC.le
      (zbo _ _ _).le hα,hlog,hprime,hsmall,
    eventually_ge_atTop (2:ℕ)] with N hevent hrange hcost hlog hprime hsmall hN
  dsimp only at hevent ⊢
  intro F hF hFb E T b hEm hT hTN hET hEres hb
  let P:=zaY ((N:ℝ)^α) ((N:ℝ)^β)
  let K:=zbe H α β N
  have hn:(0:ℝ)< N:=by exact_mod_cast lt_of_lt_of_le (by norm_num:0<2) hN
  have hn1:(1:ℝ)≤ N:=by exact_mod_cast le_trans (by norm_num:1≤2) hN
  have heps:=zdc hH
  have hend k (hk:k∈K):=zdZ (show 1≤ H by linarith)
    (show 0≤β by linarith) hn1 hk
  have hr k (hk:k∈K):=hrange (zas H k) (hend k hk).1 (hend k hk).2
  have hbound:=hevent N P K (zaG H) (zas H) (Real.exp (1/H))
    (by omega) (fun _ hp => zbD hp)
    (fun _ hp => zea (by linarith) hn hp) heps.1 heps.2.1
    (fun p hp => zdb (by linarith) (zbD hp).one_le)
    (fun k hk => ⟨(hr k hk).1,(hr k hk).2.2.1⟩) F hF hFb E T b hEm hT hTN hET hEres
    (fun k hk => (show 2*T≤2*(N:ℝ) by linarith).trans (hr k hk).2.2.2) hb
  have hc:=hcost K (zas H) T b
    (zdY (by linarith) (show 0≤β by linarith) hn hlog) hT.le hTN hend
  have hpq:(N:ℝ)^α≤(N:ℝ)^β:=Real.rpow_le_rpow_of_exponent_le hn1 hαβ
  have hs:=ziA hprime hpq
  change (∑ p ∈ P,1/(p:ℝ)^2)≤2/(N:ℝ)^α at hs
  have hs0:0 ≤ ∑ p ∈ P,1/(p:ℝ)^2:=sum_nonneg (fun _ _ => by positivity)
  have hratio:T/(N:ℝ)≤1:=(div_le_one hn).mpr hTN
  have hbase:5632*Real.exp 1*(T/N+1)*
      ((∑ p ∈ P,1/(p:ℝ)^2)+(∑ p ∈ P,1/(p:ℝ)^2)^2+(Real.exp (1/H)-1)) ≤
      zbb α N+22528*Real.exp 1/H:=by
    calc
      _≤11264*Real.exp 1*(2/(N:ℝ)^α+(2/(N:ℝ)^α)^2+2/H):=by
        apply mul_le_mul
        · calc
            _≤5632*Real.exp 1*2:=mul_le_mul_of_nonneg_left
              (by linarith only [hratio]) (by positivity)
            _ = _:=by ring
        · exact add_le_add (add_le_add hs (pow_le_pow_left₀ hs0 hs 2)) heps.2.2
        · exact add_nonneg (add_nonneg hs0 (sq_nonneg _)) (sub_nonneg.mpr heps.1)
        · positivity
      _ = _:=by dsimp [zbb]; ring
  have hbad:16*Real.exp 1*(T/N+2)*
      (((Ioc N (2*N)).filter (zay P)).card:ℝ)/N ≤
      48*Real.exp 1*(((Ioc N (2*N)).filter (zay P)).card:ℝ)/N:=by
    have hcoef:16*Real.exp 1*(T/N+2)≤48*Real.exp 1:=by
      calc
        _≤16*Real.exp 1*3:=mul_le_mul_of_nonneg_left
          (by linarith only [hratio]) (by positivity)
        _ = _:=by ring
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)) hn.le
  have hmul:=mul_le_mul_of_nonneg_left hc (by norm_num:(0:ℝ)≤8)
  change (∫ t in E,‖zak (Ioc N (2*N)) F t‖^2) ≤
    ε+22528*Real.exp 1/H+D*b^2+
      48*Real.exp 1*(((Ioc N (2*N)).filter (zay P)).card:ℝ)/N
  change zbb α N+
    8*zaS (zar P₀ Q₀ (1/12)) L (α/2) β N<ε at hsmall
  calc
    _ ≤ _:=hbound
    _≤(zbb α N+22528*Real.exp 1/H)+
        8*(zaS (zar P₀ Q₀ (1/12)) L (α/2) β N+
          L^2*b^2*C/(α/2)^2)+
        48*Real.exp 1*(((Ioc N (2*N)).filter (zay P)).card:ℝ)/N:=
      add_le_add (add_le_add hbase (by simpa only [mul_assoc] using hmul)) hbad
    _=(zbb α N+
        8*zaS (zar P₀ Q₀ (1/12)) L (α/2) β N)+
        22528*Real.exp 1/H+D*b^2+
        48*Real.exp 1*(((Ioc N (2*N)).filter (zay P)).card:ℝ)/N:=by
      dsimp only [D]
      ring
    _ ≤ _:=by gcongr
end JointDickman
end OAI

open Filter Topology Finset OAI.JointDickman OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1 OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
theorem OMA.solution:OMA.R_erdos_371_R1_H2_R2_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H2:=by
  intro hmp hmr hph
  letI:Fact zai:=⟨hmp,hmr,hph⟩
  rw [multLaw.choose_spec,res.choose_spec,band.choose_spec,bins.choose_spec,cof.choose_spec,
    powerLoss.choose_spec]
  intro P Q H hp hpq hl hq hres hh a b ha hab hb
  obtain ⟨d,hd,h⟩:=zeb P Q H hp hpq hl hq hres hh ha hab hb
  refine ⟨d,hd,fun e he => ?_⟩
  filter_upwards [h e he] with n hn
  intro F hf hF E T c hE ht htn he1 he2 he3
  have h0:=hn F hf hF E T c hE ht htn he1 he2 he3
  rw [add_assoc e,add_assoc e] at h0
  exact sub_le_iff_le_add.mpr h0
