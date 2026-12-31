import OMAReductions.R_arxiv_2603_15098_R2_H4_R1_H1_R1
/-
根据 OpenAI 的 openai/math (0364b3e06d1c3b91010358658966a9ae79491f15) 中
OAI/Analysis/CircleDomains 的证明移植，合并模块，重新组织引理并适配 v4.33.1。
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
noncomputable section Work
open Set Function Filter MeasureTheory
open scoped Topology
namespace OMA.S_arxiv_2603_15098
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma a7O (H:Set X) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX H γ < ∞ ↔ (range γ∩H).Finite:=by
 intro aX
 have he:aX H γ=((range γ∩H).encard:ℝ≥0∞):=by
  unfold aX;rw [← ENNReal.tsum_set_one]
  rw [tsum_subtype (range γ∩H) (fun _:X=>(1:ℝ≥0∞))]
  simp only [Set.indicator]
 rw [he]
 constructor
 ·intro h
  by_contra hn
  have hi:(range γ∩H).Infinite:=hn
  rw [hi.encard_eq] at h
  exact (not_lt_of_ge le_rfl) h
 ·intro h
  exact_mod_cast h.encard_lt_top
lemma amv (H A B:Set X) (γ:C(unitInterval,X)) (ay: ∀ x∈range γ∩H,x∈A∪B) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX H γ≤aX A γ+aX B γ:=by
 intro aX
 unfold aX;rw [← ENNReal.tsum_add]
 apply ENNReal.tsum_le_tsum
 intro x
 by_cases hx:x∈range γ∩H
 ·rcases ay x hx with ha | hb
  ·simp only [if_pos hx,if_pos (show x∈range γ∩A from ⟨hx.1,ha⟩)]
   exact le_self_add
  ·simp only [if_pos hx,if_pos (show x∈range γ∩B from ⟨hx.1,hb⟩)]
   exact le_add_self
 ·simp only [if_neg hx]
  exact bot_le
lemma amy {A B:Set X} (hAB:A⊆B) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX A γ≤aX B γ:=by
 intro aX
 unfold aX
 apply ENNReal.tsum_le_tsum
 intro x
 by_cases hx:x∈range γ∩A
 ·simp only [hx,show x∈range γ∩B from ⟨hx.1,hAB hx.2⟩,ite_true,le_refl]
 ·simp only [hx,ite_false,zero_le]
lemma N0 (U Flags H:Set X) (γ:C(unitInterval,X)) (dF: ¬ ∃ x∈range γ∩(Uᶜ \ Flags),x∈H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX H γ≤aX (U∩H) γ+aX (Flags∩H) γ:=by
 intro aX
 apply amv
 intro x hx
 by_cases hu:x∈U
 ·exact Or.inl ⟨hu,hx.2⟩
 ·by_cases hf:x∈Flags
  ·exact Or.inr ⟨hf,hx.2⟩
  ·exact (dF ⟨x,⟨hx.1,hu,hf⟩,hx.2⟩).elim
end J
lemma Km {X:Type} [TopologicalSpace X] [FirstCountableTopology X] {D:Set X} {f g:X->ℝ} {x:X} {c:ℝ} (heq:g=ᶠ[𝓝[D] x] fun y=>f y+c) (t:ℝ) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 (x,t+c)∈cx D g ↔ (x,t)∈cx D f:=by
 intro cx
 have DP: ∀ {X:Type} [TopologicalSpace X] [FirstCountableTopology X] {G:Set X} {f:X->ℝ} {x:X} {t:ℝ},(x,t)∈cx G f ↔ MapClusterPt t (𝓝[G] x) f:=@DP
 simp only [DP]
 constructor
 ·intro ht
  have h:=(ht.congrFun heq).continuousAt_comp
   (continuousAt_id.sub_const c)
  simpa only [Function.comp_def,id_eq,add_sub_cancel_right] using h
 ·intro ht
  have h:=ht.continuousAt_comp (continuousAt_id.add_const c)
  exact h.congrFun heq.symm
lemma ajg {X:Type} [TopologicalSpace X] [FirstCountableTopology X] {D:Set X} {f g:X->ℝ} {x:X} {c:ℝ} (heq:g=ᶠ[𝓝[D] x] fun y=>f y+c) (t:ℝ) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 (x,t+c)∈c0 (cx D g) ↔
   (x,t)∈c0 (cx D f):=by
 intro cx c0
 constructor
 ·intro ht
  obtain ⟨a,b,s,ha,hb,hs,ht⟩:=tv.mp ht
  have ha':(x,(a - c)+c)∈cx D g:=by simpa using ha
  have hb':(x,(b - c)+c)∈cx D g:=by simpa using hb
  exact tv.mpr ⟨a - c,b - c,s,
   (Km heq _).mp ha',
   (Km heq _).mp hb',hs,by nlinarith [ht]⟩
 ·intro ht
  obtain ⟨a,b,s,ha,hb,hs,ht⟩:=tv.mp ht
  exact tv.mpr ⟨a+c,b+c,s,
   (Km heq _).mpr ha,
   (Km heq _).mpr hb,hs,by nlinarith [ht]⟩
set_option maxHeartbeats 480000 in
lemma ET {X:Type} [TopologicalSpace X] [FirstCountableTopology X] {D:Set X} {f g:X->ℝ} {x:X} {k:ℤ} (heq:g=ᶠ[𝓝[D] x] fun y=>f y+(k:ℝ)) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 {θ:UnitAddCircle | (x,θ)∈bm D g} =
   {θ | (x,θ)∈bm D f}:=by
 intro cx c0 bm
 have rH (a:ℝ):((a+(k:ℝ):ℝ):UnitAddCircle)=(a:UnitAddCircle):=
  ZF.mpr ⟨k,rfl⟩
 ext θ
 constructor
 ·rintro ⟨⟨y,a⟩,ha,he⟩
  have hy:y=x:=congrArg Prod.fst he
  subst y
  have ha':(x,(a - (k:ℝ))+(k:ℝ))∈c0 (cx D g):=by
   simpa using ha
  refine ⟨(x,a - (k:ℝ)),(ajg heq _).mp ha',?_⟩
  change (x,((a - (k:ℝ):ℝ):UnitAddCircle))=(x,θ)
  have hc:=rH (a - (k:ℝ))
  have hs:((a - (k:ℝ):ℝ):UnitAddCircle)=θ:=by
   have hc':(a:UnitAddCircle)=((a - (k:ℝ):ℝ):UnitAddCircle):=by
    simpa only [sub_add_cancel] using hc
   exact hc'.symm.trans (congrArg Prod.snd he)
  exact congrArg (fun θ=>(x,θ)) hs
 ·rintro ⟨⟨y,a⟩,ha,he⟩
  have hy:y=x:=congrArg Prod.fst he
  subst y
  refine ⟨(x,a+(k:ℝ)),(ajg heq _).mpr ha,?_⟩
  change (x,((a+(k:ℝ):ℝ):UnitAddCircle))=(x,θ)
  exact Prod.ext rfl ((rH a).trans (congrArg Prod.snd he))
lemma DY {ι:Type} (D M:Set Sphere) (b:Sphere) (V:ι->Set Sphere) (f:ι->Sphere->ℝ) (bR: ∀ i,b∉V i) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 let f2 {ι:Type} (D M:Set Sphere) (b:Sphere)
   (V:ι->Set Sphere) (f:ι->Sphere->ℝ):Set (Sphere × UnitAddCircle):=
  {p | p.1∈M∧(p.1=b ∨ ∃ i,p.1∈V i∧p∈bm D (f i))}
 ∀ (cX: ∀ i j x,x∈V i->x∈V j -> ∀ θ,
   (x,θ)∈bm D (f i) ↔ (x,θ)∈bm D (f j)) {i:ι} {x:Sphere} (hx:x∈V i) (θ:UnitAddCircle),(x,θ)∈f2 D M b V f ↔ x∈M∧(x,θ)∈bm D (f i):=by
 intro cx c0 bm f2 cX i x hx θ
 constructor
 ·rintro ⟨hxM,rfl | ⟨j,hxj,hj⟩⟩
  ·exact (bR i hx).elim
  ·exact ⟨hxM,(cX j i x hxj hx θ).mp hj⟩
 ·rintro ⟨hxM,hi⟩
  exact ⟨hxM,Or.inr ⟨i,hx,hi⟩⟩
set_option maxHeartbeats 480000 in
lemma a0d {ι:Type} (D M:Set Sphere) (hM:IsClosed M) (b:Sphere) (V:ι->Set Sphere) (hV: ∀ i,IsOpen (V i)) (bR: ∀ i,b∉V i) (ay:M \ {b} ⊆ ⋃ i,V i) (f:ι->Sphere->ℝ) (bound:ι->ℝ) (hbound: ∀ i x,x∈D -> |f i x| ≤ bound i) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 let f2 {ι:Type} (D M:Set Sphere) (b:Sphere)
   (V:ι->Set Sphere) (f:ι->Sphere->ℝ):Set (Sphere × UnitAddCircle):=
  {p | p.1∈M∧(p.1=b ∨ ∃ i,p.1∈V i∧p∈bm D (f i))}
 ∀ (cX: ∀ i j x,x∈V i->x∈V j -> ∀ θ,
   (x,θ)∈bm D (f i) ↔ (x,θ)∈bm D (f j)),IsClosed (f2 D M b V f):=by
 intro cx c0 bm f2 cX
 rw [← isOpen_compl_iff]
 apply isOpen_iff_mem_nhds.mpr
 intro p hp
 by_cases hxM:p.1∈M
 ·have hxb:p.1≠b:=fun heq=>hp ⟨hxM,Or.inl heq⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp (ay ⟨hxM,hxb⟩)
  have hc:IsClosed (Prod.fst ⁻¹' M∩bm D (f i)):=
   (hM.preimage continuous_fst).inter (x5 (hbound i)).isClosed
  have hp':p∈(Prod.fst ⁻¹' M∩bm D (f i))ᶜ:=by
   intro h
   exact hp ((DY D M b V f bR cX hi p.2).mpr h)
  apply mem_of_superset (((hV i).preimage continuous_fst).inter hc.isOpen_compl |>.mem_nhds ⟨hi,hp'⟩)
  intro q hq Um
  exact hq.2 ((DY D M b V f bR cX hq.1 q.2).mp Um)
 ·apply mem_of_superset ((hM.isOpen_compl.preimage continuous_fst).mem_nhds hxM)
  intro q hq Um
  exact hq Um.1
lemma a8c {ι:Type} (D M:Set Sphere) (b:Sphere) (V:ι->Set Sphere) (f:ι->Sphere->ℝ) (hb:b∈M) (θ:UnitAddCircle) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 let f2 {ι:Type} (D M:Set Sphere) (b:Sphere)
   (V:ι->Set Sphere) (f:ι->Sphere->ℝ):Set (Sphere × UnitAddCircle):=
  {p | p.1∈M∧(p.1=b ∨ ∃ i,p.1∈V i∧p∈bm D (f i))}
 (b,θ)∈f2 D M b V f:=by
 intro cx c0 bm f2
 exact ⟨hb,Or.inl rfl⟩
lemma a8a {ι:Type} (D M:Set Sphere) (b:Sphere) (V:ι->Set Sphere) (f:ι->Sphere->ℝ) (bR: ∀ i,b∉V i) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 let f2 {ι:Type} (D M:Set Sphere) (b:Sphere)
   (V:ι->Set Sphere) (f:ι->Sphere->ℝ):Set (Sphere × UnitAddCircle):=
  {p | p.1∈M∧(p.1=b ∨ ∃ i,p.1∈V i∧p∈bm D (f i))}
 ∀ (cX: ∀ i j x,x∈V i->x∈V j -> ∀ θ,
   (x,θ)∈bm D (f i) ↔ (x,θ)∈bm D (f j)) {i:ι} {x:Sphere} (hxM:x∈M) (hx:x∈V i),{θ | (x,θ)∈f2 D M b V f} =
   {θ | (x,θ)∈bm D (f i)}:=by
 intro cx c0 bm f2 cX i x hxM hx
 ext θ
 change (x,θ)∈f2 D M b V f ↔ (x,θ)∈bm D (f i)
 rw [DY D M b V f bR cX hx]
 exact and_iff_right hxM
lemma a0e {ι:Type} [FirstCountableTopology Sphere] (D M:Set Sphere) (hM:IsClosed M) (b:Sphere) (V:ι->Set Sphere) (hV: ∀ i,IsOpen (V i)) (bR: ∀ i,b∉V i) (ay:M \ {b} ⊆ ⋃ i,V i) (f:ι->Sphere->ℝ) (bound:ι->ℝ) (hbound: ∀ i x,x∈D -> |f i x| ≤ bound i) (oz: ∀ i j x,x∈V i->x∈V j →
   ∃ k:ℤ,f j=ᶠ[𝓝[D] x] fun y=>f i y+(k:ℝ)) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 let f2 {ι:Type} (D M:Set Sphere) (b:Sphere)
   (V:ι->Set Sphere) (f:ι->Sphere->ℝ):Set (Sphere × UnitAddCircle):=
  {p | p.1∈M∧(p.1=b ∨ ∃ i,p.1∈V i∧p∈bm D (f i))}
 IsClosed (f2 D M b V f):=by
 intro cx c0 bm f2
 apply a0d D M hM b V hV bR ay f bound hbound
 intro i j x hxi hxj θ
 obtain ⟨k,hk⟩:=oz i j x hxi hxj
 exact (Set.ext_iff.mp (ET hk) θ).symm
lemma aa5 {X:Type} [TopologicalSpace X] {D:Set X} {f:X->ℝ} {x:X} (hf:ContinuousAt f x) (hx:x∈D) (θ:UnitAddCircle) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 (x,θ)∈bm D f ↔ (f x:UnitAddCircle)=θ:=by
 intro cx c0 bm
 have bO (t:ℝ):(x,t)∈c0 (cx D f) ↔ t=f x:=by
  constructor
  ·intro ht
   obtain ⟨a,b,s,ha,hb,_,heq⟩:=tv.mp ht
   rw [xg hf ha,
    xg hf hb] at heq
   nlinarith [heq]
  ·rintro rfl
   exact Eu _ (subset_closure ⟨x,hx,rfl⟩)
 constructor
 ·rintro ⟨⟨y,t⟩,ht,he⟩
  have hy:y=x:=congrArg Prod.fst he
  subst y
  simpa only [(bO t).mp ht] using congrArg Prod.snd he
 ·intro he
  exact ⟨(x,f x),(bO (f x)).mpr rfl,Prod.ext rfl he⟩
set_option maxHeartbeats 480000 in
lemma a8b {ι:Type} {D:Set Sphere} (hD:IsOpen D) (M:Set Sphere) (b:Sphere) (hb:b∉D) (V:ι->Set Sphere) (hV: ∀ i,IsOpen (V i)) (ay:M \ {b} ⊆ ⋃ i,V i) (f:ι->Sphere->ℝ) (hf: ∀ i,ContinuousOn (f i) (D∩V i)) (w:Sphere->UnitAddCircle) (hw: ∀ i x,x∈D∩V i->(f i x:UnitAddCircle)=w x) {x:Sphere} (hx:x∈D) (θ:UnitAddCircle) :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 let f2 {ι:Type} (D M:Set Sphere) (b:Sphere)
   (V:ι->Set Sphere) (f:ι->Sphere->ℝ):Set (Sphere × UnitAddCircle):=
  {p | p.1∈M∧(p.1=b ∨ ∃ i,p.1∈V i∧p∈bm D (f i))}
 (x,θ)∈f2 D M b V f ↔ x∈M∧w x=θ:=by
 intro cx c0 bm f2
 have aa5: ∀ {X:Type} [TopologicalSpace X] {D:Set X} {f:X->ℝ} {x:X} (hf:ContinuousAt f x) (hx:x∈D) (θ:UnitAddCircle),(x,θ)∈bm D f ↔ (f x:UnitAddCircle)=θ:=@aa5
 have hxb:x≠b:=fun he=>hb (he ▸ hx)
 have cd (i:ι) (hi:x∈V i) :
   (x,θ)∈bm D (f i) ↔ w x=θ:=by
  rw [aa5
   ((hf i).continuousAt ((hD.inter (hV i)).mem_nhds ⟨hx,hi⟩)) hx,
   hw i x ⟨hx,hi⟩]
 constructor
 ·rintro ⟨hxM,heq | ⟨i,hi,bO⟩⟩
  ·exact (hxb heq).elim
  ·exact ⟨hxM,(cd i hi).mp bO⟩
 ·rintro ⟨hxM,hθ⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp (ay ⟨hxM,hxb⟩)
  exact ⟨hxM,Or.inr ⟨i,hi,(cd i hi).mpr hθ⟩⟩
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma amu (S T:Set X) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX (S∩T) γ =
   ∑' x:S,if x.val∈range γ∩T then (1:ℝ≥0∞) else 0:=by
 intro aX
 classical
 unfold aX
 symm
 rw [tsum_subtype S (fun x=> if x∈range γ∩T then (1:ℝ≥0∞) else 0)]
 apply tsum_congr
 intro x
 by_cases hx:x∈S <;> simp [Set.indicator,hx]
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
variable [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
set_option maxHeartbeats 480000 in
lemma a39 {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (S:Set X) (hS:S.Countable) (a:X->ℝ≥0∞) (bO: ∀ x∈S,volume {t:UnitAddCircle | (t,x)∈H}≤a x) (μ:ProbabilityMeasure C(unitInterval,X)) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 (∫⁻ t:UnitAddCircle,∫⁻ γ,aX (S∩{x | (t,x)∈H}) γ
   ∂(μ:Measure _)) ≤ ∑' x:S,a x.val*cp μ x.val:=by
 intro cp aX
 have amu (S T:Set X) (γ:C(unitInterval,X)):aX (S∩T) γ = ∑' x:S,if x.val∈range γ∩T then (1:ℝ≥0∞) else 0:=amu (S:=S) (T:=T) (γ:=γ)
 classical
 let:Countable S:=hS.to_subtype
 have a9 (x:S):MeasurableSet {t:UnitAddCircle | (t,x.val)∈H}:=
  (hH.preimage (continuous_id.prodMk continuous_const)).measurableSet
 have gW (x:S):MeasurableSet {γ:C(unitInterval,X) | x.val∈range γ}:=
  (pv x.val).measurableSet
 have hi (t:UnitAddCircle) :
   (∫⁻ γ,aX (S∩{x | (t,x)∈H}) γ ∂(μ:Measure _)) =
    ∑' x:S,(if (t,x.val)∈H then (1:ℝ≥0∞) else 0)*cp μ x.val:=by
  simp_rw [amu]
  have pj (x:S) (γ:C(unitInterval,X)) :
    (if x.val∈range γ∩{x | (t,x)∈H} then (1:ℝ≥0∞) else 0) =
    (if (t,x.val)∈H then (1:ℝ≥0∞) else 0)*(if x.val∈range γ then 1 else 0):=by
   by_cases hl:(t,x.val)∈H <;> by_cases hh:x.val∈range γ <;> simp [hl,hh]
  simp_rw [pj]
  rw [lintegral_tsum]
  ·apply tsum_congr
   intro x
   rw [lintegral_const_mul]
   ·congr 1
    change (∫⁻ γ,Set.indicator {γ:C(unitInterval,X) | x.val∈range γ} 1 γ
     ∂(μ:Measure C(unitInterval,X))) =
     (μ:Measure C(unitInterval,X)) {γ:C(unitInterval,X) | x.val∈range γ}
    exact lintegral_indicator_one (gW x)
   ·exact (measurable_one.indicator (gW x))
  ·intro x
   exact (measurable_const.mul (measurable_one.indicator (gW x))).aemeasurable
 simp_rw [hi]
 rw [lintegral_tsum]
 ·apply ENNReal.tsum_le_tsum
  intro x
  change (∫⁻ t,{t:UnitAddCircle | (t,x.val)∈H}.indicator 1 t *
   cp μ x.val)≤_
  rw [lintegral_mul_const _ (measurable_one.indicator (a9 x)),lintegral_indicator_one (a9 x)]
  exact mul_le_mul' (bO x.val x.property) le_rfl
 ·intro x
  exact ((measurable_one.indicator (a9 x)).mul measurable_const).aemeasurable
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
lemma DK {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (S:Set X) (hS:S.Countable) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX (S∩{x | (p.2,x)∈H}) p.1):=by
 intro aX
 have amu (S T:Set X) (γ:C(unitInterval,X)):aX (S∩T) γ = ∑' x:S,if x.val∈range γ∩T then (1:ℝ≥0∞) else 0:=amu (S:=S) (T:=T) (γ:=γ)
 let:Countable S:=hS.to_subtype
 simp_rw [amu]
 apply Measurable.tsum
 intro x
 apply measurable_const.piecewise _ measurable_const
 exact (((pv x.val).preimage continuous_fst).inter
  (hH.preimage (continuous_snd.prodMk continuous_const))).measurableSet
set_option maxHeartbeats 480000 in
lemma biv (S:Set X) (m:X->ℝ≥0∞) (μ:ProbabilityMeasure C(unitInterval,X)) (hm:(support m).Countable) :
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let d2 {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  ∫⁻ γ,mv γ x ∂(μ:Measure C(unitInterval,X))
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 ∀ (ha:a8 (fun x:support m=> m x.val) < ∞) (ew:a8 (fun x:support m=>d2 μ x.val) < ∞),(∑' x:S,m x.val*cp μ x.val) < ∞:=by
 intro cp Bz mv d2 a8 ha ew
 let:Countable (support m):=hm.to_subtype
 have hs:(∑' x:X,m x*cp μ x) =
   ∑' x:support m,m x.val*cp μ x.val:=by
  symm
  apply tsum_subtype_eq_of_support_subset
   (f:=fun x:X=> m x*cp μ x)
  intro x hx
  by_contra hn
  have hz:m x=0:=notMem_support.mp hn
  simp only [mem_support,hz,zero_mul,ne_eq,not_true_eq_false] at hx
 calc
  _ ≤ ∑' x:X,m x*cp μ x:=
   ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective _
  _=_:=hs
  _≤a8 (fun x:support m=> m x.val) *
    a8 (fun x:support m=>cp μ x.val):=
   ZC _ _
  _≤a8 (fun x:support m=> m x.val) *
    a8 (fun x:support m=>d2 μ x.val):=
   mul_le_mul' le_rfl (Ff fun x=>amq μ x.val)
  _ < ∞:=ENNReal.mul_lt_top ha ew
lemma akQ {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (S:Set X) (hS:S.Countable) (m:X->ℝ≥0∞) (bO: ∀ x∈S,volume {t:UnitAddCircle | (t,x)∈H}≤ m x) (μ:ProbabilityMeasure C(unitInterval,X)) (hm:(support m).Countable) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let d2 {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  ∫⁻ γ,mv γ x ∂(μ:Measure C(unitInterval,X))
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let a8 {D:Type} (a:D->ℝ≥0∞):ℝ≥0∞:=
  (∑' s,a s ^ 2) ^ (1/2:ℝ)
 ∀ (ha:a8 (fun x:support m=> m x.val) < ∞) (ew:a8 (fun x:support m=>d2 μ x.val) < ∞),(∫⁻ t:UnitAddCircle,∫⁻ γ,aX (S∩{x | (t,x)∈H}) γ
   ∂(μ:Measure _)) < ∞:=by
 intro Bz mv d2 aX a8 ha ew
 exact (a39 hH S hS m bO μ).trans_lt
  (biv S m μ hm ha ew)
set_option maxHeartbeats 480000 in
lemma akR {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (U Flags:Set X) (hU:IsSigmaCompact U) (cz:Flags.Countable) {Z:Type} [MeasurableSpace Z] (μ:ProbabilityMeasure Z) (γmap:Z->C(unitInterval,X)) (kQ:Measurable γmap) (dF: ∀ᵐ z ∂(μ:Measure Z),∀ᵐ t:UnitAddCircle ∂volume,
   ¬ ∃ x∈range (γmap z)∩(Uᶜ \ Flags),(t,x)∈H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 (∫⁻ t:UnitAddCircle,∫⁻ z,aX {x | (t,x)∈H} (γmap z) ∂(μ:Measure Z)) ≤
   (∫⁻ t:UnitAddCircle,∫⁻ z,aX (U∩{x | (t,x)∈H}) (γmap z) ∂(μ:Measure Z)) +
   (∫⁻ t:UnitAddCircle,∫⁻ z,aX (Flags∩{x | (t,x)∈H}) (γmap z) ∂(μ:Measure Z)):=by
 intro aX
 have jn:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX {x | (p.2,x)∈H} p.1):=by
  simpa only [exists_const,Prod.swap_prod_mk,mem_preimage] using
   (DJ
    (H:=fun _:ℕ=>Prod.swap ⁻¹' H) (fun _=>hH.preimage continuous_swap))
 have ea:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX (U∩{x | (p.2,x)∈H}) p.1):=
  DM hU (hH.preimage continuous_swap)
 have jv:=DK hH Flags cz
 have GI:=jn.comp (kQ.prodMap (measurable_id (α:=UnitAddCircle)))
 have Gv:=ea.comp (kQ.prodMap (measurable_id (α:=UnitAddCircle)))
 have Ts:=jv.comp (kQ.prodMap (measurable_id (α:=UnitAddCircle)))
 have hbound: ∀ᵐ z ∂(μ:Measure Z),∀ᵐ t:UnitAddCircle ∂volume,
   aX {x | (t,x)∈H} (γmap z) ≤
    aX (U∩{x | (t,x)∈H}) (γmap z) +
    aX (Flags∩{x | (t,x)∈H}) (γmap z):=by
  filter_upwards [dF] with z hz
  filter_upwards [hz] with t ht
  exact N0 U Flags _ (γmap z) ht
 have ft:MeasurableSet {p:Z × UnitAddCircle |
   aX {x | (p.2,x)∈H} (γmap p.1) ≤
    aX (U∩{x | (p.2,x)∈H}) (γmap p.1) +
    aX (Flags∩{x | (p.2,x)∈H}) (γmap p.1)}:=
  measurableSet_le GI (Gv.add Ts)
 have kz:=(Measure.ae_ae_comm ft).mp hbound
 have aQM:Measurable (fun t:UnitAddCircle => ∫⁻ z,
   aX (U∩{x | (t,x)∈H}) (γmap z) ∂(μ:Measure Z)):=
  (Gv.comp measurable_swap).lintegral_prod_right' (ν:=(μ:Measure Z))
 rw [← lintegral_add_left aQM]
 apply lintegral_mono_ae
 filter_upwards [kz] with t ht
 have vS:Measurable (fun z:Z=>aX (U∩{x | (t,x)∈H}) (γmap z)):=
  Gv.comp (measurable_id.prodMk measurable_const)
 exact (lintegral_mono_ae ht).trans_eq
  (lintegral_add_left vS (fun z=>aX (Flags∩{x | (t,x)∈H}) (γmap z)))
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma XS (H:Set X) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX H γ=((range γ∩H).encard:ℝ≥0∞):=by
 intro aX
 unfold aX;rw [← ENNReal.tsum_set_one,
  tsum_subtype (range γ∩H) (fun _:X=>(1:ℝ≥0∞))]
 simp only [Set.indicator]
lemma a7Q {A B:Set X} (hAB:Disjoint A B) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX (A∪B) γ=aX A γ+aX B γ:=by
 intro aX
 unfold aX;rw [← ENNReal.tsum_add]
 apply tsum_congr
 intro x
 have hh: ¬ (x∈A∧x∈B):=fun h=>disjoint_left.mp hAB h.1 h.2
 by_cases hr:x∈range γ <;> by_cases ha:x∈A <;> by_cases hb:x∈B <;>
  simp_all only [mem_inter_iff,mem_union,ite_true,ite_false,and_true,and_false,
   or_true,or_false,add_zero,zero_add,
   not_true_eq_false,not_false_eq_true,and_self]
lemma XB (U Flags H:Set X) (av:Disjoint U Flags) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 ∀ (aH:aX H γ < ∞) (en:aX H γ≤aX (U∩H) γ+aX (Flags∩H) γ),¬ ∃ x∈range γ∩(Uᶜ \ Flags),x∈H:=by
 intro aX aH en
 let A:=range γ∩H
 let B:=range γ∩((U∩H)∪(Flags∩H))
 have XS (H:Set X) (γ:C(unitInterval,X)):aX H γ=((range γ∩H).encard:ℝ≥0∞):=XS (H:=H) (γ:=γ)
 have a7Q {A B:Set X} (hAB:Disjoint A B) (γ:C(unitInterval,X)):aX (A∪B) γ=aX A γ+aX B γ:=a7Q (A:=A) (B:=B) (hAB:=hAB) (γ:=γ)
 have hA:A.Finite:=(a7O H γ).mp aH
 have hBA:B⊆A:=by
  rintro x ⟨hx,h | h⟩ <;> exact ⟨hx,h.2⟩
 have agf:aX H γ≤aX ((U∩H)∪(Flags∩H)) γ:=by
  rw [a7Q (av.mono inter_subset_left inter_subset_left)]
  exact en
 have k6:A.encard≤B.encard:=by
  rw [XS,XS] at agf
  exact_mod_cast agf
 have heq:B=A:=hA.eq_of_subset_of_encard_le' hBA k6
 rintro ⟨x,⟨hx,hu,hf⟩,hxH⟩
 have hxB:x∈B:=heq.symm ▸ (show x∈A from ⟨hx,hxH⟩)
 rcases hxB.2 with h | h
 ·exact hu h.1
 ·exact hf h.1
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
set_option maxHeartbeats 480000 in
lemma Z8 {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (U Flags:Set X) (hU:IsSigmaCompact U) (cz:Flags.Countable) (av:Disjoint U Flags) {Z:Type} [MeasurableSpace Z] (P:ProbabilityMeasure Z) (γmap:Z->C(unitInterval,X)) (kQ:Measurable γmap) (dF: ∀ᵐ z ∂(P:Measure Z),∀ᵐ t:UnitAddCircle ∂volume,
   ¬ ∃ x∈range (γmap z)∩(Uᶜ \ Flags),(t,x)∈H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 ∀ (kv:(∫⁻ t:UnitAddCircle,∫⁻ z,
   aX {x | (t,x)∈H} (γmap z) ∂(P:Measure Z)) < ∞),∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ z,aX {x | (t,x)∈H} (γmap z) ∂(P:Measure Z)) < ∞ ∧
   ∀ᵐ z ∂(P:Measure Z),¬ ∃ x∈range (γmap z)∩(Uᶜ \ Flags),(t,x)∈H:=by
 intro aX kv
 have jn:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX {x | (p.2,x)∈H} p.1):=by
  simpa only [exists_const,Prod.swap_prod_mk,mem_preimage] using
   (DJ
    (H:=fun _:ℕ=>Prod.swap ⁻¹' H) (fun _=>hH.preimage continuous_swap))
 have ea:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX (U∩{x | (p.2,x)∈H}) p.1):=
  DM hU (hH.preimage continuous_swap)
 have jv:=DK hH Flags cz
 have GI:=jn.comp (kQ.prodMap (measurable_id (α:=UnitAddCircle)))
 have Gv:=ea.comp (kQ.prodMap (measurable_id (α:=UnitAddCircle)))
 have Ts:=jv.comp (kQ.prodMap (measurable_id (α:=UnitAddCircle)))
 have hbound: ∀ᵐ z ∂(P:Measure Z),∀ᵐ t:UnitAddCircle ∂volume,
   aX {x | (t,x)∈H} (γmap z) ≤
    aX (U∩{x | (t,x)∈H}) (γmap z) +
    aX (Flags∩{x | (t,x)∈H}) (γmap z):=by
  filter_upwards [dF] with z hz
  filter_upwards [hz] with t ht
  exact N0 U Flags _ (γmap z) ht
 have ft:MeasurableSet {p:Z × UnitAddCircle |
   aX {x | (p.2,x)∈H} (γmap p.1) ≤
    aX (U∩{x | (p.2,x)∈H}) (γmap p.1) +
    aX (Flags∩{x | (p.2,x)∈H}) (γmap p.1)}:=
  measurableSet_le GI (Gv.add Ts)
 have kz:=(Measure.ae_ae_comm ft).mp hbound
 have hm:Measurable (fun t:UnitAddCircle => ∫⁻ z,
   aX {x | (t,x)∈H} (γmap z) ∂(P:Measure Z)):=
  (GI.comp measurable_swap).lintegral_prod_right' (ν:=(P:Measure Z))
 filter_upwards [kz,ae_lt_top hm kv.ne] with t ht he
 refine ⟨he,?_⟩
 have vS:Measurable (fun z:Z=>aX {x | (t,x)∈H} (γmap z)):=
  GI.comp (measurable_id.prodMk measurable_const)
 filter_upwards [ht,ae_lt_top vS he.ne] with z hz hf
 exact XB U Flags _ av (γmap z) hf hz
end J
section J
open scoped ENNReal Classical
variable {X:Type} [TopologicalSpace X]
set_option maxHeartbeats 480000 in
lemma aab :
 let gProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp [AddCircle.measure_univ]⟩
 ∀ {L:Type} [LinearOrder L] (rank:ℕ->L) (H:ℕ->Set (UnitAddCircle × X)) (F:Set X),
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 let nn {X:Type} (H:ℕ->Set (UnitAddCircle × X)) (i:ℕ):Set (X × UnitAddCircle):=
  Prod.swap ⁻¹' H i
 let jI {X:Type} [TopologicalSpace X] {L:Type} [LT L] (rank:ℕ->L) (H:ℕ->Set (UnitAddCircle × X)) (F:Set X):Prop:=
  ∀ (j n:ℕ) (l:Fin n->ℕ),(∀ k,rank (l k)<rank j) →
   ((volume:Measure UnitAddCircle).prod
    (volume:Measure (Fin n->UnitAddCircle)))
    (dr F (nn H j) (nn H) l)=0
 ∀ (hP:jI rank H F) {n m:ℕ} (l:Fin n->ℕ) (r:Fin m->ℕ),∀ᵐ p ∂((volume:Measure (Fin n->UnitAddCircle)).prod
   (volume:Measure (Fin m->UnitAddCircle))),
   ∀ j:Fin m,∀ A:Finset (Fin n),(∀ k∈A,rank (l k)<rank (r j)) →
    ∀ x∈F,(p.2 j,x)∈H (r j) →
     ¬ (connectedComponentIn (⋃ k∈A,{y | (p.1 k,y)∈H (l k)}) x).Nontrivial:=by
 intro gProb L _ rank H F
 intro IJ i6 dr nn jI hP n m l r
 apply ae_all_iff.mpr
 intro j
 apply ae_all_iff.mpr
 intro A
 by_cases rP: ∀ k∈A,rank (l k)<rank (r j)
 ·let e:Fin (Fintype.card A)->Fin n:=fun k=>((Fintype.equivFin A).symm k).val
  have he:Injective e:=Subtype.val_injective.comp (Fintype.equivFin A).symm.injective
  have hp:=hP (r j) (Fintype.card A) (l∘e) (fun k =>
   rP (e k) ((Fintype.equivFin A).symm k).property)
  have bd:MeasurePreserving
    (fun p:(Fin n->UnitAddCircle) × (Fin m->UnitAddCircle)=>(p.2 j,p.1∘e))
    (volume.prod volume) (volume.prod volume):=by
   exact Measure.measurePreserving_swap.comp
    ((aqb e he).prod
     (measurePreserving_eval (fun _:Fin m=>(volume:Measure UnitAddCircle)) j))
  have hzero:=bd.quasiMeasurePreserving.preimage_null hp
  have cj: ∀ᵐ p ∂((volume:Measure (Fin n->UnitAddCircle)).prod
    (volume:Measure (Fin m->UnitAddCircle))),
    (p.2 j,p.1∘e)∉dr F (nn H (r j))
     (nn H) (l∘e):=by
   rw [ae_iff]
   simpa only [Set.preimage,not_not,ofPred_mem_eq] using hzero
  filter_upwards [cj] with p hp
  intro _ x hx hj hnt
  apply hp
  have iM:{y | (y,p.1∘e)∈i6 (nn H) (l∘e)} =
    ⋃ k∈A,{y | (p.1 k,y)∈H (l k)}:=by
   ext y
   constructor
   ·intro hy
    obtain ⟨k,hk⟩:=mem_iUnion.mp hy
    exact mem_iUnion₂.mpr ⟨e k,((Fintype.equivFin A).symm k).property,hk⟩
   ·intro hy
    obtain ⟨k,hk,hyk⟩:=mem_iUnion₂.mp hy
    refine mem_iUnion.mpr ⟨(Fintype.equivFin A) ⟨k,hk⟩,?_⟩
    change (p.1 (e ((Fintype.equivFin A) ⟨k,hk⟩)),y) ∈
     H (l (e ((Fintype.equivFin A) ⟨k,hk⟩)))
    simpa only [e,Equiv.symm_apply_apply,mem_ofPred_eq] using hyk
  refine ⟨(x,p.2 j,p.1∘e),⟨hx,hj,?_⟩,rfl⟩
  change (connectedComponentIn {y | (y,p.1∘e) ∈
   i6 (nn H) (l∘e)} x).Nontrivial
  rwa [iM]
 ·exact Eventually.of_forall fun _ h=>(rP h).elim
end J
section J
open scoped Classical
variable {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
set_option maxHeartbeats 480000 in
lemma bhp {I:Type} [LinearOrder I] (rank:ℕ->I) (H:ℕ->Set (UnitAddCircle × X)) (hH: ∀ i,IsClosed (H i)) (γ:C(unitInterval,X)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let BI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (g2 × X):=
  {q | ∃ i:Fin (q.1.1+1),(q.1.2.2.1 i,q.2)∈H (q.1.2.1 i)}
 let qs {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (bC × X):=
  {q | match q.1 with
   | Sum.inl _=>True
   | Sum.inr t=>(t,q.2)∈BI H}
 let mo {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (C(unitInterval,X) × bC):=
  {q | ∀ t:unitInterval,c7 q.2<t->t<dO q.2->(q.2,q.1 t)∈qs H}
 let uR {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  {q | ∃ s t:unitInterval,
   c7 q.2< s∧s<dO q.2 ∧
   c7 q.2<t∧t<dO q.2∧q.1 s≠q.1 t}
 let n3 {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  (Prod.snd ⁻¹' Set.range (Sum.inl:Unit->bC))∪uR
 ∀ (q:g2) (td:(γ,Sum.inr q)∈n3) (mF:(γ,Sum.inr q)∈mo H) (t:unitInterval) (hl:c7 (Sum.inr q)<t) (hr:t<dO (Sum.inr q)) (j:ℕ) (SH: ∀ k,(q.2.2.1 k,γ t)∈H (q.2.1 k)->rank (q.2.1 k)<rank j) (cX: ∀ A:Finset (Fin (q.1+1)),(∀ k∈A,rank (q.2.1 k)<rank j) →
   ¬ (connectedComponentIn (⋃ k∈A,{x | (q.2.2.1 k,x)∈H (q.2.1 k)})
    (γ t)).Nontrivial),False:=by
 intro y1 g2 bC c7 dO BI qs mo uR n3 q td mF t hl hr j SH cX
 let L:Fin (q.1+1)->Set X:=fun k=>{x | (q.2.2.1 k,x)∈H (q.2.1 k)}
 let A:Finset (Fin (q.1+1)):=Finset.univ.filter (fun k=>γ t∈L k)
 have hx:γ t ∈ ⋃ k,L k:=mem_iUnion.mpr (mF t hl hr)
 have hxA:γ t ∈ ⋃ k∈A,L k:=by
  obtain ⟨k,hk⟩:=mem_iUnion.mp hx
  exact mem_iUnion₂.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,hk⟩,hk⟩
 have he:(⋃ k∈(Finset.univ:Finset (Fin (q.1+1))),
   ⋃ (_:γ t∈L k),L k) = ⋃ k∈A,L k:=by
  ext x
  simp only [mem_iUnion,exists_prop,Finset.mem_univ,true_and,A,Finset.mem_filter]
 have bh:connectedComponentIn (⋃ k∈A,L k) (γ t)={γ t}:=
  (Set.not_nontrivial_iff.mp (cX A (fun k hk =>
   SH k (Finset.mem_filter.mp hk).2))).eq_singleton_of_mem (mem_connectedComponentIn hxA)
 have gm:connectedComponentIn (⋃ k,L k) (γ t)={γ t}:=by
  have h:=Qb Finset.univ L
   (fun k _=>(hH _).preimage (continuous_const.prodMk continuous_id))
   (by simpa only [Finset.mem_univ,iUnion_true] using hx)
   (by rw [he];exact bh)
  simpa only [Finset.mem_univ,iUnion_true] using h
 have hn:=Z0 H γ q td mF t hl hr
 rw [gm] at hn
 exact Set.not_nontrivial_singleton hn
end J
section J
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma aqZ {L:Type} [LinearOrder L] (rank:ℕ->L) (fv:Injective rank) {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (H:ℕ->Set (UnitAddCircle × X)) (hH: ∀ i,IsClosed (H i)) (Free:Set X) (γ:C(unitInterval,X)) :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let BI {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (g2 × X):=
  {q | ∃ i:Fin (q.1.1+1),(q.1.2.2.1 i,q.2)∈H (q.1.2.1 i)}
 let qs {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (bC × X):=
  {q | match q.1 with
   | Sum.inl _=>True
   | Sum.inr t=>(t,q.2)∈BI H}
 let mo {X:Type} [TopologicalSpace X] (H:ℕ->Set (UnitAddCircle × X)):Set (C(unitInterval,X) × bC):=
  {q | ∀ t:unitInterval,c7 q.2<t->t<dO q.2->(q.2,q.1 t)∈qs H}
 let uR {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  {q | ∃ s t:unitInterval,
   c7 q.2< s∧s<dO q.2 ∧
   c7 q.2<t∧t<dO q.2∧q.1 s≠q.1 t}
 let n3 {X:Type} [TopologicalSpace X] [T2Space X]:Set (C(unitInterval,X) × bC):=
  (Prod.snd ⁻¹' Set.range (Sum.inl:Unit->bC))∪uR
 let cD:=Σ n:ℕ,(Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle)
 let kk (q:g2):cD:=⟨q.1,q.2.1,q.2.2.1⟩
 let OB (i:ℕ) (θ:UnitAddCircle):cD:=
  ⟨0,(fun _=> i),fun _=>θ⟩
 let EC {X:Type} [TopologicalSpace X] {L:Type} [LT L] (rank:ℕ->L) (H:ℕ->Set (UnitAddCircle × X)) (F:Set X)
   (q r:cD):Prop:=
  (∀ i j,q.2.1 i=r.2.1 j->q.2.2 i≠r.2.2 j) ∧
  (∀ j (A:Finset (Fin (q.1+1))),(∀ k∈A,rank (q.2.1 k)<rank (r.2.1 j)) →
   ∀ x∈F,(r.2.2 j,x)∈H (r.2.1 j) →
    ¬ (connectedComponentIn (⋃ k∈A,{y | (q.2.2 k,y)∈H (q.2.1 k)}) x).Nontrivial) ∧
  (∀ i (A:Finset (Fin (r.1+1))),(∀ k∈A,rank (r.2.1 k)<rank (q.2.1 i)) →
   ∀ x∈F,(q.2.2 i,x)∈H (q.2.1 i) →
    ¬ (connectedComponentIn (⋃ k∈A,{y | (r.2.2 k,y)∈H (r.2.1 k)}) x).Nontrivial)
 ∀ (q:g2) (td:(γ,Sum.inr q)∈n3) (mF:(γ,Sum.inr q)∈mo H) (t:unitInterval) (hl:c7 (Sum.inr q)<t) (hr:t<dO (Sum.inr q)) (hx:γ t∈Free) (c2: ∀ i a b,(a,γ t)∈H i->(b,γ t)∈H i->a=b) (i:ℕ) (θ:UnitAddCircle) (hθ:(θ,γ t)∈H i) (hc:EC rank H Free (kk q) (OB i θ)),¬ (connectedComponentIn {x | (θ,x)∈H i} (γ t)).Nontrivial:=by
 intro y1 g2 bC c7 dO BI qs mo uR n3 cD kk OB EC q td mF t hl hr hx c2 i θ hθ hc
 intro hnt
 apply bhp rank H hH γ q td mF t hl hr i
 ·intro k hk
  rcases lt_trichotomy (rank (q.2.1 k)) (rank i) with hlt | he | hgt
  ·exact hlt
  ·have hei:=fv he
   have heq:q.2.2.1 k=θ:=c2 i _ _ (hei ▸ hk) hθ
   exact (hc.1 k 0 hei heq).elim
  ·have hh:=hc.2.2 k (Finset.univ:Finset (Fin 1))
    (fun _ _=>hgt) (γ t) hx hk
   apply False.elim
   have iM:(⋃ k∈(Finset.univ:Finset (Fin 1)),{y | (θ,y)∈H i}) =
     {y | (θ,y)∈H i}:=by
    ext y
    constructor
    ·intro hy
     obtain ⟨_,_,hy⟩:=mem_iUnion₂.mp hy
     exact hy
    ·intro hy
     exact mem_iUnion₂.mpr ⟨0,Finset.mem_univ _,hy⟩
   change ¬ (connectedComponentIn
    (⋃ k∈(Finset.univ:Finset (Fin 1)),{y | (θ,y)∈H i}) (γ t)).Nontrivial at hh
   rw [iM] at hh
   exact hh hnt
 ·intro A hA
  exact hc.2.1 0 A hA (γ t) hx hθ
end J
namespace al
lemma jQ {G:Set Sphere} (hG:IsOpen G) :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 IsOpen (aC G):=by
 intro aC
 exact hG.preimage (OnePoint.continuous_coe.comp Complex.equivRealProdCLM.symm.continuous)
lemma a0r {G:Set Sphere} (hG:IsOpen G) (aU:OnePoint.infty∈G) :
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 IsCompact (aC G)ᶜ:=by
 intro aC
 have hc:=((OnePoint.isOpen_iff_of_mem aU).mp hG).2
 exact Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.mpr hc
lemma Zg {A B:Set (ℝ × ℝ)} (hAB:A⊆B) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 g0 A⊆g0 B:=by
 intro g0
 intro x hx
 cases x using OnePoint.rec with
 | infty=>exact pr B
 | coe z=>exact (qD B z).mpr (hAB ((qD A z).mp hx))
lemma a0s (χ:(ℝ × ℝ)->ℝ) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 let o1 (χ:(ℝ × ℝ)->ℝ):Set Sphere:=
  g0 (interior {z | χ z=1})ᶜ
 IsCompact (o1 χ):=by
 intro g0 o1
 exact a0u isOpen_interior.isClosed_compl
lemma aYu (χ:(ℝ × ℝ)->ℝ) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 let o1 (χ:(ℝ × ℝ)->ℝ):Set Sphere:=
  g0 (interior {z | χ z=1})ᶜ
 OnePoint.infty∈o1 χ:=by
 intro g0 o1
 exact pr _
lemma ayi {G:Set Sphere} (aU:OnePoint.infty∈G) (χ:(ℝ × ℝ)->ℝ) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 let aC (G:Set Sphere):Set (ℝ × ℝ):=
  (fun z:ℝ × ℝ=>((Complex.equivRealProdCLM.symm z:ℂ):Sphere)) ⁻¹' G
 let o1 (χ:(ℝ × ℝ)->ℝ):Set Sphere:=
  g0 (interior {z | χ z=1})ᶜ
 ∀ (bK: ∀ᶠ z in 𝓝ˢ (aC G)ᶜ,χ z=1),o1 χ⊆G:=by
 intro g0 aC o1 bK
 apply bgn aU
 intro z hz
 by_contra hzG
 have hx:Complex.equivRealProdCLM z∈(aC G)ᶜ:=by
  simpa only [aC,mem_compl_iff,mem_preimage,
   ContinuousLinearEquiv.symm_apply_apply] using hzG
 have cd:{x | χ x=1}∈𝓝 (Complex.equivRealProdCLM z):=
  bK.filter_mono (nhds_le_nhdsSet hx)
 exact hz (mem_interior_iff_mem_nhds.mpr cd)
lemma apr {K:Set (ℝ × ℝ)} (χ:(ℝ × ℝ)->ℝ) (hzero: ∀ᶠ z in 𝓝ˢ K,χ z=0) :
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 let o1 (χ:(ℝ × ℝ)->ℝ):Set Sphere:=
  g0 (interior {z | χ z=1})ᶜ
 g0 K⊆o1 χ:=by
 intro g0 o1
 apply Zg
 intro z hz aVF
 have h1:χ z=1:=(interior_subset:interior {x | χ x=1}⊆{x | χ x=1}) aVF
 have h0:=hzero.self_of_nhdsSet z hz
 linarith
lemma PG (H:ℂ ≃ₜ ℂ) (χ:(ℝ × ℝ)->ℝ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let g0 (K:Set (ℝ × ℝ)):Set Sphere:=
  (((↑):ℂ->Sphere) '' (Complex.equivRealProdCLM ⁻¹' Kᶜ))ᶜ
 let o1 (χ:(ℝ × ℝ)->ℝ):Set Sphere:=
  g0 (interior {z | χ z=1})ᶜ
 ∀ (av:Disjoint (((↑):ℂ->Sphere) '' closure (ag H)) (o1 χ)),∀ z∈frontier (ag H),Complex.equivRealProdCLM z∈interior {x | χ x=1}:=by
 intro ag g0 o1 av
 intro z hz
 by_contra hnot
 exact Set.disjoint_left.mp av ⟨z,frontier_subset_closure hz,rfl⟩
  ((qD _ z).mpr hnot)
end al
lemma adq (x:(EuclideanSpace ℝ (Fin 2))) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 bk x=(x 0,x 1):=by
 intro bk
 exact rfl
lemma azO :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 bk (EuclideanSpace.single 0 1)=(1,0):=by
 intro bk
 have adq: ∀ (x:(EuclideanSpace ℝ (Fin 2))),bk x=(x 0,x 1):=@adq
 simp [adq]
lemma azN :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 bk (EuclideanSpace.single 1 1)=(0,1):=by
 intro bk
 have adq: ∀ (x:(EuclideanSpace ℝ (Fin 2))),bk x=(x 0,x 1):=@adq
 simp [adq]
lemma zA :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 MeasurePreserving bk volume volume:=by
 intro bk
 change MeasurePreserving ((MeasurableEquiv.finTwoArrow :
  (Fin 2->ℝ) ≃ᵐ (ℝ × ℝ))∘WithLp.ofLp) volume volume
 exact (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
lemma Fq :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 MeasurePreserving bk.symm volume volume:=by
 intro bk
 exact zA.symm
  bk.toHomeomorph.toMeasurableEquiv
section J
open scoped ENNReal Classical
lemma adr (i:Fin 2) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 bk.symm (if i=0 then (1,0) else (0,1)) =
   EuclideanSpace.single i 1:=by
 intro bk
 apply bk.injective
 fin_cases i <;> simp [bk] <;> rfl
lemma Ys {D:Set (ℝ × ℝ)} (hD:IsOpen D) {w:(EuclideanSpace ℝ (Fin 2))->ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 ∀ (hw:ContDiffOn ℝ (⊤: ℕ∞) w (bk ⁻¹' D)) {p:ℝ × ℝ} (hp:p∈D) (i:Fin 2),(fderiv ℝ (w∘bk.symm) p) (if i=0 then (1,0) else (0,1)) =
   (fderiv ℝ w (bk.symm p)) (EuclideanSpace.single i 1):=by
 intro bk hw p hp i
 have adr: ∀ (i:Fin 2),bk.symm (if i=0 then (1,0) else (0,1))=EuclideanSpace.single i 1:=@adr
 have hΩ:IsOpen (bk ⁻¹' D):=
  hD.preimage bk.continuous
 have hx:bk.symm p∈bk ⁻¹' D:=by
  simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hp
 have hd:DifferentiableAt ℝ w (bk.symm p):=
  (hw.differentiableOn (by simp) _ hx).differentiableAt (hΩ.mem_nhds hx)
 rw [fderiv_comp p hd bk.symm.differentiableAt,
  bk.symm.fderiv]
 change (fderiv ℝ w (bk.symm p))
  (bk.symm (if i=0 then (1,0) else (0,1)))=_
 rw [adr]
end J
namespace al
section J
open scoped ContDiff
lemma ayq {P:ℝ->ℝ}
  (hP: ∀ x,P (x+1)=P x+1) (x:ℝ) (m:ℤ) :
  deriv P (x+(m:ℝ))=deriv P x:=by
 have heq:(fun y=>P (y+(m:ℝ)))=(fun y=>P y+(m:ℝ)):=
  funext (fun y=>WZ hP y m)
 have hd:=congrArg (fun f:ℝ->ℝ=>deriv f x) heq
 simpa only [deriv_comp_add_const,deriv_add_const] using hd
lemma bgE (N:ℕ) (δ χ θ x:ℝ) (m:ℤ) (u c:ℝ × ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 iQ (aY N) δ χ θ (x+(m:ℝ)) u c =
   iQ (aY N) δ χ θ x u c:=by
 intro kg b9 aY iQ
 have hP (r:ℝ):b9 (aY N) δ θ (r+1) =
   b9 (aY N) δ θ r+1:=by
  simpa only [aY,Nat.cast_succ] using
   Ei (Nat.succ_pos N) δ θ r
 unfold iQ
 rw [ayq hP,WZ hP]
 congr 2
 ring
set_option maxHeartbeats 480000 in
lemma at7 {f:(ℝ × ℝ)->UnitAddCircle} {u χ:(ℝ × ℝ)->ℝ} {x:ℝ × ℝ} (hf:ContinuousAt f x) (hu:ContDiffAt ℝ ∞ u x) (hχ:ContDiffAt ℝ ∞ χ x) (bd:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f) (N:ℕ) {δ:ℝ} (hδ:0<δ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 ∀ (c5:δ<aY N/4) (θ:ℝ),a7 (pR f χ (b9 (aY N) δ θ)) x =
   iQ (aY N) δ (χ x) θ
    (gu (f x)) (a7 f x) (cK χ x):=by
 intro kH kg b9 cK aY iQ gu iH k0 bL a7 pR c5 θ
 let P:=b9 (aY N) δ θ
 have xk: ∀ {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ),ContDiff ℝ ∞ (b9 h δ θ):=@xk
 have Ei: ∀ {N:ℕ} (hN:0<N) (δ θ x:ℝ),b9 (1/(N:ℝ)) δ θ (x+1)=b9 (1/(N:ℝ)) δ θ x+1:=@Ei
 have ir: ∀ (N:ℕ),0<aY N:=@ir
 have a9O: ∀ {u χ:(ℝ × ℝ)->ℝ} {z:ℝ × ℝ} (hu:DifferentiableAt ℝ u z) (hχ:DifferentiableAt ℝ χ z) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (θ:ℝ),cK (kH u χ (b9 h δ θ)) z=iQ h δ (χ z) θ (u z) (cK u z) (cK χ z):=@a9O
 have zj: ∀ (t:UnitAddCircle),(gu t:UnitAddCircle)=t:=@zj
 have Kh: ∀ {f:(ℝ × ℝ)->UnitAddCircle} {u:(ℝ × ℝ)->ℝ} {x:ℝ × ℝ} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),a7 f x=cK u x:=@Kh
 have BU: ∀ {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) {P:ℝ->ℝ} (hP: ∀ r,P (r+1)=P r+1) {u:X->ℝ} {x:X} (hu:(u x:UnitAddCircle)=f x),pR f χ P x=(kH u χ P x:UnitAddCircle):=@BU
 have bgE: ∀ (N:ℕ) (δ χ θ x:ℝ) (m:ℤ) (u c:ℝ × ℝ),iQ (aY N) δ χ θ (x+(m:ℝ)) u c=iQ (aY N) δ χ θ x u c:=@bgE
 have hP (r:ℝ):P (r+1)=P r+1:=by
  simpa only [P,aY,Nat.cast_succ] using
   Ei (Nat.succ_pos N) δ θ r
 let v:=kH u χ P
 have hv:ContDiffAt ℝ ∞ v x:=hu.add (hχ.mul
  (((xk (ir N) hδ c5 θ).contDiffAt.comp x hu).sub hu))
 have fu:(fun y=>(v y:UnitAddCircle))=ᶠ[𝓝 x] pR f χ P:=by
  filter_upwards [bd] with y hy
  exact (BU f χ hP hy).symm
 have aOY:ContinuousAt (pR f χ P) x:=
  ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hv.continuousAt).congr fu
 have lM:=Kh hf hu.continuousAt bd
 have eY:=Kh aOY hv.continuousAt fu
 have aUQ:(u x:UnitAddCircle)=f x:=bd.self_of_nhds
 obtain ⟨m,hm⟩:=(ll 1 (gu (f x)) (u x)).mp
  ((zj (f x)).trans aUQ.symm)
 have hr:gu (f x)=u x+(m:ℝ):=by simpa only [mul_one] using hm
 rw [eY,a9O (hu.differentiableAt (by simp))
  (hχ.differentiableAt (by simp)) (ir N) hδ c5 θ,lM,hr]
 exact (bgE N δ (χ x) θ (u x) m
  (cK u x) (cK χ x)).symm
end J
section J
open Finset
open scoped ContDiff Matrix.Norms.Elementwise Classical
lemma awE {n:ℕ} {v:Fin n->(ℝ × ℝ)->ℝ × ℝ} (hv: ∀ i,ContDiff ℝ ∞ (v i)) (i:ℕ) :
 let uQ {n:ℕ} (v:Fin n->(ℝ × ℝ)->ℝ × ℝ) :
   ℕ->(ℝ × ℝ)->ℝ × ℝ:=fun i=> if hi:i<n then v ⟨i,hi⟩ else fun _=>0
 ContDiff ℝ ∞ (uQ v i):=by
 intro uQ
 by_cases hi:i<n
 ·simpa only [uQ,dif_pos hi] using hv ⟨i,hi⟩
 ·simp only [uQ,dif_neg hi]
  exact contDiff_const
lemma xB {n:ℕ} (v:Fin n->(ℝ × ℝ)->ℝ × ℝ) (z:ℝ × ℝ) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let Ct (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (z:ℝ × ℝ):ℝ:=
  lK (fun i=>(v i z).1) (fun i=>(v i z).2) n
 let uQ {n:ℕ} (v:Fin n->(ℝ × ℝ)->ℝ × ℝ) :
   ℕ->(ℝ × ℝ)->ℝ × ℝ:=fun i=> if hi:i<n then v ⟨i,hi⟩ else fun _=>0
 Ct (uQ v) n z =
   ∑ p:n8 n,|cG (v (c8 p).1 z) (v (c8 p).2 z)|:=by
 intro cG lK n8 c8 Ct uQ
 have axY: ∀ (x y:ℕ->ℝ) (n:ℕ),lK x y n = ∑ p:n8 n,|x p.2.val*y p.1.val - x p.1.val*y p.2.val|:=@axY
 unfold Ct;rw [axY]
 apply sum_congr rfl
 intro p _
 have h₁:=p.2.isLt.trans p.1.isLt
 have h₂:=p.1.isLt
 simp only [uQ,dif_pos h₁,dif_pos h₂,c8,
  cG,mul_comm]
end J
section J
open Finset
open scoped ContDiff Matrix.Norms.Elementwise
lemma aHj (M:Set (ℝ × ℝ)) (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ) :
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 cq (M.indicator v) g z=M.indicator (cq v g) z:=by
 intro gF cq
 by_cases hz:z∈M
 ·simp only [cq,indicator_of_mem hz]
 ·simp [cq,indicator_of_notMem hz,gF]
end J
section J
open Finset Metric
open scoped ContDiff Matrix.Norms.Elementwise Classical
set_option maxHeartbeats 480000 in
lemma aeH {n:ℕ} {Ω Q K:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsCompact Q) (j7:Q⊆Ω) (hK:IsClosed K) (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,IsClosed (M i)) (aV: ∀ i,frontier (M i)⊆interior K) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 ∀ (hf: ∀ i,bZ (f i) (Ω∩interior (M i))) {ε:ℝ} (dE:(∫ z in Q \ K,2*eQ M f z)<ε),∃ (R:ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)),0<R∧ContDiff ℝ ∞ g ∧
   (∀ z,(g z).PosDef) ∧
   (∀ᶠ z in 𝓝ˢ K,g z=bT z • 1) ∧
   (∀ z∉Metric.closedBall 0 R,g z=bT z • 1) ∧
   (∑ i:Fin n,∫ z in (Q \ K)∩M i,cq (a7 (f i)) g z)<ε:=by
 intro cG gF bT n8 c8 bZ gu iH k0 bL a7 cq eQ hf ε dE
 let yI (a b c:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=!![a,b;b,c]
 let lK (x y:ℕ->ℝ) (n:ℕ):ℝ:=
  ∑ j∈Finset.range n,∑ i∈Finset.range j,|x i*y j - x j*y i|
 let kI (x y:ℕ->ℝ) (n:ℕ):Matrix (Fin 2) (Fin 2) ℝ:=
  yI (∑ i∈Finset.range n,x i ^ 2) (∑ i∈Finset.range n,x i*y i)
   (∑ i∈Finset.range n,y i ^ 2)
 let f5 (A g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  Matrix.trace (g⁻¹*A)*Real.sqrt g.det
 let xA (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (z:ℝ × ℝ):(Matrix (Fin 2) (Fin 2) ℝ):=
  kI (fun i=>(v i z).1) (fun i=>(v i z).2) n
 let Ct (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (z:ℝ × ℝ):ℝ:=
  lK (fun i=>(v i z).1) (fun i=>(v i z).2) n
 let uQ {n:ℕ} (v:Fin n->(ℝ × ℝ)->ℝ × ℝ) :
   ℕ->(ℝ × ℝ)->ℝ × ℝ:=fun i=> if hi:i<n then v ⟨i,hi⟩ else fun _=>0
 have Qm: ∀ {f:(ℝ × ℝ)->UnitAddCircle} {U:Set (ℝ × ℝ)} (hU:IsOpen U) (hf:bZ f U),ContDiffOn ℝ ∞ (a7 f) U:=@Qm
 have aY7: ∀ {Q K:Set (ℝ × ℝ)} (hQ:IsCompact Q) (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (hv: ∀ i,Continuous (v i)) (n:ℕ) {g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)} (hg:Continuous g) (hPD: ∀ z,(g z).PosDef),(∫ z in Q \ K,f5 (xA v n z) (g z)) = ∑ i∈Finset.range n,∫ z in Q \ K,cq (v i) g z:=@aY7
 have aGd: ∀ (v:ℕ->(ℝ × ℝ)->ℝ × ℝ) (n:ℕ) (hv: ∀ i,ContDiff ℝ ∞ (v i)) {Q K:Set (ℝ × ℝ)} (hQ:IsCompact Q) (hK:IsClosed K) {ε:ℝ} (hε:(∫ z in Q \ K,2*Ct v n z)<ε),∃ (R:ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)),0<R∧ContDiff ℝ ∞ g∧(∀ z,(g z).PosDef)∧(∀ᶠ z in 𝓝ˢ K,g z=bT z • 1)∧(∀ z∉closedBall 0 R,g z=bT z • 1)∧(∫ z in Q \ K,f5 (xA v n z) (g z))<ε:=@aGd
 have awE: ∀ {n:ℕ} {v:Fin n->(ℝ × ℝ)->ℝ × ℝ} (hv: ∀ i,ContDiff ℝ ∞ (v i)) (i:ℕ),ContDiff ℝ ∞ (uQ v i):=@awE
 have xB: ∀ {n:ℕ} (v:Fin n->(ℝ × ℝ)->ℝ × ℝ) (z:ℝ × ℝ),Ct (uQ v) n z = ∑ p:n8 n,|cG (v (c8 p).1 z) (v (c8 p).2 z)|:=@xB
 have aHj: ∀ (M:Set (ℝ × ℝ)) (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ),cq (M.indicator v) g z=M.indicator (cq v g) z:=@aHj
 choose V hV i9 using fun i=>aFX
  hΩ hQ j7 (hM i) (aV i)
  (Qm (hΩ.inter isOpen_interior) (hf i))
 have hVn:=awE hV
 have hW {z:ℝ × ℝ} (hz:z∈Q \ K) :
   Ct (uQ V) n z=eQ M f z:=by
  rw [xB]
  apply sum_congr rfl
  intro p _
  rw [i9 _ z hz,i9 _ z hz]
 have aMW:(∫ z in Q \ K,2*Ct (uQ V) n z)<ε:=by
  have heq:=setIntegral_congr_fun (μ:=volume) (hQ.isClosed.measurableSet.diff hK.measurableSet)
   (fun z hz=>congrArg (fun a:ℝ=>2*a) (hW hz))
  exact heq.trans_lt dE
 obtain ⟨R,g,hR,hg,hPD,d0,dM,aF⟩:=
  aGd _ n hVn hQ hK aMW
 refine ⟨R,g,hR,hg,hPD,d0,dM,?_⟩
 have heq:(∫ z in Q \ K,f5 (xA (uQ V) n z) (g z)) =
   ∑ i:Fin n,∫ z in (Q \ K)∩M i,cq (a7 (f i)) g z:=by
  rw [aY7 hQ _ (fun i=>(hVn i).continuous) n hg.continuous hPD,
   Finset.sum_range]
  apply sum_congr rfl
  intro i _
  simp only [uQ,dif_pos i.isLt]
  calc
   (∫ z in Q \ K,cq (V i) g z) =
     ∫ z in Q \ K,(M i).indicator (cq (a7 (f i)) g) z:=by
    apply setIntegral_congr_fun (hQ.isClosed.measurableSet.diff hK.measurableSet)
    intro z hz
    rw [← aHj]
    exact congrArg (fun v:ℝ × ℝ=>gF ![v.1,v.2] (g z)) (i9 i z hz)
   _=_:=setIntegral_indicator (hM i).measurableSet
 exact heq.symm.trans_lt aF
end J
section J
open scoped ContDiff
lemma Nt :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 Measurable gu:=by
 intro gu
 apply measurable_of_continuousOn_compl_singleton (0:UnitAddCircle)
 intro t ht
 exact (continuous_subtype_val.continuousAt.comp
  (AddCircle.continuousAt_equivIco 1 0 ht)).continuousWithinAt
end J
section J
open Classical
lemma aba {f:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hf:ContinuousAt f x) {a:ℝ} (ha:f x≠(a:UnitAddCircle)) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 bL f x=fderiv ℝ (iH f a) x:=by
 intro gu iH k0 bL
 apply aeT
  (continuous_subtype_val.continuousAt.comp
   ((AddCircle.continuousAt_equivIco _ _ (tV f x)).comp hf))
  (continuous_subtype_val.continuousAt.comp
   ((AddCircle.continuousAt_equivIco _ _ ha).comp hf))
 exact Eventually.of_forall fun y=>(nL f _ y).trans (nL f _ y).symm
lemma atW {f:(ℝ × ℝ)->UnitAddCircle} {x:ℝ × ℝ} (hf: ¬ContinuousAt f x) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 bL f x=0:=by
 intro gu iH k0 bL
 apply fderiv_zero_of_not_differentiableAt
 intro hd
 apply hf
 have hc:=(AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hd.continuousAt
 exact hc.congr (Eventually.of_forall (nL f _))
set_option maxHeartbeats 480000 in
lemma alc {f:(ℝ × ℝ)->UnitAddCircle} (hf:Measurable f) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 Measurable (bL f):=by
 intro gu iH k0 bL
 let C:Set (ℝ × ℝ):={x | ContinuousAt f x}
 let A:Set (ℝ × ℝ):={x | f x≠(0:UnitAddCircle)}
 have hC:MeasurableSet C:=measurableSet_of_continuousAt f
 have hA:MeasurableSet A:=hf (isClosed_singleton.measurableSet.compl)
 have nQ:(0:UnitAddCircle)≠((1/2:ℝ):UnitAddCircle):=by
  intro he
  have h0:(0:ℝ)∈Ico (0:ℝ) (0+1):=by norm_num
  have hh:(1/2:ℝ)∈Ico (0:ℝ) (0+1):=by norm_num
  have heq:=(AddCircle.coe_eq_coe_iff_of_mem_Ico h0 hh).mp he
  norm_num at heq
 have heq:bL f=C.piecewise
   (A.piecewise (fderiv ℝ (iH f 0)) (fderiv ℝ (iH f (1/2))))
   (fun _=>0):=by
  funext x
  by_cases hc:x∈C
  ·rw [piecewise_eq_of_mem C _ _ hc]
   by_cases ha:x∈A
   ·rw [piecewise_eq_of_mem A _ _ ha]
    exact aba hc ha
   ·rw [piecewise_eq_of_notMem A _ _ ha]
    apply aba hc
    simpa only [A,mem_ofPred_eq,not_not.mp ha] using nQ
  ·rw [piecewise_eq_of_notMem C _ _ hc]
   exact atW hc
 rw [heq]
 exact ((measurable_fderiv ℝ _).piecewise hA (measurable_fderiv ℝ _)).piecewise hC measurable_const
lemma ald {f:(ℝ × ℝ)->UnitAddCircle} (hf:Measurable f) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 Measurable (a7 f):=by
 intro gu iH k0 bL a7
 exact (((ContinuousLinearMap.measurable_apply (1,0)).comp (alc hf)).prodMk
  ((ContinuousLinearMap.measurable_apply (0,1)).comp (alc hf)))
end J
end al
section J
open Classical al
open scoped ENNReal Classical
set_option maxHeartbeats 700000 in
lemma aES {D:Set (ℝ × ℝ)} (hD:IsOpen D) (w:(EuclideanSpace ℝ (Fin 2))->UnitAddCircle) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 ∀ (hw:bZ w (bk ⁻¹' D)) (aF: ∀ i:Fin 2,MemLp (fun x=>bL w x (EuclideanSpace.single i 1))
   2 (volume.restrict (bk ⁻¹' D))),∃ f:(ℝ × ℝ)->UnitAddCircle,Measurable f∧Measurable (a7 f) ∧
   bZ f D∧MemLp (a7 f) 2 (volume.restrict D) ∧
   (∀ i:Fin 2,eLpNorm (fun p=>bL f p
     (if i=0 then (1,0) else (0,1))) 2 (volume.restrict D) =
    eLpNorm (fun x=>bL w x (EuclideanSpace.single i 1))
     2 (volume.restrict (bk ⁻¹' D))) ∧
   ∀ p∈D,f p=w (bk.symm p):=by
 intro bZ gu iH k0 bL a7 bk hw aF
 let q:=bk.symm
 let f₁:=w∘q
 have nL: ∀ {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X),(iH f a x:UnitAddCircle)=f x:=@nL
 have tV: ∀ {X:Type} (f:X->UnitAddCircle) (x:X),f x≠(k0 f x:UnitAddCircle):=@tV
 have sh: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {U:Set E},bZ f U ↔ ∀ x∈U,∃ u:E->ℝ,ContDiffAt ℝ (⊤: ℕ∞) u x∧(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f:=@sh
 have vg: ∀ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f:E->UnitAddCircle} {u:E->ℝ} {x:E} (hf:ContinuousAt f x) (hu:ContinuousAt u x) (heq:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f),bL f x=fderiv ℝ u x:=@vg
 have BV: ∀ {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} (hU:IsOpen U) (hu:bZ u U) {f:E->H} {x:E} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),bL (u∘f) x=(bL u (f x)).comp (fderiv ℝ f x):=@BV
 have Fq:MeasurePreserving bk.symm volume volume:=@Fq
 have adr: ∀ (i:Fin 2),bk.symm (if i=0 then (1,0) else (0,1))=EuclideanSpace.single i 1:=@adr
 have ald: ∀ {f:(ℝ × ℝ)->UnitAddCircle} (hf:Measurable f),Measurable (a7 f):=@ald
 have hΩ:=hD.preimage bk.continuous
 have aho (p:ℝ × ℝ) (hp:p∈D):q p∈bk ⁻¹' D:=by
  simpa only [q,mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hp
 have hs:bZ f₁ D:=by
  intro p hp a ha
  exact (hw (q p) (aho p hp) a ha).comp p q.contDiff.contDiffAt
 have hmp:MeasurePreserving q (volume.restrict D)
   (volume.restrict (bk ⁻¹' D)):=by
  have he:=Fq.restrict_preimage hΩ.measurableSet
  have hs':bk.symm ⁻¹' (bk ⁻¹' D)=D:=by
   ext x
   simp only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply]
  rw [hs'] at he
  exact he
 have CX (i:Fin 2) (p:ℝ × ℝ) (hp:p∈D) :
   bL f₁ p (if i=0 then (1,0) else (0,1)) =
    bL w (q p) (EuclideanSpace.single i 1):=by
  rw [BV hΩ hw q.differentiableAt (aho p hp),q.fderiv]
  change bL w (q p) (bk.symm
   (if i=0 then (1,0) else (0,1)))=_
  rw [adr]
 let f:(ℝ × ℝ)->UnitAddCircle:=D.piecewise f₁ (fun _=>0)
 have heq (p:ℝ × ℝ) (hp:p∈D):f=ᶠ[𝓝 p] f₁:=by
  filter_upwards [hD.mem_nhds hp] with x hx
  exact piecewise_eq_of_mem D _ _ hx
 have ft:Measurable f:=(_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hs).measurable_piecewise continuousOn_const hD.measurableSet
 have hsf:bZ f D:=by
  apply sh.mpr
  intro p hp
  obtain ⟨u,hu,bd⟩:=sh.mp hs p hp
  exact ⟨u,hu,bd.trans (heq p hp).symm⟩
 have jN (i:Fin 2):(fun p=>bL f p
   (if i=0 then (1,0) else (0,1)))=ᵐ[volume.restrict D]
   (fun p=>bL w (q p) (EuclideanSpace.single i 1)):=by
  filter_upwards [ae_restrict_mem hD.measurableSet] with p hp
  have he:=(heq p hp)
  have hf':bL f p=bL f₁ p:=by
   have hu:ContinuousAt (iH f₁ (k0 f₁ p)) p:=
    (hs p hp _ (tV f₁ p)).continuousAt
   have hlift:(fun x=>(iH f₁ (k0 f₁ p) x:UnitAddCircle))=ᶠ[𝓝 p] f:=
    (show (fun x=>(iH f₁ (k0 f₁ p) x:UnitAddCircle))=ᶠ[𝓝 p] f₁ from
     Eventually.of_forall (nL f₁ _)).trans he.symm
   exact vg
    (((_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn hs).continuousAt (hD.mem_nhds hp)).congr he.symm) hu hlift
  rw [hf']
  exact CX i p hp
 have hi (i:Fin 2):MemLp (fun p=>bL f p
   (if i=0 then (1,0) else (0,1))) 2 (volume.restrict D):=
  ((aF i).comp_measurePreserving hmp).ae_eq (jN i).symm
 have hp:MemLp (a7 f) 2 (volume.restrict D):=by
  apply memLp_prod_iff.mpr
  constructor
  ·simpa [a7] using hi 0
  ·simpa [a7] using hi 1
 refine ⟨f,ft,ald ft,hsf,hp,?_,fun p hp=>(heq p hp).self_of_nhds⟩
 intro i
 have he:=eLpNorm_comp_measurePreserving (p:=(2:ℝ≥0∞)) (aF i).aestronglyMeasurable hmp
 exact (eLpNorm_congr_ae (p:=(2:ℝ≥0∞)) (jN i)).trans he
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma avC (K:Set C(unitInterval,ℂ)) (hK:IsCompact K) (b:ℂ) (hinj: ∀ γ∈K,Injective γ) (bg: ∀ γ∈K,γ ⊤ = b) (q:C({x:ℂ // x≠b},UnitAddCircle)) (c:unitInterval) (hc:c < ⊤) :
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 ∃ M:ℝ,∀ γ:K,∀ t:unitInterval,
   |jr (nW q γ.val (hinj _ γ.property)
    (bg _ γ.property) c hc) t| ≤ M:=by
 intro gu jr nW
 let F:K->C(unitInterval,UnitAddCircle):=fun γ =>
  nW q γ.val (hinj _ γ.property) (bg _ γ.property) c hc
 have hF:Continuous F:=by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply q.continuous.comp
  apply Continuous.subtype_mk
  exact continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk
   (continuous_snd.mul continuous_const))
 let:CompactSpace K:=isCompact_iff_compactSpace.mp hK
 obtain ⟨M,hM⟩:=avv (range F) (isCompact_range hF)
 exact ⟨M,fun γ t=>hM (F γ) (mem_range_self γ) t⟩
end J
section J
open Metric
open scoped ComplexConjugate
lemma zv {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ ≤ 1) :
  1 - conj a*z≠0:=by
 have bu: ‖conj a*z‖ < 1:=by
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_mul_of_nonneg_left hz (norm_nonneg a)).trans_lt (by simpa using ha)
 intro h
 rw [(sub_eq_zero.mp h).symm,norm_one] at bu
 exact lt_irrefl _ bu
lemma QM (a z:ℂ) :
  Complex.normSq (1 - conj a*z) - Complex.normSq (z - a) =
   (1 - Complex.normSq a)*(1 - Complex.normSq z):=by
 simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
  Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
 ring
lemma acV {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ ≤ 1) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 ‖m4 a z‖ ≤ 1:=by
 intro m4
 have ha2:0≤1 - ‖a‖ ^ 2:=by nlinarith [norm_nonneg a]
 have hz2:0≤1 - ‖z‖ ^ 2:=by nlinarith [norm_nonneg z]
 have hi:=QM a z
 simp only [← Complex.sq_norm] at hi
 have hsq: ‖z - a‖ ^ 2 ≤ ‖1 - conj a*z‖ ^ 2:=by
  nlinarith [mul_nonneg ha2 hz2]
 have hn: ‖z - a‖ ≤ ‖1 - conj a*z‖:=by
  nlinarith [norm_nonneg (z - a),norm_nonneg (1 - conj a*z)]
 unfold m4;rw [norm_div]
 exact (div_le_one (norm_pos_iff.mpr (zv ha hz))).mpr hn
lemma acW {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ < 1) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 ‖m4 a z‖ < 1:=by
 intro m4
 have ha2:0<1 - ‖a‖ ^ 2:=by nlinarith [norm_nonneg a]
 have hz2:0<1 - ‖z‖ ^ 2:=by nlinarith [norm_nonneg z]
 have hi:=QM a z
 simp only [← Complex.sq_norm] at hi
 have hsq: ‖z - a‖ ^ 2 < ‖1 - conj a*z‖ ^ 2:=by
  nlinarith [mul_pos ha2 hz2]
 have hn: ‖z - a‖ < ‖1 - conj a*z‖:=by
  nlinarith [norm_nonneg (z - a),norm_nonneg (1 - conj a*z)]
 unfold m4;rw [norm_div]
 exact (div_lt_one (norm_pos_iff.mpr (zv ha hz.le))).mpr hn
lemma acU {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ = 1) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 ‖m4 a z‖ = 1:=by
 intro m4
 have hi:=QM a z
 simp only [← Complex.sq_norm,hz,one_pow,sub_self,mul_zero] at hi
 have hn: ‖z - a‖ = ‖1 - conj a*z‖:=by
  nlinarith [norm_nonneg (z - a),norm_nonneg (1 - conj a*z)]
 unfold m4;rw [norm_div,hn,div_self (norm_ne_zero_iff.mpr (zv ha hz.le))]
lemma ayG (a:ℂ) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 m4 a a=0:=by
 intro m4
 simp only [m4,sub_self,zero_div]
lemma acp {a:ℂ} (ha: ‖a‖ < 1) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 ContinuousOn (m4 a) (closedBall (0:ℂ) 1):=by
 intro m4
 apply (continuous_id.sub continuous_const).continuousOn.div
  (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
 intro z hz
 exact zv ha (by simpa only [mem_closedBall_zero_iff,id_eq] using hz)
lemma QL {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ ≤ 1) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 m4 (-a) (m4 a z)=z:=by
 intro m4
 have iJ:=zv ha hz
 have haa:=zv ha ha.le
 have ng: ‖-a‖ < 1:=by simpa only [norm_neg] using ha
 have eL:=zv ng (acV ha hz)
 unfold m4 at eL ⊢
 simp only [map_neg,neg_mul,sub_neg_eq_add] at eL ⊢
 have aMC:1+conj a*((z - a)/(1 - conj a*z)) =
   (1 - conj a*a)/(1 - conj a*z):=by
  field_simp
  ring
 rw [aMC]
 have aNR:1 - z*conj a≠0:=by simpa only [mul_comm] using iJ
 have aL3:1 - a*conj a≠0:=by simpa only [mul_comm] using haa
 field_simp [iJ,aNR,haa,aL3]
 ring
lemma ayF (a:ℂ) (ha: ‖a‖ < 1) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 InjOn (m4 a) (closedBall (0:ℂ) 1):=by
 intro m4
 have QL: ∀ {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ ≤ 1),m4 (-a) (m4 a z)=z:=@QL
 intro z hz w hw h
 have he:=congrArg (m4 (-a)) h
 rwa [QL ha (mem_closedBall_zero_iff.mp hz),
  QL ha (mem_closedBall_zero_iff.mp hw)] at he
end J
section J
open ProbabilityTheory
open scoped ENNReal
lemma aas (μ:Measure ℝ) [IsProbabilityMeasure μ]
  [NullSingletonClass μ] (x:ℝ):leftLim (cdf μ) x=cdf μ x:=by
 have hz:=(cdf μ).measure_singleton x
 rw [measure_cdf μ,measure_singleton,eq_comm,ENNReal.ofReal_eq_zero] at hz
 exact le_antisymm ((cdf μ).mono.leftLim_le le_rfl) (sub_nonpos.mp hz)
lemma awV (μ:Measure ℝ) [IsProbabilityMeasure μ]
  [NullSingletonClass μ]:Continuous (cdf μ):=by
 apply continuous_iff_continuousAt.mpr
 intro x
 apply (cdf μ).mono.continuousAt_iff_leftLim_eq_rightLim.mpr
 rw [aas μ x,(cdf μ).rightLim_eq x]
lemma aAM (μ:Measure ℝ) [IsProbabilityMeasure μ]
  [NullSingletonClass μ] {q:ℝ} (hq0:0<q) (hq1:q<1) :
  ∃ x:ℝ,cdf μ x=q:=by
 have hi:=isPreconnected_univ.intermediate_value_Ioo
  (f:=cdf μ) (l₁:=atBot) (l₂:=atTop) (by simp) (by simp)
  (awV μ).continuousOn (tendsto_cdf_atBot μ) (tendsto_cdf_atTop μ)
 obtain ⟨x,_,hx⟩:=hi ⟨hq0,hq1⟩
 exact ⟨x,hx⟩
lemma asw (μ:Measure ℝ) [IsProbabilityMeasure μ]
  [NullSingletonClass μ] (a b:ℝ) :
  μ (Ioo a b)=ENNReal.ofReal (cdf μ b - cdf μ a):=by
 simpa only [measure_cdf,aas] using (cdf μ).measure_Ioo (a:=a) (b:=b)
lemma aCa (μ:Measure ℝ) [IsProbabilityMeasure μ]
  [NullSingletonClass μ] :
  ∃ q:Fin 8->ℝ,StrictMono q ∧ ∀ i,cdf μ (q i)=((i.val:ℝ)+1)/9:=by
 choose q hq using fun i:Fin 8=>aAM μ
  (q:=((i.val:ℝ)+1)/9) (by positivity) (by
   have hi:(i.val:ℝ)<8:=by exact_mod_cast i.isLt
   apply (div_lt_one (by norm_num:(0:ℝ)<9)).mpr
   linarith)
 refine ⟨q,?_,hq⟩
 intro i j hij
 by_contra hn
 have hle:=(cdf μ).mono (le_of_not_gt hn)
 rw [hq i,hq j] at hle
 have fL:(i.val:ℝ)<j.val:=by exact_mod_cast hij
 linarith
lemma aEN (μ:Measure ℝ) [IsFiniteMeasure μ]
  (a b:ℝ) {r:ℝ≥0∞} (hr:r<μ (Ioo a b)) :
  ∃ l u:ℚ,a<(l:ℝ)∧l<u∧(u:ℝ)<b∧r<μ (Ioo (l:ℝ) (u:ℝ)):=by
 obtain ⟨K,zU,hK,hrK⟩:=measurableSet_Ioo.exists_lt_isCompact (μ:=μ) hr
 have xE:K.Nonempty:=nonempty_of_measure_ne_zero
  (ne_of_gt (lt_of_le_of_lt bot_le hrK))
 obtain ⟨x,hx,lv⟩:=hK.exists_isMinOn xE continuous_id.continuousOn
 obtain ⟨y,hy,ot⟩:=hK.exists_isMaxOn xE continuous_id.continuousOn
 obtain ⟨l,hal,hlx⟩:=exists_rat_btwn (zU hx).1
 obtain ⟨u,hyu,hub⟩:=exists_rat_btwn (zU hy).2
 have hlu:l<u:=by exact_mod_cast (hlx.trans_le (ot hx)).trans hyu
 refine ⟨l,u,hal,hlu,hub,hrK.trans_le (measure_mono ?_)⟩
 intro z hz
 exact ⟨hlx.trans_le (lv hz),(ot hz).trans_lt hyu⟩
lemma aCu (μ:Measure ℝ)
  [IsProbabilityMeasure μ] [NullSingletonClass μ] (a b:ℝ)
  (ha:cdf μ a=0) (hb:cdf μ b=1) :
  ∃ l u:Fin 4->ℚ,
   (∀ i,a<(l i:ℝ)∧l i<u i∧(u i:ℝ)<b ∧
    (1/10:ℝ≥0∞)<μ (Ioo (l i:ℝ) (u i:ℝ))) ∧
   ∀ i j,i<j->u i<l j:=by
 obtain ⟨q,dc,hq⟩:=aCa μ
 have hqa (i:Fin 8):a<q i:=by
  by_contra hn
  have h:=(cdf μ).mono (le_of_not_gt hn)
  rw [ha,hq] at h
  have:(0:ℝ)<((i.val:ℝ)+1)/9:=by positivity
  linarith
 have hqb (i:Fin 8):q i<b:=by
  by_contra hn
  have h:=(cdf μ).mono (le_of_not_gt hn)
  rw [hb,hq] at h
  have hi:(i.val:ℝ)<8:=by exact_mod_cast i.isLt
  linarith
 let L (i:Fin 4):Fin 8:=⟨2*i.val,by omega⟩
 let U (i:Fin 4):Fin 8:=⟨2*i.val+1,by omega⟩
 have hm (i:Fin 4):(1/10:ℝ≥0∞)<μ (Ioo (q (L i)) (q (U i))):=by
  rw [asw,hq,hq]
  have he:(((U i).val:ℝ)+1)/9 - (((L i).val:ℝ)+1)/9=1/9:=by
   simp only [L,U,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
   ring
  rw [he,ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num
 choose l u hl hlu hu ik using fun i=>aEN μ
  (q (L i)) (q (U i)) (hm i)
 refine ⟨l,u,fun i=>⟨(hqa _).trans (hl i),hlu i,(hu i).trans (hqb _),ik i⟩,?_⟩
 intro i j hij
 have aSg:q (U i)<q (L j):=dc (by change 2*i.val+1<2*j.val;omega)
 exact_mod_cast (hu i).trans (aSg.trans (hl j))
lemma js (θ:UnitAddCircle) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 cP θ∈Ico (0:ℝ) 1:=by
 intro cP
 simpa only [cP,zero_add] using (AddCircle.equivIco 1 0 θ).property
lemma O5 :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 Injective cP:=by
 intro cP
 intro x y h
 exact (AddCircle.equivIco 1 0).injective (Subtype.ext h)
lemma awO {θ:UnitAddCircle} (hθ:θ≠0) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 ContinuousAt cP θ:=by
 intro cP
 exact continuous_subtype_val.continuousAt.comp (AddCircle.continuousAt_equivIco 1 0 hθ)
lemma pA :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 Measurable cP:=by
 intro cP
 apply measurable_of_continuousOn_compl_singleton (0:UnitAddCircle)
 intro θ hθ
 exact (awO hθ).continuousWithinAt
lemma Xd (l u:ℚ) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let pC (l u:ℚ):Set UnitAddCircle:=
  cP ⁻¹' Ioo (l:ℝ) (u:ℝ)
 MeasurableSet (pC l u):=by
 intro cP pC
 exact pA measurableSet_Ioo
lemma al0 (μ:ProbabilityMeasure UnitAddCircle) [NullSingletonClass (μ:Measure UnitAddCircle)] :
 NullSingletonClass (μ.map pA.aemeasurable:Measure ℝ):=by
 constructor
 intro x
 rw [ProbabilityMeasure.map_apply' μ pA.aemeasurable (measurableSet_singleton x)]
 apply Set.Subsingleton.measure_zero
 intro a ha b hb
 apply O5
 exact ha.trans hb.symm
lemma biW (μ:ProbabilityMeasure UnitAddCircle) [NullSingletonClass (μ:Measure UnitAddCircle)] :
 cdf (μ.map pA.aemeasurable:Measure ℝ) 0=0 ∧
   cdf (μ.map pA.aemeasurable:Measure ℝ) 1=1:=by
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 have:=al0 μ
 have hzero:(μ.map pA.aemeasurable:Measure ℝ) (Iic 0)=0:=by
  rw [ProbabilityMeasure.map_apply' μ pA.aemeasurable measurableSet_Iic]
  apply measure_mono_null (t:=cP ⁻¹' {0})
  ·intro θ hθ
   exact le_antisymm hθ (js θ).1
  ·apply Set.Subsingleton.measure_zero
   intro a ha b hb
   exact O5 (ha.trans hb.symm)
 have bK:(μ.map pA.aemeasurable:Measure ℝ) (Iic 1)=1:=by
  rw [ProbabilityMeasure.map_apply' μ pA.aemeasurable measurableSet_Iic]
  have he:cP ⁻¹' Iic (1:ℝ)=univ:=by
   ext θ
   simp only [mem_preimage,mem_Iic,mem_univ,iff_true]
   exact (js θ).2.le
  rw [he,measure_univ]
 constructor
 ·rw [cdf_eq_real,measureReal_def,hzero,ENNReal.toReal_zero]
 ·rw [cdf_eq_real,measureReal_def,bK,ENNReal.toReal_one]
lemma aCt (μ:ProbabilityMeasure UnitAddCircle) [NullSingletonClass (μ:Measure UnitAddCircle)] :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let pC (l u:ℚ):Set UnitAddCircle:=
  cP ⁻¹' Ioo (l:ℝ) (u:ℝ)
 ∃ l u:Fin 4->ℚ,
   (∀ i,0<l i∧l i<u i∧u i<1 ∧
    (1/10:ℝ≥0∞)<(μ:Measure UnitAddCircle) (pC (l i) (u i))) ∧
   ∀ i j,i<j->u i<l j:=by
 intro cP pC
 have pA:Measurable cP:=@pA
 have:=al0 μ
 obtain ⟨hz,ho⟩:=biW μ
 obtain ⟨l,u,hlu,s7⟩:=aCu
  (μ.map pA.aemeasurable:Measure ℝ) 0 1 hz ho
 refine ⟨l,u,?_,s7⟩
 intro i
 obtain ⟨hl,gI,hu,ik⟩:=hlu i
 refine ⟨by exact_mod_cast hl,gI,by exact_mod_cast hu,?_⟩
 rw [ProbabilityMeasure.map_apply' μ pA.aemeasurable measurableSet_Ioo] at ik
 exact ik
end J
section J
open Metric
lemma Jp :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 Injective eR:=by
 intro eR
 exact Subtype.val_injective.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).injective
lemma Oe (K:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let Jl (K:ℂ ≃ₜ ℂ) (θ:UnitAddCircle):Sphere:=
  ((K (eR θ):ℂ):Sphere)
 range (Jl K)=frontier (((↑):ℂ->Sphere) '' ag K):=by
 intro ag eR Jl
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 have qQ: ∀ (H:ℂ ≃ₜ ℂ),frontier (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' frontier (ag H):=@qQ
 rw [qQ,l8]
 ext x
 constructor
 ·rintro ⟨θ,rfl⟩
  exact ⟨_,⟨eR θ,
   (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ).property,rfl⟩,rfl⟩
 ·rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨θ,hθ⟩:=(AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).surjective ⟨z,hz⟩
  exact ⟨θ,congrArg (fun z:Circle=>((K (z:ℂ):ℂ):Sphere)) hθ⟩
lemma Xb :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (K:ℂ ≃ₜ ℂ),
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let Jl (K:ℂ ≃ₜ ℂ) (θ:UnitAddCircle):Sphere:=
  ((K (eR θ):ℂ):Sphere)
 MeasurableEmbedding (Jl K):=by
 intro gBorel gBor K
 intro eR Jl
 have hi:Topology.IsEmbedding (Jl K):=
  OnePoint.isOpenEmbedding_coe.isEmbedding.comp (K.isEmbedding.comp
   (Topology.IsEmbedding.subtypeVal.comp
    (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).isEmbedding))
 exact hi.measurableEmbedding (by rw [Oe];exact isClosed_frontier.measurableSet)
lemma apm (K:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 ContinuousOn (n2 K)
   (closure (((↑):ℂ->Sphere) '' ag K)):=by
 intro ag n2
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 exact K.symm.continuous.comp_continuousOn
  (Qp (by
   rw [qC]
   rintro ⟨z,_,hz⟩
   exact OnePoint.coe_ne_infty z hz))
lemma apn (K:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 InjOn (n2 K) (closure (((↑):ℂ->Sphere) '' ag K)):=by
 intro ag n2
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 intro x hx y hy h
 rw [qC] at hx hy
 obtain ⟨z,hz,rfl⟩:=hx
 obtain ⟨w,hw,rfl⟩:=hy
 exact congrArg ((↑):ℂ->Sphere) (K.symm.injective h)
lemma Jm (K:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 MapsTo (n2 K)
  (closure (((↑):ℂ->Sphere) '' ag K)) (closedBall 0 1):=by
 intro ag n2
 have qB: ∀ (H:ℂ ≃ₜ ℂ),closure (ag H)=H '' Metric.closedBall (0:ℂ) 1:=@qB
 have qC: ∀ (H:ℂ ≃ₜ ℂ),closure (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' closure (ag H):=@qC
 intro x hx
 rw [qC,qB] at hx
 obtain ⟨_,⟨z,hz,rfl⟩,rfl⟩:=hx
 simpa only [n2,fP,K.symm_apply_apply] using hz
lemma bgd :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (K:ℂ ≃ₜ ℂ),
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 ∀ x∈frontier (((↑):ℂ->Sphere) '' ag K),
   n2 K x=eR
    ((Xb K).invFun x):=by
 intro gBorel gBor K
 intro ag eR n2
 let Jl (K:ℂ ≃ₜ ℂ) (θ:UnitAddCircle):Sphere:=
  ((K (eR θ):ℂ):Sphere)
 intro x hx
 have Oe: ∀ (K:ℂ ≃ₜ ℂ),range (Jl K)=frontier (((↑):ℂ->Sphere) '' ag K):=@Oe
 have Xb: ∀ (K:ℂ ≃ₜ ℂ),MeasurableEmbedding (Jl K):=@Xb
 rw [← Oe] at hx
 obtain ⟨θ,rfl⟩:=hx
 rw [(Xb K).leftInverse_invFun θ]
 simp only [n2,Jl,fP,K.symm_apply_apply]
lemma tJ (K:ℂ ≃ₜ ℂ) {x:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 ∀ (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=by
 intro ag n2 hx
 obtain ⟨z,⟨w,hw,rfl⟩,rfl⟩:=hx
 simpa only [n2,fP,K.symm_apply_apply,
  mem_ball_zero_iff] using hw
lemma bge (K:ℂ ≃ₜ ℂ) {x:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 ∀ (hx:x∈frontier (((↑):ℂ->Sphere) '' ag K)),‖n2 K x‖ = 1:=by
 intro ag n2 hx
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 rw [← Oe] at hx
 obtain ⟨θ,rfl⟩:=hx
 change ‖K.symm (K (eR θ))‖ = 1
 rw [K.symm_apply_apply]
 exact Circle.norm_coe _
end J
section J
open Metric
open scoped ComplexConjugate
lemma atC (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K),ContinuousOn (kp K b)
   (closure (((↑):ℂ->Sphere) '' ag K)):=by
 intro ag m4 n2 kp hb
 have acp: ∀ {a:ℂ} (ha: ‖a‖ < 1),ContinuousOn (m4 a) (closedBall (0:ℂ) 1):=@acp
 have apm: ∀ (K:ℂ ≃ₜ ℂ),ContinuousOn (n2 K) (closure (((↑):ℂ->Sphere) '' ag K)):=@apm
 have Jm: ∀ (K:ℂ ≃ₜ ℂ),MapsTo (n2 K) (closure (((↑):ℂ->Sphere) '' ag K)) (closedBall 0 1):=@Jm
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 exact (acp (tJ K hb)).comp
  (apm K) (Jm K)
lemma zc (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K),InjOn (kp K b)
   (closure (((↑):ℂ->Sphere) '' ag K)):=by
 intro ag m4 n2 kp hb
 have ayF: ∀ (a:ℂ) (ha: ‖a‖ < 1),InjOn (m4 a) (closedBall (0:ℂ) 1):=@ayF
 have apn: ∀ (K:ℂ ≃ₜ ℂ),InjOn (n2 K) (closure (((↑):ℂ->Sphere) '' ag K)):=@apn
 have Jm: ∀ (K:ℂ ≃ₜ ℂ),MapsTo (n2 K) (closure (((↑):ℂ->Sphere) '' ag K)) (closedBall 0 1):=@Jm
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 intro x hx y hy he
 apply apn K hx hy
 exact ayF _ (tJ K hb)
  (Jm K hx) (Jm K hy) he
lemma PL (K:ℂ ≃ₜ ℂ) (b:Sphere) :
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 kp K b b=0:=by
 intro m4 n2 kp
 have ayG: ∀ (a:ℂ),m4 a a=0:=@ayG
 exact ayG _
lemma atD (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) {x:Sphere} (hx:x∈closure (((↑):ℂ->Sphere) '' ag K)),‖kp K b x‖ ≤ 1:=by
 intro ag m4 n2 kp hb x hx
 have acV: ∀ {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ ≤ 1),‖m4 a z‖ ≤ 1:=@acV
 have Jm: ∀ (K:ℂ ≃ₜ ℂ),MapsTo (n2 K) (closure (((↑):ℂ->Sphere) '' ag K)) (closedBall 0 1):=@Jm
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 exact acV (tJ K hb)
  (mem_closedBall_zero_iff.mp (Jm K hx))
lemma PK (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) {x:Sphere} (hx:x∈frontier (((↑):ℂ->Sphere) '' ag K)),‖kp K b x‖ = 1:=by
 intro ag m4 n2 kp hb x hx
 have acU: ∀ {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ = 1),‖m4 a z‖ = 1:=@acU
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 have bge: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈frontier (((↑):ℂ->Sphere) '' ag K)),‖n2 K x‖ = 1:=@bge
 exact acU (tJ K hb)
  (bge K hx)
lemma aAT (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K),∃ F:C(Sphere,ℂ),EqOn F (kp K b)
   (closure (((↑):ℂ->Sphere) '' ag K)):=by
 intro ag m4 n2 kp hb
 have atC: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K),ContinuousOn (kp K b) (closure (((↑):ℂ->Sphere) '' ag K)):=@atC
 let:TietzeExtension ℂ:=TietzeExtension.of_homeo Complex.equivRealProdCLM.toHomeomorph
 let S:=closure (((↑):ℂ->Sphere) '' ag K)
 let f:C(S,ℂ):=⟨fun x=>kp K b x.val,
  continuousOn_iff_continuous_domRestrict.mp (atC K hb)⟩
 obtain ⟨F,hF⟩:=f.exists_restrict_eq isClosed_closure
 refine ⟨F,fun x hx => ?_⟩
 exact congrArg (fun g:C(S,ℂ)=>g ⟨x,hx⟩) hF
end J
namespace al
section J
open scoped Classical
lemma Iz :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 Measurable bS:=by
 intro bS
 have h:Measurable (fun z:ℂ =>
   ((Complex.arg z/(2*Real.pi):ℝ):UnitAddCircle)):=
  (AddCircle.continuous_mk' (1:ℝ)).measurable.comp
   (Complex.measurable_arg.div_const _)
 convert (postTransparency:=.instances) h using 1
 funext z
 exact DS z
end J
end al
section J
open ProbabilityTheory al
lemma Xm (x:ℝ) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 Measurable (fun a:UnitAddCircle=>(⌊x - cP a⌋: ℝ)):=by
 intro cP
 exact (measurable_of_countable (fun n:ℤ=>(n:ℝ))).comp
  (measurable_const.sub pA).floor
lemma PC (x:ℝ) (a:UnitAddCircle) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 |(⌊x - cP a⌋: ℝ)| ≤ |x| + 2:=by
 intro cP
 have ha:=js a
 have hlo:=Int.floor_le (x - cP a)
 have hhi:=Int.lt_floor_add_one (x - cP a)
 apply abs_le.mpr
 constructor <;> linarith [ha.1,ha.2,le_abs_self x,neg_abs_le x]
lemma aYF (β:ProbabilityMeasure UnitAddCircle) (x:ℝ) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 Integrable (fun a:UnitAddCircle=>(⌊x - cP a⌋: ℝ))
   (β:Measure UnitAddCircle):=by
 intro cP
 exact Integrable.of_bound (Xm x).aestronglyMeasurable (|x| + 2)
  (Eventually.of_forall fun a=>by simpa only [Real.norm_eq_abs] using PC x a)
lemma awH (a:UnitAddCircle) (x:ℝ) (ha:a≠(x:UnitAddCircle)) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 ContinuousAt (fun y:ℝ=>(⌊y - cP a⌋: ℝ)) x:=by
 intro cP
 let y:=x - cP a
 have hne:(⌊y⌋: ℝ)≠y:=by
  intro h
  have hx:x=cP a+(⌊y⌋: ℝ):=by dsimp [y] at h;linarith
  apply ha
  rw [hx,AddCircle.coe_add]
  have hn:((⌊y⌋: ℝ):UnitAddCircle)=0:=
   (ll 1 (⌊y⌋: ℝ) 0).mpr ⟨⌊y⌋,by simp⟩
  rw [hn,add_zero]
  exact AddCircle.coe_equivIco.symm
 have hy:(⌊y⌋: ℝ)<y:=lt_of_le_of_ne (Int.floor_le y) hne
 have hn:Ico (⌊y⌋: ℝ) ((⌊y⌋: ℝ)+1)∈𝓝 y:=
  mem_of_superset (Ioo_mem_nhds hy (Int.lt_floor_add_one y)) Ioo_subset_Ico_self
 exact ((continuousOn_floor ⌊y⌋).continuousAt hn).comp
  (f:=fun z:ℝ=>z - cP a) (continuous_id.sub continuous_const).continuousAt
lemma awW (β:ProbabilityMeasure UnitAddCircle) [NullSingletonClass (β:Measure UnitAddCircle)] :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let l4 (β:ProbabilityMeasure UnitAddCircle) (x:ℝ):ℝ:=
  ∫ a,(⌊x - cP a⌋: ℝ) ∂(β:Measure UnitAddCircle)
 Continuous (l4 β):=by
 intro cP l4
 apply continuous_iff_continuousAt.mpr
 intro x
 apply continuousAt_of_dominated (bound:=fun _ => |x| + 3)
 ·exact Eventually.of_forall fun y=>(Xm y).aestronglyMeasurable
 ·filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  apply Eventually.of_forall
  intro a
  have hd: |y - x| < 1:=by simpa only [Metric.mem_ball,Real.dist_eq] using hy
  have hb:=PC y a
  have ha: |y| ≤ |y - x| + |x|:=by
   simpa only [sub_add_cancel] using abs_add_le (y - x) x
  simpa only [Real.norm_eq_abs] using (show |(⌊y - cP a⌋: ℝ)| ≤ |x| + 3 by linarith)
 ·exact integrable_const _
 ·have ha: ∀ᵐ a ∂(β:Measure UnitAddCircle),a≠(x:UnitAddCircle):=by
   exact ae_iff.mpr (by simp)
  exact ha.mono fun a h=>awH a x h
lemma aaI (β:ProbabilityMeasure UnitAddCircle) (x:ℝ) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let l4 (β:ProbabilityMeasure UnitAddCircle) (x:ℝ):ℝ:=
  ∫ a,(⌊x - cP a⌋: ℝ) ∂(β:Measure UnitAddCircle)
 l4 β (x+1)=l4 β x+1:=by
 intro cP l4
 have aYF: ∀ (β:ProbabilityMeasure UnitAddCircle) (x:ℝ),Integrable (fun a:UnitAddCircle=>(⌊x - cP a⌋: ℝ)) (β:Measure UnitAddCircle):=@aYF
 have he:(fun a:UnitAddCircle=>(⌊x+1 - cP a⌋: ℝ)) =
   fun a=>(⌊x - cP a⌋: ℝ)+1:=by
  funext a
  rw [show x+1 - cP a=(x - cP a)+1 by ring,
   Int.floor_add_one,Int.cast_add,Int.cast_one]
 simp only [l4,he,integral_add (aYF β x)
  (integrable_const 1),integral_const,measureReal_def,measure_univ,
  ENNReal.toReal_one,one_smul]
end J
namespace al
lemma Xj :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 Measurable (fun γ:C(unitInterval,ℂ)=>bS (γ 0)):=by
 intro gMpath gPath
 intro bS
 exact Iz.comp (continuous_eval_const 0).measurable
end al
section J
open Metric
open scoped ENNReal
lemma OU {V:Set Sphere} {b:Sphere} {γ:C(unitInterval,Sphere)} :
 let mU (V:Set Sphere) (b:Sphere):Set C(unitInterval,Sphere):=
  {α | Injective α∧α ⊥ ∈ frontier V∧α ⊤ = b ∧
   MapsTo α (Ioo ⊥ ⊤) V}
 ∀ (hγ:γ∈mU V b) (hb:b∈V),MapsTo γ univ (closure V):=by
 intro mU hγ hb
 intro t _
 by_cases h0:t = ⊥
 ·exact h0 ▸ frontier_subset_closure hγ.2.1
 by_cases h1:t = ⊤
 ·exact h1 ▸ hγ.2.2.1.symm ▸ subset_closure hb
 exact subset_closure (hγ.2.2.2 ⟨lt_of_le_of_ne bot_le (Ne.symm h0),
  lt_of_le_of_ne le_top h1⟩)
end J
section J
open Metric
open scoped ENNReal ComplexConjugate
set_option maxHeartbeats 480000 in
lemma aaX (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let mU (V:Set Sphere) (b:Sphere):Set C(unitInterval,Sphere):=
  {α | Injective α∧α ⊥ ∈ frontier V∧α ⊤ = b ∧
   MapsTo α (Ioo ⊥ ⊤) V}
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) (F:C(Sphere,ℂ)) (hF:EqOn F (kp K b)
   (closure (((↑):ℂ->Sphere) '' ag K))) {γ:C(unitInterval,Sphere)} (hγ:γ∈mU (((↑):ℂ->Sphere) '' ag K) b),F.comp γ∈bH:=by
 intro ag mU m4 n2 kp bH hb F hF γ hγ
 have PL: ∀ (K:ℂ ≃ₜ ℂ) (b:Sphere),kp K b b=0:=@PL
 have acW: ∀ {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ < 1),‖m4 a z‖ < 1:=@acW
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 have zc: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K),InjOn (kp K b) (closure (((↑):ℂ->Sphere) '' ag K)):=@zc
 have PK: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) {x:Sphere} (hx:x∈frontier (((↑):ℂ->Sphere) '' ag K)),‖kp K b x‖ = 1:=@PK
 have OU: ∀ {V:Set Sphere} {b:Sphere} {γ:C(unitInterval,Sphere)} (hγ:γ∈mU V b) (hb:b∈V),MapsTo γ univ (closure V):=@OU
 have hcl:=OU hγ hb
 have he (t:unitInterval):(F.comp γ) t=kp K b (γ t):=
  hF (hcl (mem_univ t))
 refine ⟨fun s t h=>hγ.1 ?_,?_,?_,?_⟩
 ·exact zc K hb (hcl (mem_univ s))
   (hcl (mem_univ t)) ((he s).symm.trans (h.trans (he t)))
 ·rw [he]
  exact PK K hb hγ.2.1
 ·rw [he]
  change kp K b (γ ⊤)=0
  rw [hγ.2.2.1,PL]
 ·intro t ht
  rw [he]
  exact acW (tJ K hb)
   (tJ K (hγ.2.2.2 ht))
end J
section J
open Metric
open scoped ENNReal ComplexConjugate
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
set_option maxHeartbeats 480000 in
lemma aty :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere},
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let mU (V:Set Sphere) (b:Sphere):Set C(unitInterval,Sphere):=
  {α | Injective α∧α ⊥ ∈ frontier V∧α ⊤ = b ∧
   MapsTo α (Ioo ⊥ ⊤) V}
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 let BS [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] (η:ProbabilityMeasure C(unitInterval,Sphere)) (F:C(Sphere,ℂ)) :
   ProbabilityMeasure C(unitInterval,ℂ):=η.map F.continuous_postcomp.measurable.aemeasurable
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) (F:C(Sphere,ℂ)) (hF:EqOn F (kp K b)
   (closure (((↑):ℂ->Sphere) '' ag K))) (η:ProbabilityMeasure C(unitInterval,Sphere)) (hη: ∀ᵐ γ ∂(η:Measure C(unitInterval,Sphere)),
   γ∈mU (((↑):ℂ->Sphere) '' ag K) b) {x:Sphere} (hx:x∈closure (((↑):ℂ->Sphere) '' ag K)),cp (BS η F) (kp K b x) =
   cp η x:=by
 intro gMet gMpath gPath K b
 intro ag cp mU m4 n2 kp BS hb F hF η hη x hx
 have zc: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K),InjOn (kp K b) (closure (((↑):ℂ->Sphere) '' ag K)):=@zc
 have OU: ∀ {V:Set Sphere} {b:Sphere} {γ:C(unitInterval,Sphere)} (hγ:γ∈mU V b) (hb:b∈V),MapsTo γ univ (closure V):=@OU
 unfold cp BS;rw [ProbabilityMeasure.map_apply' η
  F.continuous_postcomp.measurable.aemeasurable (pv _).measurableSet]
 apply measure_congr
 filter_upwards [hη] with γ hγ
 apply propext
 change (∃ t,F (γ t)=kp K b x) ↔ ∃ t,γ t=x
 constructor
 ·rintro ⟨t,ht⟩
  have hcl:=OU hγ hb (mem_univ t)
  exact ⟨t,zc K hb hcl hx ((hF hcl).symm.trans ht)⟩
 ·rintro ⟨t,rfl⟩
  exact ⟨t,hF (OU hγ hb (mem_univ t))⟩
end J
section J
open al
open scoped ENNReal
lemma alX :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 InjOn bS {z:ℂ | ‖z‖ = 1}:=by
 intro bS
 intro z hz w hw h
 apply Complex.ext_norm_arg (hz.trans hw.symm)
 apply Complex.arg_coe_angle_eq_iff.mp
 exact (AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).injective h
set_option maxHeartbeats 480000 in
lemma ayT :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (η:ProbabilityMeasure C(unitInterval,ℂ)) (hη: ∀ᵐ γ ∂(η:Measure C(unitInterval,ℂ)),‖γ 0‖ = 1),
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cp {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] (μ:ProbabilityMeasure C(unitInterval,X)) (x:X):ℝ≥0∞:=
  (μ:Measure C(unitInterval,X)) {γ | ∃ t:unitInterval,γ t=x}
 let EK (η:ProbabilityMeasure C(unitInterval,ℂ)):ProbabilityMeasure UnitAddCircle:=
  η.map (f:=fun γ:C(unitInterval,ℂ)=>bS (γ 0)) (Iz.comp (continuous_eval_const 0).measurable).aemeasurable
 ∀ (cv: ∀ z:ℂ,‖z‖ = 1->cp η z=0),NullSingletonClass (EK η:Measure UnitAddCircle):=by
 intro gMpath gPath η hη
 intro bS cp EK cv
 have Xj:Measurable (fun γ:C(unitInterval,ℂ)=>bS (γ 0)):=@Xj
 have alX:InjOn bS {z:ℂ | ‖z‖ = 1}:=@alX
 constructor
 intro θ
 unfold EK;rw [ProbabilityMeasure.map_apply' η
  Xj.aemeasurable (measurableSet_singleton θ)]
 by_cases hz: ∃ z:ℂ,‖z‖ = 1∧bS z=θ
 ·obtain ⟨z,hz,hθ⟩:=hz
  apply le_antisymm ?_ bot_le
  calc
   (η:Measure C(unitInterval,ℂ))
     ((fun γ=>bS (γ 0)) ⁻¹' {θ})≤cp η z:=by
    apply measure_mono_ae
    filter_upwards [hη] with γ hγ he
    exact ⟨0,alX hγ hz (he.trans hθ.symm)⟩
   _=0:=cv z hz
 ·apply measure_mono_null (t:={γ:C(unitInterval,ℂ) | ¬ ‖γ 0‖ = 1})
  ·intro γ he hγ
   exact hz ⟨γ 0,hγ,he⟩
  ·exact ae_iff.mp hη
lemma ayX {γ:C(unitInterval,ℂ)} :
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 ∀ (hγ:γ∈bH) (t:unitInterval),‖γ t‖ ≤ 1:=by
 intro bH hγ t
 by_cases h0:t=0
 ·simpa only [h0,hγ.2.1] using (le_refl (1:ℝ))
 by_cases h1:t=1
 ·simp only [h1,hγ.2.2.1,norm_zero,zero_le_one]
 exact (hγ.2.2.2 t ⟨lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm h0),
  lt_of_le_of_ne (unitInterval.le_one t) h1⟩).le
end J
section J
open Metric al
lemma abQ
  (K:Set C(unitInterval,ℂ)) (hK:IsCompact K)
  (bg: ∀ γ∈K,γ 1=0) {r:ℝ} (hr:0<r) :
  ∃ c:unitInterval,0<c∧c<1 ∧
   ∀ γ∈K,∀ t,c≤t -> ‖γ t‖ < r:=by
 let:CompactSpace K:=isCompact_iff_compactSpace.mp hK
 let E:K × unitInterval->ℂ:=fun p=>p.1.val p.2
 have hE:Continuous E:=continuous_eval.comp
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
 obtain ⟨δ,hδ,eY⟩:=Metric.uniformContinuous_iff.mp
  (CompactSpace.uniformContinuous_of_continuous hE) r hr
 let d:=min δ 1
 have hd:0<d:=lt_min hδ zero_lt_one
 have hd1:d≤1:=min_le_right _ _
 let c:unitInterval:=⟨1 - d/2,by constructor <;> linarith⟩
 have hc0:(0:unitInterval)<c:=by
  change (0:ℝ)<1 - d/2
  linarith
 have hc1:c<1:=by
  change 1 - d/2<(1:ℝ)
  linarith
 refine ⟨c,hc0,hc1,?_⟩
 intro γ hγ t ht
 have htd:dist t (1:unitInterval)<δ:=by
  rw [Subtype.dist_eq,Real.dist_eq]
  change |(t:ℝ) - 1| < δ
  rw [abs_of_nonpos (sub_nonpos.mpr t.property.2)]
  have hct:1 - d/2≤(t:ℝ):=ht
  have agt:d≤δ:=min_le_left _ _
  change -((t:ℝ) - 1)<δ
  linarith
 have hp:dist ((⟨γ,hγ⟩:K),t) ((⟨γ,hγ⟩:K),(1:unitInterval))<δ:=by
  simpa only [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] using htd
 simpa only [E,bg γ hγ,dist_zero_right] using eY hp
set_option maxHeartbeats 480000 in
lemma avz (K:Set C(unitInterval,ℂ)) (hK:IsCompact K) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 ∀ (hKS:K⊆bH) {r:ℝ} (hr:0<r),∃ (c:unitInterval) (hc:c < ⊤) (M:ℝ),
   0<c ∧
   (∀ γ∈K,∀ t,r ≤ ‖γ t‖ -> t<c) ∧
   ∀ γ:K,∀ t:unitInterval,
    |jr (nW nr γ.val
     (hKS γ.property).1 (hKS γ.property).2.2.1 c hc) t| ≤ M:=by
 intro bS gu jr nW bH nr hKS r hr
 obtain ⟨c,hc0,hc1,cI⟩:=abQ K hK
  (fun γ hγ=>(hKS hγ).2.2.1) hr
 have hc:c < ⊤:=hc1
 obtain ⟨M,hM⟩:=avC K hK 0
  (fun γ hγ=>(hKS hγ).1) (fun γ hγ=>(hKS hγ).2.2.1)
  nr c hc
 refine ⟨c,hc,M,hc0,?_,hM⟩
 intro γ hγ t ht
 by_contra! hct
 exact (not_lt_of_ge ht) (cI γ hγ t hct)
end J
section J
open al
set_option maxHeartbeats 480000 in
lemma QN (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let oc (γ:C(unitInterval,UnitAddCircle)):ℝ:=
  jr γ 1 - jr γ 0
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 ∀ (t:gM),k2 γ hi he t=gu (bS (γ 0)) +
   oc (nW nr γ hi he t.val t.property):=by
 intro bS gu jr oc nW nr gM k2 t
 have h0:jr (nW nr γ hi he t.val t.property) 0 =
   gu (bS (γ 0)):=by
  unfold jr;rw [(AddCircle.isCoveringMap_coe (1:ℝ)).liftPath_zero]
  simp only [nW,ContinuousMap.coe_mk,zero_mul,nr]
 unfold k2 oc
 rw [h0]
 ring
lemma Qq (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 Continuous (k2 γ hi he):=by
 intro bS gu jr nW nr gM k2
 let A:gM->C(unitInterval,UnitAddCircle):=fun t =>
  nW nr γ hi he t.val t.property
 have hA:Continuous A:=by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply nr.continuous.comp
  apply Continuous.subtype_mk
  exact γ.continuous.comp (continuous_snd.mul (continuous_subtype_val.comp continuous_fst))
 have hc:=(continuous_const (y:=gu (bS (γ 0)))).add
  (KA.comp hA)
 exact hc.congr (fun t=>(QN γ hi he t).symm)
set_option maxHeartbeats 480000 in
lemma Fi (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 ∀ (t:gM),(k2 γ hi he t:UnitAddCircle)=bS (γ t.val):=by
 intro bS gu jr nW nr gM k2 t
 have Ef: ∀ (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval),(jr γ t:UnitAddCircle)=γ t:=@Ef
 simpa only [k2,nW,nr,ContinuousMap.coe_mk,one_mul] using
  Ef (nW nr γ hi he t.val t.property) 1
lemma ac2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 ∀ (c:gM) (u:unitInterval),k2 γ hi he ⟨u*c.val,(unitInterval.mul_le_right.trans_lt c.property)⟩ =
   jr (nW nr γ hi he c.val c.property) u:=by
 intro bS gu jr nW nr gM k2 c u
 let Ki (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval) :
   C(unitInterval,UnitAddCircle):=
  γ.comp ⟨fun s=> s*t,continuous_id.mul continuous_const⟩
 let A:=nW nr γ hi he c.val c.property
 let oc (γ:C(unitInterval,UnitAddCircle)):ℝ:=
  jr γ 1 - jr γ 0
 have abj: ∀ (γ:C(unitInterval,UnitAddCircle)) (t:unitInterval),oc (Ki γ t)=jr γ t - jr γ 0:=@abj
 have QN: ∀ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) (t:gM),k2 γ hi he t=gu (bS (γ 0))+oc (nW nr γ hi he t.val t.property):=@QN
 have hp:nW nr γ hi he (u*c.val)
   (unitInterval.mul_le_right.trans_lt c.property)=Ki A u:=by
  ext s
  change bS (γ (s*(u*c.val)))=bS (γ ((s*u)*c.val))
  rw [mul_assoc]
 rw [QN,hp,abj]
 have h0:jr A 0=gu (bS (γ 0)):=by
  unfold jr;rw [(AddCircle.isCoveringMap_coe (1:ℝ)).liftPath_zero]
  simp only [A,nW,nr,ContinuousMap.coe_mk,zero_mul]
 rw [h0]
 ring
 all_goals assumption
lemma tZ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let gM:={t:unitInterval // t < ⊤}
 ∀ (t:gM),γ t.val≠0:=by
 intro gM t
 intro h
 have ht:=hi (h.trans he.symm)
 exact (ne_of_lt t.property) ht
lemma Qr (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let gM:={t:unitInterval // t < ⊤}
 let mB (γ:C(unitInterval,ℂ)) (t:gM):ℝ:=-Real.log ‖γ t.val‖
 Continuous (mB γ):=by
 intro gM mB
 exact ((γ.continuous.comp continuous_subtype_val).norm.log
  (fun t=>norm_ne_zero_iff.mpr (tZ γ hi he t))).neg
set_option maxHeartbeats 480000 in
lemma ayQ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 let mB (γ:C(unitInterval,ℂ)) (t:gM):ℝ:=-Real.log ‖γ t.val‖
 let zx (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
   C(gM,ℝ × ℝ):=
  ⟨fun t=>(k2 γ hi he t,mB γ t),
   (Qq γ hi he).prodMk (Qr γ hi he)⟩
 Injective (zx γ hi he):=by
 intro bS gu jr nW nr gM k2 mB zx
 have tZ: ∀ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) (t:gM),γ t.val≠0:=@tZ
 intro s t h
 apply Subtype.ext
 apply hi
 apply Complex.ext_norm_arg
 ·have hd:Real.log ‖γ s.val‖ = Real.log ‖γ t.val‖:=
   neg_injective (congrArg Prod.snd h)
  have mG:=congrArg Real.exp hd
  simpa only [Real.exp_log (norm_pos_iff.mpr (tZ γ hi he s)),
   Real.exp_log (norm_pos_iff.mpr (tZ γ hi he t))] using mG
 ·apply Complex.arg_coe_angle_eq_iff.mp
  apply (AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).injective
  exact (Fi γ hi he s).symm.trans
   ((congrArg (fun x:ℝ=>(x:UnitAddCircle)) (congrArg Prod.fst h)).trans
    (Fi γ hi he t))
lemma avy (K:Set C(unitInterval,ℂ)) (hK:IsCompact K) :
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 let gM:={t:unitInterval // t < ⊤}
 let mB (γ:C(unitInterval,ℂ)) (t:gM):ℝ:=-Real.log ‖γ t.val‖
 ∀ (hKS:K⊆bH) (Y:ℝ),∃ c:unitInterval,0<c∧c<1 ∧
   ∀ γ∈K,∀ t:gM,c≤t.val->Y< mB γ t:=by
 intro bH gM mB hKS Y
 obtain ⟨c,hc0,hc1,cI⟩:=abQ K hK
  (fun γ hγ=>(hKS hγ).2.2.1) (Real.exp_pos (-Y))
 refine ⟨c,hc0,hc1,fun γ hγ t ht => ?_⟩
 have hp:0 < ‖γ t.val‖:=norm_pos_iff.mpr
  (tZ γ (hKS hγ).1 (hKS hγ).2.2.1 t)
 have hh:Real.log ‖γ t.val‖ < -Y:=(Real.log_lt_iff_lt_exp hp).mpr (cI γ hγ t.val ht)
 change Y < -Real.log ‖γ t.val‖
 linarith
set_option maxHeartbeats 480000 in
lemma abP (K:Set C(unitInterval,ℂ)) (hK:IsCompact K) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 let mB (γ:C(unitInterval,ℂ)) (t:gM):ℝ:=-Real.log ‖γ t.val‖
 ∀ (hKS:K⊆bH) (Y:ℝ),∃ M:ℝ,∀ γ:K,∀ t:gM,mB γ.val t≤Y →
   |k2 γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 t| ≤ M:=by
 intro bS gu jr nW bH nr gM k2 mB hKS Y
 have avz: ∀ (K:Set C(unitInterval,ℂ)) (hK:IsCompact K) (hKS:K⊆bH) {r:ℝ} (hr:0<r),∃ (c:unitInterval) (hc:c < ⊤) (M:ℝ),0<c∧(∀ γ∈K,∀ t,r ≤ ‖γ t‖ -> t<c) ∧ ∀ γ:K,∀ t:unitInterval,|jr (nW nr γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 c hc) t| ≤ M:=@avz
 have ac2: ∀ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) (c:gM) (u:unitInterval),k2 γ hi he ⟨u*c.val,(unitInterval.mul_le_right.trans_lt c.property)⟩=jr (nW nr γ hi he c.val c.property) u:=@ac2
 have tZ: ∀ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) (t:gM),γ t.val≠0:=@tZ
 obtain ⟨c,hc,M,hc0,Hf,hM⟩:=
  avz K hK hKS (Real.exp_pos (-Y))
 refine ⟨M,fun γ t ht => ?_⟩
 have hp:0 < ‖γ.val t.val‖:=norm_pos_iff.mpr
  (tZ γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 t)
 have bu:Real.exp (-Y) ≤ ‖γ.val t.val‖:=by
  apply (Real.le_log_iff_exp_le hp).mp
  change -Real.log ‖γ.val t.val‖ ≤ Y at ht
  linarith
 have htc:=Hf γ.val γ.property t.val bu
 have hcp:(0:ℝ)<c:=hc0
 let u:unitInterval:=⟨(t.val:ℝ)/(c:ℝ),
  div_nonneg t.val.property.1 hcp.le,(div_le_one hcp).mpr htc.le⟩
 have hut:u*c=t.val:=by
  apply Subtype.ext
  exact div_mul_cancel₀ _ hcp.ne'
 have he:(⟨u*c,unitInterval.mul_le_right.trans_lt hc⟩:gM)=t:=
  Subtype.ext hut
 have ha:=ac2 γ.val (hKS γ.property).1
  (hKS γ.property).2.2.1 (⟨c,hc⟩:gM) u
 have hat:k2 γ.val (hKS γ.property).1 (hKS γ.property).2.2.1 t =
   jr (nW nr γ.val
    (hKS γ.property).1 (hKS γ.property).2.2.1 c hc) u:=by
  simpa only [he] using ha
 exact (congrArg abs hat).symm ▸ hM γ u
lemma ayP {γ:C(unitInterval,ℂ)} :
 let bH:Set C(unitInterval,ℂ):=
  {γ | Injective γ ∧ ‖γ 0‖ = 1∧γ 1=0 ∧
   ∀ t∈Ioo (0:unitInterval) 1,‖γ t‖ < 1}
 let gM:={t:unitInterval // t < ⊤}
 let mB (γ:C(unitInterval,ℂ)) (t:gM):ℝ:=-Real.log ‖γ t.val‖
 ∀ (hγ:γ∈bH) (t:gM),0≤ mB γ t:=by
 intro bH gM mB hγ t
 have hp:0 < ‖γ t.val‖:=norm_pos_iff.mpr (tZ γ hγ.1 hγ.2.2.1 t)
 have hle:=(Real.log_le_iff_le_exp hp).mpr
  (show ‖γ t.val‖ ≤ Real.exp 0 by simpa only [Real.exp_zero] using ayX hγ t.val)
 exact neg_nonneg.mpr hle
set_option maxHeartbeats 480000 in
lemma ayS (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 let mB (γ:C(unitInterval,ℂ)) (t:gM):ℝ:=-Real.log ‖γ t.val‖
 ∀ (s t:gM) (Sx:(k2 γ hi he s:UnitAddCircle)=k2 γ hi he t) (aNV:mB γ s=mB γ t),s=t:=by
 intro bS gu jr nW nr gM k2 mB s t Sx aNV
 have tZ: ∀ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) (t:gM),γ t.val≠0:=@tZ
 apply Subtype.ext
 apply hi
 apply Complex.ext_norm_arg
 ·have hd:Real.log ‖γ s.val‖ = Real.log ‖γ t.val‖:=neg_injective aNV
  have mG:=congrArg Real.exp hd
  simpa only [Real.exp_log (norm_pos_iff.mpr (tZ γ hi he s)),
   Real.exp_log (norm_pos_iff.mpr (tZ γ hi he t))] using mG
 ·apply Complex.arg_coe_angle_eq_iff.mp
  apply (AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).injective
  exact (Fi γ hi he s).symm.trans
   (Sx.trans (Fi γ hi he t))
lemma bid (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) (k l:ℤ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 let mB (γ:C(unitInterval,ℂ)) (t:gM):ℝ:=-Real.log ‖γ t.val‖
 let yJ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (k:ℤ):C(gM,ℝ × ℝ):=
  ⟨fun t=>(k2 γ hi he t+(k:ℝ),mB γ t),
   ((Qq γ hi he).add continuous_const).prodMk
    (Qr γ hi he)⟩
 ∀ (s t:gM),yJ γ hi he k s=yJ γ hi he l t ↔ k=l∧s=t:=by
 intro bS gu jr nW nr gM k2 mB yJ s t
 constructor
 ·intro h
  have ha:k2 γ hi he s+(k:ℝ)=k2 γ hi he t+(l:ℝ):=
   congrArg Prod.fst h
  have hd:mB γ s=mB γ t:=congrArg Prod.snd h
  have hk:((k:ℝ):UnitAddCircle)=0:=
   (ll 1 (k:ℝ) 0).mpr ⟨k,by simp⟩
  have hl:((l:ℝ):UnitAddCircle)=0:=
   (ll 1 (l:ℝ) 0).mpr ⟨l,by simp⟩
  have hs:s=t:=ayS γ hi he s t (by
   have hc:=congrArg (fun x:ℝ=>(x:UnitAddCircle)) ha
   simpa only [AddCircle.coe_add,hk,hl,add_zero] using hc) hd
  subst t
  exact ⟨Int.cast_injective (add_left_cancel ha),rfl⟩
 ·rintro ⟨rfl,rfl⟩
  rfl
end J
lemma uh {z:ℂ} (hz:0≤z.im):z+Complex.I≠0:=by
 intro h
 have hi:=congrArg Complex.im h
 simp only [Complex.add_im,Complex.I_im,Complex.zero_im] at hi
 linarith
lemma LD (z:ℂ) :
  Complex.normSq (z+Complex.I) - Complex.normSq (z - Complex.I)=4*z.im:=by
 simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,
  Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
 ring
lemma vu {z:ℂ} (hz:0≤z.im) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 ‖bJ z‖ ≤ 1:=by
 intro bJ
 have hn:=LD z
 simp only [← Complex.sq_norm] at hn
 have hb: ‖z - Complex.I‖ ≤ ‖z+Complex.I‖:=by
  nlinarith [norm_nonneg (z - Complex.I),norm_nonneg (z+Complex.I)]
 unfold bJ;rw [norm_div]
 exact (div_le_one (norm_pos_iff.mpr (uh hz))).mpr hb
lemma af4 {z:ℂ} (hz:0<z.im) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 ‖bJ z‖ < 1:=by
 intro bJ
 have hn:=LD z
 simp only [← Complex.sq_norm] at hn
 have hb: ‖z - Complex.I‖ < ‖z+Complex.I‖:=by
  nlinarith [norm_nonneg (z - Complex.I),norm_nonneg (z+Complex.I)]
 unfold bJ;rw [norm_div]
 exact (div_lt_one (norm_pos_iff.mpr (uh hz.le))).mpr hb
lemma af3 {z:ℂ} (hz:z.im=0) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 ‖bJ z‖ = 1:=by
 intro bJ
 have hn:=LD z
 simp only [← Complex.sq_norm,hz,mul_zero] at hn
 have hb: ‖z - Complex.I‖ = ‖z+Complex.I‖:=by
  nlinarith [norm_nonneg (z - Complex.I),norm_nonneg (z+Complex.I)]
 unfold bJ;rw [norm_div,hb,
  div_self (norm_ne_zero_iff.mpr (uh hz.ge))]
lemma xl :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 ContinuousOn bJ {z:ℂ | 0≤z.im}:=by
 intro bJ
 exact (continuous_id.sub continuous_const).continuousOn.div
  (continuous_id.add continuous_const).continuousOn (fun _ h=>uh h)
lemma CI :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 InjOn bJ {z:ℂ | 0≤z.im}:=by
 intro bJ
 intro z hz w hw he
 have hc:=(div_eq_div_iff (uh hz)
  (uh hw)).mp he
 have h:(z - w)*(2*Complex.I)=0:=by
  calc
   _=(z - Complex.I)*(w+Complex.I) - (w - Complex.I)*(z+Complex.I):=by ring
   _=0:=sub_eq_zero.mpr hc
 exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (by simp))
lemma af5 {z:ℂ} (hz:0≤z.im) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 bJ z - 1=(-2*Complex.I)/(z+Complex.I):=by
 intro bJ
 unfold bJ
 field_simp [uh hz]
 ring
lemma z4 {z:ℂ} (hz:0≤z.im) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 bJ z≠1:=by
 intro bJ
 have af5: ∀ {z:ℂ} (hz:0≤z.im),bJ z - 1=(-2*Complex.I)/(z+Complex.I):=@af5
 intro h
 have he:=af5 hz
 rw [h,sub_self,eq_comm,div_eq_zero_iff] at he
 rcases he with he | he
 ·simp at he
 ·exact uh hz he
lemma aMi {z:ℂ} (hz:0≤z.im) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 dist (bJ z) 1≤2/(z.im+1):=by
 intro bJ
 have af5: ∀ {z:ℂ} (hz:0≤z.im),bJ z - 1=(-2*Complex.I)/(z+Complex.I):=@af5
 rw [dist_eq_norm,af5 hz,norm_div,norm_mul]
 have hd:z.im+1 ≤ ‖z+Complex.I‖:=by
  simpa only [Complex.add_im,Complex.I_im] using Complex.im_le_norm (z+Complex.I)
 have hp:0<z.im+1:=by linarith
 simpa using div_le_div_of_nonneg_left (by norm_num:(0:ℝ)≤2) hp hd
section J
open Metric al
lemma yH {z:ℂ} (hz: ‖z‖ = 1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 eR (bS z)=z:=by
 intro bS eR
 change (Circle.exp (Complex.arg z*((2*Real.pi)⁻¹*1) *
  ((1:ℝ)⁻¹*(2*Real.pi))):ℂ)=z
 have he:Complex.arg z*((2*Real.pi)⁻¹*1) *
   ((1:ℝ)⁻¹*(2*Real.pi))=Complex.arg z:=by
  field_simp
 rw [he]
 exact congrArg ((↑):Circle->ℂ)
  (Circle.exp_arg ⟨z,mem_sphere_zero_iff_norm.mpr hz⟩)
lemma IK (θ:UnitAddCircle) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 bS (eR θ)=θ:=by
 intro bS eR
 apply Jp
 exact yH (Circle.norm_coe _)
end J
section J
open Metric al
open scoped ComplexConjugate
lemma awZ (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let sD (K:ℂ ≃ₜ ℂ) (b:Sphere) (θ:UnitAddCircle):Sphere:=
  ((K (m4 (-n2 K b) (eR θ)):ℂ):Sphere)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K),Continuous (sD K b):=by
 intro ag m4 eR n2 sD hb
 have acp: ∀ {a:ℂ} (ha: ‖a‖ < 1),ContinuousOn (m4 a) (closedBall (0:ℂ) 1):=@acp
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 have ha: ‖-n2 K b‖ < 1:=by
  simpa only [norm_neg] using tJ K hb
 apply OnePoint.continuous_coe.comp
 apply K.continuous.comp
 apply (acp ha).comp_continuous
  (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous)
 intro θ
 exact mem_closedBall_zero_iff.mpr (Circle.norm_coe _).le
lemma J9 (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let sD (K:ℂ ≃ₜ ℂ) (b:Sphere) (θ:UnitAddCircle):Sphere:=
  ((K (m4 (-n2 K b) (eR θ)):ℂ):Sphere)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) (θ:UnitAddCircle),sD K b θ∈frontier (((↑):ℂ->Sphere) '' ag K):=by
 intro ag m4 eR n2 sD hb θ
 have l8: ∀ (H:ℂ ≃ₜ ℂ),frontier (ag H)=H '' Metric.sphere (0:ℂ) 1:=@l8
 have qQ: ∀ (H:ℂ ≃ₜ ℂ),frontier (((↑):ℂ->Sphere) '' ag H)=((↑):ℂ->Sphere) '' frontier (ag H):=@qQ
 have acU: ∀ {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ = 1),‖m4 a z‖ = 1:=@acU
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 rw [qQ,l8]
 refine ⟨_,⟨_,?_,rfl⟩,rfl⟩
 apply mem_sphere_zero_iff_norm.mpr
 apply acU
 ·simpa only [norm_neg] using tJ K hb
 ·exact Circle.norm_coe _
lemma Ka (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 let sD (K:ℂ ≃ₜ ℂ) (b:Sphere) (θ:UnitAddCircle):Sphere:=
  ((K (m4 (-n2 K b) (eR θ)):ℂ):Sphere)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) (θ:UnitAddCircle),kp K b (sD K b θ)=eR θ:=by
 intro ag m4 eR n2 kp sD hb θ
 have QL: ∀ {a z:ℂ} (ha: ‖a‖ < 1) (hz: ‖z‖ ≤ 1),m4 (-a) (m4 a z)=z:=@QL
 have tJ: ∀ (K:ℂ ≃ₜ ℂ) {x:Sphere} (hx:x∈((↑):ℂ->Sphere) '' ag K),‖n2 K x‖ < 1:=@tJ
 change m4 (n2 K b)
  (K.symm (K (m4 (-n2 K b) (eR θ))))=_
 rw [K.symm_apply_apply]
 have h:=QL
  (a:=-n2 K b) (z:=eR θ)
  (by simpa only [norm_neg] using tJ K hb)
  (Circle.norm_coe _).le
 simpa only [neg_neg] using h
set_option maxHeartbeats 480000 in
lemma atB (K:ℂ ≃ₜ ℂ) {b:Sphere} :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let m4 (a z:ℂ):ℂ:=(z - a)/(1 - conj a*z)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let n2 (K:ℂ ≃ₜ ℂ) (x:Sphere):ℂ:=K.symm (finiteCoord x)
 let kp (K:ℂ ≃ₜ ℂ) (b x:Sphere):ℂ:=
  m4 (n2 K b) (n2 K x)
 let sD (K:ℂ ≃ₜ ℂ) (b:Sphere) (θ:UnitAddCircle):Sphere:=
  ((K (m4 (-n2 K b) (eR θ)):ℂ):Sphere)
 ∀ (hb:b∈((↑):ℂ->Sphere) '' ag K) {x:Sphere} (hx:x∈frontier (((↑):ℂ->Sphere) '' ag K)),sD K b (bS (kp K b x))=x:=by
 intro bS ag m4 eR n2 kp sD hb x hx
 have PK: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) {x:Sphere} (hx:x∈frontier (((↑):ℂ->Sphere) '' ag K)),‖kp K b x‖ = 1:=@PK
 have yH: ∀ {z:ℂ} (hz: ‖z‖ = 1),eR (bS z)=z:=@yH
 have Ka: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) (θ:UnitAddCircle),kp K b (sD K b θ)=eR θ:=@Ka
 have zc: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K),InjOn (kp K b) (closure (((↑):ℂ->Sphere) '' ag K)):=@zc
 have J9: ∀ (K:ℂ ≃ₜ ℂ) {b:Sphere} (hb:b∈((↑):ℂ->Sphere) '' ag K) (θ:UnitAddCircle),sD K b θ∈frontier (((↑):ℂ->Sphere) '' ag K):=@J9
 apply zc K hb
  (frontier_subset_closure (J9 K hb _))
  (frontier_subset_closure hx)
 rw [Ka K hb,
  yH (PK K hb hx)]
end J
lemma EU {a:ℂ} (p:Path a a) (θ:UnitAddCircle) :
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let rz {a:ℂ} (p:Path a a):C(UnitAddCircle,ℂ):=
  ⟨AddCircle.liftIco 1 0 p.extend,
   AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩
 rz p θ=p ⟨cP θ,
   (js θ).1,(js θ).2.le⟩:=by
 intro cP rz
 exact p.extend_apply ⟨(js θ).1,(js θ).2.le⟩
lemma auc {a:ℂ} (p:Path a a) (hp: ∀ s t:unitInterval,s<1->t<1->p s=p t-> s=t) :
 let rz {a:ℂ} (p:Path a a):C(UnitAddCircle,ℂ):=
  ⟨AddCircle.liftIco 1 0 p.extend,
   AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩
 Injective (rz p):=by
 intro rz
 intro θ φ h
 rw [EU,EU] at h
 have he:=hp _ _ (js θ).2 (js φ).2 h
 apply O5
 exact congrArg (fun t:unitInterval=>(t:ℝ)) he
lemma abi {a:ℂ} (p:Path a a) :
 let rz {a:ℂ} (p:Path a a):C(UnitAddCircle,ℂ):=
  ⟨AddCircle.liftIco 1 0 p.extend,
   AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩
 range (rz p)=range p:=by
 intro rz
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 apply Subset.antisymm
 ·rintro _ ⟨θ,rfl⟩
  rw [EU]
  exact mem_range_self _
 ·rintro _ ⟨t,rfl⟩
  by_cases ht:t<1
  ·refine ⟨((t:ℝ):UnitAddCircle),?_⟩
   rw [EU]
   congr 1
   apply Subtype.ext
   change cP ((t:ℝ):UnitAddCircle)=(t:ℝ)
   exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
    (show (t:ℝ)∈Ico (0:ℝ) (0+1) from ⟨t.property.1,by simpa using ht⟩))
  ·have ht1:t=1:=le_antisymm le_top (not_lt.mp ht)
   refine ⟨0,?_⟩
   rw [ht1,p.target,EU]
   have hc:cP (0:UnitAddCircle)=0:=by
    exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
     (show (0:ℝ)∈Ico (0:ℝ) (0+1) by constructor <;> norm_num))
   have he:(⟨cP (0:UnitAddCircle),
     (js 0).1,(js 0).2.le⟩:unitInterval)=0:=
    Subtype.ext hc
   rw [he,p.source]
lemma aFl :
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let rz {a:ℂ} (p:Path a a):C(UnitAddCircle,ℂ):=
  ⟨AddCircle.liftIco 1 0 p.extend,
   AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩
 ∀ (ai:aG) {a:ℂ} (p:Path a a) (hp: ∀ s t:unitInterval,s<1->t<1->p s=p t-> s=t),∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,
   H z=rz p ((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm z):=by
 intro aG rz ai a p hp
 exact ai _ ((rz p).continuous.comp
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm.continuous)
  ((auc p hp).comp
   (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm.injective)
lemma biK {a b:ℂ} (p:Path a b) (q:Path b a)
  (hp:Injective p) (hq:Injective q)
  (kx: ∀ s t:unitInterval,p s=q t->(s=1∧t=0)∨(s=0∧t=1)) :
  ∀ s t:unitInterval,s<1->t<1->(p.trans q) s=(p.trans q) t-> s=t:=by
 intro s t hs1 ht1 he
 have hs':(s:ℝ)<1:=hs1
 have ht':(t:ℝ)<1:=ht1
 rw [Path.trans_apply,Path.trans_apply] at he
 split_ifs at he with hs ht
 ·have h:=congrArg Subtype.val (hp he)
  apply Subtype.ext
  change 2*(s:ℝ)=2*(t:ℝ) at h
  linarith
 ·rcases kx _ _ he with ⟨ha,hb⟩ | ⟨ha,hb⟩
  ·have h:=congrArg Subtype.val hb
   change 2*(t:ℝ) - 1=0 at h
   linarith
  ·have h:=congrArg Subtype.val hb
   change 2*(t:ℝ) - 1=1 at h
   linarith
 ·rcases kx _ _ he.symm with ⟨ha,hb⟩ | ⟨ha,hb⟩
  ·have h:=congrArg Subtype.val hb
   change 2*(s:ℝ) - 1=0 at h
   linarith
  ·have h:=congrArg Subtype.val hb
   change 2*(s:ℝ) - 1=1 at h
   linarith
 ·have h:=congrArg Subtype.val (hq he)
  apply Subtype.ext
  change 2*(s:ℝ) - 1=2*(t:ℝ) - 1 at h
  linarith
section J
open al
lemma Es :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 eR 0=1:=by
 intro eR
 simp only [eR,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_zero,Circle.coe_one]
lemma J1 {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 0<cP (bS a):=by
 intro bS cP
 have js: ∀ (θ:UnitAddCircle),cP θ∈Ico (0:ℝ) 1:=@js
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 have yH: ∀ {z:ℂ} (hz: ‖z‖ = 1),eR (bS z)=z:=@yH
 have Es:eR 0=1:=@Es
 apply lt_of_le_of_ne (js _).1
 intro h
 apply ha1
 rw [← yH ha]
 have he:bS a=0:=by
  have hc:(cP (bS a):UnitAddCircle)=bS a:=
   AddCircle.coe_equivIco
  rw [← h] at hc
  exact hc.symm
 rw [he,Es]
lemma J2 {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) (t:unitInterval) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 cP (bS a)*(t:ℝ)∈Ico (0:ℝ) 1:=by
 intro bS cP
 have a0:=J1 ha ha1
 exact ⟨mul_nonneg a0.le t.property.1,
  (mul_le_of_le_one_right a0.le t.property.2).trans_lt (js _).2⟩
lemma xb (a:ℂ) (ha: ‖a‖ = 1) (t:unitInterval) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ‖ib a ha t‖ = 1:=by
 intro bS cP eR ib
 exact Circle.norm_coe _
set_option maxHeartbeats 480000 in
lemma aaH {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 Injective (ib a ha):=by
 intro bS cP eR ib
 have Jp:Injective eR:=@Jp
 have J1: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),0<cP (bS a):=@J1
 have J2: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) (t:unitInterval),cP (bS a)*(t:ℝ)∈Ico (0:ℝ) 1:=@J2
 intro s t he
 have hc:=Jp he
 have hs:cP (bS a)*(s:ℝ)∈Ico (0:ℝ) (0+1):=by
  simpa only [zero_add] using J2 ha ha1 s
 have ht:cP (bS a)*(t:ℝ)∈Ico (0:ℝ) (0+1):=by
  simpa only [zero_add] using J2 ha ha1 t
 have hst:=(AddCircle.coe_eq_coe_iff_of_mem_Ico hs ht).mp hc
 apply Subtype.ext
 exact mul_left_cancel₀ (ne_of_gt (J1 ha ha1)) hst
lemma ax2 {a:ℂ} (p:Path a 1) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (ha: ‖a‖ = 1) (ha1:a≠1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ∀ s t:unitInterval,p s=ib a ha t →
   (s=1∧t=0)∨(s=0∧t=1):=by
 intro bS cP eR ib
 have xb: ∀ (a:ℂ) (ha: ‖a‖ = 1) (t:unitInterval),‖ib a ha t‖ = 1:=@xb
 have aaH: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),Injective (ib a ha):=@aaH
 intro s t he
 have hi:=aaH ha ha1
 by_cases hs0:s=0
 ·right
  refine ⟨hs0,hi ?_⟩
  simpa only [hs0,p.source,(ib a ha).target] using he.symm
 by_cases hs1:s=1
 ·left
  refine ⟨hs1,hi ?_⟩
  simpa only [hs1,p.target,(ib a ha).source] using he.symm
 have hh:=hp s ⟨lt_of_le_of_ne bot_le (Ne.symm hs0),lt_of_le_of_ne le_top hs1⟩
 rw [he,xb] at hh
 exact (lt_irrefl _ hh).elim
 all_goals assumption
set_option maxHeartbeats 480000 in
lemma aew :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let aG:Prop:=
  ∀ γ:Circle->ℂ,Continuous γ->Injective γ →
   ∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H (z:ℂ)=γ z
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let rz {a:ℂ} (p:Path a a):C(UnitAddCircle,ℂ):=
  ⟨AddCircle.liftIco 1 0 p.extend,
   AddCircle.liftIco_zero_continuous (by simp) p.continuous_extend.continuousOn⟩
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 ∀ (ai:aG) {a:ℂ} (p:Path a 1) (hi:Injective p) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (ha: ‖a‖ = 1) (ha1:a≠1),∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,
   H z=rz (p.trans (ib a ha))
    ((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm z):=by
 intro bS aG cP eR rz ib ai a p hi hp ha ha1
 have aFl: ∀ (ai:aG) {a:ℂ} (p:Path a a) (hp: ∀ s t:unitInterval,s<1->t<1->p s=p t-> s=t),∃ H:ℂ ≃ₜ ℂ,∀ z:Circle,H z=rz p ((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).symm z):=@aFl
 have aaH: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),Injective (ib a ha):=@aaH
 have ax2: ∀ {a:ℂ} (p:Path a 1) (hp: ∀ t∈Ioo (0:unitInterval) 1,‖p t‖ < 1) (ha: ‖a‖ = 1) (ha1:a≠1),∀ s t:unitInterval,p s=ib a ha t->(s=1∧t=0)∨(s=0∧t=1):=@ax2
 apply aFl ai
 exact biK p (ib a ha) hi
  (aaH ha ha1) (ax2 p hp ha ha1)
lemma pQ (x:ℝ) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 ‖bJ x‖ = 1:=by
 intro bJ
 exact af3 (by simp)
lemma J8 (x:ℝ) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 bJ x≠1:=by
 intro bJ
 exact z4 (by simp)
lemma awY :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qz (x:ℝ):ℝ:=cP (bS (bJ x))
 Continuous qz:=by
 intro bS cP bJ qz
 have pQ: ∀ (x:ℝ),‖bJ x‖ = 1:=@pQ
 have tX: ∀ {z:ℂ} (hz:z≠0),ContinuousAt bS z:=@tX
 have xl:ContinuousOn bJ {z:ℂ | 0≤z.im}:=@xl
 have J8: ∀ (x:ℝ),bJ x≠1:=@J8
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 have yH: ∀ {z:ℂ} (hz: ‖z‖ = 1),eR (bS z)=z:=@yH
 have Es:eR 0=1:=@Es
 have hM:Continuous (fun x:ℝ=>bJ x):=
  xl.comp_continuous Complex.continuous_ofReal (by intro x;simp)
 apply continuous_iff_continuousAt.mpr
 intro x
 have hn:bJ (x:ℂ)≠0:=by
  intro he
  have hh:=pQ x
  rw [he,norm_zero] at hh
  exact zero_ne_one hh
 have hzero:bS (bJ x)≠(0:ℝ):=by
  intro he
  apply J8 x
  rw [← yH (pQ x),he,
   AddCircle.coe_zero,Es]
 exact continuous_subtype_val.continuousAt.comp
  ((AddCircle.continuousAt_equivIco (1:ℝ) 0 hzero).comp
   (f:=fun y:ℝ=>bS (bJ y))
   ((tX hn).comp (f:=fun y:ℝ=>bJ y) hM.continuousAt))
lemma att :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qz (x:ℝ):ℝ:=cP (bS (bJ x))
 Injective qz:=by
 intro bS cP bJ qz
 intro x y he
 have ha:=alX (pQ x)
  (pQ y) (O5 he)
 exact Complex.ofReal_injective (CI (by simp) (by simp) ha)
lemma atv :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qz (x:ℝ):ℝ:=cP (bS (bJ x))
 qz 0=1/2:=by
 intro bS cP bJ qz
 have DS: ∀ (z:ℂ),bS z=(Complex.arg z/(2*Real.pi):ℝ):=@DS
 have hM:bJ 0 = -1:=by simp [bJ]
 have hπ:Real.pi/(2*Real.pi)=1/2:=by field_simp
 unfold qz
 rw [Complex.ofReal_zero,hM,DS,Complex.arg_neg_one,hπ]
 exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
  (show (1/2:ℝ)∈Ico (0:ℝ) (0+1) by constructor <;> norm_num))
lemma atu :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qz (x:ℝ):ℝ:=cP (bS (bJ x))
 qz 1=3/4:=by
 intro bS cP bJ qz
 have DS: ∀ (z:ℂ),bS z=(Complex.arg z/(2*Real.pi):ℝ):=@DS
 have hM:bJ 1 = -Complex.I:=by
  unfold bJ
  apply (div_eq_iff (uh (z:=1) (by simp))).mpr
  rw [mul_add]
  simp only [neg_mul,mul_one,Complex.I_mul_I,neg_neg]
  ring
 have hπ: -(Real.pi/2)/(2*Real.pi) = -(1/4):=by field_simp;ring
 have hc:((-(1/4):ℝ):UnitAddCircle)=((3/4:ℝ):UnitAddCircle):=
  (ll 1 _ _).mpr ⟨-1,by norm_num⟩
 unfold qz
 rw [Complex.ofReal_one,hM,DS,Complex.arg_neg_I,hπ,hc]
 exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
  (show (3/4:ℝ)∈Ico (0:ℝ) (0+1) by constructor <;> norm_num))
lemma apB :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qz (x:ℝ):ℝ:=cP (bS (bJ x))
 StrictMono qz:=by
 intro bS cP bJ qz
 have atv:qz 0=1/2:=@atv
 have atu:qz 1=3/4:=@atu
 have awY:Continuous qz:=@awY
 have att:Injective qz:=@att
 rcases awY.strictMono_of_inj att with h | h
 ·exact h
 ·have hh:=h (show (0:ℝ)<1 by norm_num)
  rw [atv,atu] at hh
  norm_num at hh
set_option maxHeartbeats 480000 in
lemma atw (a x:ℝ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let cP (θ:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 θ
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let ib (a:ℂ) (ha: ‖a‖ = 1):Path 1 a:={
  toFun t:=eR ((cP (bS a)*(t:ℝ):ℝ):UnitAddCircle)
  continuous_toFun:=
   (continuous_subtype_val.comp (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous).comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp (continuous_const.mul continuous_subtype_val))
  source':=by
   change eR ((cP (bS a)*0:ℝ):UnitAddCircle)=1
   simp only [mul_zero,AddCircle.coe_zero];exact Es
  target':=by
   change eR ((cP (bS a)*1:ℝ):UnitAddCircle)=a
   simp only [mul_one]
   rw [show (cP (bS a):UnitAddCircle)=bS a from
    AddCircle.coe_equivIco]
   exact yH ha}
 bJ x∈range (ib (bJ a) (pQ a)) ↔ x≤a:=by
 intro bS cP eR bJ ib
 let qz (x:ℝ):ℝ:=cP (bS (bJ x))
 let A:=qz a
 have js: ∀ (θ:UnitAddCircle),cP θ∈Ico (0:ℝ) 1:=@js
 have yH: ∀ {z:ℂ} (hz: ‖z‖ = 1),eR (bS z)=z:=@yH
 have IK: ∀ (θ:UnitAddCircle),bS (eR θ)=θ:=@IK
 have J1: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1),0<cP (bS a):=@J1
 have J2: ∀ {a:ℂ} (ha: ‖a‖ = 1) (ha1:a≠1) (t:unitInterval),cP (bS a)*(t:ℝ)∈Ico (0:ℝ) 1:=@J2
 have pQ: ∀ (x:ℝ),‖bJ x‖ = 1:=@pQ
 have J8: ∀ (x:ℝ),bJ x≠1:=@J8
 have apB:StrictMono qz:=@apB
 have hA:0<A:=J1 (pQ a) (J8 a)
 constructor
 ·rintro ⟨t,ht⟩
  have hc:=congrArg bS ht
  change bS (eR ((A*(t:ℝ):ℝ):UnitAddCircle)) =
   bS (bJ x) at hc
  rw [IK] at hc
  have hb:=J2 (pQ a) (J8 a) t
  change A*(t:ℝ)∈Ico (0:ℝ) 1 at hb
  have hqx:qz x=A*(t:ℝ):=by
   unfold qz cP
   rw [← hc]
   exact congrArg Subtype.val (AddCircle.equivIco_coe_eq
    (show A*(t:ℝ)∈Ico (0:ℝ) (0+1) by simpa only [zero_add] using hb))
  apply apB.le_iff_le.mp
  rw [hqx]
  exact mul_le_of_le_one_right hA.le t.property.2
 ·intro hxa
  have hqx:qz x≤A:=apB.monotone hxa
  let t:unitInterval:=⟨qz x/A,
   div_nonneg (js _).1 hA.le,(div_le_one hA).mpr hqx⟩
  refine ⟨t,?_⟩
  change eR ((A*(qz x/A):ℝ):UnitAddCircle)=_
  rw [mul_div_cancel₀ _ hA.ne']
  change eR ((cP (bS (bJ x)):ℝ):UnitAddCircle)=_
  rw [show ((cP (bS (bJ x)):ℝ):UnitAddCircle) =
   bS (bJ x) from AddCircle.coe_equivIco]
  exact yH (pQ x)
end J
lemma ajZ (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hf: ∀ z∈frontier (ag H),‖z‖ ≤ 1),closure (ag H)⊆Metric.closedBall (0:ℂ) 1:=by
 intro ag hf
 apply Kk H
 ·simpa only [ag,Homeomorph.refl_apply,image_id,
   closure_ball _ one_ne_zero]
   using (Na (Homeomorph.refl ℂ)).isPreconnected
 ·intro hb
  apply NormedSpace.unbounded_univ ℝ ℂ
  have h:=(isCompact_closedBall (0:ℂ) 1).isBounded.union hb
  simpa only [union_compl_self] using h
 ·intro z hz
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hf z hz)
set_option maxHeartbeats 480000 in
lemma abr (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (hU:ag H⊆Metric.ball 0 1) {x:ℂ} (hx:x∈frontier (ag H)) {ε:ℝ} (hε:0<ε) (a5:Metric.ball x ε∩frontier (ag H)⊆Metric.sphere 0 1),Metric.ball x ε∩Metric.closedBall 0 1⊆closure (ag H):=by
 intro ag hU x hx ε hε a5
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 have hC:IsPreconnected (Metric.ball x ε∩Metric.ball (0:ℂ) 1):=
  ((convex_ball x ε).inter (convex_ball (0:ℂ) 1)).isPreconnected
 have bR:Disjoint (Metric.ball x ε∩Metric.ball (0:ℂ) 1)
   (frontier (ag H)):=by
  apply Set.disjoint_left.mpr
  intro z hz hf
  have hn: ‖z‖ = 1:=mem_sphere_zero_iff_norm.mp (a5 ⟨hz.1,hf⟩)
  have hl: ‖z‖ < 1:=by simpa only [Metric.mem_ball,dist_zero_right] using hz.2
  exact (ne_of_lt hl) hn
 have kP:Metric.ball x ε∩Metric.ball (0:ℂ) 1⊆ag H ∨
   Metric.ball x ε∩Metric.ball (0:ℂ) 1⊆(closure (ag H))ᶜ:=by
  apply hC.subset_or_subset (b2 H) isClosed_closure.isOpen_compl
  ·exact disjoint_compl_right.mono_left subset_closure
  ·intro z hz
   by_cases hi:z∈ag H
   ·exact Or.inl hi
   ·right
    intro hc
    apply Set.disjoint_left.mp bR hz
    rw [(b2 H).frontier_eq]
    exact ⟨hc,hi⟩
 have ds:Metric.ball x ε∩Metric.ball (0:ℂ) 1⊆ag H:=by
  rcases kP with hi | ho
  ·exact hi
  ·obtain ⟨z,hzB,hzU⟩:=mem_closure_iff_nhds.mp (frontier_subset_closure hx)
    (Metric.ball x ε) (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε))
   exact (ho ⟨hzB,hU hzU⟩ (subset_closure hzU)).elim
 intro z hz
 apply closure_mono ds
 apply Metric.isOpen_ball.inter_closure
 simpa only [closure_ball _ one_ne_zero] using hz
lemma ZP (x y:ℝ) (hy:0≤y) (t:unitInterval) :
  0≤((x:ℂ)+((t:ℝ)*y:ℝ)*Complex.I).im:=by
 simpa using mul_nonneg t.property.1 hy
lemma bi8 (x y:ℝ) (hy:0≤y) (t:unitInterval) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qt (x y:ℝ) (hy:0≤y):C(unitInterval,ℂ):=
  ⟨fun t=>bJ ((x:ℂ)+((t:ℝ)*y:ℝ)*Complex.I),
   xl.comp_continuous
    (continuous_const.add ((Complex.continuous_ofReal.comp
     (continuous_subtype_val.mul_const y)).mul continuous_const))
    (ZP x y hy)⟩
 ‖qt x y hy t‖ ≤ 1:=by
 intro bJ qt
 exact vu (ZP x y hy t)
lemma aqD (x y:ℝ) (hy:0≤y) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qt (x y:ℝ) (hy:0≤y):C(unitInterval,ℂ):=
  ⟨fun t=>bJ ((x:ℂ)+((t:ℝ)*y:ℝ)*Complex.I),
   xl.comp_continuous
    (continuous_const.add ((Complex.continuous_ofReal.comp
     (continuous_subtype_val.mul_const y)).mul continuous_const))
    (ZP x y hy)⟩
 qt x y hy 0=bJ x:=by
 intro bJ qt
 simp [qt]
lemma bi9 (x y:ℝ) (hy:0≤y) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let qt (x y:ℝ) (hy:0≤y):C(unitInterval,ℂ):=
  ⟨fun t=>bJ ((x:ℂ)+((t:ℝ)*y:ℝ)*Complex.I),
   xl.comp_continuous
    (continuous_const.add ((Complex.continuous_ofReal.comp
     (continuous_subtype_val.mul_const y)).mul continuous_const))
    (ZP x y hy)⟩
 qt x y hy 1=bJ ((x:ℂ)+(y:ℂ)*Complex.I):=by
 intro bJ qt
 simp [qt]
section J
open Classical al
set_option maxHeartbeats 480000 in
lemma ac3 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let jr (γ:C(unitInterval,UnitAddCircle)):C(unitInterval,ℝ):=
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath γ (gu (γ 0))
   (zj (γ 0)).symm
 let nW {b:ℂ}
   (q:C({x:ℂ // x≠b},UnitAddCircle))
   (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = b)
   (c:unitInterval) (hc:c < ⊤):C(unitInterval,UnitAddCircle):=
  ⟨fun t=>q ⟨γ (t*c),fun h=>by
   have ht:t*c = ⊤:=hi (h.trans he.symm)
   exact (not_le_of_gt hc) (ht ▸ unitInterval.mul_le_right)⟩,
   q.continuous.comp (((γ.continuous.comp (continuous_id.mul continuous_const))).subtype_mk _)⟩
 let nr:C({z:ℂ // z≠0},UnitAddCircle):=
  ⟨fun z=>bS z.val,by
   apply continuous_iff_continuousAt.mpr
   intro z
   exact (tX z.property).comp continuous_subtype_val.continuousAt⟩
 let gM:={t:unitInterval // t < ⊤}
 let k2 (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0)
   (t:gM):ℝ:=
  jr (nW nr γ hi he t.val t.property) 1
 k2 γ hi he ⟨0,bot_lt_top⟩=gu (bS (γ 0)):=by
 intro bS gu jr nW nr gM k2
 have ac2: ∀ (γ:C(unitInterval,ℂ)) (hi:Injective γ) (he:γ ⊤ = 0) (c:gM) (u:unitInterval),k2 γ hi he ⟨u*c.val,(unitInterval.mul_le_right.trans_lt c.property)⟩=jr (nW nr γ hi he c.val c.property) u:=@ac2
 have h:=ac2 γ hi he (⟨0,bot_lt_top⟩:gM) 0
 simpa only [zero_mul,jr,
  (AddCircle.isCoveringMap_coe (1:ℝ)).liftPath_zero,
  nW,ContinuousMap.coe_mk,nr] using h
end J
section J
open al
lemma acu :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 Continuous b6:=by
 intro eR b6
 apply Continuous.mul
 ·exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp Complex.continuous_im.neg)
 ·exact continuous_subtype_val.comp
   ((AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero).continuous.comp
    ((AddCircle.continuous_mk' (1:ℝ)).comp Complex.continuous_re))
lemma pU (z:ℂ) :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 ‖b6 z‖ = Real.exp (-z.im):=by
 intro eR b6
 unfold b6;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
  abs_of_pos (Real.exp_pos _)]
 have hn: ‖eR (z.re:UnitAddCircle)‖ = 1:=Circle.norm_coe _
 rw [hn,mul_one]
lemma qK (z:ℂ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 bS (b6 z)=(z.re:UnitAddCircle):=by
 intro bS eR b6
 have IK: ∀ (θ:UnitAddCircle),bS (eR θ)=θ:=@IK
 unfold b6 bS;rw [
  Complex.arg_real_mul _ (Real.exp_pos _)]
 exact IK _
end J
lemma a0a :
  IsClosed {p:C(unitInterval,ℂ) × C(unitInterval,ℂ) | ¬ Disjoint (range p.1) (range p.2)}:=by
 let E:Set ((C(unitInterval,ℂ) × C(unitInterval,ℂ)) × (unitInterval × unitInterval)):=
  {p | p.1.1 p.2.1=p.1.2 p.2.2}
 have hE:IsClosed E:=isClosed_eq
  (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd.fst))
  (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd.snd))
 have he:Prod.fst '' E={p:C(unitInterval,ℂ) × C(unitInterval,ℂ) |
   ¬ Disjoint (range p.1) (range p.2)}:=by
  ext p
  constructor
  ·rintro ⟨⟨_,s,t⟩,h,rfl⟩ hd
   exact Set.disjoint_left.mp hd (mem_range_self s) (h ▸ mem_range_self t)
  ·intro h
   obtain ⟨z,hz,hw⟩:=Set.not_disjoint_iff.mp h
   obtain ⟨s,hs⟩:=hz
   obtain ⟨t,ht⟩:=hw
   exact ⟨(p,s,t),hs.trans ht.symm,rfl⟩
 rw [← he]
 exact isClosedMap_fst_of_compactSpace E hE
set_option maxHeartbeats 480000 in
lemma aao :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ {X:Type} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] (p:X->C(unitInterval,ℂ)) (hp:Measurable p) (z w:X->ℂ) (hz:Measurable z) (hw:Measurable w),
 let u8 (p:C(unitInterval,ℂ)) (z w:ℂ):Prop:=
  ∃ δ:C(unitInterval,ℂ),δ 0=z∧δ 1=w ∧
   ∀ t,δ t∈Metric.closedBall 0 1 \ range p
 AnalyticSet {x | u8 (p x) (z x) (w x)}:=by
 intro gMpath gPath X _ _ _ _ p hp z w hz hw
 intro u8
 let E:Set (X × C(unitInterval,ℂ)):={q |
  q.2 0=z q.1∧q.2 1=w q.1 ∧
   (∀ t,q.2 t∈Metric.closedBall 0 1)∧Disjoint (range (p q.1)) (range q.2)}
 have bV:IsClosed {δ:C(unitInterval,ℂ) | ∀ t,δ t∈Metric.closedBall 0 1}:=by
  simp only [ofPred_forall]
  exact isClosed_iInter fun t=>Metric.isClosed_closedBall.preimage (continuous_eval_const t)
 have hE:MeasurableSet E:=by
  have bR:MeasurableSet {q:X × C(unitInterval,ℂ) |
    Disjoint (range (p q.1)) (range q.2)}:=by
   convert (postTransparency:=.instances) (a0a.measurableSet.compl.preimage
    ((hp.comp measurable_fst).prodMk measurable_snd)) using 1
   ext q
   change Disjoint (range (p q.1)) (range q.2) ↔ ¬¬ Disjoint (range (p q.1)) (range q.2)
   exact not_not.symm
  exact (measurableSet_eq_fun ((continuous_eval_const 0).measurable.comp measurable_snd)
   (hz.comp measurable_fst)).inter
   ((measurableSet_eq_fun ((continuous_eval_const 1).measurable.comp measurable_snd)
    (hw.comp measurable_fst)).inter
    ((bV.measurableSet.preimage measurable_snd).inter bR))
 have he:Prod.fst '' E={x | u8 (p x) (z x) (w x)}:=by
  ext x
  constructor
  ·rintro ⟨⟨x,δ⟩,h,rfl⟩
   refine ⟨δ,h.1,h.2.1,fun t=>⟨h.2.2.1 t,?_⟩⟩
   intro ht
   exact Set.disjoint_left.mp h.2.2.2 ht (mem_range_self t)
  ·rintro ⟨δ,h0,h1,hδ⟩
   refine ⟨(x,δ),⟨h0,h1,fun t=>(hδ t).1,?_⟩,rfl⟩
   apply Set.disjoint_left.mpr
   rintro u hu ⟨t,rfl⟩
   exact (hδ t).2 hu
 rw [← he]
 exact hE.analyticSet.image_of_continuous continuous_fst
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
lemma a7P (F:C(X,Y)) (γ:C(unitInterval,X)) (H:Set X) (hF:InjOn F (range γ∪H)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX (F '' H) (F.comp γ)≤aX H γ:=by
 intro aX
 let tk {X:Type} [MetricSpace X] (H:Set X) (n:ℕ):Set C(unitInterval,X):=
  {γ | ∃ t:Fin n->unitInterval,Injective (γ∘t) ∧ ∀ i,γ (t i)∈H}
 have Bb: ∀ {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)),aX H γ = ⨆ n:ℕ,if γ∈tk H n then (n:ℝ≥0∞) else 0:=@Bb
 rw [Bb]
 apply iSup_le
 intro n
 split
 ·rename_i hn
  obtain ⟨t,ht,hH⟩:=hn
  have hti:Injective (γ∘t):=by
   intro i j hij
   exact ht (congrArg F hij)
  have hm (i:Fin n):γ (t i)∈H:=by
   obtain ⟨x,hx,heq⟩:=hH i
   have he:x=γ (t i):=hF (Or.inr hx) (Or.inl (mem_range_self _)) heq
   exact he ▸ hx
  rw [Bb]
  exact (if_pos (show γ∈tk H n from ⟨t,hti,hm⟩)).symm.le.trans
   (le_iSup (fun k=> if γ∈tk H k then (k:ℝ≥0∞) else 0) n)
 ·exact bot_le
end J
section J
open scoped ENNReal Classical
lemma a9W (I J:Set ℝ) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 bA I J=Complex.measurableEquivRealProd.symm '' (I ×ˢ J):=by
 intro bA
 ext z
 constructor
 ·intro hz
  exact ⟨(z.re,z.im),hz,rfl⟩
 ·rintro ⟨p,hp,rfl⟩
  exact hp
lemma x6 {I J:Set ℝ} (hI:IsCompact I) (hJ:IsCompact J) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 IsCompact (bA I J):=by
 intro bA
 have a9W: ∀ (I J:Set ℝ),bA I J=Complex.measurableEquivRealProd.symm '' (I ×ˢ J):=@a9W
 rw [a9W]
 exact (hI.prod hJ).image Complex.equivRealProdCLM.symm.continuous
lemma yp {I I' J J':Set ℝ} (hI:I⊆I') (hJ:J⊆J') :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 bA I J⊆bA I' J':=by
 intro bA
 exact fun _ hz=>⟨hI hz.1,hJ hz.2⟩
lemma aki {I J:Set ℝ} (hI:MeasurableSet I) (hJ:MeasurableSet J) (g:ℂ->ℝ≥0∞) (hg:Measurable g) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 (∫⁻ z in bA I J,g z) =
   ∫⁻ y in J,∫⁻ x in I,g ⟨x,y⟩:=by
 intro bA
 let e:=Complex.measurableEquivRealProd.symm
 have hm:MeasurableSet (bA I J):=
  (hI.preimage Complex.continuous_re.measurable).inter
   (hJ.preimage Complex.continuous_im.measurable)
 rw [← lintegral_indicator hm,
  ← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp_emb
   Complex.measurableEquivRealProd.symm.measurableEmbedding]
 change (∫⁻ p:ℝ × ℝ,(bA I J).indicator g (e p))=_
 have heq:(fun p:ℝ × ℝ=>(bA I J).indicator g (e p)) =
   (I ×ˢ J).indicator (fun p:ℝ × ℝ=>g ⟨p.1,p.2⟩):=by
  funext p
  simp only [e,Complex.measurableEquivRealProd_symm_apply,Set.indicator_apply,
   bA,mem_ofPred_eq,mem_prod]
 rw [heq,Measure.volume_eq_prod,lintegral_indicator (hI.prod hJ)]
 apply setLIntegral_prod_symm
 exact (hg.comp (show Continuous (fun p:ℝ × ℝ=>(⟨p.1,p.2⟩:ℂ)) from
  Complex.equivRealProdCLM.symm.continuous).measurable).aemeasurable
lemma a9X (I J B:Set ℝ) (y:ℝ) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 bA I (J∩B)∩Complex.im ⁻¹' {y} =
   if y∈B then bA I J∩Complex.im ⁻¹' {y} else ∅:=by
 intro bA
 ext z
 by_cases hy:y∈B <;> simp only [hy,ite_true,ite_false]
 ·simp only [bA,mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_singleton_iff]
  aesop
 ·simp only [bA,mem_inter_iff,mem_ofPred_eq,mem_preimage,mem_singleton_iff,
   mem_empty_iff_false]
  aesop
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma amz (π:ℂ->X) (γ:C(unitInterval,X)) (I J B:Set ℝ) (y:ℝ) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 aX (π '' (bA I (J∩B)∩Complex.im ⁻¹' {y})) γ =
   B.indicator (fun y=>aX (π '' (bA I J∩Complex.im ⁻¹' {y})) γ) y:=by
 intro aX bA
 have a9X: ∀ (I J B:Set ℝ) (y:ℝ),bA I (J∩B)∩Complex.im ⁻¹' {y}=if y∈B then bA I J∩Complex.im ⁻¹' {y} else ∅:=@a9X
 rw [a9X]
 by_cases hy:y∈B <;> simp [hy,aX]
end J
section J
open Metric
open scoped ENNReal NNReal
lemma aqC {a b:unitInterval} (hab:a≤b) :
  eVariationOn (id:unitInterval->unitInterval) (Icc a b)=edist b a:=by
 have hm:Monotone (Subtype.val:unitInterval->ℝ):=fun _ _ h=>h
 have he:eVariationOn (id:unitInterval->unitInterval) (Icc a b) =
   eVariationOn (Subtype.val:unitInterval->ℝ) (Icc a b):=rfl
 rw [he]
 have hv:=(hm.monotoneOn univ).eVariationOn_eq (mem_univ a) (mem_univ b)
 rw [univ_inter] at hv
 rw [hv]
 rw [edist_dist,Subtype.dist_eq,Real.dist_eq]
 rw [abs_of_nonneg (show (0:ℝ)≤(b:ℝ) - a from sub_nonneg.mpr hab)]
end J
section J
open Metric
open scoped NNReal ENNReal
lemma an7 (a b:ℝ) :
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 jB a b ⊥ = a:=by
 intro jB
 simp [jB]
lemma an6 (a b:ℝ) :
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 jB a b ⊤ = b:=by
 intro jB
 simp [jB]
lemma Yq (a b:ℝ) :
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 LipschitzWith (nndist a b) (jB a b):=by
 intro jB
 apply LipschitzWith.of_dist_le_mul
 intro s t
 change dist (AffineMap.lineMap a b (s:ℝ)) (AffineMap.lineMap a b (t:ℝ))≤_
 rw [dist_lineMap_lineMap,Subtype.dist_eq,coe_nndist,mul_comm]
lemma Yp {a b:ℝ} (hab:a≠b) :
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 AntilipschitzWith (nndist a b)⁻¹ (jB a b):=by
 intro jB
 apply AntilipschitzWith.of_le_mul_dist
 intro s t
 change dist s t≤_*dist (AffineMap.lineMap a b (s:ℝ))
  (AffineMap.lineMap a b (t:ℝ))
 rw [dist_lineMap_lineMap,Subtype.dist_eq,NNReal.coe_inv,coe_nndist,
  mul_left_comm,inv_mul_cancel₀ (dist_ne_zero.mpr hab),mul_one]
lemma wO {a b:ℝ} (hab:a≤b) (s:unitInterval) :
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 jB a b s∈Icc a b:=by
 intro jB
 change AffineMap.lineMap a b (s:ℝ)∈Icc a b
 rw [AffineMap.lineMap_apply_module]
 simp only [smul_eq_mul]
 constructor <;> nlinarith [s.property.1,s.property.2]
lemma anV {a b:ℝ} (hab:a<b) :
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 range (jB a b)=Icc a b:=by
 intro jB
 apply Subset.antisymm
 ·rintro _ ⟨s,rfl⟩
  exact wO hab.le s
 ·intro y hy
  have hd:0<b - a:=sub_pos.mpr hab
  let s:unitInterval:=⟨(y-a)/(b-a),div_nonneg (sub_nonneg.mpr hy.1) hd.le,
   (div_le_one hd).mpr (sub_le_sub_right hy.2 a)⟩
  refine ⟨s,?_⟩
  change AffineMap.lineMap a b ((y-a)/(b-a))=y
  rw [AffineMap.lineMap_apply_module]
  dsimp
  field_simp
  ring
lemma akm {X:Type} [MetricSpace X]
  {γ:unitInterval->X} {L:ℝ≥0} (hL:LipschitzWith L γ) :
  BoundedVariationOn γ univ:=by
 have hid:BoundedVariationOn (id:unitInterval->unitInterval) univ:=by
  change eVariationOn (id:unitInterval->unitInterval) univ ≠ ∞
  rw [← Icc_bot_top,aqC (bot_le:(⊥: unitInterval) ≤ ⊤)]
  exact edist_ne_top _ _
 exact hL.comp_boundedVariationOn hid
end J
section J
open Metric
open scoped NNReal ENNReal
variable {X:Type} [MetricSpace X]
lemma ajj (φ:ℝ->X) {a b:ℝ} (hab:a≤b) {L:ℝ≥0} (hL:LipschitzOnWith L φ (Icc a b)) :
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 LipschitzWith (L*nndist a b) (φ∘jB a b):=by
 intro jB
 have Yq: ∀ (a b:ℝ),LipschitzWith (nndist a b) (jB a b):=@Yq
 have wO: ∀ {a b:ℝ} (hab:a≤b) (s:unitInterval),jB a b s∈Icc a b:=@wO
 intro s t
 calc
  edist (φ (jB a b s)) (φ (jB a b t)) ≤
    L*edist (jB a b s) (jB a b t):=
   hL (wO hab s) (wO hab t)
  _≤(L*nndist a b:ℝ≥0)*edist s t:=by
   calc
    _≤(L:ℝ≥0∞)*((nndist a b:ℝ≥0∞)*edist s t):=
     mul_le_mul' le_rfl (Yq a b s t)
    _=_:=by simp only [ENNReal.coe_mul,mul_assoc]
lemma aZG (φ:ℝ->X) {a b:ℝ} (hab:a≤b) {L:ℝ≥0} (hL:LipschitzOnWith L φ (Icc a b)) :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 let wm {X:Type} [MetricSpace X] (φ:ℝ->X) {a b:ℝ} (hab:a≤b) {L:ℝ≥0}
   (hL:LipschitzOnWith L φ (Icc a b)):cW X:=
  let hl:=ajj φ hab hL
  ⟨⟨φ∘jB a b,hl.continuous⟩,akm hl⟩
 LipschitzWith (L*nndist a b) (wm φ hab hL).val:=by
 intro cW jB wm
 exact ajj φ hab hL
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma amx {S T:Set X} (h:S⊆T) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX S γ≤aX T γ:=by
 intro aX
 unfold aX
 apply ENNReal.tsum_le_tsum
 intro z
 by_cases hz:z∈range γ∩S
 ·simp only [hz,show z∈range γ∩T from ⟨hz.1,h hz.2⟩,ite_true,le_refl]
 ·simp only [hz,ite_false,zero_le]
end J
section J
open scoped ENNReal
lemma a1A (μ:Measure ℝ)
  {a b x y:ℝ} (hax:a<x) (hyb:y<b)
  (bj:μ (Icc a b) < ∞) (c:ℝ≥0∞)
  (h: ∀ p q:ℚ,a<(p:ℝ)->(p:ℝ)<x →
   y<(q:ℝ)->(q:ℝ)<b->c≤μ (Icc (p:ℝ) q)) :
  c≤μ (Icc x y):=by
 obtain ⟨p,hp,Mg,Au⟩:=
  Rat.denseRange_cast.exists_seq_strictMono_tendsto_of_lt Rat.cast_mono hax
 obtain ⟨q,hq,Mj,vN⟩:=
  Rat.denseRange_cast.exists_seq_strictAnti_tendsto_of_lt Rat.cast_mono hyb
 let V:ℕ->Set ℝ:=fun n=>Icc (p n:ℝ) (q n:ℝ)
 have cV:Antitone V:=fun i j hij =>
  Icc_subset_Icc (Rat.cast_mono (hp.monotone hij)) (Rat.cast_mono (hq.antitone hij))
 have q1:(⋂ n,V n)=Icc x y:=by
  ext z
  constructor
  ·intro hz
   exact ⟨le_of_tendsto Au (Eventually.of_forall fun n=>(mem_iInter.mp hz n).1),
    ge_of_tendsto vN (Eventually.of_forall fun n=>(mem_iInter.mp hz n).2)⟩
  ·intro hz
   exact mem_iInter.mpr fun n =>
    ⟨(Mg n).2.le.trans hz.1,hz.2.trans (Mj n).1.le⟩
 have aLq:μ (V 0) ≠ ∞:=
  ((measure_mono (Icc_subset_Icc (Mg 0).1.le (Mj 0).2.le)).trans_lt bj).ne
 rw [← q1,cV.measure_iInter (fun _=> measurableSet_Icc.nullMeasurableSet) ⟨0,aLq⟩]
 exact le_iInf fun n=>h (p n) (q n) (Mg n).1 (Mg n).2 (Mj n).1 (Mj n).2
end J
section J
variable {X Y:Type} [PseudoMetricSpace X] [PseudoMetricSpace Y]
lemma aqV
  {f:ℝ->X} {g:ℝ->Y} {a b:ℝ}
  (hg:AbsolutelyContinuousOnInterval g a b)
  (hfg: ∀x∈uIcc a b,∀y∈uIcc a b,dist (f x) (f y)≤dist (g x) (g y)) :
  AbsolutelyContinuousOnInterval f a b:=by
 rw [absolutelyContinuousOnInterval_iff] at hg ⊢
 intro ε hε
 obtain ⟨δ,hδ,h⟩:=hg ε hε
 refine ⟨δ,hδ,fun E hE hlen => ?_⟩
 apply lt_of_le_of_lt _ (h E hE hlen)
 exact Finset.sum_le_sum fun i hi=>hfg _ (hE.1 i hi).1 _ (hE.1 i hi).2
lemma aqW
  {f:ℝ->X} {g:ℝ->ℝ} {a b:ℝ}
  (hg:IntervalIntegrable g volume a b)
  (hfg: ∀x∈uIcc a b,∀y∈uIcc a b,
   dist (f x) (f y) ≤ ∫t in uIoc x y,g t) :
  AbsolutelyContinuousOnInterval f a b:=by
 apply aqV
  (hg.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc))
 intro x hx y hy
 apply (hfg x hx y hy).trans
 rw [Real.dist_eq,intervalIntegral.integral_interval_sub_left
  (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hx)))
  (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc hy))),
  intervalIntegral.abs_intervalIntegral_eq]
 simpa only [uIoc_comm y x] using (le_abs_self (∫t in uIoc x y,g t))
end J
section J
open AbsolutelyContinuousOnInterval
open scoped ENNReal
variable {X:Type} [PseudoMetricSpace X]
set_option maxHeartbeats 480000 in
lemma ZZ
  {f:ℝ->X} {g:ℝ->ℝ≥0∞} {a b:ℝ}
  (hg:(∫⁻t in uIoc a b,g t) < ∞)
  (hfg: ∀x∈uIcc a b,∀y∈uIcc a b,
   ENNReal.ofReal (dist (f x) (f y)) ≤ ∫⁻t in uIoc x y,g t) :
  AbsolutelyContinuousOnInterval f a b:=by
 let S (E:ℕ × (ℕ->ℝ × ℝ)):=⋃i∈Finset.range E.1,uIoc (E.2 i).1 (E.2 i).2
 have br:Tendsto (fun E => ∫⁻t in S E,g t ∂volume.restrict (uIoc a b))
   (totalLengthFilter ⊓ 𝓟 (disjWithin a b)) (𝓝 0):=
  tendsto_setLIntegral_zero hg.ne (tendsto_volume_restrict_totalLengthFilter_disjWithin_nhds_zero a b)
 have hr:=(ENNReal.continuousAt_toReal (by simp)).tendsto.comp br
 simp only [ENNReal.toReal_zero] at hr
 apply squeeze_zero' (Eventually.of_forall fun E =>
  Finset.sum_nonneg (fun _ _=>dist_nonneg)) _ hr
 have hev: ∀ᶠ E in totalLengthFilter ⊓ 𝓟 (disjWithin a b),E∈disjWithin a b:=
  eventually_inf_principal.mpr (by simp)
 filter_upwards [hev] with E hE
 have bj:(∫⁻t in S E,g t ∂volume.restrict (uIoc a b)) ≠ ∞:=
  (lt_of_le_of_lt (lintegral_mono_set (subset_univ (S E)))
   (by simpa only [Measure.restrict_univ] using hg)).ne
 apply (ENNReal.ofReal_le_iff_le_toReal bj).mp
 rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>dist_nonneg)]
 change (∑i∈Finset.range E.1,ENNReal.ofReal (dist (f (E.2 i).1) (f (E.2 i).2))) ≤
  ∫⁻t in ⋃i∈Finset.range E.1,uIoc (E.2 i).1 (E.2 i).2,
   g t ∂volume.restrict (uIoc a b)
 rw [lintegral_biUnion_finset hE.2 (fun _ _=> measurableSet_uIoc)]
 apply Finset.sum_le_sum
 intro i hi
 rw [Measure.restrict_restrict_of_subset
  (uIoc_subset_of_mem_disjWithin hE (Finset.mem_range.mp hi))]
 exact hfg _ (hE.1 i hi).1 _ (hE.1 i hi).2
end J
section J
open scoped ENNReal
lemma akc {g:ℝ->ℝ≥0∞}
  {a b x y:ℝ} (hax:a<x) (hyb:y<b)
  (bj:(∫⁻ t in Icc a b,g t) < ∞) (c:ℝ≥0∞)
  (h: ∀ p q:ℚ,a<(p:ℝ)->(p:ℝ)<x →
   y<(q:ℝ)->(q:ℝ)<b->c ≤ ∫⁻ t in Icc (p:ℝ) q,g t) :
  c ≤ ∫⁻ t in Icc x y,g t:=by
 have aW2:(volume.withDensity g) (Icc a b) < ∞:=by
  rwa [withDensity_apply _ measurableSet_Icc]
 have hh:=a1A (volume.withDensity g) hax hyb aW2 c
  (fun p q hp hpx hyq hq=>by
   rw [withDensity_apply _ measurableSet_Icc]
   exact h p q hp hpx hyq hq)
 rwa [withDensity_apply _ measurableSet_Icc] at hh
lemma a27
  {X:Type} [PseudoMetricSpace X] (f:ℝ->X) (g:ℝ->ℝ≥0∞)
  {a b c d:ℝ} (hac:a<c) (hcd:c≤d) (hdb:d<b)
  (bj:(∫⁻ t in Icc a b,g t) < ∞)
  (hbound: ∀ x∈Ioo a b,∀ y∈Ioo a b,x<y →
   ∀ p q:ℚ,a<(p:ℝ)->(p:ℝ)<x →
    y<(q:ℝ)->(q:ℝ)<b →
     ENNReal.ofReal (dist (f x) (f y)) ≤ ∫⁻ t in Icc (p:ℝ) q,g t) :
  AbsolutelyContinuousOnInterval f c d:=by
 have aq:Icc c d⊆Ioo a b:=fun _ hx=>⟨hac.trans_le hx.1,hx.2.trans_lt hdb⟩
 have SN:Icc c d⊆Icc a b:=Icc_subset_Icc hac.le hdb.le
 have GC:(∫⁻ t in uIoc c d,g t) < ∞:=by
  apply (lintegral_mono_set ?_).trans_lt bj
  rw [uIoc_of_le hcd]
  exact Ioc_subset_Icc_self.trans SN
 apply ZZ GC
 intro x hx y hy
 rw [uIcc_of_le hcd] at hx hy
 have nT (u v:ℝ) (hu:u∈Icc c d) (hv:v∈Icc c d) (huv:u<v) :
   ENNReal.ofReal (dist (f u) (f v)) ≤ ∫⁻ t in uIoc u v,g t:=by
  rw [uIoc_of_le huv.le]
  have he:(∫⁻ t in Ioc u v,g t) = ∫⁻ t in Icc u v,g t:=
   setLIntegral_congr Ioc_ae_eq_Icc
  rw [he]
  exact akc (aq hu).1 (aq hv).2 bj _
   (hbound u (aq hu) v (aq hv) huv)
 rcases lt_trichotomy x y with hxy | hxy | hyx
 ·exact nT x y hx hy hxy
 ·subst y
  simp only [dist_self,ENNReal.ofReal_zero,zero_le]
 ·simpa only [dist_comm,uIoc_comm y x] using nT y x hy hx hyx
end J
lemma aqP
  {f F:ℝ->ℝ} {x f' F':ℝ}
  (hf:HasDerivAt f f' x) (hF:HasDerivAt F F' x)
  (h: ∀ᶠ y in 𝓝 x,|f y - f x| ≤ |F y - F x|): |f'| ≤ |F'|:=by
 apply le_of_tendsto_of_tendsto hf.tendsto_slope.abs hF.tendsto_slope.abs
 filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
 simp only [slope,smul_eq_mul,abs_mul]
 exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
set_option maxHeartbeats 480000 in
lemma aq7
  {f g:ℝ->ℝ} {a b:ℝ} (hab:a≤b)
  (hg:IntervalIntegrable g volume a b)
  (aPx: ∀ᵐ x ∂volume.restrict (Icc a b),0≤g x)
  (hbound: ∀x∈Icc a b,∀y∈Icc a b,
   |f x - f y| ≤ ∫t in uIoc x y,g t) :
  ∀ᵐ x ∂volume.restrict (Icc a b),|deriv f x| ≤ g x:=by
 have hac:AbsolutelyContinuousOnInterval f a b:=
  aqW hg (by
   simpa only [uIcc_of_le hab,Real.dist_eq] using hbound)
 have hd:=hac.ae_differentiableAt
 have hH:=hg.ae_hasDerivAt_integral
 have hi: ∀ᵐ x ∂volume.restrict (Icc a b),x∈Ioo a b:=by
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [show ∀ᵐ x:ℝ,x≠a by simp [ae_iff],show ∀ᵐ x:ℝ,x≠b by simp [ae_iff]] with x hxa hxb hx
  exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa),lt_of_le_of_ne hx.2 hxb⟩
 filter_upwards [ae_restrict_of_ae hd,ae_restrict_of_ae hH,aPx,hi] with x hdx hHx a0 hx
 have aOp:DifferentiableAt ℝ f x:=hdx (by simpa only [uIcc_of_le hab] using ⟨hx.1.le,hx.2.le⟩)
 have aKo:=hHx (by simpa only [uIcc_of_le hab] using (show x∈Icc a b from ⟨hx.1.le,hx.2.le⟩))
  a left_mem_uIcc
 have ea: ∀ᶠ y in 𝓝 x,|f y - f x| ≤
   |(∫t in a..y,g t) - ∫t in a..x,g t|:=by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  apply (hbound y ⟨hy.1.le,hy.2.le⟩ x ⟨hx.1.le,hx.2.le⟩).trans
  rw [intervalIntegral.integral_interval_sub_left
   (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
    (uIcc_subset_uIcc left_mem_uIcc (by simpa only [uIcc_of_le hab] using (show y∈Icc a b from ⟨hy.1.le,hy.2.le⟩)))))
   (hg.mono_set' (uIoc_subset_uIoc_of_uIcc_subset_uIcc
    (uIcc_subset_uIcc left_mem_uIcc (by simpa only [uIcc_of_le hab] using (show x∈Icc a b from ⟨hx.1.le,hx.2.le⟩))))),
   intervalIntegral.abs_intervalIntegral_eq]
  simpa only [uIoc_comm x y] using (le_abs_self (∫t in uIoc y x,g t))
 simpa only [abs_of_nonneg a0] using
  aqP aOp.hasDerivAt aKo ea
section J
open scoped ENNReal
lemma Z2
  {f:ℝ->ℝ} {g:ℝ->ℝ≥0∞} {a b:ℝ} (hab:a≤b)
  (hg:Measurable g) (aH:(∫⁻t in Icc a b,g t) < ∞)
  (hbound: ∀x∈Icc a b,∀y∈Icc a b,
   ENNReal.ofReal |f x - f y| ≤ ∫⁻t in uIoc x y,g t) :
  ∀ᵐ x ∂volume.restrict (Icc a b),|deriv f x| ≤ (g x).toReal:=by
 have GJ:Integrable (fun t=>(g t).toReal) (volume.restrict (Icc a b)):=
  integrable_toReal_of_lintegral_ne_top hg.aemeasurable aH.ne
 apply aq7 hab
  ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 GJ)
  (Eventually.of_forall fun _=>ENNReal.toReal_nonneg)
 intro x hx y hy
 have aq:uIoc x y⊆Icc a b:=
  uIoc_subset_uIcc.trans (uIcc_subset_Icc hx hy)
 have bj:(∫⁻t in uIoc x y,g t) < ∞:=
  (lintegral_mono_set aq).trans_lt aH
 have gd: |f x - f y| ≤ (∫⁻t in uIoc x y,g t).toReal:=by
  exact (ENNReal.ofReal_le_iff_le_toReal bj.ne).1 (hbound x hx y hy)
 rw [integral_toReal hg.aemeasurable (ae_lt_top hg bj.ne)]
 exact gd
lemma a28
  (f:ℝ->ℝ) (g:ℝ->ℝ≥0∞) (hg:Measurable g)
  {a b c d:ℝ} (hac:a<c) (hcd:c≤d) (hdb:d<b)
  (bj:(∫⁻ t in Icc a b,g t) < ∞)
  (hbound: ∀ x∈Ioo a b,∀ y∈Ioo a b,x<y →
   ∀ p q:ℚ,a<(p:ℝ)->(p:ℝ)<x →
    y<(q:ℝ)->(q:ℝ)<b →
     ENNReal.ofReal (dist (f x) (f y)) ≤ ∫⁻ t in Icc (p:ℝ) q,g t) :
  ∀ᵐ x ∂volume.restrict (Icc c d),|deriv f x| ≤ (g x).toReal:=by
 have aq:Icc c d⊆Ioo a b:=fun _ hx=>⟨hac.trans_le hx.1,hx.2.trans_lt hdb⟩
 have SN:Icc c d⊆Icc a b:=Icc_subset_Icc hac.le hdb.le
 apply Z2 hcd hg ((lintegral_mono_set SN).trans_lt bj)
 intro x hx y hy
 have nT (u v:ℝ) (hu:u∈Icc c d) (hv:v∈Icc c d) (huv:u<v) :
   ENNReal.ofReal (dist (f u) (f v)) ≤ ∫⁻ t in uIoc u v,g t:=by
  rw [uIoc_of_le huv.le]
  have he:(∫⁻ t in Ioc u v,g t) = ∫⁻ t in Icc u v,g t:=
   setLIntegral_congr Ioc_ae_eq_Icc
  rw [he]
  exact akc (aq hu).1 (aq hv).2 bj _
   (hbound u (aq hu) v (aq hv) huv)
 rcases lt_trichotomy x y with hxy | hxy | hyx
 ·simpa only [Real.dist_eq] using nT x y hx hy hxy
 ·subst y
  simp only [sub_self,abs_zero,ENNReal.ofReal_zero,zero_le]
 ·simpa only [Real.dist_eq,abs_sub_comm,uIoc_comm y x] using nT y x hy hx hyx
lemma arp {f g:ℝ->ℝ≥0∞}
  (hf:Measurable f) (bj:(∫⁻ x,f x) < ∞)
  (h: ∀ K:Set ℝ,IsCompact K->(∫⁻ x in K,f x) ≤ ∫⁻ x in K,g x) :
  f≤ᵐ[volume] g:=by
 let ν:Measure ℝ:=volume.withDensity f
 let:IsFiniteMeasure ν:=isFiniteMeasure_withDensity bj.ne
 apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
 intro S hS _
 rw [← withDensity_apply f hS]
 change ν S≤_
 rw [hS.measure_eq_iSup_isCompact ν]
 apply iSup_le
 intro K
 apply iSup_le
 intro hKS
 apply iSup_le
 intro hK
 change (volume.withDensity f) K≤_
 rw [withDensity_apply f hK.measurableSet]
 exact (h K hK).trans (lintegral_mono_set hKS)
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [BorelSpace C(unitInterval,X)] in
lemma a3S (π:ℂ->X) (K:Set C(unitInterval,X)) (η:Measure K) (I J B:Set ℝ) (hB:MeasurableSet B) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 (∫⁻ y,∫⁻ γ:K,aX
   (π '' (bA I (J∩B)∩Complex.im ⁻¹' {y})) γ.val ∂η) =
   ∫⁻ y in B,∫⁻ γ:K,aX
    (π '' (bA I J∩Complex.im ⁻¹' {y})) γ.val ∂η:=by
 intro aX bA
 have amz (π:ℂ->X) (γ:C(unitInterval,X)) (I J B:Set ℝ) (y:ℝ):aX (π '' (bA I (J∩B)∩Complex.im ⁻¹' {y})) γ=B.indicator (fun y=>aX (π '' (bA I J∩Complex.im ⁻¹' {y})) γ) y:=amz (π:=π) (γ:=γ) (I:=I) (J:=J) (B:=B) (y:=y)
 rw [← lintegral_indicator hB]
 apply lintegral_congr
 intro y
 by_cases hy:y∈B
 ·simp only [indicator_of_mem hy]
  apply lintegral_congr
  intro γ
  rw [amz,indicator_of_mem hy]
 ·simp only [indicator_of_notMem hy]
  have he:(fun γ:K=>aX
    (π '' (bA I (J∩B)∩Complex.im ⁻¹' {y})) γ.val)=0:=by
   funext γ
   rw [amz,indicator_of_notMem hy]
   rfl
  rw [he]
  change (∫⁻ _:K,(0:ℝ≥0∞) ∂η)=0
  exact lintegral_zero
end J
section J
open scoped ENNReal
lemma azD (a:ℝ≥0∞):a≤1+a ^ 2:=by
 by_cases h:a≤1
 ·exact h.trans le_self_add
 ·have ha:1≤a:=le_of_not_ge h
  calc
   a=a*1:=(mul_one a).symm
   _≤a*a:=mul_le_mul' le_rfl ha
   _≤1+a ^ 2:=by rw [pow_two];exact le_add_self
lemma Ii {X:Type} [MeasurableSpace X]
  (μ:Measure X) [IsFiniteMeasure μ] (g:X->ℝ≥0∞)
  (hg:(∫⁻x,g x ^ 2 ∂μ) < ∞):(∫⁻x,g x ∂μ) < ∞:=by
 apply lt_of_le_of_lt (lintegral_mono fun x=>azD (g x))
 rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
 exact ENNReal.add_lt_top.mpr ⟨measure_lt_top μ univ,hg⟩
lemma a90 :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (aF:(∫⁻x,g x ^ 2 ∂aR) < ∞) {K:Set ℂ} (hK:IsCompact K),(∫⁻z in K,g (z:Sphere)) < ∞:=by
 intro gBorel gBor g hg
 intro jF aR aF K hK
 have yb: ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),∫⁻x,g x ∂aR = ∫⁻z:ℂ,ENNReal.ofReal (jF z)*g (z:Sphere):=@yb
 have ang: ∀ {K:Set ℂ} (hK:IsCompact K) (g:ℂ->ℝ≥0∞) (aF:(∫⁻z,ENNReal.ofReal (jF z)*g z ^ 2) < ∞),(∫⁻z in K,g z ^ 2) < ∞:=@ang
 let:IsFiniteMeasure (volume.restrict K):=isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
 apply Ii
 apply ang hK
 rwa [← yb _ (hg.pow_const 2)]
set_option maxHeartbeats 480000 in
lemma Z5 :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 ∀ (aF:(∫⁻x,g x ^ 2 ∂aR) < ∞) {K:Set ℂ} (hK:IsCompact K),(∀ᵐ y:ℝ,(∫⁻x:ℝ,K.indicator (fun z=>g (z:Sphere)) ⟨x,y⟩) < ∞) ∧
  (∀ᵐ x:ℝ,(∫⁻y:ℝ,K.indicator (fun z=>g (z:Sphere)) ⟨x,y⟩) < ∞):=by
 intro gBorel gBor g hg
 intro jF aR aF K hK
 let f:ℂ->ℝ≥0∞:=K.indicator (fun z=>g (z:Sphere))
 have hf:Measurable f:=(hg.comp OnePoint.continuous_coe.measurable).indicator hK.measurableSet
 have bj:(∫⁻z,f z) < ∞:=by
  rw [lintegral_indicator hK.measurableSet]
  exact a90 g hg aF hK
 let F:ℝ × ℝ->ℝ≥0∞:=fun p=>f (Complex.equivRealProd.symm p)
 have hF:Measurable F:=hf.comp Complex.measurableEquivRealProd.symm.measurable
 have afJ:(∫⁻p,F p) < ∞:=by
  calc
   _ = ∫⁻z,f z:=
    (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).lintegral_comp hf
   _ < ∞:=bj
 constructor
 ·apply ae_lt_top hF.lintegral_prod_left'
  rw [← lintegral_prod_symm F hF.aemeasurable]
  exact afJ.ne
 ·apply ae_lt_top hF.lintegral_prod_right'
  rw [← lintegral_prod F hF.aemeasurable]
  exact afJ.ne
lemma Fc :
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 Continuous jS:=by
 intro jS
 exact Complex.equivRealProdCLM.symm.continuous.comp
  (continuous_swap.comp Complex.equivRealProdCLM.continuous)
lemma X7 (z:ℂ) :
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 jS (jS z)=z:=by
 intro jS
 exact rfl
lemma a9D :
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 Bijective jS:=by
 intro jS
 exact (show Involutive jS from X7).bijective
lemma a9F :
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 MeasurePreserving jS:=by
 intro jS
 have hs:MeasurePreserving (Prod.swap:ℝ × ℝ->ℝ × ℝ):=by
  simpa only [Measure.volume_eq_prod] using
   Measure.measurePreserving_swap (μ:=(volume:Measure ℝ)) (ν:=(volume:Measure ℝ))
 exact Complex.volume_preserving_equiv_real_prod.symm.comp
  (hs.comp Complex.volume_preserving_equiv_real_prod)
lemma a9G (I J:Set ℝ) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 jS ⁻¹' bA I J=bA J I:=by
 intro bA jS
 ext z
 change (z.im∈I∧z.re∈J) ↔ (z.re∈J∧z.im∈I)
 exact and_comm
lemma a9E (I J:Set ℝ) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 jS '' bA I J=bA J I:=by
 intro bA jS
 ext z
 constructor
 ·rintro ⟨w,hw,rfl⟩
  exact ⟨hw.2,hw.1⟩
 ·intro hz
  exact ⟨jS z,⟨hz.2,hz.1⟩,X7 z⟩
lemma X6 (I J:Set ℝ) (x:ℝ) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 jS '' (bA I J∩Complex.im ⁻¹' {x}) =
   bA J I∩Complex.re ⁻¹' {x}:=by
 intro bA jS
 ext z
 constructor
 ·rintro ⟨w,⟨hw,hx⟩,rfl⟩
  exact ⟨⟨hw.2,hw.1⟩,hx⟩
 ·rintro ⟨hz,hx⟩
  exact ⟨jS z,⟨⟨hz.2,hz.1⟩,hx⟩,X7 z⟩
lemma WS (I J:Set ℝ) (hI:MeasurableSet I) (hJ:MeasurableSet J) (ρ:ℂ->ℝ≥0∞) (hρ:Measurable ρ) :
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 let jS (z:ℂ):ℂ:=⟨z.im,z.re⟩
 (∫⁻ z in bA I J,ρ (jS z)) =
   ∫⁻ z in bA J I,ρ z:=by
 intro bA jS
 have a9G: ∀ (I J:Set ℝ),jS ⁻¹' bA I J=bA J I:=@a9G
 have hm:MeasurableSet (bA J I):=
  (hJ.preimage Complex.continuous_re.measurable).inter
   (hI.preimage Complex.continuous_im.measurable)
 rw [← a9G J I]
 exact a9F.setLIntegral_comp_preimage hm hρ
end J
section J
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)]
lemma arq :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (A:Set C(unitInterval,X)) (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure A) (F:C(X,ℂ)) (f:A->K) (hf:Measurable f) (bn: ∀ γ:A,(f γ).val=F.comp γ.val) (x:X) (hx: ∀ᵐ γ:A ∂(η:Measure A),x∉range γ.val) (hF: ∀ γ:A,InjOn F (range γ.val∪{x})),
 ∀ᵐ γ:K ∂((η.map hf.aemeasurable:ProbabilityMeasure K):Measure K),F x∉range γ.val:=by
 intro gMpath gPath A K η F f hf bn x hx hF
 rw [ProbabilityMeasure.toMeasure_map]
 apply (ae_map_iff hf.aemeasurable ?_).mpr
 ·filter_upwards [hx] with γ hγ
  rw [bn γ]
  rintro ⟨t,ht⟩
  exact hγ ⟨t,hF γ (Or.inl (mem_range_self t)) (Or.inr (mem_singleton x)) ht⟩
 ·exact ((AW.preimage
   (continuous_subtype_val.prodMk continuous_const)).isOpen_compl.measurableSet)
end J
section J
variable {A B:Type} [MetricSpace A] [SecondCountableTopology A]
 [MeasurableSpace A] [BorelSpace A] [Nonempty A] [MeasurableSpace B]
lemma arP
  (μ:Measure A) (ν:Measure B) [SFinite ν] (f:A × B->ℝ)
  (D:Set A) (hD:Dense D)
  (U3: ∀x∈D,Measurable fun y=>f (x,y))
  (TE: ∀ᵐ y ∂ν,Continuous fun x=>f (x,y)) :
  AEStronglyMeasurable f (μ.prod ν):=by
 classical
 obtain ⟨x₀,xU⟩:=hD.nonempty
 let q (n:ℕ):SimpleFunc A A:=SimpleFunc.approxOn id measurable_id D x₀ xU n
 have hq (n:ℕ) (x:A):q n x∈D:=SimpleFunc.approxOn_mem measurable_id xU n x
 let F (n:ℕ) (p:A × B):=f (q n p.1,p.2)
 have hF (n:ℕ):Measurable (F n):=by
  let Q:={x:A // x∈(q n).range}
  let q':A->Q:=fun x=>⟨q n x,(q n).mem_range_self x⟩
  have hq':Measurable q':=(q n).measurable.subtype_mk
  have hv:Measurable (fun p:Q × B=>f (p.1.val,p.2)):=by
   apply measurable_from_prod_countable_right
   intro x
   apply U3 x.val
   obtain ⟨a,ha⟩:=SimpleFunc.mem_range.mp x.property
   exact ha ▸ hq n a
  exact hv.comp ((hq'.comp measurable_fst).prodMk measurable_snd)
 apply aestronglyMeasurable_of_tendsto_ae (f:=F) atTop
  (fun n=>(hF n).stronglyMeasurable.aestronglyMeasurable)
 filter_upwards [Measure.quasiMeasurePreserving_snd.ae TE] with p hp
 exact hp.tendsto p.1 |>.comp (SimpleFunc.tendsto_approxOn measurable_id xU (hD p.1))
lemma arO
  [TopologicalSpace B] [BorelSpace B]
  (μ:Measure A) [μ.IsOpenPosMeasure] (ν:Measure B) [SFinite ν]
  (f:A × B->ℝ)
  (U3: ∀ᵐ x ∂μ,Continuous fun y=>f (x,y))
  (TE: ∀ᵐ y ∂ν,Continuous fun x=>f (x,y)) :
  AEStronglyMeasurable f (μ.prod ν):=by
 apply arP μ ν f
  {x | Continuous fun y=>f (x,y)} (μ.dense_of_ae U3)
 ·intro x hx
  exact hx.measurable
 ·exact TE
end J
set_option maxHeartbeats 480000 in
lemma aag
  (f:ℝ × ℝ->ℝ) {a b c d:ℝ} (hab:a<b) (hcd:c<d)
  (hh: ∀ᵐ y ∂volume.restrict (Icc c d),
   AbsolutelyContinuousOnInterval (fun x=>f (x,y)) a b)
  (hv: ∀ᵐ x ∂volume.restrict (Icc a b),
   AbsolutelyContinuousOnInterval (fun y=>f (x,y)) c d) :
  AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)):=by
 let U:=Ioo a b
 let V:=Ioo c d
 let μ:Measure U:=volume.comap ((↑):U->ℝ)
 let ν:Measure V:=volume.comap ((↑):V->ℝ)
 obtain ⟨u,hau,hub⟩:=exists_between hab
 let:Nonempty U:=⟨⟨u,hau,hub⟩⟩
 let:μ.IsOpenPosMeasure:=
  Measure.IsOpenPosMeasure.comap volume isOpen_Ioo.isOpenEmbedding_subtypeVal
 have aW5:μ univ=volume U:=by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
  simp only [image_univ,Subtype.range_coe]
  rfl
 have aXc:ν univ=volume V:=by
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
  simp only [image_univ,Subtype.range_coe]
  rfl
 let:IsFiniteMeasure μ:=⟨by rw [aW5];exact measure_Ioo_lt_top⟩
 let:IsFiniteMeasure ν:=⟨by rw [aXc];exact measure_Ioo_lt_top⟩
 have hhv: ∀ᵐ y ∂ν,Continuous fun x:U=>f (x.val,y.val):=by
  have h:=ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hh
  have h': ∀ᵐ y:V ∂ν,AbsolutelyContinuousOnInterval (fun x=>f (x,y.val)) a b:=
   (ae_restrict_iff_subtype (s:=V) measurableSet_Ioo).mp h
  filter_upwards [h'] with y hy
  have hc:ContinuousOn (fun x=>f (x,y.val)) (Icc a b):=by
   simpa only [uIcc_of_le hab.le] using hy.continuousOn
  exact (hc.mono Ioo_subset_Icc_self).domRestrict
 have hvh: ∀ᵐ x ∂μ,Continuous fun y:V=>f (x.val,y.val):=by
  have h:=ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hv
  have h': ∀ᵐ x:U ∂μ,AbsolutelyContinuousOnInterval (fun y=>f (x.val,y)) c d:=
   (ae_restrict_iff_subtype (s:=U) measurableSet_Ioo).mp h
  filter_upwards [h'] with x hx
  have hc:ContinuousOn (fun y=>f (x.val,y)) (Icc c d):=by
   simpa only [uIcc_of_le hcd.le] using hx.continuousOn
  exact (hc.mono Ioo_subset_Icc_self).domRestrict
 have hF:AEStronglyMeasurable (fun p:U × V=>f (p.1.val,p.2.val)) (μ.prod ν):=
  arO μ ν _ hvh hhv
 have bn:(μ.prod ν).map (Prod.map ((↑):U->ℝ) ((↑):V->ℝ)) =
   volume.restrict (Ioo a b ×ˢ Ioo c d):=by
  rw [← Measure.map_prod_map μ ν measurable_subtype_coe measurable_subtype_coe,
   map_comap_subtype_coe measurableSet_Ioo,map_comap_subtype_coe measurableSet_Ioo,
   Measure.prod_restrict]
  rfl
 rw [← bn]
 exact ((MeasurableEmbedding.subtype_coe measurableSet_Ioo).prodMap
  (MeasurableEmbedding.subtype_coe measurableSet_Ioo)).aestronglyMeasurable_map_iff.mpr hF
section J
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E]
 {μ:Measure E} [Measure.IsAddRightInvariant μ]
set_option maxHeartbeats 480000 in
lemma aef
  {U:Set E} (hU:IsOpen U) {f:E->ℝ} (v:E)
  (hf:AEStronglyMeasurable f (μ.restrict U)) :
  ∃ G:E->ℝ,Measurable G ∧
   ∀ᵐ x ∂μ,x∈U->LineDifferentiableAt ℝ f x v →
    G x=lineDeriv ℝ f x v:=by
 let F:E->ℝ:=U.indicator f
 have hF:AEStronglyMeasurable F μ:=
  (aestronglyMeasurable_indicator_iff hU.measurableSet).2 hf
 let F₀:=hF.mk F
 let h:ℕ->ℝ:=fun n=>1/((n:ℝ)+1)
 let q:ℕ->E->ℝ:=fun n x=>(h n)⁻¹*(F₀ (x+h n • v) - F₀ x)
 have hq (n:ℕ):Measurable (q n):=
  ((hF.measurable_mk.comp (continuous_id.add continuous_const).measurable).sub
   hF.measurable_mk).const_mul _
 refine ⟨fun x=>limsup (fun n=>q n x) atTop,Measurable.limsup hq,?_⟩
 have he (n:ℕ): ∀ᵐ x ∂μ,F (x+h n • v)=F₀ (x+h n • v):=
  (measurePreserving_add_right μ (h n • v)).quasiMeasurePreserving.ae hF.ae_eq_mk
 filter_upwards [hF.ae_eq_mk,ae_all_iff.2 he] with x xU aU2 hx hd
 have aU1:F x=F₀ x:=xU
 have hh:Tendsto h atTop (𝓝[≠] (0:ℝ)):=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
   Eventually.of_forall (fun n=>by
    change 1/((n:ℝ)+1)≠0
    positivity)⟩
 have br:=hd.hasDerivAt.tendsto_slope_zero.comp hh
 have hin: ∀ᶠ n in atTop,x+h n • v∈U:=by
  have ht:Tendsto (fun n=>x+h n • v) atTop (𝓝 x):=by
   simpa only [zero_smul,add_zero] using
    tendsto_const_nhds.add ((tendsto_nhds_of_tendsto_nhdsWithin hh).smul_const v)
  exact ht (hU.mem_nhds hx)
 have aSa:Tendsto (fun n=>q n x) atTop (𝓝 (lineDeriv ℝ f x v)):=by
  apply br.congr'
  filter_upwards [hin] with n hn
  simp only [q,← aU1,← aU2 n,F,indicator_of_mem hn,
   indicator_of_mem hx,zero_add,zero_smul,add_zero,smul_eq_mul,Function.comp_apply]
 exact aSa.limsup_eq
end J
lemma JS (a b:ℝ) :
  ∀ᵐ x ∂volume.restrict (Icc a b),x∈Ioo a b:=by
 rw [ae_restrict_iff' measurableSet_Icc]
 filter_upwards [show ∀ᵐ x:ℝ,x≠a by simp [ae_iff],
  show ∀ᵐ x:ℝ,x≠b by simp [ae_iff]] with x hxa hxb hx
 exact ⟨lt_of_le_of_ne hx.1 (Ne.symm hxa),lt_of_le_of_ne hx.2 hxb⟩
lemma a10 (f:ℝ × ℝ->ℝ) (p:ℝ × ℝ) :
  lineDeriv ℝ f p (1,0)=deriv (fun t=>f (t,p.2)) p.1:=by
 rcases p with ⟨x,y⟩
 simp only [lineDeriv,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,
  Prod.mk_add_mk,add_zero]
 simpa only [add_zero] using deriv_comp_const_add (fun t=>f (t,y)) x 0
lemma a11 (f:ℝ × ℝ->ℝ) (p:ℝ × ℝ) :
  lineDeriv ℝ f p (0,1)=deriv (fun t=>f (p.1,t)) p.2:=by
 rcases p with ⟨x,y⟩
 simp only [lineDeriv,Prod.smul_mk,smul_eq_mul,mul_one,mul_zero,
  Prod.mk_add_mk,add_zero]
 simpa only [add_zero] using deriv_comp_const_add (fun t=>f (x,t)) y 0
set_option maxHeartbeats 480000 in
lemma aDu
  (f:ℝ × ℝ->ℝ) {a b c d:ℝ}
  (hf:AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)))
  (hac: ∀ᵐ y ∂volume.restrict (Icc c d),
   AbsolutelyContinuousOnInterval (fun x=>f (x,y)) a b) :
  ∃ G:ℝ × ℝ->ℝ,Measurable G ∧
   ∀ᵐ y ∂volume.restrict (Icc c d),∀ᵐ x ∂volume.restrict (Icc a b),
    G (x,y)=deriv (fun t=>f (t,y)) x:=by
 let:Measure.IsAddRightInvariant (volume:Measure (ℝ × ℝ)):=by
  rw [Measure.volume_eq_prod]
  infer_instance
 obtain ⟨G,hG,ni⟩:=aef
  (isOpen_Ioo.prod isOpen_Ioo) (1,0) hf
 have Ut: ∀ᵐ y ∂volume,∀ᵐ x ∂volume,
   (x,y)∈Ioo a b ×ˢ Ioo c d->LineDifferentiableAt ℝ f (x,y) (1,0) →
    G (x,y)=lineDeriv ℝ f (x,y) (1,0):=by
  have hr:=(Measure.measurePreserving_swap (μ:=(volume:Measure ℝ))
   (ν:=(volume:Measure ℝ))).quasiMeasurePreserving.ae (by
    simpa only [Measure.volume_eq_prod] using ni)
  exact Measure.ae_ae_of_ae_prod hr
 refine ⟨G,hG,?_⟩
 filter_upwards [hac,JS c d,ae_restrict_of_ae Ut] with y hy hyI hyr
 filter_upwards [JS a b,
  ae_restrict_of_ae hy.ae_differentiableAt,ae_restrict_of_ae hyr] with x hxI hxd hxr
 have hd:=hxd (Icc_subset_uIcc ⟨hxI.1.le,hxI.2.le⟩)
 have vJ:LineDifferentiableAt ℝ f (x,y) (1,0):=by
  have h:HasDerivAt (fun t=>f (t,y)) (deriv (fun t=>f (t,y)) x) (x+0):=by
   simpa only [add_zero] using hd.hasDerivAt
  have ht:=h.comp_const_add x 0
  simpa only [LineDifferentiableAt,Prod.smul_mk,smul_eq_mul,mul_one,
   mul_zero,Prod.mk_add_mk,add_zero] using ht.differentiableAt
 exact (hxr ⟨hxI,hyI⟩ vJ).trans (a10 f (x,y))
lemma aDw
  (f:ℝ × ℝ->ℝ) {a b c d:ℝ}
  (hf:AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)))
  (hac: ∀ᵐ x ∂volume.restrict (Icc a b),
   AbsolutelyContinuousOnInterval (fun y=>f (x,y)) c d) :
  ∃ G:ℝ × ℝ->ℝ,Measurable G ∧
   ∀ᵐ x ∂volume.restrict (Icc a b),∀ᵐ y ∂volume.restrict (Icc c d),
    G (x,y)=deriv (fun t=>f (x,t)) y:=by
 let:Measure.IsAddRightInvariant (volume:Measure (ℝ × ℝ)):=by
  rw [Measure.volume_eq_prod]
  infer_instance
 obtain ⟨G,hG,ni⟩:=aef
  (isOpen_Ioo.prod isOpen_Ioo) (0,1) hf
 have Ut: ∀ᵐ x ∂volume,∀ᵐ y ∂volume,
   (x,y)∈Ioo a b ×ˢ Ioo c d->LineDifferentiableAt ℝ f (x,y) (0,1) →
    G (x,y)=lineDeriv ℝ f (x,y) (0,1):=
  Measure.ae_ae_of_ae_prod (by simpa only [Measure.volume_eq_prod] using ni)
 refine ⟨G,hG,?_⟩
 filter_upwards [hac,JS a b,ae_restrict_of_ae Ut] with x hx hxI hxr
 filter_upwards [JS c d,
  ae_restrict_of_ae hx.ae_differentiableAt,ae_restrict_of_ae hxr] with y hyI hyd hyr
 have hd:=hyd (Icc_subset_uIcc ⟨hyI.1.le,hyI.2.le⟩)
 have vJ:LineDifferentiableAt ℝ f (x,y) (0,1):=by
  have h:HasDerivAt (fun t=>f (x,t)) (deriv (fun t=>f (x,t)) y) (y+0):=by
   simpa only [add_zero] using hd.hasDerivAt
  have ht:=h.comp_const_add y 0
  simpa only [LineDifferentiableAt,Prod.smul_mk,smul_eq_mul,mul_one,
   mul_zero,Prod.mk_add_mk,add_zero] using ht.differentiableAt
 exact (hyr ⟨hxI,hyI⟩ vJ).trans (a11 f (x,y))
set_option maxHeartbeats 480000 in
lemma ai8
  {f G:ℝ × ℝ->ℝ} {a b c d:ℝ} (hab:a≤b)
  (hf:Integrable f (volume.restrict (Icc a b ×ˢ Icc c d)))
  (hG:Integrable G (volume.restrict (Icc a b ×ˢ Icc c d)))
  (hac: ∀ᵐ y ∂volume.restrict (Icc c d),
   AbsolutelyContinuousOnInterval (fun x=>f (x,y)) a b)
  (ni: ∀ᵐ y ∂volume.restrict (Icc c d),∀ᵐ x ∂volume.restrict (Icc a b),
   G (x,y)=deriv (fun t=>f (t,y)) x)
  {φ:ℝ × ℝ->ℝ} (hφ:ContDiff ℝ (⊤: ℕ∞) φ)
  (gJ:HasCompactSupport φ) (aq:tsupport φ⊆Ioo a b ×ˢ Ioo c d) :
  (∫p in Icc a b ×ˢ Icc c d,f p*(fderiv ℝ φ p) (1,0)) =
   -(∫p in Icc a b ×ˢ Icc c d,G p*φ p):=by
 have hcD:Continuous (fun p=>(fderiv ℝ φ p) (1,0)):=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
 obtain ⟨C,hC⟩:=hcD.bounded_above_of_compact_support (gJ.fderiv_apply (𝕜:=ℝ) (1,0))
 obtain ⟨D,hD⟩:=hφ.continuous.bounded_above_of_compact_support gJ
 have hl:Integrable (fun p=>f p*(fderiv ℝ φ p) (1,0))
   (volume.restrict (Icc a b ×ˢ Icc c d)):=
  hf.mul_bdd hcD.aestronglyMeasurable (Eventually.of_forall hC)
 have hr:Integrable (fun p=>G p*φ p)
   (volume.restrict (Icc a b ×ˢ Icc c d)):=
  hG.mul_bdd hφ.continuous.aestronglyMeasurable (Eventually.of_forall hD)
 have hp (x y:ℝ):deriv (fun t=>φ (t,y)) x=(fderiv ℝ φ (x,y)) (1,0):=by
  exact ((hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt x
   ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv
 have hzero (x y:ℝ) (hx:x∉Ioo a b):φ (x,y)=0:=by
  by_contra hn
  exact hx (aq (subset_tsupport φ hn)).1
 have vJ: ∀ᵐ y ∂volume.restrict (Icc c d),
   (∫x in Icc a b,f (x,y)*(fderiv ℝ φ (x,y)) (1,0)) =
    -(∫x in Icc a b,G (x,y)*φ (x,y)):=by
  filter_upwards [hac,ni] with y hy hyr
  have aXH:AbsolutelyContinuousOnInterval (fun x=>φ (x,y)) a b:=
   ((hφ.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have hi:=hy.integral_mul_deriv_eq_deriv_mul aXH
  rw [hzero b y (by simp),hzero a y (by simp),mul_zero,mul_zero,sub_self,
   zero_sub] at hi
  simp only [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hi
  calc
   _ = ∫x in Icc a b,f (x,y)*deriv (fun t=>φ (t,y)) x:=by
    apply integral_congr_ae
    exact Eventually.of_forall fun x=>congrArg (fun z=>f (x,y)*z) (hp x y).symm
   _ = -(∫x in Icc a b,deriv (fun t=>f (t,y)) x*φ (x,y)):=hi
   _ = -(∫x in Icc a b,G (x,y)*φ (x,y)):=by
    congr 1
    exact integral_congr_ae (hyr.mono fun x hx=>congrArg (fun z=>z*φ (x,y)) hx.symm)
 have he:(volume:Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c d) =
   (volume.restrict (Icc a b)).prod (volume.restrict (Icc c d)):=by
  rw [Measure.volume_eq_prod,Measure.prod_restrict]
 rw [he] at hl hr ⊢
 rw [integral_prod_symm _ hl,integral_prod_symm _ hr,← integral_neg]
 exact integral_congr_ae vJ
lemma aZj
  {f G:ℝ × ℝ->ℝ} {a b c d:ℝ} (hcd:c≤d)
  (hf:Integrable f (volume.restrict (Icc a b ×ˢ Icc c d)))
  (hG:Integrable G (volume.restrict (Icc a b ×ˢ Icc c d)))
  (hac: ∀ᵐ x ∂volume.restrict (Icc a b),
   AbsolutelyContinuousOnInterval (fun y=>f (x,y)) c d)
  (ni: ∀ᵐ x ∂volume.restrict (Icc a b),∀ᵐ y ∂volume.restrict (Icc c d),
   G (x,y)=deriv (fun t=>f (x,t)) y)
  {φ:ℝ × ℝ->ℝ} (hφ:ContDiff ℝ (⊤: ℕ∞) φ)
  (gJ:HasCompactSupport φ) (aq:tsupport φ⊆Ioo a b ×ˢ Ioo c d) :
  (∫p in Icc a b ×ˢ Icc c d,f p*(fderiv ℝ φ p) (0,1)) =
   -(∫p in Icc a b ×ˢ Icc c d,G p*φ p):=by
 let e:=ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
 have kz:MeasurePreserving e
   (volume.restrict (Icc c d ×ˢ Icc a b))
   (volume.restrict (Icc a b ×ˢ Icc c d)):=by
  change MeasurePreserving Prod.swap _ _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict]
  exact Measure.measurePreserving_swap
 have hs:tsupport (φ∘e)⊆Ioo c d ×ˢ Ioo a b:=by
  change tsupport (φ∘e.toHomeomorph)⊆_
  rw [tsupport_comp_eq_preimage φ e.toHomeomorph]
  intro p hp
  exact ⟨(aq hp).2,(aq hp).1⟩
 have hi:=ai8 hcd
  (kz.integrable_comp_of_integrable hf) (kz.integrable_comp_of_integrable hG)
  hac ni (hφ.comp e.contDiff) (gJ.comp_homeomorph e.toHomeomorph) hs
 have hd (p:ℝ × ℝ) :
   (fderiv ℝ (φ∘e) p) (1,0)=(fderiv ℝ φ (e p)) (0,1):=by
  rw [fderiv_comp p (hφ.differentiable (by simp)).differentiableAt e.differentiableAt,
   e.fderiv]
  rfl
 simp only [Function.comp_apply,hd] at hi
 calc
  _ = ∫p in Icc c d ×ˢ Icc a b,f (e p)*(fderiv ℝ φ (e p)) (0,1):=
   (kz.integral_comp e.toHomeomorph.measurableEmbedding _).symm
  _ = -(∫p in Icc c d ×ˢ Icc a b,G (e p)*φ (e p)):=hi
  _=_:=congrArg Neg.neg (kz.integral_comp e.toHomeomorph.measurableEmbedding
   (fun p=>G p*φ p))
section J
open scoped ENNReal
lemma yv (a b c d:ℝ) :
  (volume:Measure (ℝ × ℝ)).restrict (Ioo a b ×ˢ Ioo c d) =
   volume.restrict (Icc a b ×ˢ Icc c d):=by
 rw [Measure.volume_eq_prod]
 exact Measure.restrict_congr_set (Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc)
set_option maxHeartbeats 480000 in
lemma aes
  {f ρ:ℝ × ℝ->ℝ} {a b c d:ℝ} (hab:a≤b) (hcd:c≤d)
  (hf:MemLp f 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
  (hρ:Measurable ρ) (ML:MemLp ρ 2 (volume.restrict (Icc a b ×ˢ Icc c d)))
  (z2: ∀ᵐ y ∂volume.restrict (Icc c d),
   AbsolutelyContinuousOnInterval (fun x=>f (x,y)) a b)
  (z3: ∀ᵐ x ∂volume.restrict (Icc a b),
   AbsolutelyContinuousOnInterval (fun y=>f (x,y)) c d)
  (hbx: ∀ᵐ y ∂volume.restrict (Icc c d),∀ᵐ x ∂volume.restrict (Icc a b),
   |deriv (fun t=>f (t,y)) x| ≤ ρ (x,y))
  (hby: ∀ᵐ x ∂volume.restrict (Icc a b),∀ᵐ y ∂volume.restrict (Icc c d),
   |deriv (fun t=>f (x,t)) y| ≤ ρ (x,y)) :
  ∃ Gx Gy:ℝ × ℝ->ℝ,Measurable Gx∧Measurable Gy ∧
   MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c d)) ∧
   MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c d)) ∧
   (∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d),|Gx p| ≤ ρ p ∧ |Gy p| ≤ ρ p) ∧
   ∀ φ:ℝ × ℝ->ℝ,ContDiff ℝ (⊤: ℕ∞) φ->HasCompactSupport φ →
    tsupport φ⊆Ioo a b ×ˢ Ioo c d →
    (∫p in Icc a b ×ˢ Icc c d,f p*(fderiv ℝ φ p) (1,0)) =
     -(∫p in Icc a b ×ˢ Icc c d,Gx p*φ p) ∧
    (∫p in Icc a b ×ˢ Icc c d,f p*(fderiv ℝ φ p) (0,1)) =
     -(∫p in Icc a b ×ˢ Icc c d,Gy p*φ p):=by
 let:IsFiniteMeasure ((volume:Measure (ℝ × ℝ)).restrict (Icc a b ×ˢ Icc c d)):=
  isFiniteMeasure_restrict.mpr (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
 have LV:AEStronglyMeasurable f (volume.restrict (Ioo a b ×ˢ Ioo c d)):=by
  rw [yv]
  exact hf.aestronglyMeasurable
 obtain ⟨Gx,hGx,hrx⟩:=aDu f LV z2
 obtain ⟨Gy,hGy,hry⟩:=aDw f LV z3
 have hx: ∀ᵐ y ∂volume.restrict (Icc c d),∀ᵐ x ∂volume.restrict (Icc a b),
   |Gx (x,y)| ≤ ρ (x,y):=by
  filter_upwards [hrx,hbx] with y hy hb
  filter_upwards [hy,hb] with x hx hb
  simpa only [hx] using hb
 have hy: ∀ᵐ x ∂volume.restrict (Icc a b),∀ᵐ y ∂volume.restrict (Icc c d),
   |Gy (x,y)| ≤ ρ (x,y):=by
  filter_upwards [hry,hby] with x hx hb
  filter_upwards [hx,hb] with y hy hb
  simpa only [hy] using hb
 have ag0:MeasurableSet {p:ℝ × ℝ | |Gx p| ≤ ρ p}:=
  by simpa only [Real.norm_eq_abs] using measurableSet_le hGx.norm hρ
 have aQN:MeasurableSet {p:ℝ × ℝ | |Gy p| ≤ ρ p}:=
  by simpa only [Real.norm_eq_abs] using measurableSet_le hGy.norm hρ
 have hBx: ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d),|Gx p| ≤ ρ p:=by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  exact (Measure.ae_prod_iff_ae_ae ag0).2 ((Measure.ae_ae_comm ag0).2 hx)
 have hBy: ∀ᵐ p ∂volume.restrict (Icc a b ×ˢ Icc c d),|Gy p| ≤ ρ p:=by
  rw [Measure.volume_eq_prod,← Measure.prod_restrict]
  exact (Measure.ae_prod_iff_ae_ae aQN).2 hy
 have Mz:MemLp Gx 2 (volume.restrict (Icc a b ×ˢ Icc c d)):=
  ML.of_le hGx.aestronglyMeasurable (hBx.mono fun p hp=>by
   simpa only [Real.norm_eq_abs] using hp.trans (le_abs_self _))
 have MA:MemLp Gy 2 (volume.restrict (Icc a b ×ˢ Icc c d)):=
  ML.of_le hGy.aestronglyMeasurable (hBy.mono fun p hp=>by
   simpa only [Real.norm_eq_abs] using hp.trans (le_abs_self _))
 refine ⟨Gx,Gy,hGx,hGy,Mz,MA,hBx.and hBy,?_⟩
 intro φ hφ hs aq
 exact ⟨ai8 hab (hf.integrable (by norm_num))
  (Mz.integrable (by norm_num)) z2 hrx hφ hs aq,
  aZj hcd (hf.integrable (by norm_num))
  (MA.integrable (by norm_num)) z3 hry hφ hs aq⟩
end J
end S_arxiv_2603_15098
namespace DeGiorgi
section J
open Metric Topology Matrix
open scoped ENNReal NNReal Convolution Pointwise
variable {d:ℕ} [NeZero d]
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma jH.ae_eq {Ω:Set (EuclideanSpace ℝ (Fin d))} (hΩ:IsOpen Ω) {i:Fin d} {g₁ g₂ f:(EuclideanSpace ℝ (Fin d))->ℝ} :
 let jH {d:ℕ} (i:Fin d) (g f:(EuclideanSpace ℝ (Fin d))->ℝ) (Ω:Set (EuclideanSpace ℝ (Fin d))):Prop:=
  ∀ φ:(EuclideanSpace ℝ (Fin d))->ℝ,
   ContDiff ℝ (⊤: ℕ∞) φ →
   HasCompactSupport φ →
   tsupport φ⊆Ω →
   ∫ x in Ω,f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Ω,g x*φ x
 ∀ (h1:jH i g₁ f Ω) (h2:jH i g₂ f Ω) (mI:LocallyIntegrable g₁ (volume.restrict Ω)) (um:LocallyIntegrable g₂ (volume.restrict Ω)),g₁=ᵐ[volume.restrict Ω] g₂:=by
 intro jH h1 h2 mI um
 suffices h: ∀ᵐ x ∂(volume.restrict Ω),(g₁ - g₂) x=0 by
  filter_upwards [h] with x hx
  simp [sub_eq_zero] at hx
  exact hx
 rw [ae_restrict_iff' hΩ.measurableSet]
 apply IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hΩ
 ·exact locallyIntegrableOn_of_locallyIntegrable_restrict (mI.sub um)
 ·intro φ hφ jb VW
  have eq1:=h1 φ hφ jb VW
  have eq2:=h2 φ hφ jb VW
  have h_eq: ∫ x in Ω,g₁ x*φ x = ∫ x in Ω,g₂ x*φ x:=by
   linarith
  have aL0: ∀ x,x∉Ω->φ x • (g₁ - g₂) x=0:=by
   intro x hx
   have HT:φ x=0:=by
    by_contra h
    exact hx (VW (subset_tsupport _ h))
   simp [HT]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero aL0]
  simp_rw [Pi.sub_apply,smul_eq_mul,mul_sub]
  rw [integral_sub]
  ·simp_rw [mul_comm (φ _)]
   linarith
  ·
   have:Integrable (fun x=>φ x • g₁ x) (volume.restrict Ω):=
    mI.integrable_smul_left_of_hasCompactSupport hφ.continuous jb
   simpa [smul_eq_mul] using this
  ·
   have:Integrable (fun x=>φ x • g₂ x) (volume.restrict Ω):=
    um.integrable_smul_left_of_hasCompactSupport hφ.continuous jb
   simpa [smul_eq_mul] using this
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma jH.of_contDiff {Ω:Set (EuclideanSpace ℝ (Fin d))} (hΩ:IsOpen Ω) {i:Fin d} {f:(EuclideanSpace ℝ (Fin d))->ℝ} (hf:ContDiff ℝ 1 f) :
 let jH {d:ℕ} (i:Fin d) (g f:(EuclideanSpace ℝ (Fin d))->ℝ) (Ω:Set (EuclideanSpace ℝ (Fin d))):Prop:=
  ∀ φ:(EuclideanSpace ℝ (Fin d))->ℝ,
   ContDiff ℝ (⊤: ℕ∞) φ →
   HasCompactSupport φ →
   tsupport φ⊆Ω →
   ∫ x in Ω,f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Ω,g x*φ x
 jH i (fun x=>(fderiv ℝ f x) (EuclideanSpace.single i 1)) f Ω:=by
 intro jH
 let _:=hΩ
 intro φ hφ jb lA
 let v:=EuclideanSpace.single i (1:ℝ)
 have aLM:tsupport (fun x=>(fderiv ℝ φ x) v)⊆Ω:=
  (tsupport_fderiv_apply_subset ℝ v).trans lA
 have agA:Differentiable ℝ f:=hf.differentiable one_ne_zero
 have Do:Differentiable ℝ φ:=hφ.differentiable (by simp)
 have agz:Continuous f:=agA.continuous
 have aiz:Continuous φ:=Do.continuous
 have aON:Continuous (fun x=>(fderiv ℝ φ x) v):=
  (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
 have aOM:Continuous (fun x=>(fderiv ℝ f x) v):=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
 have aXD:HasCompactSupport (fun x=>(fderiv ℝ φ x) v):=
  jb.fderiv_apply (𝕜:=ℝ) v
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero,setIntegral_eq_integral_of_forall_compl_eq_zero]
 ·
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
   ((aOM.mul aiz).integrable_of_hasCompactSupport jb.mul_left)
   ((agz.mul aON).integrable_of_hasCompactSupport aXD.mul_left)
   ((agz.mul aiz).integrable_of_hasCompactSupport jb.mul_left)
   (fun x _=>agA x) (fun x _=>Do x)
 ·
  intro x hx
  have:x∉tsupport φ:=fun h=>hx (lA h)
  simp only [mul_eq_zero]
  right
  by_contra hf'
  exact this (subset_tsupport φ (mem_support.mpr hf'))
 ·
  intro x hx
  have:x∉tsupport (fun x=>(fderiv ℝ φ x) v):=fun h=>hx (aLM h)
  simp only [mul_eq_zero]
  right
  by_contra hf'
  exact this (subset_tsupport _ (mem_support.mpr hf'))
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma jH.a50 {Ω:Set (EuclideanSpace ℝ (Fin d))} (hΩ:IsOpen Ω) {i:Fin d} {g f η:(EuclideanSpace ℝ (Fin d))->ℝ} :
 let jH {d:ℕ} (i:Fin d) (g f:(EuclideanSpace ℝ (Fin d))->ℝ) (Ω:Set (EuclideanSpace ℝ (Fin d))):Prop:=
  ∀ φ:(EuclideanSpace ℝ (Fin d))->ℝ,
   ContDiff ℝ (⊤: ℕ∞) φ →
   HasCompactSupport φ →
   tsupport φ⊆Ω →
   ∫ x in Ω,f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Ω,g x*φ x
 ∀ (hf:jH i g f Ω) (hη:ContDiff ℝ (⊤: ℕ∞) η) (hf_int:LocallyIntegrable f (volume.restrict Ω)) (hg_int:LocallyIntegrable g (volume.restrict Ω)),jH i
   (fun x=>η x*g x+(fderiv ℝ η x) (EuclideanSpace.single i 1)*f x)
   (fun x=>η x*f x) Ω:=by
 intro jH hf hη hf_int hg_int
 let _:=hΩ
 intro φ jO jb lA
 have aWR:ContDiff ℝ (⊤: ℕ∞) (fun x=>η x*φ x):=hη.mul jO
 have ain:HasCompactSupport (fun x=>η x*φ x):=jb.mul_left
 have aWS:tsupport (fun x=>η x*φ x)⊆Ω:=
  (tsupport_smul_subset_right η φ).trans lA
 have aWH:Differentiable ℝ η:=hη.differentiable (by simp)
 have Do:Differentiable ℝ φ:=jO.differentiable (by simp)
 let ei:(EuclideanSpace ℝ (Fin d)):=EuclideanSpace.single i (1:ℝ)
 have fderiv_prod: ∀ x:(EuclideanSpace ℝ (Fin d)),(fderiv ℝ (fun y=>η y*φ y) x) ei =
   η x*(fderiv ℝ φ x) ei+φ x*(fderiv ℝ η x) ei:=by
  intro x
  rw [fderiv_fun_mul aWH.differentiableAt Do.differentiableAt]
  simp [smul_eq_mul]
 have key :
   ∫ x in Ω,f x*(η x*(fderiv ℝ φ x) ei+φ x*(fderiv ℝ η x) ei) =
    -∫ x in Ω,g x*(η x*φ x):=by
  simpa [fderiv_prod,ei] using hf (fun x=>η x*φ x) aWR ain aWS
 have aWG:Continuous (fun x=>(fderiv ℝ η x) ei):=
  (hη.continuous_fderiv (by simp)).clm_apply continuous_const
 have aXA:Continuous (fun x=>(fderiv ℝ φ x) ei):=
  (jO.continuous_fderiv (by simp)).clm_apply continuous_const
 have aXB:HasCompactSupport (fun x=>(fderiv ℝ φ x) ei):=
  jb.fderiv_apply (𝕜:=ℝ) ei
 have int_f_φ_dη :
   Integrable (fun x=>f x*(φ x*(fderiv ℝ η x) ei)) (volume.restrict Ω):=by
  have h:=hf_int.integrable_smul_right_of_hasCompactSupport
   (jO.continuous.mul aWG) jb.smul_right
  simpa [smul_eq_mul] using h
 have int_f_η_dφ :
   Integrable (fun x=>f x*(η x*(fderiv ℝ φ x) ei)) (volume.restrict Ω):=by
  have h:=hf_int.integrable_smul_right_of_hasCompactSupport
   (hη.continuous.mul aXA) aXB.mul_left
  simpa [smul_eq_mul] using h
 have int_g_ηφ:Integrable (fun x=>g x*(η x*φ x)) (volume.restrict Ω):=by
  have h:=hg_int.integrable_smul_right_of_hasCompactSupport
   (hη.continuous.mul jO.continuous) ain
  simpa [smul_eq_mul] using h
 have key2 :
   ∫ x in Ω,f x*(η x*(fderiv ℝ φ x) ei)+f x*(φ x*(fderiv ℝ η x) ei) =
    -∫ x in Ω,g x*(η x*φ x):=by
  simp_rw [← mul_add] at key ⊢
  exact key
 rw [integral_add int_f_η_dφ int_f_φ_dη] at key2
 show ∫ x in Ω,η x*f x*(fderiv ℝ φ x) ei =
  -∫ x in Ω,(η x*g x+(fderiv ℝ η x) ei*f x)*φ x
 have goal_rhs_conv :
   (fun x=>(η x*g x+(fderiv ℝ η x) ei*f x)*φ x) =
    (fun x=>g x*(η x*φ x)+f x*(φ x*(fderiv ℝ η x) ei)):=by
  ext x
  ring
 simp_rw [goal_rhs_conv]
 rw [integral_add int_g_ηφ int_f_φ_dη,neg_add]
 have goal_lhs_conv :
   (fun x=>η x*f x*(fderiv ℝ φ x) ei) =
    (fun x=>f x*(η x*(fderiv ℝ φ x) ei)):=by
  ext x
  ring
 simp_rw [goal_lhs_conv]
 linarith
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma jH.restrict {Ω Ω':Set (EuclideanSpace ℝ (Fin d))} (Vp:IsOpen Ω') (Sv:Ω'⊆Ω) {i:Fin d} {g f:(EuclideanSpace ℝ (Fin d))->ℝ} :
 let jH {d:ℕ} (i:Fin d) (g f:(EuclideanSpace ℝ (Fin d))->ℝ) (Ω:Set (EuclideanSpace ℝ (Fin d))):Prop:=
  ∀ φ:(EuclideanSpace ℝ (Fin d))->ℝ,
   ContDiff ℝ (⊤: ℕ∞) φ →
   HasCompactSupport φ →
   tsupport φ⊆Ω →
   ∫ x in Ω,f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Ω,g x*φ x
 ∀ (hf:jH i g f Ω),jH i g f Ω':=by
 intro jH hf
 let _:=Vp
 intro φ jO pq jb
 have aXF:tsupport φ⊆Ω:=jb.trans Sv
 have key:=hf φ jO pq aXF
 have h1: ∀ x,x∉Ω'->f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1)=0:=by
  intro x hx
  have aUL:x∉tsupport φ:=fun h=>hx (jb h)
  have aXC:φ=ᶠ[𝓝 x] 0:=
   (isClosed_tsupport (f:=φ)).isOpen_compl.eventually_mem aUL |>.mono
    (fun y hy=> image_eq_zero_of_notMem_tsupport hy)
  rw [Filter.EventuallyEq.fderiv_eq aXC]
  simp
 have h2: ∀ x,x∉Ω'->g x*φ x=0:=by
  intro x hx
  simp [image_eq_zero_of_notMem_tsupport (fun h=>hx (jb h))]
 have h3: ∀ x,x∉Ω->f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1)=0:=
  fun x hx=>h1 x (fun h=>hx (Sv h))
 have h4: ∀ x,x∉Ω->g x*φ x=0:=
  fun x hx=>h2 x (fun h=>hx (Sv h))
 rw [setIntegral_eq_integral_of_forall_compl_eq_zero h1,
  setIntegral_eq_integral_of_forall_compl_eq_zero h2,
  ← setIntegral_eq_integral_of_forall_compl_eq_zero h3,
  ← setIntegral_eq_integral_of_forall_compl_eq_zero h4,
  key]
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma apV
  {μ:Measure (EuclideanSpace ℝ (Fin d))} {f:(EuclideanSpace ℝ (Fin d))->ℝ} {g:ℕ->(EuclideanSpace ℝ (Fin d))->ℝ} {p q:ℝ}
  (hpq:p⁻¹+q⁻¹=1) (hp:1<p) (hq:1<q)
  (hf:MemLp f (ENNReal.ofReal q) μ)
  (hg: ∀ n,MemLp (g n) (ENNReal.ofReal p) μ)
  (br:Tendsto (fun n=>eLpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0)) :
  Tendsto (fun n => ∫ x,f x*g n x ∂μ) atTop (nhds 0):=by
 have G4:p.HolderConjugate q:=Real.holderConjugate_iff.mpr ⟨hp,hpq⟩
 let C:ℝ:=MeasureTheory.lpNorm f (ENNReal.ofReal q) μ
 have CR:Tendsto (fun n=>MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0):=by
  have aQy :
    Tendsto (fun n=>(eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) atTop (nhds 0):=
   (ENNReal.tendsto_toReal_zero_iff (fun n=>(hg n).eLpNorm_ne_top)).2 br
  have hEq :
    (fun n=>(eLpNorm (g n) (ENNReal.ofReal p) μ).toReal) =
     (fun n=>MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ):=by
   funext n
   simpa using
    (MeasureTheory.toReal_eLpNorm
     (μ:=μ) (p:=ENNReal.ofReal p) (f:=g n) (hg n).1)
  simpa [hEq] using aQy
 have hbound :
   ∀ n,|∫ x,f x*g n x ∂μ| ≤ C*MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ:=by
  intro n
  have aLR :
    |∫ x,f x*g n x ∂μ| ≤ ∫ x,‖f x‖ * ‖g n x‖ ∂μ:=by
   calc
    |∫ x,f x*g n x ∂μ| = ‖∫ x,f x*g n x ∂μ‖:=by rw [Real.norm_eq_abs]
    _ ≤ ∫ x,‖f x*g n x‖ ∂μ:=by
     simpa using norm_integral_le_integral_norm (μ:=μ) (f:=fun x=>f x*g n x)
    _ = ∫ x,‖f x‖ * ‖g n x‖ ∂μ:=by simp_rw [norm_mul]
  have aLQ:=
   MeasureTheory.integral_mul_norm_le_Lp_mul_Lq
    (μ:=μ) (f:=f) (g:=g n) (p:=q) (q:=p) G4.symm hf (hg n)
  have hp0:ENNReal.ofReal p≠0:=by
   intro aRG
   have:p≤0:=by simpa [ENNReal.ofReal_eq_zero] using aRG
   linarith
  have hq0:ENNReal.ofReal q≠0:=by
   intro aR8
   have:q≤0:=by simpa [ENNReal.ofReal_eq_zero] using aR8
   linarith
  have aLL :
    MeasureTheory.lpNorm f (ENNReal.ofReal q) μ =
     (∫ x,‖f x‖ ^ q ∂μ) ^ q⁻¹:=by
   simpa [ENNReal.toReal_ofReal (by linarith:0≤q)] using
    (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
     (μ:=μ) (p:=ENNReal.ofReal q) (f:=f) hq0 (by simp) hf.aestronglyMeasurable)
  have aLO :
    MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ =
     (∫ x,‖g n x‖ ^ p ∂μ) ^ p⁻¹:=by
   simpa [ENNReal.toReal_ofReal (by linarith:0≤p)] using
    (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
     (μ:=μ) (p:=ENNReal.ofReal p) (f:=g n) hp0 (by simp) (hg n).aestronglyMeasurable)
  calc
   |∫ x,f x*g n x ∂μ| ≤ ∫ x,‖f x‖ * ‖g n x‖ ∂μ:=aLR
   _≤C*MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ:=by
    simpa [C,aLL,aLO,mul_comm,mul_left_comm,mul_assoc] using aLQ
 have aLZ :
   Tendsto (fun n=>C*MeasureTheory.lpNorm (g n) (ENNReal.ofReal p) μ) atTop (nhds 0):=by
  simpa using Tendsto.const_mul C CR
 have aLG :
   Tendsto (fun n => |∫ x,f x*g n x ∂μ|) atTop (nhds 0):=
  squeeze_zero (fun n=>abs_nonneg _) hbound aLZ
 exact (tendsto_zero_iff_abs_tendsto_zero _).2 aLG
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma jH.a6Z {Ω:Set (EuclideanSpace ℝ (Fin d))} (hΩ:IsOpen Ω) {p:ℝ} (hp:1<p) {i:Fin d} {f g:(EuclideanSpace ℝ (Fin d))->ℝ} {ψ:ℕ->(EuclideanSpace ℝ (Fin d))->ℝ} {gψ:ℕ->(EuclideanSpace ℝ (Fin d))->ℝ} (To:MemLp f (ENNReal.ofReal p) (volume.restrict Ω)) (sZ:MemLp g (ENNReal.ofReal p) (volume.restrict Ω)) :
 let jH {d:ℕ} (i:Fin d) (g f:(EuclideanSpace ℝ (Fin d))->ℝ) (Ω:Set (EuclideanSpace ℝ (Fin d))):Prop:=
  ∀ φ:(EuclideanSpace ℝ (Fin d))->ℝ,
   ContDiff ℝ (⊤: ℕ∞) φ →
   HasCompactSupport φ →
   tsupport φ⊆Ω →
   ∫ x in Ω,f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Ω,g x*φ x
 ∀ (aX4: ∀ n,jH i (gψ n) (ψ n) Ω) (aiG: ∀ n,MemLp (fun x=>ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω)) (aXW :
   Tendsto (fun n=>eLpNorm (fun x=>ψ n x - f x) (ENNReal.ofReal p) (volume.restrict Ω))
    atTop (nhds 0)) (aiH: ∀ n,MemLp (fun x=>gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω)) (aX0 :
   Tendsto (fun n=>eLpNorm (fun x=>gψ n x - g x) (ENNReal.ofReal p) (volume.restrict Ω))
    atTop (nhds 0)),jH i g f Ω:=by
 intro jH aX4 aiG aXW aiH aX0
 let _:=hΩ
 intro φ hφ jb lA
 let μ:Measure (EuclideanSpace ℝ (Fin d)):=volume.restrict Ω
 let dφ:(EuclideanSpace ℝ (Fin d))->ℝ:=fun x=>(fderiv ℝ φ x) (EuclideanSpace.single i 1)
 let q:ℝ:=Real.conjExponent p
 have G4:p.HolderConjugate q:=Real.HolderConjugate.conjExponent hp
 have hpq:p⁻¹+q⁻¹=1:=(Real.holderConjugate_iff.mp G4).2
 have hq:1<q:=(Real.holderConjugate_iff.mp G4.symm).1
 let:(ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1:=
  ENNReal.HolderConjugate.of_toReal <| by
   simpa [ENNReal.toReal_ofReal (by linarith:0≤p),
    ENNReal.toReal_ofReal (by linarith:0≤q)] using G4
 have Ta:MemLp dφ (ENNReal.ofReal q) μ:=by
  have dZ:Continuous dφ:=by
   simpa [dφ] using
    ((hφ.continuous_fderiv (by simp:((⊤: ℕ∞):WithTop ℕ∞)≠0)).clm_apply
     continuous_const)
  have aNI:HasCompactSupport dφ:=by
   simpa [dφ] using jb.fderiv_apply (𝕜:=ℝ) (EuclideanSpace.single i 1)
  exact (dZ.memLp_of_hasCompactSupport aNI).restrict _
 have HR:MemLp φ (ENNReal.ofReal q) μ:=
  (hφ.continuous.memLp_of_hasCompactSupport jb).restrict _
 have aLN :
   Tendsto (fun n => ∫ x,dφ x*(ψ n x - f x) ∂μ) atTop (nhds 0):=
  apV hpq hp hq Ta aiG aXW
 have aLP :
   Tendsto (fun n => ∫ x,φ x*(gψ n x - g x) ∂μ) atTop (nhds 0):=
  apV hpq hp hq HR aiH aX0
 have aLX :
   Tendsto (fun n => ∫ x in Ω,ψ n x*dφ x)
    atTop (nhds (∫ x in Ω,f x*dφ x)):=by
  have h_eq :
    (fun n => ∫ x in Ω,ψ n x*dφ x) =
     fun n=>(∫ x in Ω,f x*dφ x) + ∫ x,dφ x*(ψ n x - f x) ∂μ:=by
   funext n
   have hfi:Integrable (fun x=>f x*dφ x) μ:=
    To.integrable_mul Ta
   have hdi:Integrable (fun x=>dφ x*(ψ n x - f x)) μ:=
    Ta.integrable_mul (aiG n)
   calc
    ∫ x in Ω,ψ n x*dφ x
      = ∫ x,(f x*dφ x)+dφ x*(ψ n x - f x) ∂μ:=by
        congr with x
        ring
    _=(∫ x,f x*dφ x ∂μ) + ∫ x,dφ x*(ψ n x - f x) ∂μ:=
       integral_add hfi hdi
  rw [h_eq]
  simpa [μ] using Tendsto.const_add _ aLN
 have aLY :
   Tendsto (fun n => -∫ x in Ω,gψ n x*φ x)
    atTop (nhds (-∫ x in Ω,g x*φ x)):=by
  have h_eq :
    (fun n => -∫ x in Ω,gψ n x*φ x) =
     fun n => -(∫ x in Ω,g x*φ x) - ∫ x,φ x*(gψ n x - g x) ∂μ:=by
   funext n
   have hgi:Integrable (fun x=>g x*φ x) μ:=
    sZ.integrable_mul HR
   have hdi:Integrable (fun x=>φ x*(gψ n x - g x)) μ:=
    HR.integrable_mul (aiH n)
   have: ∫ x,gψ n x*φ x ∂μ =
     (∫ x,g x*φ x ∂μ) + ∫ x,φ x*(gψ n x - g x) ∂μ:=by
    calc
     ∫ x,gψ n x*φ x ∂μ
       = ∫ x,(g x*φ x)+φ x*(gψ n x - g x) ∂μ:=by
         congr with x
         ring
     _=(∫ x,g x*φ x ∂μ) + ∫ x,φ x*(gψ n x - g x) ∂μ:=
        integral_add hgi hdi
   linarith
  have aLH :
    Tendsto
     (fun n => -(∫ x,g x*φ x ∂μ) - ∫ x,φ x*(gψ n x - g x) ∂μ)
     atTop (nhds (-(∫ x,g x*φ x ∂μ) - 0)):=
   Tendsto.const_sub _ aLP
  simpa [μ,h_eq] using aLH
 have aLJ :
   ∀ n,
    ∫ x in Ω,ψ n x*dφ x = -∫ x in Ω,gψ n x*φ x:=by
  intro n
  exact aX4 n φ hφ jb lA
 have aLK :
   Tendsto (fun n => ∫ x in Ω,ψ n x*dφ x)
    atTop (nhds (-∫ x in Ω,g x*φ x)):=by
  simpa [aLJ] using aLY
 exact tendsto_nhds_unique aLX aLK
end J
end DeGiorgi
namespace S_arxiv_2603_15098
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma aox {B:Set X} :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 ∀ {Γ:b5 X} (h: ∀ t,Γ.1 t∉B),ej B Γ = ∅:=by
 intro y1 g2 bC c7 dO b5 Oq ej Γ h
 apply Set.eq_empty_iff_forall_notMem.mpr
 intro t ht
 exact h t ht.1
lemma bdn {B:Set X} :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let gS {X:Type} [MetricSpace X] (B:Set X) (Γ:b5 X):Set X:=
  Γ.1 '' ej B Γ
 ∀ {Γ:b5 X} (h: ∀ t,Γ.1 t∉B),gS B Γ = ∅:=by
 intro y1 g2 bC c7 dO b5 Oq ej gS Γ h
 have aox {B:Set X} {Γ:b5 X} (h: ∀ t,Γ.1 t∉B):ej B Γ = ∅:=aox (B:=B) (Γ:=Γ) (h:=h)
 unfold gS;rw [aox h,image_empty]
lemma bdv {Z:Type} [TopologicalSpace Z] {B:Set X} :
 let y1 (n:ℕ):=
  (Fin (n+1)->ℕ) × (Fin (n+1)->UnitAddCircle) × unitInterval × unitInterval
 let g2:=Σ n:ℕ,y1 n
 let bC:=Unit ⊕ g2
 let c7:bC->unitInterval:=
  Sum.elim (fun _ => ⊤) (fun t=>t.2.2.2.1)
 let dO:bC->unitInterval:=
  Sum.elim (fun _ => ⊥) (fun t=>t.2.2.2.2)
 let b5 (X:Type) [TopologicalSpace X]:=
  C(unitInterval,X) × (ℕ->bC)
 let Oq {X:Type} [TopologicalSpace X] (B:Set X) :
   Set (b5 X × unitInterval):=
  {q | q.1.1 q.2∈B ∧ ∀ k,
   q.2≤c7 (q.1.2 k)∨dO (q.1.2 k)≤q.2}
 let ej {X:Type} [TopologicalSpace X] (B:Set X) (Γ:b5 X) :
   Set unitInterval:={t | (Γ,t)∈Oq B}
 let jD {X:Type} {Y:Type} [MetricSpace X] (B:Set X) (I:Set unitInterval) (R:Set (Y × X))
   (P:Set X):Set (b5 X × Y):=
  {q | ∃ t∈ej B q.1,t∈I∧(q.2,q.1.1 t)∈R∧q.1.1 t∉P}
 ∀ {Γ:b5 X} (h: ∀ t,Γ.1 t∉B) (I:Set unitInterval) (R:Set (Z × X)) (P:Set X),{z | (Γ,z)∈jD B I R P} = ∅:=by
 intro y1 g2 bC c7 dO b5 Oq ej jD Γ h I R P
 have aox {B:Set X} {Γ:b5 X} (h: ∀ t,Γ.1 t∉B):ej B Γ = ∅:=aox (B:=B) (Γ:=Γ) (h:=h)
 apply Set.eq_empty_iff_forall_notMem.mpr
 rintro z ⟨t,ht,_⟩
 rw [aox h] at ht
 exact ht
end J
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X}
lemma Ec (e:G ≃ₜ U) (β:C(unitInterval,Y)) (hβ: ∀ t,β t∈G) (t:unitInterval) :
 let r8 {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (β:C(unitInterval,Y)) (hβ: ∀ t,β t∈G) :
   C(unitInterval,X):={
  toFun t:=(e ⟨β t,hβ t⟩).val
  continuous_toFun:=continuous_subtype_val.comp (e.continuous.comp (β.continuous.subtype_mk _))}
 r8 e β hβ t∈U:=by
 intro r8
 exact (e _).property
end J
section J
open scoped ENNReal Classical
variable {X Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X}
set_option maxHeartbeats 480000 in
lemma amP (e:G ≃ₜ U) (y₀:Y) (β:C(unitInterval,Y)) (hβ: ∀ t,β t∈G) (n:ℕ) (i:Fin (2 ^ n)) :
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 let dA {X:Type} [TopologicalSpace X] (U:Set X) (a b:unitInterval):Set C(unitInterval,X):=
  {γ | MapsTo γ (Icc a b) U}
 let cZ {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (γ:dA U a b):C(unitInterval,Y):={
  toFun t:=(e.symm ⟨γ.val (es a b t),γ.property (by
   rw [← qm hab]
   exact mem_range_self t)⟩).val
  continuous_toFun:=continuous_subtype_val.comp
   (e.symm.continuous.comp ((γ.val.continuous.comp (es a b).continuous).subtype_mk _))}
 let oU {X:Type} {Y:Type} [TopologicalSpace X] [TopologicalSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U)
   {a b:unitInterval} (hab:a≤b) (y₀:Y) (γ:C(unitInterval,X)):C(unitInterval,Y):=by
  classical
  exact if h:γ∈dA U a b then cZ e hab ⟨γ,h⟩
   else ContinuousMap.const _ y₀
 let pV (n i:ℕ):ℝ:=(i:ℝ)/(2:ℝ) ^ n
 let zz (n:ℕ) (i:Fin (2 ^ n+1)):unitInterval:=
  ⟨pV n i.val,azk n i.val,azj (by omega)⟩
 let bU (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.castSucc
 let bG (n:ℕ) (i:Fin (2 ^ n)):unitInterval:=zz n i.succ
 let gg {X:Type} {Y:Type} [TopologicalSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n))
   (γ:C(unitInterval,X)):C(unitInterval,Y):=
  oU e (f6 n i) y₀ γ
 let r8 {X:Type} {Y:Type} [MetricSpace X] [MetricSpace Y] {G:Set Y} {U:Set X} (e:G ≃ₜ U) (β:C(unitInterval,Y)) (hβ: ∀ t,β t∈G) :
   C(unitInterval,X):={
  toFun t:=(e ⟨β t,hβ t⟩).val
  continuous_toFun:=continuous_subtype_val.comp (e.continuous.comp (β.continuous.subtype_mk _))}
 gg e y₀ n i (r8 e β hβ) =
   β.comp (es (bU n i) (bG n i)):=by
 intro es dA cZ oU pV zz bU bG gg r8
 have lZ (e:G ≃ₜ U) (y₀:Y) (n:ℕ) (i:Fin (2 ^ n)) (γ:C(unitInterval,X)) (hγ:γ∈dA U (bU n i) (bG n i)):gg e y₀ n i γ=cZ e (f6 n i) ⟨γ,hγ⟩:=lZ (e:=e) (y₀:=y₀) (n:=n) (i:=i) (γ:=γ) (hγ:=hγ)
 have hi:r8 e β hβ∈dA U (bU n i) (bG n i):=
  fun t _=>Ec e β hβ t
 rw [lZ e y₀ n i _ hi]
 ext t
 change (e.symm ⟨(e ⟨β (es _ _ t),hβ _⟩).val,_⟩).val=β (es _ _ t)
 exact congrArg Subtype.val (e.symm_apply_apply _)
end J
section J
open scoped ENNReal
set_option maxHeartbeats 480000 in
lemma JU {a b:unitInterval} (hab:a<b) (t:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 bs a b (dG a b t)=es a b t:=by
 intro bs dG es
 rcases le_total t a with hta | hat
 ·have hr:dG a b t = ⊥:=by
   apply Subtype.ext
   rw [Bk]
   have hq:((t:ℝ) - a)/((b:ℝ) - a)≤0:=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) (sub_nonneg.mpr hab.le)
   change max 0 (min 1 _)=0
   exact max_eq_left ((min_le_right _ _).trans hq)
  rw [hr,l3]
  change a=max a (min b t)
  exact (max_eq_left ((min_le_right _ _).trans hta)).symm
 ·rcases le_total b t with hbt | htb
  ·have hr:dG a b t = ⊤:=by
    apply Subtype.ext
    rw [Bk]
    have hq:1≤((t:ℝ) - a)/((b:ℝ) - a):=by
     apply (le_div_iff₀ (sub_pos.mpr (show (a:ℝ)<b from hab))).mpr
     linarith [show (b:ℝ)≤t from hbt]
    change max 0 (min 1 _)=1
    rw [min_eq_left hq]
    norm_num
   rw [hr,kC]
   change b=max a (min b t)
   rw [min_eq_left hbt,max_eq_right hab.le]
  ·rw [rv hab ⟨hat,htb⟩]
   change t=max a (min b t)
   rw [min_eq_right htb,max_eq_right hat]
lemma arX {a b:unitInterval} (hab:a<b) {c d:unitInterval} (hc:c≤b) (hd:a≤d) (t:unitInterval) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let es (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun t:=max a (min b t)
  continuous_toFun:=continuous_const.max (continuous_const.min continuous_id)}
 bs a b (es (dG a b c) (dG a b d) t) =
   es c d (bs a b t):=by
 intro bs dG es
 rw [aai hab,JU hab,JU hab]
 have hm:=qw hab.le t
 change max (max a (min b c)) (min (max a (min b d)) _)=max c (min d _)
 rw [min_eq_right hc,min_max_distrib_right,min_eq_left hm.1,
  min_assoc,min_left_comm b d _,min_eq_right hm.2,
  ← max_assoc,max_right_comm a c a,max_self,max_assoc,max_left_comm a c _,
  max_eq_right (le_min hd hm.1)]
lemma aol {a b:unitInterval} (hab:a<b) :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 Monotone (dG a b):=by
 intro dG
 have Bk: ∀ (a b t:unitInterval),(dG a b t:ℝ)=max 0 (min 1 (((t:ℝ) - a)/((b:ℝ) - a))):=@Bk
 intro s t hst
 change (dG a b s:ℝ)≤(dG a b t:ℝ)
 simp only [Bk]
 apply max_le_max le_rfl
 apply min_le_min le_rfl
 exact div_le_div_of_nonneg_right (sub_le_sub_right (show (s:ℝ)≤t from hst) _) (sub_nonneg.mpr hab.le)
end J
lemma BY (n:ℕ) :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 (⊥: unitInterval)<cm n:=by
 intro cm
 change (0:ℝ)<(1/2:ℝ) ^ n
 positivity
lemma BZ :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 cm 0 = ⊤:=by
 intro cm
 apply Subtype.ext
 simp [cm]
lemma lJ :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 StrictAnti cm:=by
 intro cm
 apply strictAnti_nat_of_succ_lt
 intro n
 change (1/2:ℝ) ^ (n+1)<(1/2:ℝ) ^ n
 rw [pow_succ]
 nlinarith [pow_pos (by norm_num:(0:ℝ)<1/2) n]
lemma abH :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 Tendsto cm atTop (𝓝 (⊥: unitInterval)):=by
 intro cm
 apply tendsto_subtype_rng.mpr
 exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
lemma Co {t:unitInterval} (ht: ⊥ < t) :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 ∃ n,cm (n+1)<t∧t≤cm n:=by
 intro cm
 obtain ⟨n,hn⟩:=exists_nat_pow_near_of_lt_one
  (show (0:ℝ)<t from ht) t.property.2
  (by norm_num:(0:ℝ)<1/2) (by norm_num:(1/2:ℝ)<1)
 exact ⟨n,hn⟩
lemma PY :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 Pairwise (Disjoint on (fun n=>Ioo (cm (n+1)) (cm n))):=by
 intro cm
 intro i j hij
 apply disjoint_left.mpr
 intro t hi hj
 rcases lt_or_gt_of_ne hij with h | h
 ·have hb:=lJ.antitone (Nat.succ_le_of_lt h)
  exact (hi.1.trans hj.2).not_ge hb
 ·have hb:=lJ.antitone (Nat.succ_le_of_lt h)
  exact (hj.1.trans hi.2).not_ge hb
lemma abE :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 (⋃ n,Ioo (cm (n+1)) (cm n))ᶜ.Countable:=by
 intro cm
 apply (Set.countable_range cm |>.insert ⊥).mono
 intro t ht
 by_cases hzero:t = ⊥
 ·exact Or.inl hzero
 ·obtain ⟨n,nR,TD⟩:=Co (bot_lt_iff_ne_bot.mpr hzero)
  have heq:t=cm n:=by
   by_contra hne
   have hint:t∈Ioo (cm (n+1)) (cm n):=
    ⟨nR,TD.lt_of_ne hne⟩
   exact ht (mem_iUnion.mpr ⟨n,hint⟩)
  exact Or.inr ⟨n,heq.symm⟩
lemma au1 :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 let Ph:={t:unitInterval // ⊥ < t}
 LocallyFinite (fun n=>(Subtype.val:Ph->unitInterval) ⁻¹' qE n):=by
 intro cm qE Ph
 intro t
 have oo: ∀ᶠ n in atTop,cm n<t.val:=
  abH.eventually (gt_mem_nhds t.property)
 obtain ⟨N,hN⟩:=oo.exists
 refine ⟨{s | cm N<(s:unitInterval)},?_,?_⟩
 ·exact (isOpen_lt continuous_const continuous_subtype_val).mem_nhds hN
 ·apply (Set.finite_lt_nat N).subset
  rintro n ⟨s,hs,hsn⟩
  change cm N< s.val at hsn
  by_contra hn
  have hle:=lJ.antitone (Nat.le_of_not_gt hn)
  exact (hsn.trans_le hs.2).not_ge hle
lemma au0 :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 let Ph:={t:unitInterval // ⊥ < t}
 (⋃ n,(Subtype.val:Ph->unitInterval) ⁻¹' qE n)=univ:=by
 intro cm qE Ph
 apply eq_univ_of_forall
 intro t
 obtain ⟨n,nR,TD⟩:=Co t.property
 exact mem_iUnion.mpr ⟨n,nR.le,TD⟩
section J
open scoped Classical
variable {X:Type} [TopologicalSpace X]
lemma PZ {t:unitInterval} (ht: ⊥ < t) :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let E0 (t:unitInterval):ℕ:=
  if h: ⊥ < t then Classical.choose (Co h) else 0
 cm (E0 t+1)<t∧t≤cm (E0 t):=by
 intro cm E0
 simp only [E0,dif_pos ht]
 exact Classical.choose_spec (Co ht)
end J
section J
variable {X:Type} [TopologicalSpace X]
lemma au9 (γ:ℕ->C(unitInterval,X)) (n:ℕ) :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let xi {X:Type} [TopologicalSpace X] (γ:ℕ->C(unitInterval,X)) (n:ℕ):C(unitInterval,X):=
  (γ n).comp (dG (cm (n+1)) (cm n))
 xi γ n (cm (n+1))=γ n ⊥:=by
 intro dG cm xi
 have lJ:StrictAnti cm:=@lJ
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 have l3: ∀ (a b:unitInterval),bs a b ⊥ = a:=@l3
 have Jd: ∀ {a b:unitInterval} (hab:a<b) (t:unitInterval),dG a b (bs a b t)=t:=@Jd
 have h:=Jd (lJ (Nat.lt_succ_self n)) ⊥
 rw [l3] at h
 change γ n _=γ n ⊥
 rw [h]
lemma ava (γ:ℕ->C(unitInterval,X)) (n:ℕ) :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let xi {X:Type} [TopologicalSpace X] (γ:ℕ->C(unitInterval,X)) (n:ℕ):C(unitInterval,X):=
  (γ n).comp (dG (cm (n+1)) (cm n))
 xi γ n (cm n)=γ n ⊤:=by
 intro dG cm xi
 have lJ:StrictAnti cm:=@lJ
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 have kC: ∀ (a b:unitInterval),bs a b ⊤ = b:=@kC
 have Jd: ∀ {a b:unitInterval} (hab:a<b) (t:unitInterval),dG a b (bs a b t)=t:=@Jd
 have h:=Jd (lJ (Nat.lt_succ_self n)) ⊤
 rw [kC] at h
 change γ n _=γ n ⊤
 rw [h]
lemma avb (γ:ℕ->C(unitInterval,X)) (eG: ∀ n,γ (n+1) ⊤ = γ n ⊥) {i j:ℕ} {t:unitInterval} :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 let xi {X:Type} [TopologicalSpace X] (γ:ℕ->C(unitInterval,X)) (n:ℕ):C(unitInterval,X):=
  (γ n).comp (dG (cm (n+1)) (cm n))
 ∀ (hi:t∈qE i) (hj:t∈qE j),xi γ i t=xi γ j t:=by
 intro dG cm qE xi hi hj
 wlog hij:i≤j generalizing i j
 ·exact (this hj hi (Nat.le_of_not_ge hij)).symm
 rcases hij.eq_or_lt with rfl | hij
 ·rfl
 have hji:j≤ i+1:=by
  by_contra hn
  have hb:=lJ (Nat.lt_of_not_ge hn)
  exact (hj.2.trans_lt hb).not_ge hi.1
 have heq:j=i+1:=le_antisymm hji (Nat.succ_le_of_lt hij)
 subst j
 have ht:t=cm (i+1):=le_antisymm hj.2 hi.1
 rw [ht,au9,ava,eG]
end J
section J
open scoped Classical
variable {X:Type} [TopologicalSpace X]
lemma abF (p:X) (γ:ℕ->C(unitInterval,X)) (eG: ∀ n,γ (n+1) ⊤ = γ n ⊥) (n:ℕ) {t:unitInterval} :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 let E0 (t:unitInterval):ℕ:=
  if h: ⊥ < t then Classical.choose (Co h) else 0
 let xi {X:Type} [TopologicalSpace X] (γ:ℕ->C(unitInterval,X)) (n:ℕ):C(unitInterval,X):=
  (γ n).comp (dG (cm (n+1)) (cm n))
 let pS {X:Type} [TopologicalSpace X] (p:X) (γ:ℕ->C(unitInterval,X)) (t:unitInterval):X:=
  if t = ⊥ then p else xi γ (E0 t) t
 ∀ (ht:t∈qE n),pS p γ t=xi γ n t:=by
 intro dG cm qE E0 xi pS ht
 have a0: ⊥ < t:=(BY (n+1)).trans_le ht.1
 unfold pS;rw [if_neg (ne_of_gt a0)]
 exact avb γ eG
  ⟨(PZ a0).1.le,(PZ a0).2⟩ ht
lemma au5 (p:X) (γ:ℕ->C(unitInterval,X)) (eG: ∀ n,γ (n+1) ⊤ = γ n ⊥) :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let Ph:={t:unitInterval // ⊥ < t}
 let E0 (t:unitInterval):ℕ:=
  if h: ⊥ < t then Classical.choose (Co h) else 0
 let xi {X:Type} [TopologicalSpace X] (γ:ℕ->C(unitInterval,X)) (n:ℕ):C(unitInterval,X):=
  (γ n).comp (dG (cm (n+1)) (cm n))
 let pS {X:Type} [TopologicalSpace X] (p:X) (γ:ℕ->C(unitInterval,X)) (t:unitInterval):X:=
  if t = ⊥ then p else xi γ (E0 t) t
 Continuous (fun t:Ph=>pS p γ t):=by
 intro dG cm Ph E0 xi pS
 apply au1.continuous au0
 ·intro n
  exact isClosed_Icc.preimage continuous_subtype_val
 ·intro n
  apply ((xi γ n).continuous.comp continuous_subtype_val).continuousOn.congr
  intro t ht
  exact abF p γ eG n ht
set_option maxHeartbeats 480000 in
lemma au4 (p:X) (γ:ℕ->C(unitInterval,X)) (eG: ∀ n,γ (n+1) ⊤ = γ n ⊥) (cI: ∀ V∈𝓝 p,∃ N:ℕ,∀ n≥N,∀ s,γ n s∈V) :
 let dG (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>projIcc 0 1 zero_le_one (((t:ℝ) - a)/((b:ℝ) - a))
  continuous_toFun:=by fun_prop}
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let E0 (t:unitInterval):ℕ:=
  if h: ⊥ < t then Classical.choose (Co h) else 0
 let xi {X:Type} [TopologicalSpace X] (γ:ℕ->C(unitInterval,X)) (n:ℕ):C(unitInterval,X):=
  (γ n).comp (dG (cm (n+1)) (cm n))
 let pS {X:Type} [TopologicalSpace X] (p:X) (γ:ℕ->C(unitInterval,X)) (t:unitInterval):X:=
  if t = ⊥ then p else xi γ (E0 t) t
 Continuous (pS p γ):=by
 intro dG cm E0 xi pS
 apply continuous_iff_continuousAt.mpr
 intro t
 by_cases ht:t = ⊥
 ·subst t
  change Tendsto _ _ (𝓝 (pS p γ ⊥))
  have heq:pS p γ ⊥ = p:=by
   simp [pS]
  rw [heq]
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨N,hN⟩:=cI V hV
  filter_upwards [gt_mem_nhds (BY N)] with t ht
  change pS p γ t∈V
  by_cases ht0:t = ⊥
  ·simpa only [pS,if_pos ht0] using mem_of_mem_nhds hV
  ·have a0: ⊥ < t:=bot_lt_iff_ne_bot.mpr ht0
   have uo:N≤E0 t:=by
    by_contra hn
    have hb:=lJ.antitone
     (Nat.succ_le_of_lt (Nat.lt_of_not_ge hn))
    exact (ht.trans_le hb).not_ge (PZ a0).1.le
   simp only [pS,if_neg ht0,xi,ContinuousMap.comp_apply]
   exact hN _ uo _
 ·have a0:t∈Ioi (⊥: unitInterval):=bot_lt_iff_ne_bot.mpr ht
  have dZ:ContinuousOn (pS p γ) (Ioi ⊥):=
   continuousOn_iff_continuous_domRestrict.mpr
    (au5 p γ eG)
  exact (dZ t a0).continuousAt (isOpen_Ioi.mem_nhds a0)
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma abI (γ:unitInterval->X) (N:ℕ) :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 (∑ n∈Finset.range N,eVariationOn γ (qE n)) =
   eVariationOn γ (Icc (cm N) ⊤):=by
 intro cm qE
 have BZ:cm 0 = ⊤:=@BZ
 induction N with
 | zero=> simp [BZ]
 | succ N ih =>
  rw [Finset.sum_range_succ,ih,add_comm]
  have he:=eVariationOn.Icc_add_Icc γ (s:=univ)
   (lJ (Nat.lt_succ_self N)).le (le_top:cm N ≤ ⊤)
   (mem_univ (cm N))
  simpa only [univ_inter,qE] using he
lemma avh (γ:C(unitInterval,X)) :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 eVariationOn γ univ = ∑' n,eVariationOn γ (qE n):=by
 intro cm qE
 apply le_antisymm
 ·have he:=eVariationOn.eVariationOn_Ioc_eq_Icc_of_continuousWithinAt
   (γ.continuous.continuousAt (x:=(⊥: unitInterval))).continuousWithinAt
   (b:=(⊤: unitInterval))
  rw [Icc_bot_top] at he
  rw [← he,eVariationOn]
  apply iSup_le
  rintro ⟨k,u,hu,bw⟩
  obtain ⟨N,hN⟩:=(abH.eventually (gt_mem_nhds (bw 0).1)).exists
  have g5: ∀ i,u i∈Icc (cm N) ⊤:=by
   intro i
   exact ⟨hN.le.trans (hu (Nat.zero_le i)),le_top⟩
  exact (eVariationOn.sum_le hu g5).trans
   ((abI γ N).symm.le.trans (ENNReal.sum_le_tsum _))
 ·rw [ENNReal.tsum_eq_iSup_nat]
  apply iSup_le
  intro N
  rw [abI]
  exact eVariationOn.mono γ (subset_univ _)
end J
section J
open scoped ENNReal
lemma bh0 {T X Z:Type} (R:Set (Z × X)) {γ η:T->X} {A:Set T} (h:EqOn γ η A) :
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 lE R γ A=lE R η A:=by
 intro lE
 ext z
 constructor
 ·rintro ⟨t,ht,hr⟩
  exact ⟨t,ht,(h ht) ▸ hr⟩
 ·rintro ⟨t,ht,hr⟩
  exact ⟨t,ht,(h ht).symm ▸ hr⟩
lemma Ey {T X:Type} (m:X->ℝ≥0∞) {γ η:T->X} {A:Set T} (h:EqOn γ η A) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ A m=d5 η A m:=by
 intro d5
 exact tsum_congr fun t=>congrArg m (h t.property)
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
lemma baR (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 let h8 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,if t = ⊤ then 0 else m (γ t)
 h8 γ m = ∑' x,m x*iO γ x:=by
 intro Bz mv u4 iO h8
 have anz (γ:C(unitInterval,X)) (x:X):iO γ x = ∑' t:unitInterval,if t ≠ ⊤ ∧ γ t=x then (1:ℝ≥0∞) else 0:=anz (γ:=γ) (x:=x)
 unfold h8;rw [← ENNReal.tsum_fiberwise (fun t=> if t = ⊤ then 0 else m (γ t)) γ]
 apply tsum_congr
 intro x
 rw [anz,← ENNReal.tsum_mul_left,
  tsum_subtype (γ ⁻¹' {x}) (fun t:unitInterval=> if t = ⊤ then 0 else m (γ t))]
 apply tsum_congr
 intro t
 by_cases ht:t = ⊤ <;> by_cases hx:γ t=x <;> simp [ht,hx,Set.indicator]
lemma anx (γ:C(unitInterval,X)) {m n:X->ℝ≥0∞} (hmn:m≤n) :
 let h8 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,if t = ⊤ then 0 else m (γ t)
 h8 γ m≤h8 γ n:=by
 intro h8
 unfold h8
 apply ENNReal.tsum_le_tsum
 intro t
 split_ifs
 ·exact le_rfl
 ·exact hmn _
lemma bjB {D:Type} (γ:C(unitInterval,X)) (p:D->X) {c m:D->ℝ≥0∞} {δ:ℝ≥0∞} (hm: ∀ s,δ*c s≤ m s) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 δ*(∑' s,c s*iO γ (p s)) ≤
   ∑' s,m s*iO γ (p s):=by
 intro Bz mv u4 iO
 rw [← ENNReal.tsum_mul_left]
 apply ENNReal.tsum_le_tsum
 intro s
 rw [← mul_assoc]
 exact mul_le_mul' (hm s) le_rfl
lemma aHV {D:Type} (γ:C(unitInterval,X)) (p:D->X) {c m:D->ℝ≥0∞} {δ:ℝ≥0∞} (hδ:0<δ) (hm: ∀ s,δ*c s≤ m s) :
 let Bz {X:Type} [MetricSpace X] (n:ℕ) :
   Set (C(unitInterval,X) × X):=
  {q | ∃ t:Fin n->unitInterval,Injective t ∧ ∀ i,q.1 (t i)=q.2}
 let mv {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=by
  classical
  exact ⨆ n:ℕ,if (γ,x)∈Bz n then (n:ℝ≥0∞) else 0
 let u4 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  if γ ⊤ = x then 1 else 0
 let iO {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (x:X):ℝ≥0∞:=
  mv γ x - u4 γ x
 ∀ (aH:(∑' s,m s*iO γ (p s)) < ∞),(∑' s,c s*iO γ (p s)) < ∞:=by
 intro Bz mv u4 iO aH
 have bjB {D:Type} (γ:C(unitInterval,X)) (p:D->X) {c m:D->ℝ≥0∞} {δ:ℝ≥0∞} (hm: ∀ s,δ*c s≤ m s):δ*(∑' s,c s*iO γ (p s)) ≤ ∑' s,m s*iO γ (p s):=bjB (D:=D) (γ:=γ) (p:=p) (c:=c) (m:=m) (δ:=δ) (hm:=hm)
 by_contra h
 have he:(∑' s,c s*iO γ (p s)) = ∞:=
  top_unique (not_lt.mp h)
 have hb:=lt_of_le_of_lt (bjB γ p hm) aH
 simp only [he,ENNReal.mul_top hδ.ne',lt_self_iff_false] at hb
lemma Yf (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let h8 {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,if t = ⊤ then 0 else m (γ t)
 h8 γ m=d5 γ (Iio (⊤: unitInterval)) m:=by
 intro d5 h8
 have Bv: ∀ {T X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞),d5 γ A m = ∑' t,if t∈A then m (γ t) else 0:=@Bv
 rw [Bv]
 unfold h8
 apply tsum_congr
 intro t
 by_cases ht:t = ⊤ <;> simp [ht,lt_top_iff_ne_top]
lemma EN (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) :
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 fW γ m=d5 γ univ m:=by
 intro fW d5
 have Bv: ∀ {T X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞),d5 γ A m = ∑' t,if t∈A then m (γ t) else 0:=@Bv
 rw [Bv]
 simp only [mem_univ,ite_true]
 rfl
lemma aaL (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) {a b:unitInterval} (hab:a<b) :
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let fo {X:Type} [MetricSpace X] (a b:unitInterval) (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp (bs a b)
 fW (fo a b γ) m=d5 γ (Icc a b) m:=by
 intro fW bs d5 fo
 have Jw: ∀ {S T X:Type} (γ:T->X) (f:S->T) (hf:Injective f) (A:Set S) (m:X->ℝ≥0∞),d5 γ (f '' A) m=d5 (γ∘f) A m:=@Jw
 have gP: ∀ {a b:unitInterval} (hab:a<b),StrictMono (bs a b):=@gP
 have I7: ∀ {a b:unitInterval} (hab:a<b),range (bs a b)=Icc a b:=@I7
 have EN (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):fW γ m=d5 γ univ m:=EN (γ:=γ) (m:=m)
 rw [EN,← I7 hab,← image_univ,
  Jw γ _ (gP hab).injective]
 rfl
lemma Ds (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) {a b:unitInterval} (hab:a<b) :
 let bs (a b:unitInterval):C(unitInterval,unitInterval):={
  toFun:=fun t=>Set.Icc.convexComb a b t
  continuous_toFun:=by
   apply Continuous.subtype_mk
   change Continuous (fun t:unitInterval=>(1 - (t:ℝ))*(a:ℝ)+(t:ℝ)*(b:ℝ))
   fun_prop}
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 let fo {X:Type} [MetricSpace X] (a b:unitInterval) (γ:C(unitInterval,X)):C(unitInterval,X):=
  γ.comp (bs a b)
 d5 (fo a b γ) (Ioo (⊥: unitInterval) ⊤) m =
   d5 γ (Ioo a b) m:=by
 intro bs d5 fo
 have Jw: ∀ {S T X:Type} (γ:T->X) (f:S->T) (hf:Injective f) (A:Set S) (m:X->ℝ≥0∞),d5 γ (f '' A) m=d5 (γ∘f) A m:=@Jw
 have l3: ∀ (a b:unitInterval),bs a b ⊥ = a:=@l3
 have kC: ∀ (a b:unitInterval),bs a b ⊤ = b:=@kC
 have gP: ∀ {a b:unitInterval} (hab:a<b),StrictMono (bs a b):=@gP
 have he:=(bs a b).continuous.image_Ioo_of_strictMono
  (gP hab) (a:=⊥) (b:=⊤)
 rw [l3,kC] at he
 rw [← he,Jw γ _ (gP hab).injective]
 rfl
omit [MetricSpace X] in
lemma Jv {T:Type} (γ:T->X) (m:X->ℝ≥0∞) {A B:Set T} (hBA:B⊆A) (hz: ∀ t∈A \ B,m (γ t)=0) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ A m=d5 γ B m:=by
 intro d5
 have Bv: ∀ {T X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞),d5 γ A m = ∑' t,if t∈A then m (γ t) else 0:=@Bv
 rw [Bv,Bv]
 apply tsum_congr
 intro t
 by_cases ht:t∈B
 ·simp only [ht,hBA ht,ite_true]
 ·by_cases ha:t∈A
  ·simp only [ha,ht,ite_true,ite_false,hz t ⟨ha,ht⟩]
  ·simp only [ha,ht,ite_false]
end J
section J
open scoped ENNReal
variable {X:Type} [MetricSpace X]
lemma ap8 (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) (hzero:m (γ ⊥)=0) (bK:m (γ ⊤)=0) :
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 fW γ m=d5 γ (Ioo (⊥: unitInterval) ⊤) m:=by
 intro fW d5
 have EN (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):fW γ m=d5 γ univ m:=EN (γ:=γ) (m:=m)
 rw [EN]
 apply Jv γ m (subset_univ _)
 intro t ht
 have he:t = ⊥ ∨ t = ⊤:=by
  by_contra h
  push Not at h
  exact ht.2 ⟨bot_lt_iff_ne_bot.mpr h.1,lt_top_iff_ne_top.mpr h.2⟩
 rcases he with rfl | rfl
 ·exact hzero
 ·exact bK
end J
section J
open scoped ENNReal
lemma au2 :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 (⋃ n,qE n)=Ioi (⊥: unitInterval):=by
 intro cm qE
 ext t
 constructor
 ·intro ht
  obtain ⟨n,hn⟩:=mem_iUnion.mp ht
  exact (BY (n+1)).trans_le hn.1
 ·intro ht
  obtain ⟨n,hl,hr⟩:=Co ht
  exact mem_iUnion.mpr ⟨n,hl.le,hr⟩
lemma auZ (μ:Measure unitInterval) [NullSingletonClass μ] :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 Pairwise (AEDisjoint μ on qE):=by
 intro cm qE
 intro i j hij
 wlog hlt:i<j generalizing i j
 ·exact (this hij.symm (lt_of_le_of_ne (Nat.le_of_not_gt hlt) hij.symm)).symm
 change μ (qE i∩qE j)=0
 apply measure_mono_null (t:={cm (i+1)}) _ (measure_singleton _)
 intro t ht
 apply mem_singleton_iff.mpr
 exact le_antisymm (ht.2.2.trans
  (lJ.antitone (Nat.succ_le_of_lt hlt))) ht.1.1
lemma bg1 (μ:Measure unitInterval) [NullSingletonClass μ] :
 let cm (n:ℕ):unitInterval:=
  ⟨(1/2:ℝ) ^ n,pow_nonneg (by norm_num) n,pow_le_one₀ (by norm_num) (by norm_num)⟩
 let qE (n:ℕ):Set unitInterval:=Icc (cm (n+1)) (cm n)
 Measure.sum (fun n=>μ.restrict (qE n))=μ:=by
 intro cm qE
 have au2:(⋃ n,qE n)=Ioi (⊥: unitInterval):=@au2
 have auZ: ∀ (μ:Measure unitInterval) [NullSingletonClass μ],Pairwise (AEDisjoint μ on qE):=@auZ
 rw [← Measure.restrict_iUnion_ae (auZ μ)
  (fun _=> measurableSet_Icc.nullMeasurableSet),au2]
 apply Measure.restrict_eq_self_of_ae_mem
 rw [ae_iff]
 have he:(Ioi (⊥: unitInterval))ᶜ={⊥}:=by
  ext t
  simp only [mem_compl_iff,mem_Ioi,not_lt,le_bot_iff,mem_singleton_iff]
 change μ (Ioi (⊥: unitInterval))ᶜ=0
 rw [he,measure_singleton]
end J
section J
open scoped ENNReal Classical
lemma Wn {α:Type} (a b:ℕ->α) (n:ℕ) :
 let oF {α:Type} (a b:ℕ->α) (n:ℕ):α:=
  if n % 2=0 then a (n/2) else b (n/2)
 oF a b (2*n)=a n:=by
 intro oF
 simp [oF]
lemma Wo {α:Type} (a b:ℕ->α) (n:ℕ) :
 let oF {α:Type} (a b:ℕ->α) (n:ℕ):α:=
  if n % 2=0 then a (n/2) else b (n/2)
 oF a b (2*n+1)=b n:=by
 intro oF
 simp [oF,Nat.add_div]
lemma aZC {X:Type} (a b:ℕ->unitInterval->X) (cr: ∀n,b n ⊥ = a (n+1) ⊤) (cS: ∀n,b n ⊤ = a n ⊥) :
 let oF {α:Type} (a b:ℕ->α) (n:ℕ):α:=
  if n % 2=0 then a (n/2) else b (n/2)
 ∀n,oF a b (n+1) ⊤ = oF a b n ⊥:=by
 intro oF
 have Wn: ∀ {α:Type} (a b:ℕ->α) (n:ℕ),oF a b (2*n)=a n:=@Wn
 have Wo: ∀ {α:Type} (a b:ℕ->α) (n:ℕ),oF a b (2*n+1)=b n:=@Wo
 intro n
 rcases Nat.mod_two_eq_zero_or_one n with he | ho
 ·have hn:n=2*(n/2):=by omega
  rw [hn]
  simpa only [Wo,Wn] using cS (n/2)
 ·have hn:n=2*(n/2)+1:=by omega
  rw [hn]
  have he:2*(n/2)+1+1=2*(n/2+1):=by omega
  rw [he]
  simpa only [Wn,Wo] using (cr (n/2)).symm
lemma aZD {X:Type} [TopologicalSpace X] (a b:ℕ->unitInterval->X) (p:X) (ha: ∀V∈𝓝 p,∃N:ℕ,∀n≥N,∀t,a n t∈V) (hb: ∀V∈𝓝 p,∃N:ℕ,∀n≥N,∀t,b n t∈V) :
 let oF {α:Type} (a b:ℕ->α) (n:ℕ):α:=
  if n % 2=0 then a (n/2) else b (n/2)
 ∀V∈𝓝 p,∃N:ℕ,∀n≥N,∀t,oF a b n t∈V:=by
 intro oF
 intro V hV
 obtain ⟨N,hN⟩:=ha V hV
 obtain ⟨M,hM⟩:=hb V hV
 refine ⟨2*max N M,?_⟩
 intro n hn t
 have hNn:N≤n/2:=by omega
 have hMn:M≤n/2:=by omega
 unfold oF
 split
 ·exact hN _ hNn t
 ·exact hM _ hMn t
lemma biu {α:Type} (a b:ℕ->α) (c:α->ℝ≥0∞) :
 let oF {α:Type} (a b:ℕ->α) (n:ℕ):α:=
  if n % 2=0 then a (n/2) else b (n/2)
 (∑' n,c (oF a b n))=(∑'n,c (a n)) + ∑'n,c (b n):=by
 intro oF
 have Wn: ∀ {α:Type} (a b:ℕ->α) (n:ℕ),oF a b (2*n)=a n:=@Wn
 have Wo: ∀ {α:Type} (a b:ℕ->α) (n:ℕ),oF a b (2*n+1)=b n:=@Wo
 rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable]
 simp only [Wn,Wo]
end J
section J
open scoped ENNReal
variable {X Y:Type} [MetricSpace X] [MetricSpace Y]
 [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
 [MeasurableSpace C(unitInterval,X)]
omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace C(unitInterval,X)] in
lemma bh2 (γ:C(unitInterval,X)) (m:X->ℝ≥0∞) {a b:unitInterval} (ha:m (γ a)=0) (hb:m (γ b)=0) :
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 d5 γ (Icc a b) m=d5 γ (Ioo a b) m:=by
 intro d5
 apply Jv γ m Ioo_subset_Icc_self
 intro t ht
 by_cases hta:t=a
 ·simpa only [hta] using ha
 by_cases htb:t=b
 ·simpa only [htb] using hb
 exact (ht.2 ⟨lt_of_le_of_ne ht.1.1 (Ne.symm hta),lt_of_le_of_ne ht.1.2 htb⟩).elim
end J
section J
open scoped ENNReal Classical
variable {T X Z:Type} [MeasurableSpace Z]
lemma bhY (R:Set (Z × X)) (P:Set X) (γ:T->X) (A C:Set T) (ν:Measure Z) (m:X->ℝ≥0∞) (aO: ∀ x,ν {z | (z,x)∈R}≤ m x) (hAC:A⊆C) (en:(γ '' (C \ A)).Countable) :
 let ku {X:Type} (P:Set X) (m:X->ℝ≥0∞) (x:X):ℝ≥0∞:=
  if x∈P then 0 else m x
 let lE {T:Type} {X:Type} {Z:Type} (R:Set (Z × X)) (γ:T->X) (A:Set T):Set Z:=
  {z | ∃ t∈A,(z,γ t)∈R}
 let d5 {T:Type} {X:Type} (γ:T->X) (A:Set T) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:A,m (γ t)
 ∀ (hbound:ν (lE {q | q∈R∧q.2∉P} γ A) ≤
   d5 γ A (ku P m)),ν (lE {q | q∈R∧q.2∉P} γ C) ≤
   d5 γ C (ku P m):=by
 intro ku lE d5 hbound
 have ap7 (R:Set (Z × X)) (γ:T->X) (A C:Set T):lE R γ (A∪C)=lE R γ A∪lE R γ C:=ap7 (R:=R) (γ:=γ) (A:=A) (C:=C)
 have Jx (γ:T->X) (m:X->ℝ≥0∞) {A C:Set T} (eK:Disjoint A C):d5 γ (A∪C) m=d5 γ A m+d5 γ C m:=Jx (γ:=γ) (m:=m) (A:=A) (C:=C) (eK:=eK)
 have he:(C \ A)∪A=C:=sdiff_union_of_subset hAC
 rw [← he,ap7,Jx γ _ disjoint_sdiff_left]
 exact (measure_union_le _ _).trans (add_le_add
  (acE R P γ (C \ A) ν m aO en) hbound)
end J
section J
open Metric
open scoped ENNReal NNReal
variable {X:Type} [MetricSpace X]
set_option maxHeartbeats 480000 in
lemma ajh (φ:ℝ->X) (ψ:X->ℝ) {a b:ℝ} (hab:a<b) {L K:ℝ≥0} (hL:LipschitzOnWith L φ (Icc a b)) {U:Set X} (hK:LipschitzOnWith K ψ U) (hU:MapsTo φ (Icc a b) U) (hinv: ∀u∈Icc a b,ψ (φ u)=u) :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 let wm {X:Type} [MetricSpace X] (φ:ℝ->X) {a b:ℝ} (hab:a≤b) {L:ℝ≥0}
   (hL:LipschitzOnWith L φ (Icc a b)):cW X:=
  let hl:=ajj φ hab hL
  ⟨⟨φ∘jB a b,hl.continuous⟩,akm hl⟩
 AntilipschitzWith ((nndist a b)⁻¹*K) (wm φ hab.le hL).val:=by
 intro cW jB wm
 apply AntilipschitzWith.of_le_mul_dist
 intro s t
 have hs:=wO hab.le s
 have ht:=wO hab.le t
 change dist s t≤_*dist (φ (jB a b s)) (φ (jB a b t))
 calc
  dist s t≤((nndist a b)⁻¹:ℝ≥0) *
    dist (jB a b s) (jB a b t):=
   (Yp hab.ne).le_mul_dist s t
  _=((nndist a b)⁻¹:ℝ≥0) *
    dist (ψ (φ (jB a b s))) (ψ (φ (jB a b t))):=by
   rw [hinv _ hs,hinv _ ht]
  _≤((nndist a b)⁻¹:ℝ≥0) *
    (K*dist (φ (jB a b s)) (φ (jB a b t))):=by
   exact mul_le_mul_of_nonneg_left (hK.dist_le_mul _ (hU hs) _ (hU ht)) (by positivity)
  _=_:=by simp only [NNReal.coe_mul,mul_assoc]
lemma aji (φ:ℝ->X) {a b:ℝ} (hab:a<b) {L:ℝ≥0} (hL:LipschitzOnWith L φ (Icc a b)) :
 let cW [MetricSpace X] (X:Type) [MetricSpace X]:=
  {γ:C(unitInterval,X) // BoundedVariationOn γ univ}
 let jB (a b:ℝ):C(unitInterval,ℝ):={
  toFun s:=AffineMap.lineMap a b (s:ℝ)
  continuous_toFun:=(lipschitzWith_lineMap a b).continuous.comp continuous_subtype_val}
 let wm {X:Type} [MetricSpace X] (φ:ℝ->X) {a b:ℝ} (hab:a≤b) {L:ℝ≥0}
   (hL:LipschitzOnWith L φ (Icc a b)):cW X:=
  let hl:=ajj φ hab hL
  ⟨⟨φ∘jB a b,hl.continuous⟩,akm hl⟩
 range (wm φ hab.le hL).val=φ '' Icc a b:=by
 intro cW jB wm
 have anV: ∀ {a b:ℝ} (hab:a<b),range (jB a b)=Icc a b:=@anV
 change range (φ∘jB a b)=_
 rw [range_comp,anV hab]
end J
section J
open scoped ENNReal NNReal
lemma ajz (a b c e:ℝ) :
 let j4 (a b c e:ℝ):Set ℂ:=
  Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c e)
 IsCompact (j4 a b c e):=by
 intro j4
 exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
lemma lW {a b c e x y:ℝ} (hx:x∈Icc a b) (hy:y∈Icc c e) :
 let j4 (a b c e:ℝ):Set ℂ:=
  Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c e)
 (⟨x,y⟩:ℂ)∈j4 a b c e:=by
 intro j4
 exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
end J
section J
open scoped ENNReal
lemma Xw
  {X:Type} [MeasurableSpace X] (μ:Measure X) {g:X->ℝ≥0∞}
  (hg:Measurable g) (aH:(∫⁻x,g x ^ 2 ∂μ) ≠ ∞) :
  MemLp (fun x=>(g x).toReal) 2 μ:=by
 apply (memLp_two_iff_integrable_sq hg.ennreal_toReal.aestronglyMeasurable).2
 simpa only [ENNReal.toReal_pow] using
  integrable_toReal_of_lintegral_ne_top (hg.pow_const 2).aemeasurable aH
end J
section J
open scoped ENNReal NNReal
variable [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)]
omit [MeasurableSpace C(unitInterval,Sphere)] [BorelSpace C(unitInterval,Sphere)] in
lemma bfd :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 ∀ (aF:(∫⁻ p,g p ^ 2 ∂aR) < ∞) (a b c d:ℝ),MemLp (fun p:ℝ × ℝ=>(gL B g ⟨p.1,p.2⟩).toReal) 2
   (volume.restrict (Icc a b ×ˢ Icc c d)):=by
 intro gBorel gBor B g hg
 intro jF aR gL aF a b c d
 have hL:=Xw volume
  (A5 B hg) (Ek B g hg aF).ne
 have hP:=hL.comp_measurePreserving
  (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
 exact hP.restrict (Icc a b ×ˢ Icc c d)
end J
lemma Fh {w:ℂ} (hw:w≠1):1 - w≠0:=by
 exact sub_ne_zero.mpr hw.symm
lemma ayL {w:ℂ} (hw:w≠1) :
 let nM (w:ℂ):ℂ:=Complex.I*(1+w)/(1 - w)
 nM w+Complex.I=(2*Complex.I)/(1 - w):=by
 intro nM
 unfold nM
 field_simp [Fh hw]
 ring
lemma ac0 {w:ℂ} (hw:w≠1) :
 let nM (w:ℂ):ℂ:=Complex.I*(1+w)/(1 - w)
 nM w+Complex.I≠0:=by
 intro nM
 have ayL: ∀ {w:ℂ} (hw:w≠1),nM w+Complex.I=(2*Complex.I)/(1 - w):=@ayL
 rw [ayL hw]
 exact div_ne_zero (by simp) (Fh hw)
lemma af2 {w:ℂ} (hw:w≠1) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let nM (w:ℂ):ℂ:=Complex.I*(1+w)/(1 - w)
 bJ (nM w)=w:=by
 intro bJ nM
 have ac0: ∀ {w:ℂ} (hw:w≠1),nM w+Complex.I≠0:=@ac0
 unfold bJ;rw [div_eq_iff (ac0 hw)]
 unfold nM
 field_simp [Fh hw]
 ring
lemma ac1 {z:ℂ} (hz:0≤z.im) :
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 let nM (w:ℂ):ℂ:=Complex.I*(1+w)/(1 - w)
 nM (bJ z)=z:=by
 intro bJ nM
 have z4: ∀ {z:ℂ} (hz:0≤z.im),bJ z≠1:=@z4
 unfold nM;rw [div_eq_iff (Fh (z4 hz))]
 unfold bJ
 field_simp [uh hz]
 ring
lemma ayM {w:ℂ} (hw:w≠1) (hn: ‖w‖ ≤ 1) :
 let nM (w:ℂ):ℂ:=Complex.I*(1+w)/(1 - w)
 0≤(nM w).im:=by
 intro nM
 let bJ (z:ℂ):ℂ:=(z - Complex.I)/(z+Complex.I)
 have ac0: ∀ {w:ℂ} (hw:w≠1),nM w+Complex.I≠0:=@ac0
 have af2: ∀ {w:ℂ} (hw:w≠1),bJ (nM w)=w:=@af2
 have hh: ‖bJ (nM w)‖ ≤ 1:=by rw [af2 hw];exact hn
 unfold bJ at *;rw [norm_div] at hh
 have hb: ‖nM w - Complex.I‖ ≤ ‖nM w+Complex.I‖:=
  (div_le_one (norm_pos_iff.mpr (ac0 hw))).mp hh
 have hs:=LD (nM w)
 simp only [← Complex.sq_norm] at hs
 nlinarith [norm_nonneg (nM w - Complex.I)]
lemma awR :
 let nM (w:ℂ):ℂ:=Complex.I*(1+w)/(1 - w)
 ContinuousOn nM {w:ℂ | w≠1}:=by
 intro nM
 exact (continuous_const.mul (continuous_const.add continuous_id)).continuousOn.div
  (continuous_const.sub continuous_id).continuousOn (fun _ h=>Fh h)
section J
open scoped ENNReal NNReal
lemma Y4 :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 ∀ (aF:(∫⁻ p,g p ^ 2 ∂aR) < ∞),MemLp (fun z:ℂ=>(gL B g z).toReal) 2 volume:=by
 intro gBorel gBor B g hg
 intro jF aR gL aF
 exact Xw volume
  (A5 B hg) (Ek B g hg aF).ne
lemma bfe :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 ∀ (aF:(∫⁻ p,g p ^ 2 ∂aR) < ∞),MemLp (fun p:ℝ × ℝ=>(gL B g ⟨p.1,p.2⟩).toReal) 2 volume:=by
 intro gBorel gBor B g hg
 intro jF aR gL aF
 exact (Y4 B g hg aF).comp_measurePreserving
  (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd)
lemma bfc :
 let gBorel:MeasurableSpace Sphere:=borel _
 let gBor:BorelSpace Sphere:=⟨rfl⟩
 ∀ (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (hg:Measurable g),
 let jF (z:ℂ):ℝ:=4/(1 + ‖z‖ ^ 2) ^ 2
 let aR:Measure Sphere:=
  Measure.map ((↑):ℂ->Sphere)
   (volume.withDensity (fun z=>ENNReal.ofReal (jF z)))
 let gL (B:ℝ≥0) (g:Sphere->ℝ≥0∞) (z:ℂ):ℝ≥0∞:=
  (B:ℝ≥0∞)*ENNReal.ofReal (jF z)*g (z:Sphere)
 ∀ (aF:(∫⁻ p,g p ^ 2 ∂aR) < ∞),MemLp (fun p:(EuclideanSpace ℝ (Fin 2))=>(gL B g ⟨p 0,p 1⟩).toReal) 2 volume:=by
 intro gBorel gBor B g hg
 intro jF aR gL aF
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 have heq:(fun p:(EuclideanSpace ℝ (Fin 2))=>(gL B g ⟨p 0,p 1⟩).toReal) =
   (fun p:ℝ × ℝ=>(gL B g ⟨p.1,p.2⟩).toReal) ∘
    bk:=by
  funext p
  rfl
 rw [heq]
 exact (bfe B g hg aF).comp_measurePreserving
  zA
end J
lemma abo
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U:Set E} (hU:IsOpen U) {u v:E->ℝ}
  (hu:ContinuousOn u U) (hv:ContinuousOn v U)
  (he: ∀ x∈U,(u x:UnitAddCircle)=(v x:UnitAddCircle))
  {x:E} (hx:x∈U) :
  (fun y=>u y - v y)=ᶠ[𝓝 x] (fun _=>u x - v x):=by
 let a:=u x - v x - 1/2
 have bw:u x - v x∈Ioo a (a+1):=by dsimp [a];constructor <;> linarith
 have eb:=((hu.sub hv).continuousAt (hU.mem_nhds hx)).eventually
  (isOpen_Ioo.mem_nhds bw)
 filter_upwards [hU.mem_nhds hx,eb] with y hy hyI
 have eY:((u y - v y:ℝ):UnitAddCircle)=((u x - v x:ℝ):UnitAddCircle):=by
  rw [AddCircle.coe_sub,he y hy,sub_self,AddCircle.coe_sub,he x hx,sub_self]
 exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (Ioo_subset_Ico_self hyI)
  (Ioo_subset_Ico_self bw)).mp eY
lemma PR
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U:Set E} (hU:IsOpen U) {u v:E->ℝ}
  (hu:ContinuousOn u U) (hv:ContinuousOn v U)
  (he: ∀ x∈U,(u x:UnitAddCircle)=(v x:UnitAddCircle))
  {x:E} (hx:x∈U) :
  ContDiffAt ℝ (⊤: ℕ∞) (fun y=>u y - v y) x:=
 contDiffAt_const.congr_of_eventuallyEq
  (abo hU hu hv he hx)
lemma awx
  {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {u:E->ℝ} {x:E} (hu:ContDiffAt ℝ (⊤: ℕ∞) u x)
  (a:ℝ) (ha:(u x:UnitAddCircle)≠(a:UnitAddCircle)) :
  ContDiffAt ℝ (⊤: ℕ∞)
   (fun y=>(AddCircle.equivIco (1:ℝ) a (u y:UnitAddCircle):ℝ)) x:=by
 have eY: ¬ u x ≡ a [PMOD (1:ℝ)]:=AddCommGroup.not_modEq_iff_ne_mod_zmultiples.mpr ha
 have hconst:=(eventuallyEq_toIcoDiv_nhds (by norm_num:(0:ℝ)<1) a eY).comp_tendsto
  hu.continuousAt
 have heq:(fun y=>(AddCircle.equivIco (1:ℝ) a (u y:UnitAddCircle):ℝ))
   =ᶠ[𝓝 x] (fun y=>u y - (toIcoDiv (by norm_num:(0:ℝ)<1) a (u x):ℝ)):=by
  filter_upwards [hconst] with y hy
  change toIcoDiv (by norm_num:(0:ℝ)<1) a (u y) =
   toIcoDiv (by norm_num:(0:ℝ)<1) a (u x) at hy
  change toIcoMod (by norm_num:(0:ℝ)<1) a (u y)=_
  simp only [toIcoMod,hy,zsmul_eq_mul,mul_one]
 exact (hu.sub contDiffAt_const).congr_of_eventuallyEq heq
section J
open Metric
variable {X ι:Type}
variable [TopologicalSpace X]
set_option maxHeartbeats 480000 in
lemma asC
  (G:Set X) (u v:X->ℝ) {s:X} (hGs:s∈closure G)
  (hb: ∀x,u x∈Icc 0 1)
  (UR: ∀a b:ℝ,(∀ᶠ y in 𝓝[G] s,u y∈Icc a b) →
   ∀ᶠ x in 𝓝[G] s,v x∈Icc a b) :
  liminf u (𝓝[G] s)≤liminf v (𝓝[G] s) ∧
   limsup v (𝓝[G] s)≤limsup u (𝓝[G] s):=by
 let:NeBot (𝓝[G] s):=mem_closure_iff_nhdsWithin_neBot.mp hGs
 have hv:=UR 0 1 (Eventually.of_forall hb)
 have hul:IsBoundedUnder (· ≥ ·) (𝓝[G] s) u:=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun x=>(hb x).1)
 have huu:IsBoundedUnder (· ≤ ·) (𝓝[G] s) u:=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun x=>(hb x).2)
 have hvl:IsBoundedUnder (· ≥ ·) (𝓝[G] s) v:=
  isBoundedUnder_of_eventually_ge (hv.mono fun _ h=>h.1)
 have hvu:IsBoundedUnder (· ≤ ·) (𝓝[G] s) v:=
  isBoundedUnder_of_eventually_le (hv.mono fun _ h=>h.2)
 constructor
 ·apply (le_liminf_iff' hvu.isCoboundedUnder_ge hvl).2
  intro a ha
  have he: ∀ᶠ y in 𝓝[G] s,u y∈Icc a 1:=by
   filter_upwards [eventually_lt_of_lt_liminf ha hul] with y hy
   exact ⟨hy.le,(hb y).2⟩
  exact (UR a 1 he).mono fun _ h=>h.1
 ·apply (limsup_le_iff' hvl.isCoboundedUnder_le hvu).2
  intro b hb'
  have he: ∀ᶠ y in 𝓝[G] s,u y∈Icc 0 b:=by
   filter_upwards [eventually_lt_of_limsup_lt hb' huu] with y hy
   exact ⟨(hb y).1,hy.le⟩
  exact (UR 0 b he).mono fun _ h=>h.2
end J
section J
open Metric
open scoped Convolution
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
 [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
 (μ:Measure E) [μ.IsAddHaarMeasure]
lemma XF
  (β:ContDiffBump (0:E)) {u:E->ℝ} (hu:AEStronglyMeasurable u μ)
  {x:E} {a b:ℝ} (hb: ∀y∈ball x β.rOut,u y∈Icc a b) :
  ((β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,μ] u) x)∈Icc a b:=by
 have hab:a≤b:=(hb x (mem_ball_self β.rOut_pos)).1.trans
  (hb x (mem_ball_self β.rOut_pos)).2
 have hr:0≤(b - a)/2:=by linarith
 have ff: ∀y∈ball x β.rOut,dist (u y) ((a+b)/2)≤(b - a)/2:=by
  intro y hy
  obtain ⟨hya,hyb⟩:=hb y hy
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith
 have h:=dist_convolution_le hr (β.support_normed_eq.subset)
  β.nonneg_normed β.integral_normed hu ff
 rw [Real.dist_eq,abs_le] at h
 constructor <;> linarith [h.1,h.2]
lemma a6O
  [HasContDiffBump E] (β:ContDiffBump (0:E)) {u:E->ℝ} {x:E} {c:ℝ}
  (hc: ∀y∈ball x β.rOut,u y=c) :
  ((β.normed μ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,μ] u) x)=c:=by
 rw [β.normed_convolution_eq_right (fun y hy=>(hc y hy).trans
  (hc x (mem_ball_self β.rOut_pos)).symm)]
 exact hc x (mem_ball_self β.rOut_pos)
end J
end S_arxiv_2603_15098
namespace DeGiorgi
section J
open Metric Topology Matrix
open scoped ENNReal NNReal Convolution Pointwise
variable {d:ℕ} [NeZero d]
omit [NeZero d] in
lemma aeE
  {K Ω:Set (EuclideanSpace ℝ (Fin d))}
  (hK:IsCompact K) (hΩ:IsOpen Ω) (qS:K⊆Ω) :
  ∃ η:(EuclideanSpace ℝ (Fin d))->ℝ,
   ContDiff ℝ (⊤: ℕ∞) η ∧
   HasCompactSupport η ∧
   Set.range η⊆Set.Icc (0:ℝ) 1 ∧
   (∀ x∈K,η x=1) ∧
   tsupport η⊆Ω:=by
 obtain ⟨δ,AN,uz⟩:=hK.exists_cthickening_subset_open hΩ qS
 rcases exists_contMDiff_support_eq_eq_one_iff
   (I:=modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin d))) (s:=Metric.thickening δ K) (t:=K)
   isOpen_thickening hK.isClosed (self_subset_thickening AN K) with
  ⟨η,HL,VM,aik,aWK⟩
 refine ⟨η,contMDiff_iff_contDiff.mp HL,?_,VM,?_,?_⟩
 ·apply HasCompactSupport.intro' (K:=Metric.cthickening δ K)
  ·exact hK.cthickening (r:=δ)
  ·simpa using (isClosed_cthickening:IsClosed (Metric.cthickening δ K))
  ·intro x hx
   have hxt:x∉tsupport η:=by
    intro hxt
    have aUK:x∈closure (Metric.thickening δ K):=by
     rw [tsupport,aik] at hxt
     exact hxt
    exact hx ((Metric.closure_thickening_subset_cthickening δ K) aUK)
   exact image_eq_zero_of_notMem_tsupport hxt
 ·intro x hx
  exact (aWK x).1 hx
 ·rw [tsupport,aik]
  exact Metric.closure_thickening_subset_cthickening δ K |>.trans uz
omit [NeZero d] in
lemma sv
  {Ω:Set (EuclideanSpace ℝ (Fin d))} {f:(EuclideanSpace ℝ (Fin d))->ℝ}
  (aq:tsupport f⊆Ω) {x:(EuclideanSpace ℝ (Fin d))} (hx:x∉Ω) :
  f x=0:=by
 by_cases hfx:f x=0
 ·exact hfx
 ·exfalso
  exact hx (aq (subset_tsupport f (mem_support.mpr hfx)))
lemma aeS
  {Ω:Set (EuclideanSpace ℝ (Fin d))} {f:(EuclideanSpace ℝ (Fin d))->ℝ}
  (hf:ContDiff ℝ (⊤: ℕ∞) f)
  (aq:tsupport f⊆Ω) {x:(EuclideanSpace ℝ (Fin d))} (hx:x∉Ω) (i:Fin d) :
  (fderiv ℝ f x) (EuclideanSpace.single i 1)=0:=by
 let _:=(inferInstance:NeZero d)
 let _:=hf
 apply sv
  (Ω:=Ω)
  (f:=fun y=>(fderiv ℝ f y) (EuclideanSpace.single i 1))
 ·exact (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single i (1:ℝ))).trans aq
 ·exact hx
omit [NeZero d] in
lemma biy
  {κ u:(EuclideanSpace ℝ (Fin d))->ℝ} {r:ℝ}
  (hκ:Function.support κ⊆Metric.closedBall (0:(EuclideanSpace ℝ (Fin d))) r)
  (hu:HasCompactSupport u) :
  tsupport (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u)
   ⊆ Metric.cthickening r (tsupport u):=by
 let _:=hu
 have fA :
   Function.support (κ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u)
    ⊆ Function.support κ+Function.support u:=
  support_convolution_subset (L:=ContinuousLinearMap.lsmul ℝ ℝ) (μ:=volume)
 have hsum :
   Function.support κ+Function.support u⊆Metric.cthickening r (tsupport u):=by
  intro x hx
  rcases Set.mem_add.mp hx with ⟨a,ha,b,hb,rfl⟩
  have aL2:a∈Metric.closedBall (0:(EuclideanSpace ℝ (Fin d))) r:=hκ ha
  have aMG:b∈tsupport u:=subset_tsupport u hb
  refine Metric.mem_cthickening_of_dist_le (x:=a+b) (y:=b) (δ:=r)
   (tsupport u) aMG ?_
  simpa [Metric.mem_closedBall,dist_eq_norm,sub_eq_add_neg,add_comm,add_left_comm,add_assoc]
   using aL2
 simpa [tsupport] using
  closure_minimal (fA.trans hsum) isClosed_cthickening
omit [NeZero d] in
lemma O0
  (φ:ContDiffBump (0:(EuclideanSpace ℝ (Fin d)))) {u:(EuclideanSpace ℝ (Fin d))->ℝ}
  (hu:HasCompactSupport u) :
  tsupport ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u)
   ⊆ Metric.cthickening φ.rOut (tsupport u):=
 biy
  (r:=φ.rOut)
  (fun x hx=>(Metric.mem_ball.1 ((by simpa [φ.support_normed_eq] using hx))).le)
  hu
omit [NeZero d] in
lemma apX :
 let ca {d:ℕ} (n:ℕ):ContDiffBump (0:(EuclideanSpace ℝ (Fin d))):={
  rIn:=(((n:ℝ)+1)⁻¹)/2
  rOut:=((n:ℝ)+1)⁻¹
  rIn_pos:=by positivity
  rIn_lt_rOut:=by
   have bkw:0<(((n:ℝ)+1)⁻¹:ℝ):=by positivity
   nlinarith}
 Tendsto (fun n=>(ca (d:=d) n).rOut) atTop (nhds 0):=by
 intro ca
 have h :
   Tendsto (fun n:ℕ=>(((n:ℝ)+1):ℝ)⁻¹) atTop (nhds (0:ℝ)):=
  by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
 simpa [ca] using h
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma azo
  (φ:ContDiffBump (0:(EuclideanSpace ℝ (Fin d))))
  {p:ℝ} (hp:1≤p) {f:(EuclideanSpace ℝ (Fin d))->ℝ}
  (hf:MemLp f (ENNReal.ofReal p) volume) :
  eLpNorm ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f)
   (ENNReal.ofReal p) volume ≤
  eLpNorm f (ENNReal.ofReal p) volume:=by
 let ψ:(EuclideanSpace ℝ (Fin d))->ℝ:=φ.normed volume
 let ρ:(EuclideanSpace ℝ (Fin d))->ℝ≥0∞:=fun y=>ENNReal.ofReal (ψ y)
 let ν:Measure (EuclideanSpace ℝ (Fin d)):=volume.withDensity ρ
 have CV:0<p:=lt_of_lt_of_le zero_lt_one hp
 have hp0:ENNReal.ofReal p≠0:=by
  exact ne_of_gt (ENNReal.ofReal_pos.mpr CV)
 have Me:(ENNReal.ofReal p).toReal=p:=by
  simp [CV.le]
 have MJ:Measurable ρ:=by
  exact φ.continuous_normed.measurable.ennreal_ofReal
 have HO: ∀ᵐ y ∂volume,ρ y < ∞:=by
  filter_upwards with y
  simp [ρ]
 have bkN: ∀ᵐ y ∂volume,ρ y ≠ ∞:=by
  filter_upwards [HO] with y hy
  exact hy.ne
 have bkM:IsProbabilityMeasure ν:=by
  refine ⟨?_⟩
  rw [show ν=volume.withDensity ρ by rfl,withDensity_apply _ MeasurableSet.univ]
  rw [Measure.restrict_univ]
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
   φ.integrable_normed (Filter.Eventually.of_forall φ.nonneg_normed)]
  simpa [ρ,ψ] using φ.integral_normed (μ:=volume)
 have LR:LocallyIntegrable f volume:=by
  exact hf.locallyIntegrable (by simpa using (ENNReal.ofReal_le_ofReal hp:ENNReal.ofReal (1:ℝ)≤ENNReal.ofReal p))
 have TC:Integrable (fun x => ‖f x‖ ^ p) volume:=by
  simpa [Me] using hf.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
 have aiI:Integrable ψ volume:=by
  simpa [ψ] using φ.integrable_normed
 have V4:Continuous ψ:=by
  simpa [ψ] using φ.continuous_normed
 have V5:HasCompactSupport ψ:=by
  simpa [ψ] using φ.hasCompactSupport_normed (μ:=volume)
 have agn :
   Continuous (((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f):(EuclideanSpace ℝ (Fin d))->ℝ):=by
  exact V5.continuous_convolution_left (L:=ContinuousLinearMap.lsmul ℝ ℝ) V4 LR
 have ahf :
   ∀ x:(EuclideanSpace ℝ (Fin d)),
    ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x)‖ ^ p ≤
     (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (fun y => ‖f y‖ ^ p)) x:=by
  intro x
  have SO :
    ConvolutionExistsAt ψ f x (ContinuousLinearMap.lsmul ℝ ℝ) volume:=by
   exact (V5.convolutionExists_left (L:=ContinuousLinearMap.lsmul ℝ ℝ) V4 LR) x
  have aNa :
    ConvolutionExistsAt ψ (fun y => ‖f y‖ ^ p) x (ContinuousLinearMap.lsmul ℝ ℝ) volume:=by
   exact (V5.convolutionExists_left
    (L:=ContinuousLinearMap.lsmul ℝ ℝ) V4 TC.locallyIntegrable) x
  have aNB :
    ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x) = ∫ y,f (x - y) ∂ν:=by
   rw [show ν=volume.withDensity ρ by rfl]
   rw [integral_withDensity_eq_integral_toReal_smul MJ HO]
   rw [MeasureTheory.convolution_def]
   refine integral_congr_ae ?_
   filter_upwards with y
   simp [ρ,ψ,ContinuousLinearMap.lsmul_apply,smul_eq_mul,φ.nonneg_normed y,mul_comm]
  have aLU :
    Integrable (fun y=>(ρ y).toReal * ‖f (x - y)‖) volume:=by
   refine SO.integrable.norm.congr ?_
   filter_upwards with y
   simp [ρ,ψ,ContinuousLinearMap.lsmul_apply,smul_eq_mul,φ.nonneg_normed y]
  have aLT :
    Integrable (fun y => ‖f (x - y)‖) ν:=by
   exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' MJ HO).2 <| by
    simpa [ρ,ψ,φ.nonneg_normed] using aLU
  have aLW :
    Integrable (fun y=>(ρ y).toReal * ‖f (x - y)‖ ^ p) volume:=by
   refine aNa.integrable.congr ?_
   filter_upwards with y
   simp [ρ,ψ,ContinuousLinearMap.lsmul_apply,smul_eq_mul,φ.nonneg_normed y,mul_comm]
  have aLV :
    Integrable (fun y => ‖f (x - y)‖ ^ p) ν:=by
   exact (MeasureTheory.integrable_withDensity_iff_integrable_smul' MJ HO).2 <| by
    simpa [ρ,ψ,φ.nonneg_normed] using aLW
  have aRf: ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x)‖ ≤ ∫ y,‖f (x - y)‖ ∂ν:=by
   rw [aNB]
   exact MeasureTheory.norm_integral_le_integral_norm _
  have aKu :
    (∫ y,‖f (x - y)‖ ∂ν) ^ p ≤ ∫ y,‖f (x - y)‖ ^ p ∂ν:=by
   have sU:ConvexOn ℝ (Set.Ici 0) (fun t:ℝ=>t ^ p):=convexOn_rpow hp
   have dZ:ContinuousOn (fun t:ℝ=>t ^ p) (Set.Ici (0:ℝ)):=by
    exact continuousOn_id.rpow_const (by
     intro t ht
     exact Or.inr CV.le)
   have bw: ∀ᵐ y ∂ν,‖f (x - y)‖ ∈ Set.Ici (0:ℝ):=by
    filter_upwards with y
    exact norm_nonneg _
   exact sU.map_integral_le dZ isClosed_Ici bw aLT aLV
  calc
   ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x)‖ ^ p
     ≤ (∫ y,‖f (x - y)‖ ∂ν) ^ p:=by
      exact Real.rpow_le_rpow (norm_nonneg _) aRf CV.le
   _ ≤ ∫ y,‖f (x - y)‖ ^ p ∂ν:=aKu
   _ = ∫ y,ψ y * ‖f (x - y)‖ ^ p ∂volume:=by
      rw [show ν=volume.withDensity ρ by rfl]
      rw [integral_withDensity_eq_integral_toReal_smul MJ HO]
      refine integral_congr_ae ?_
      filter_upwards with y
      simp [ρ,ψ,φ.nonneg_normed y,mul_comm]
   _=(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (fun y => ‖f y‖ ^ p)) x:=by
      simp [MeasureTheory.convolution_def,ContinuousLinearMap.lsmul_apply,mul_comm]
 have ago :
   Integrable (ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (fun y => ‖f y‖ ^ p)) volume:=by
  exact aiI.integrable_convolution (L:=ContinuousLinearMap.lsmul ℝ ℝ) TC
 have ahj :
   Integrable (fun x =>
    ‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x)‖ ^ p) volume:=by
  refine Integrable.mono' ago ?_ ?_
  ·exact (agn.norm.rpow_const (by intro x;exact Or.inr CV.le)).aestronglyMeasurable
  ·filter_upwards with x
   have ma:0 ≤ |((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x)| ^ p:=by
    positivity
   simpa [Real.norm_eq_abs,abs_of_nonneg ma] using ahf x
 have aLS :
   ∫ x,‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x)‖ ^ p ∂volume ≤
    ∫ x,(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (fun y => ‖f y‖ ^ p)) x ∂volume:=by
  refine integral_mono_ae ahj ago ?_
  filter_upwards with x
  exact ahf x
 have aLI :
   ∫ x,(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (fun y => ‖f y‖ ^ p)) x ∂volume =
    ∫ x,‖f x‖ ^ p ∂volume:=by
  calc
   ∫ x,(ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] (fun y => ‖f y‖ ^ p)) x ∂volume
     = (∫ x,ψ x ∂volume)*(∫ x,‖f x‖ ^ p ∂volume):=by
       simpa [ContinuousLinearMap.lsmul_apply,mul_comm,mul_left_comm,mul_assoc] using
        (MeasureTheory.integral_convolution
         (L:=ContinuousLinearMap.lsmul ℝ ℝ)
         (μ:=volume) (ν:=volume) aiI TC)
   _ = ∫ x,‖f x‖ ^ p ∂volume:=by
      simp [ψ,φ.integral_normed (μ:=volume)]
 have aNz :
   MemLp ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f):(EuclideanSpace ℝ (Fin d))->ℝ)
    (ENNReal.ofReal p) volume:=by
  exact (MeasureTheory.integrable_norm_rpow_iff
   agn.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top).1 <| by
    simpa [Me] using ahj
 calc
  eLpNorm ((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f):(EuclideanSpace ℝ (Fin d))->ℝ)
    (ENNReal.ofReal p) volume
   = ENNReal.ofReal ((∫ x,‖((ψ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x)‖ ^ p ∂volume) ^ p⁻¹):=by
     simpa [Me] using
      aNz.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
  _≤ENNReal.ofReal ((∫ x,‖f x‖ ^ p ∂volume) ^ p⁻¹):=by
     apply ENNReal.ofReal_le_ofReal
     refine Real.rpow_le_rpow ?_ (aLS.trans_eq aLI) ?_
     ·exact integral_nonneg fun _=>by positivity
     ·exact inv_nonneg.mpr CV.le
  _=eLpNorm f (ENNReal.ofReal p) volume:=by
     symm
     simpa [Me] using hf.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.ofReal_ne_top
omit [NeZero d] in
lemma a6N
  (φ:ContDiffBump (0:(EuclideanSpace ℝ (Fin d)))) {f g:(EuclideanSpace ℝ (Fin d))->ℝ}
  (LR:LocallyIntegrable f volume) (aPf:LocallyIntegrable g volume) :
  (fun x =>
   ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
    ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x) =
  (fun x =>
   ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] fun y=>f y - g y) x):=by
 ext x
 have SO:=(φ.hasCompactSupport_normed (μ:=volume)).convolutionExists_left
  (L:=ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed LR
 have aM9:=(φ.hasCompactSupport_normed (μ:=volume)).convolutionExists_left
  (L:=ContinuousLinearMap.lsmul ℝ ℝ) φ.continuous_normed aPf
 have hf_int :
   Integrable (fun t=>φ.normed volume t*f (x - t)) volume:=by
  exact (SO x).congr <| Eventually.of_forall fun t=>by
   simp [ContinuousLinearMap.lsmul_apply,smul_eq_mul]
 have hg_int :
   Integrable (fun t=>φ.normed volume t*g (x - t)) volume:=by
  exact (aM9 x).congr <| Eventually.of_forall fun t=>by
   simp [ContinuousLinearMap.lsmul_apply,smul_eq_mul]
 simp only [MeasureTheory.convolution_def,ContinuousLinearMap.lsmul_apply,smul_eq_mul]
 rw [← integral_sub hf_int hg_int]
 congr 1
 ext t
 ring
omit [NeZero d] in
lemma azp
  (φ:ContDiffBump (0:(EuclideanSpace ℝ (Fin d))))
  {p:ℝ} (hp:1≤p) {f g:(EuclideanSpace ℝ (Fin d))->ℝ}
  (hf:MemLp f (ENNReal.ofReal p) volume)
  (hg:MemLp g (ENNReal.ofReal p) volume) :
  eLpNorm
   (fun x =>
    ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
     ((φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
   (ENNReal.ofReal p) volume ≤
   eLpNorm (fun x=>f x - g x) (ENNReal.ofReal p) volume:=by
 rw [a6N (d:=d) φ
  (hf.locallyIntegrable (by
   simpa using (ENNReal.ofReal_le_ofReal hp:ENNReal.ofReal (1:ℝ)≤ENNReal.ofReal p)))
  (hg.locallyIntegrable (by
   simpa using (ENNReal.ofReal_le_ofReal hp:ENNReal.ofReal (1:ℝ)≤ENNReal.ofReal p)))]
 exact azo (d:=d) φ hp (hf.sub hg)
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma bhA {p:ℝ} (hp:1≤p) {g:(EuclideanSpace ℝ (Fin d))->ℝ} (agH:Continuous g) (Ah:HasCompactSupport g) :
 let ca {d:ℕ} (n:ℕ):ContDiffBump (0:(EuclideanSpace ℝ (Fin d))):={
  rIn:=(((n:ℝ)+1)⁻¹)/2
  rOut:=((n:ℝ)+1)⁻¹
  rIn_pos:=by positivity
  rIn_lt_rOut:=by
   have bkw:0<(((n:ℝ)+1)⁻¹:ℝ):=by positivity
   nlinarith}
 Tendsto
   (fun n =>
    eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
       g x)
     (ENNReal.ofReal p) volume)
   atTop (nhds 0):=by
 intro ca
 let _:=hp
 let S:Set (EuclideanSpace ℝ (Fin d)):=Metric.cthickening 1 (tsupport g)
 let T:Set (EuclideanSpace ℝ (Fin d)):=Metric.cthickening (1+1) (tsupport g)
 have afQ:IsCompact S:=Ah.isCompact.cthickening (r:=1)
 have aLd:IsCompact T:=Ah.isCompact.cthickening (r:=1+1)
 have aK7:MeasurableSet S:=afQ.measurableSet
 have aK6:volume S < ∞:=afQ.measure_lt_top
 have aK8:S⊆T:=by
  simpa [S,T] using (cthickening_mono (show (1:ℝ)≤1+1 by norm_num) (tsupport g))
 have aPg:Function.support g⊆S:=by
  intro x hx
  exact Metric.mem_cthickening_of_dist_le (x:=x) (y:=x) (δ:=1)
   (tsupport g) (subset_tsupport g hx) (by simp)
 have huc:UniformContinuousOn g T:=aLd.uniformContinuousOn_of_continuous agH.continuousOn
 refine ENNReal.tendsto_nhds_zero.2 ?_
 intro ε hε
 by_cases AQ:ε = ∞
 ·filter_upwards with n
  simp [AQ]
 let εr:ℝ:=ε.toReal
 have VK:0<εr:=ENNReal.toReal_pos hε.ne' AQ
 let M:ℝ≥0∞:=volume S ^ ((1:ℝ)/(ENNReal.ofReal p).toReal)
 have aKJ:M ≠ ∞:=by
  simp [M,aK6.ne]
 let C:ℝ:=M.toReal+1
 have bjZ:0<C:=by
  have aKI:0≤M.toReal:=ENNReal.toReal_nonneg
  dsimp [C]
  linarith
 let ε0:ℝ:=εr/C
 have VJ:0<ε0:=by
  dsimp [ε0]
  positivity
 rcases Metric.uniformContinuousOn_iff.mp huc ε0 VJ with ⟨δ0,aWr,MB⟩
 let δ:ℝ:=min δ0 1
 have AN:0<δ:=by
  dsimp [δ]
  exact lt_min aWr zero_lt_one
 have bh :
   ∀ᶠ n in atTop,(ca (d:=d) n).rOut<δ:=by
  exact (tendsto_order.1 apX).2 _ AN
 filter_upwards [bh] with n hn
 have Ur:(ca (d:=d) n).rOut≤1:=by
  exact le_trans hn.le (min_le_right _ _)
 have aNA :
   Function.support
     (((ca (d:=d) n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g)
    ⊆ S:=by
  intro x hx
  have hts :
    tsupport
      (((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g))
     ⊆ S:=by
   refine (O0 (d:=d) (ca (d:=d) n) Ah).trans ?_
   simpa [S] using cthickening_mono Ur (tsupport g)
  exact hts (subset_tsupport _ hx)
 have ff :
   ∀ x:(EuclideanSpace ℝ (Fin d)),
    dist
      (((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
      (g x)≤ε0:=by
  intro x
  by_cases hx:x∈S
  ·have hxT:x∈T:=aK8 hx
   refine (ca (d:=d) n).dist_normed_convolution_le agH.aestronglyMeasurable ?_
   intro y hy
   have hyT:y∈T:=by
    have hyS :
      y∈Metric.cthickening 1 S:=by
     refine Metric.mem_cthickening_of_dist_le (x:=y) (y:=x) (δ:=1) S hx ?_
     exact le_trans hy.le Ur
    have aU3:y∈Metric.cthickening 1 (Metric.cthickening 1 (tsupport g)):=by
     simpa [S] using hyS
    have aU4:y∈Metric.cthickening (1+1) (tsupport g):=by
     simpa [S,cthickening_cthickening (show (0:ℝ)≤1 by positivity)
      (show (0:ℝ)≤1 by positivity) (tsupport g)] using aU3
    simpa [T] using aU4
   exact (MB y hyT x hxT (lt_of_lt_of_le hy (le_trans hn.le (min_le_left _ _)))).le
  ·have aNC :
     (((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)=0:=by
    exact sv
     (Ω:=S)
     ((O0 (d:=d) (ca (d:=d) n) Ah).trans
      (by simpa [S] using cthickening_mono Ur (tsupport g)))
     hx
   have hgx:g x=0:=sv (Ω:=S)
    (show tsupport g⊆S by
     intro y hy
     exact Metric.mem_cthickening_of_dist_le (x:=y) (y:=y) (δ:=1)
      (tsupport g) hy (by simp))
    hx
   simp [aNC,hgx,VJ.le]
 have hbound :
   eLpNorm
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
      g x)
    (ENNReal.ofReal p) volume≤ENNReal.ofReal ε0*M:=by
  refine eLpNorm_sub_le_of_dist_bdd
   (μ:=volume) (p:=ENNReal.ofReal p) (s:=S) (hp:=by simp)
   aK7 VJ.le ff ?_ ?_
  ·intro x hx
   exact aNA hx
  ·exact aPg
 have aOQ :
   ENNReal.ofReal ε0*M<ε:=by
  have aKH:M=ENNReal.ofReal (M.toReal):=by
   exact (ENNReal.ofReal_toReal aKJ).symm
  have aQE:ε0*M.toReal<εr:=by
   dsimp [ε0,C]
   have aO3:M.toReal/(M.toReal+1)<1:=by
    have aKI:0≤M.toReal:=ENNReal.toReal_nonneg
    have aNS:0<M.toReal+1:=by linarith
    have aRl:M.toReal<M.toReal+1:=by linarith
    exact (div_lt_one aNS).2 aRl
   have aQ0:εr*(M.toReal/(M.toReal+1))<εr:=by
    simpa [mul_comm,mul_left_comm,mul_assoc] using
     (mul_lt_mul_of_pos_left aO3 VK)
   have aM4 :
     εr/(M.toReal+1)*M.toReal=εr*(M.toReal/(M.toReal+1)):=by
    field_simp [show M.toReal+1≠0 by linarith]
   simpa [aM4] using aQ0
  have aQD :
    ENNReal.ofReal ε0*M<ENNReal.ofReal εr:=by
   rw [aKH,← ENNReal.ofReal_mul (show 0≤ε0 by positivity),
    ENNReal.ofReal_lt_ofReal_iff VK]
   exact aQE
  simpa [εr,AQ] using aQD
 exact hbound.trans aOQ.le
set_option maxHeartbeats 1800000 in
omit [NeZero d] in
lemma Zs {p:ℝ} (hp:1≤p) {f:(EuclideanSpace ℝ (Fin d))->ℝ} (hf:MemLp f (ENNReal.ofReal p) volume) :
 let ca {d:ℕ} (n:ℕ):ContDiffBump (0:(EuclideanSpace ℝ (Fin d))):={
  rIn:=(((n:ℝ)+1)⁻¹)/2
  rOut:=((n:ℝ)+1)⁻¹
  rIn_pos:=by positivity
  rIn_lt_rOut:=by
   have bkw:0<(((n:ℝ)+1)⁻¹:ℝ):=by positivity
   nlinarith}
 Tendsto
   (fun n =>
    eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
       f x)
     (ENNReal.ofReal p) volume)
   atTop (nhds 0):=by
 intro ca
 refine ENNReal.tendsto_nhds_zero.2 ?_
 intro ε hε
 by_cases AQ:ε = ∞
 ·filter_upwards with n
  simp [AQ]
 let εr:ℝ:=ε.toReal
 have VK:0<εr:=ENNReal.toReal_pos hε.ne' AQ
 have aii:0<εr/3:=by positivity
 obtain ⟨g,Ah,agI,hfg⟩:=
  hf.exist_eLpNorm_sub_le (by simp) (by
   simpa using (ENNReal.ofReal_le_ofReal hp:ENNReal.ofReal (1:ℝ)≤ENNReal.ofReal p))
   aii
 have sZ:MemLp g (ENNReal.ofReal p) volume:=
  agI.continuous.memLp_of_hasCompactSupport Ah
 have gI :
   Tendsto
    (fun n =>
     eLpNorm
      (fun x =>
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
        g x)
      (ENNReal.ofReal p) volume)
    atTop (nhds 0):=
  bhA (d:=d) hp agI.continuous Ah
 have aNy :
   ∀ n,
    eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
     (ENNReal.ofReal p) volume ≤
     eLpNorm (fun x=>f x - g x) (ENNReal.ofReal p) volume:=by
  intro n
  exact azp (d:=d) (ca (d:=d) n) hp hf sZ
 filter_upwards [ENNReal.tendsto_nhds_zero.1 gI (ENNReal.ofReal (εr/3))
   (ENNReal.ofReal_pos.mpr aii)] with n hn
 have rQ:(1:ℝ≥0∞)≤ENNReal.ofReal p:=by
  simpa using (ENNReal.ofReal_le_ofReal hp:ENNReal.ofReal (1:ℝ)≤ENNReal.ofReal p)
 have aJi :
   Continuous
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume]
       (fun y=>f y - g y)) x):=by
  exact (ca (d:=d) n).hasCompactSupport_normed.continuous_convolution_left
   (L:=ContinuousLinearMap.lsmul ℝ ℝ)
   (ca (d:=d) n).continuous_normed ((hf.sub sZ).locallyIntegrable rQ)
 have afv :
   Continuous
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x):=by
  exact (ca (d:=d) n).hasCompactSupport_normed.continuous_convolution_left
   (L:=ContinuousLinearMap.lsmul ℝ ℝ)
   (ca (d:=d) n).continuous_normed (sZ.locallyIntegrable rQ)
 have aJ7 :
   Continuous
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x):=by
  exact (ca (d:=d) n).hasCompactSupport_normed.continuous_convolution_left
   (L:=ContinuousLinearMap.lsmul ℝ ℝ)
   (ca (d:=d) n).continuous_normed (hf.locallyIntegrable rQ)
 have bjY :
   AEStronglyMeasurable
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume]
       (fun y=>f y - g y)) x)
    volume:=aJi.aestronglyMeasurable
 have afI :
   AEStronglyMeasurable
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
    volume:=aJ7.aestronglyMeasurable.sub afv.aestronglyMeasurable
 have afw :
   AEStronglyMeasurable
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
      g x)
    volume:=afv.aestronglyMeasurable.sub sZ.aestronglyMeasurable
 have aJA :
   AEStronglyMeasurable (fun x=>g x - f x) volume:=
  sZ.aestronglyMeasurable.sub hf.aestronglyMeasurable
 have Mu :
   eLpNorm
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
      f x)
    (ENNReal.ofReal p) volume ≤
   eLpNorm
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
    (ENNReal.ofReal p) volume +
   eLpNorm
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
      g x)
    (ENNReal.ofReal p) volume +
   eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume:=by
  have aNQ :
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
      f x) =
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x) +
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
      g x) +
    (fun x=>g x - f x):=by
   ext x
   simp [sub_eq_add_neg,add_assoc,add_comm]
   ring
  rw [aNQ]
  calc
   eLpNorm
     ((fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x) +
      (fun x =>
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
        g x) +
      (fun x=>g x - f x))
     (ENNReal.ofReal p) volume
     ≤
    eLpNorm
      ((fun x =>
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
        ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x) +
      (fun x =>
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
        g x))
      (ENNReal.ofReal p) volume +
     eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume:=by
     exact eLpNorm_add_le (afI.add afw) aJA rQ
   _ ≤
    eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
     (ENNReal.ofReal p) volume +
    eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
       g x)
     (ENNReal.ofReal p) volume +
    eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume:=by
     gcongr
     exact eLpNorm_add_le afI afw rQ
 have ph :
   eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
     (ENNReal.ofReal p) volume +
    eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
       g x)
     (ENNReal.ofReal p) volume +
    eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume ≤
   (ENNReal.ofReal (εr/3)+ENNReal.ofReal (εr/3))+ENNReal.ofReal (εr/3):=by
  have agC:eLpNorm (fun x=>f x - g x) (ENNReal.ofReal p) volume≤ENNReal.ofReal (εr/3):=by
   simpa [sub_eq_add_neg,add_comm] using! hfg
  have bkh:eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume≤ENNReal.ofReal (εr/3):=by
   have hEq :
     eLpNorm (fun x=>f x - g x) (ENNReal.ofReal p) volume =
      eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume:=by
    simpa [sub_eq_add_neg] using!
     (eLpNorm_sub_comm (fun x=>f x) (fun x=>g x) (ENNReal.ofReal p) volume)
   rw [← hEq]
   exact agC
  have bkf :
    eLpNorm
      (fun x =>
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
        ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
      (ENNReal.ofReal p) volume ≤
     ENNReal.ofReal (εr/3):=(aNy n).trans agC
  calc
   eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
     (ENNReal.ofReal p) volume +
    eLpNorm
     (fun x =>
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
       g x)
     (ENNReal.ofReal p) volume +
    eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume
     ≤
    ENNReal.ofReal (εr/3) +
     eLpNorm
      (fun x =>
       ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
        g x)
      (ENNReal.ofReal p) volume +
     eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume:=by
      gcongr
   _≤ENNReal.ofReal (εr/3)+ENNReal.ofReal (εr/3) +
      eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume:=by
      gcongr
   _≤ENNReal.ofReal (εr/3)+ENNReal.ofReal (εr/3) +
      ENNReal.ofReal (εr/3):=by
      gcongr
   _=(ENNReal.ofReal (εr/3)+ENNReal.ofReal (εr/3)) +
      ENNReal.ofReal (εr/3):=by ac_rfl
 calc
  eLpNorm
   (fun x =>
    ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
     f x)
   (ENNReal.ofReal p) volume
    ≤
   eLpNorm
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] f) x -
      ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x)
    (ENNReal.ofReal p) volume +
   eLpNorm
    (fun x =>
     ((ca (d:=d) n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x -
      g x)
    (ENNReal.ofReal p) volume +
   eLpNorm (fun x=>g x - f x) (ENNReal.ofReal p) volume:=Mu
  _≤(ENNReal.ofReal (εr/3)+ENNReal.ofReal (εr/3))+ENNReal.ofReal (εr/3):=ph
  _≤ε:=by
    have hsum:(εr/3+εr/3)+εr/3=εr:=by ring
    rw [← ENNReal.ofReal_add (by positivity:0≤εr/3) (by positivity:0≤εr/3),
     ← ENNReal.ofReal_add (by positivity:0≤εr/3+εr/3) (by positivity:0≤εr/3)]
    simp [hsum,εr,AQ]
omit [NeZero d] in
set_option maxHeartbeats 480000 in
lemma acx {u g φ:(EuclideanSpace ℝ (Fin d))->ℝ} {i:Fin d} :
 let jH {d:ℕ} (i:Fin d) (g f:(EuclideanSpace ℝ (Fin d))->ℝ) (Ω:Set (EuclideanSpace ℝ (Fin d))):Prop:=
  ∀ φ:(EuclideanSpace ℝ (Fin d))->ℝ,
   ContDiff ℝ (⊤: ℕ∞) φ →
   HasCompactSupport φ →
   tsupport φ⊆Ω →
   ∫ x in Ω,f x*(fderiv ℝ φ x) (EuclideanSpace.single i 1) =
    -∫ x in Ω,g x*φ x
 ∀ (rV:jH i g u Set.univ) (jO:ContDiff ℝ (⊤: ℕ∞) φ) (pq:HasCompactSupport φ),∀ x,
   ((fun y=>(fderiv ℝ φ y) (EuclideanSpace.single i 1))
     ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u) x =
    (φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x:=by
 intro jH rV jO pq
 intro x
 let T:Homeomorph (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)):=(Homeomorph.neg (EuclideanSpace ℝ (Fin d))).trans (Homeomorph.addLeft x)
 let ψ:(EuclideanSpace ℝ (Fin d))->ℝ:=φ∘T
 have V6:ContDiff ℝ (⊤: ℕ∞) ψ:=by
  simpa [ψ,T,Function.comp,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using!
   jO.comp (contDiff_const.add contDiff_id.neg)
 have V3:HasCompactSupport ψ:=by
  simpa [ψ,T,Function.comp] using pq.comp_homeomorph T
 have key:=rV ψ V6 V3 (by simp)
 have dJ :
   ∀ t,
    (fderiv ℝ ψ t) (EuclideanSpace.single i 1) =
     - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1):=by
  intro t
  have hfd :
    HasFDerivAt ψ
     (((fderiv ℝ φ (x + -t)).comp ((0:(EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) - 1)):(EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ) t:=by
   simpa [ψ,T,Function.comp,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using!
    ((jO.differentiable
      (show (((⊤: ℕ∞):WithTop ℕ∞))≠0 by simp) (x + -t)).hasFDerivAt.comp t
     ((hasFDerivAt_const x t).add (hasFDerivAt_id t).neg))
  calc
   (fderiv ℝ ψ t) (EuclideanSpace.single i 1)
    = (((fderiv ℝ φ (x + -t)).comp ((0:(EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) - 1))
      (EuclideanSpace.single i 1)):=by
       rw [hfd.fderiv]
   _=(fderiv ℝ φ (x + -t))
      (((0:(EuclideanSpace ℝ (Fin d)) →L[ℝ] (EuclideanSpace ℝ (Fin d))) - 1) (EuclideanSpace.single i 1)):=by
       rfl
   _=(fderiv ℝ φ (x + -t)) (- EuclideanSpace.single i 1):=by
      simp
   _ = - (fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1):=by
      simp
 have aQe :
   ∫ t,g t*ψ t ∂volume =
    ∫ t,u t*(fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume:=by
  have bkj :
    ∫ t,u t*(fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
     -∫ t,g t*ψ t ∂volume:=by
   simpa [Measure.restrict_univ] using key
  have bka :
    ∫ t,u t*(fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume =
     -∫ t,u t*(fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume:=by
   calc
    ∫ t,u t*(fderiv ℝ ψ t) (EuclideanSpace.single i 1) ∂volume
     = ∫ t,-(u t*(fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1)) ∂volume:=by
       refine integral_congr_ae ?_
       filter_upwards with t
       rw [dJ t]
       ring
    _ = -∫ t,u t*(fderiv ℝ φ (x + -t)) (EuclideanSpace.single i 1) ∂volume:=by
       rw [integral_neg]
  linarith
 calc
   ((fun y=>(fderiv ℝ φ y) (EuclideanSpace.single i 1))
    ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u) x
   = ∫ t,u t*(fderiv ℝ φ (x - t)) (EuclideanSpace.single i 1) ∂volume:=by
     simpa [smul_eq_mul,mul_comm] using
      (MeasureTheory.convolution_lsmul_swap
       (f:=fun y=>(fderiv ℝ φ y) (EuclideanSpace.single i 1)) (g:=u) (x:=x)
       (μ:=volume))
  _ = ∫ t,g t*ψ t ∂volume:=aQe.symm
  _=(φ ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] g) x:=by
     simpa [ψ,T,Function.comp,sub_eq_add_neg,add_comm,add_left_comm,add_assoc,
      smul_eq_mul,mul_comm] using
      (MeasureTheory.convolution_lsmul_swap (f:=φ) (g:=g) (x:=x) (μ:=volume)).symm
omit [NeZero d] in
lemma aHg
  {K:Set (EuclideanSpace ℝ (Fin d))} {δ:ℝ} (hδ:0<δ)
  {η:(EuclideanSpace ℝ (Fin d))->ℝ}
  (VL: ∀ x∈Metric.cthickening δ K,η x=1)
  {x:(EuclideanSpace ℝ (Fin d))} (hx:x∈K) (i:Fin d) :
  (fderiv ℝ η x) (EuclideanSpace.single i 1)=0:=by
 have aWI:η=ᶠ[𝓝 x] fun _=>(1:ℝ):=by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds x (by linarith:0<δ/2)) ?_
  intro y hy
  rw [Metric.mem_ball] at hy
  have aU5:y∈Metric.closedBall x (δ/2):=by
   rw [Metric.mem_closedBall]
   exact le_of_lt hy
  have aU7:y∈Metric.cthickening (δ/2) K:=
   Metric.closedBall_subset_cthickening hx (δ/2) aU5
  have aU6:y∈Metric.cthickening δ K:=
   Metric.cthickening_mono (by linarith:δ/2≤δ) K aU7
  exact VL y aU6
 rw [Filter.EventuallyEq.fderiv_eq aWI]
 simp
end J
end DeGiorgi
namespace S_arxiv_2603_15098
section J
open scoped ENNReal Convolution
lemma X8 {u:(EuclideanSpace ℝ (Fin 2))->ℝ} (hu:MemLp u 2 volume) :
 let ca {d:ℕ} (n:ℕ):ContDiffBump (0:(EuclideanSpace ℝ (Fin d))):={
  rIn:=(((n:ℝ)+1)⁻¹)/2
  rOut:=((n:ℝ)+1)⁻¹
  rIn_pos:=by positivity
  rIn_lt_rOut:=by
   have bkw:0<(((n:ℝ)+1)⁻¹:ℝ):=by positivity
   nlinarith}
 let np (u:(EuclideanSpace ℝ (Fin 2))->ℝ) (n:ℕ):(EuclideanSpace ℝ (Fin 2))->ℝ:=
  ((ca (d:=2) n).normed volume
   ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] u)
 Tendsto (fun n=>eLpNorm (fun x=>np u n x - u x) 2 volume)
   atTop (𝓝 0):=by
 intro ca np
 have hu':MemLp u (ENNReal.ofReal (2:ℝ)) volume:=by simpa using hu
 simpa only [np,ENNReal.ofReal_ofNat] using
  DeGiorgi.Zs (d:=2) (p:=2) (by norm_num) hu'
end J
section J
open scoped ENNReal
lemma avx
  {Ω:Set (EuclideanSpace ℝ (Fin 2))} {u η:(EuclideanSpace ℝ (Fin 2))->ℝ}
  (hu: ∀x∈Ω,u x∈Icc 0 1) (hη: ∀x,η x∈Icc 0 1)
  (aq:tsupport η⊆Ω) (x:(EuclideanSpace ℝ (Fin 2))):η x*u x∈Icc 0 1:=by
 by_cases hx:x∈Ω
 ·exact ⟨mul_nonneg (hη x).1 (hu x hx).1,
   (mul_le_mul (hη x).2 (hu x hx).2 (hu x hx).1 zero_le_one).trans_eq (one_mul 1)⟩
 ·have hzero:η x=0:=by
   by_contra hn
   exact hx (aq (subset_tsupport η hn))
  simp only [hzero,zero_mul,mem_Icc,le_rfl,zero_le_one,and_self]
end J
section J
open Metric
lemma aeC
  {K Ω:Set (EuclideanSpace ℝ (Fin 2))} (hK:IsCompact K) (hΩ:IsOpen Ω) (qS:K⊆Ω) :
  ∃ (η:(EuclideanSpace ℝ (Fin 2))->ℝ) (V:Set (EuclideanSpace ℝ (Fin 2))),
   ContDiff ℝ (⊤: ℕ∞) η∧HasCompactSupport η ∧
   (∀x,η x∈Icc 0 1)∧tsupport η⊆Ω ∧
   IsOpen V∧K⊆V ∧ ∀x∈V,η x=1:=by
 obtain ⟨δ,hδ,uz⟩:=hK.exists_cthickening_subset_open hΩ qS
 have aq:cthickening (δ/2) K⊆thickening δ K:=
  cthickening_subset_thickening' hδ (half_lt_self hδ) K
 obtain ⟨η,hη,et,gJ,bK⟩:=
  exists_contMDiff_support_eq_eq_one_iff (I:=modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 2))) isOpen_thickening isClosed_cthickening aq
   (n:=(⊤: ℕ∞))
 have hs:tsupport η⊆cthickening δ K:=by
  rw [tsupport,gJ]
  exact closure_thickening_subset_cthickening δ K
 refine ⟨η,thickening (δ/2) K,contMDiff_iff_contDiff.mp hη,
  (hK.cthickening (r:=δ)).of_isClosed_subset isClosed_closure hs,
  fun x=>et (mem_range_self x),hs.trans uz,isOpen_thickening,
  self_subset_thickening (half_pos hδ) K,?_⟩
 intro x hx
 exact (bK x).1 (thickening_subset_cthickening (δ/2) K hx)
end J
section J
open scoped ENNReal
lemma OT
  {f:ℕ->(EuclideanSpace ℝ (Fin 2))->ℝ} {V:Set (EuclideanSpace ℝ (Fin 2))}
  (hf:Tendsto (fun n=>eLpNorm (f n) 2 volume) atTop (𝓝 0)) :
  Tendsto (fun n=>eLpNorm (f n) 2 (volume.restrict V)) atTop (𝓝 0):=by
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
  (fun _=>bot_le) (fun n=>eLpNorm_mono_measure (f n) Measure.restrict_le_self)
end J
section J
open scoped ENNReal NNReal
lemma EE
  {V:Set (EuclideanSpace ℝ (Fin 2))} (hV:MeasurableSet V)
  {f ψ:(EuclideanSpace ℝ (Fin 2))->ℝ} (hf:AEStronglyMeasurable f (volume.restrict V))
  (hψ:Continuous ψ) (hs:Function.support ψ⊆V) :
  AEStronglyMeasurable (fun x=>ψ x*f x) volume:=by
 have hi:V.indicator (fun x=>ψ x*f x)=fun x=>ψ x*f x:=by
  funext x
  by_cases hx:x∈V
  ·exact indicator_of_mem hx _
  ·rw [indicator_of_notMem hx,Function.notMem_support.mp (fun h=>hx (hs h)),zero_mul]
 rw [← hi]
 exact (aestronglyMeasurable_indicator_iff hV).2 (hψ.aestronglyMeasurable.restrict.mul hf)
lemma azn
  {V:Set (EuclideanSpace ℝ (Fin 2))} (hV:MeasurableSet V)
  {f ψ:(EuclideanSpace ℝ (Fin 2))->ℝ} (hf:AEStronglyMeasurable f (volume.restrict V))
  (hψ:Continuous ψ) {C:ℝ≥0} (hC: ∀x,‖ψ x‖ ≤ C)
  (hs:Function.support ψ⊆V) :
  eLpNorm (fun x=>ψ x*f x) 2 volume≤C*eLpNorm f 2 (volume.restrict V):=by
 have hi:V.indicator (fun x=>ψ x*f x)=fun x=>ψ x*f x:=by
  funext x
  by_cases hx:x∈V
  ·exact indicator_of_mem hx _
  ·rw [indicator_of_notMem hx,Function.notMem_support.mp (fun h=>hx (hs h)),zero_mul]
 rw [← hi,eLpNorm_indicator_eq_eLpNorm_restrict hV]
 apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
 exact Eventually.of_forall fun x=>by
  have hnn: ‖ψ x‖₊ ≤ C:=by exact_mod_cast hC x
  simpa only [Pi.mul_apply,nnnorm_mul] using mul_le_mul' hnn (le_refl ‖f x‖₊)
lemma apT
  {V:Set (EuclideanSpace ℝ (Fin 2))} (hV:MeasurableSet V)
  {f:ℕ->(EuclideanSpace ℝ (Fin 2))->ℝ} (hf: ∀n,AEStronglyMeasurable (f n) (volume.restrict V))
  {ψ:(EuclideanSpace ℝ (Fin 2))->ℝ} (hψ:Continuous ψ) (C6:HasCompactSupport ψ)
  (hs:Function.support ψ⊆V)
  (br:Tendsto (fun n=>eLpNorm (f n) 2 (volume.restrict V)) atTop (𝓝 0)) :
  Tendsto (fun n=>eLpNorm (fun x=>ψ x*f n x) 2 volume) atTop (𝓝 0):=by
 obtain ⟨A,hA⟩:=hψ.bounded_above_of_compact_support C6
 let C:ℝ≥0:=⟨max A 0,le_max_right _ _⟩
 have hC: ∀x,‖ψ x‖ ≤ C:=fun x=>(hA x).trans (le_max_left _ _)
 have hl:Tendsto (fun n=>(C:ℝ≥0∞)*eLpNorm (f n) 2 (volume.restrict V))
   atTop (𝓝 0):=by
  simpa using ENNReal.Tendsto.const_mul br (Or.inr ENNReal.coe_ne_top)
 exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
  (fun _=>bot_le) (fun n=>azn hV (hf n) hψ hC hs)
end J
section J
open scoped ENNReal
lemma aeZ {ι:Type} (f:ι->ℝ)
  (hf:HasFiniteSupport f):HasSum f (∑ᶠ i,f i):=by
 rw [← show (∑' i,f i) = ∑ᶠ i,f i from tsum_eq_finsum hf]
 exact (summable_of_hasFiniteSupport hf).hasSum
lemma arN
  {ι:Type} [Countable ι] (μ:Measure (EuclideanSpace ℝ (Fin 2)))
  (f:ι->(EuclideanSpace ℝ (Fin 2))->ℝ) (hf: ∀i,AEStronglyMeasurable (f i) μ)
  (bj: ∀x,HasFiniteSupport (fun i=>f i x)) :
  AEStronglyMeasurable (fun x => ∑ᶠ i,f i x) μ:=by
 apply aestronglyMeasurable_of_tendsto_ae (atTop:Filter (Finset ι))
  (f:=fun s x => ∑ i∈s,f i x)
 ·intro s
  exact Finset.aestronglyMeasurable_fun_sum s (fun i _=>hf i)
 ·exact Eventually.of_forall fun x=>aeZ _ (bj x)
lemma adg
  {ι:Type} [Countable ι] (μ:Measure (EuclideanSpace ℝ (Fin 2)))
  (f:ι->(EuclideanSpace ℝ (Fin 2))->ℝ) (hf: ∀i,AEStronglyMeasurable (f i) μ)
  (bj: ∀x,HasFiniteSupport (fun i=>f i x)) :
  eLpNorm (fun x => ∑ᶠ i,f i x) 2 μ ≤ ∑' i,eLpNorm (f i) 2 μ:=by
 apply Lp.eLpNorm_le_of_ae_tendsto
  (u:=(atTop:Filter (Finset ι)))
  (f:=fun s x => ∑ i∈s,f i x)
 ·apply Eventually.of_forall
  intro s
  have h:=eLpNorm_sum_le (f:=f) (s:=s) (μ:=μ) (fun i _=>hf i) (by norm_num:(1:ℝ≥0∞)≤2)
  have he:(fun x => ∑ i∈s,f i x) = ∑i∈s,f i:=by
   ext x
   simp only [Finset.sum_apply]
  rw [he]
  exact h.trans (ENNReal.sum_le_tsum s)
 ·intro s
  exact Finset.aestronglyMeasurable_fun_sum s (fun i _=>hf i)
 ·exact Eventually.of_forall fun x=>aeZ _ (bj x)
end J
lemma bhM
  {X:Type} {l:Filter X} {r e:X->ℝ}
  (he:Tendsto e l (𝓝 0)) (hbound: ∀ᶠ x in l,|r x| ≤ e x) :
  Tendsto r l (𝓝 0):=by
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 filter_upwards [hbound,(tendsto_order.mp he).2 ε hε] with x hx he'
 simpa only [dist_zero_right,Real.norm_eq_abs] using hx.trans_lt he'
lemma atg
  {X:Type} {l:Filter X} [NeBot l] {u v:X->ℝ}
  (hul:IsBoundedUnder (· ≥ ·) l u) (huu:IsBoundedUnder (· ≤ ·) l u)
  (aq:Tendsto (fun x=>v x - u x) l (𝓝 0)) :
  liminf v l=liminf u l∧limsup v l=limsup u l:=by
 let r:=fun x=>v x - u x
 have heq:u+r=v:=by
  funext x
  dsimp [r]
  ring
 have GA:r+u=v:=by rw [add_comm,heq]
 have hrl:IsBoundedUnder (· ≥ ·) l r:=aq.isBoundedUnder_ge
 have hru:IsBoundedUnder (· ≤ ·) l r:=aq.isBoundedUnder_le
 have hlo:=le_liminf_add (u:=u) (v:=r) hul huu hrl hru.isCoboundedUnder_ge
 have hhi:=liminf_add_le (u:=r) (v:=u) hrl hru hul huu.isCoboundedUnder_ge
 have ahK:=le_limsup_add (u:=u) (v:=r) huu hul.isCoboundedUnder_le hru hrl
 have ahJ:=limsup_add_le (u:=u) (v:=r) hul huu hrl.isCoboundedUnder_le hru
 have aQz:liminf r l=0:=aq.liminf_eq
 have agX:limsup r l=0:=aq.limsup_eq
 rw [heq,aQz,add_zero] at hlo ahK
 rw [GA,agX,zero_add] at hhi
 rw [heq,agX,add_zero] at ahJ
 exact ⟨le_antisymm hhi hlo,le_antisymm ahJ ahK⟩
section J
open al
set_option maxHeartbeats 480000 in
lemma aC9 {U:Set ℂ} [SimplyConnectedSpace U] [LocallyPathConnectedSpace U] (w:ℂ->ℂ) (hw:ContinuousOn w U) (hw0: ∀ z∈U,w z≠0) (hw1: ∀ z∈U,‖w z‖ ≤ 1) {z₀:ℂ} (AF:z₀∈U) :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 ∃ Ψ:ℂ->ℂ,ContinuousOn Ψ U ∧
   (∀ z∈U,0≤(Ψ z).im) ∧
   ∀ z∈U,b6 (Ψ z)=w z:=by
 intro eR b6
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 have tX: ∀ {z:ℂ} (hz:z≠0),ContinuousAt bS z:=@tX
 have pU: ∀ (z:ℂ),‖b6 z‖ = Real.exp (-z.im):=@pU
 have qK: ∀ (z:ℂ),bS (b6 z)=(z.re:UnitAddCircle):=@qK
 have i8:ContinuousOn (bS∘w) U:=fun z hz =>
  (tX (hw0 z hz)).comp_continuousWithinAt (hw z hz)
 obtain ⟨r,_,hr⟩:=AddCircle.eq_coe_Ico (bS (w z₀))
 obtain ⟨u,hu,_,bd⟩:=Fx (bS∘w) i8 AF r hr
 let Ψ:ℂ->ℂ:=fun z=>(u z:ℂ)+((-Real.log ‖w z‖: ℝ):ℂ)*Complex.I
 have him (z:ℂ):(Ψ z).im = -Real.log ‖w z‖:=by simp [Ψ]
 have hre (z:ℂ):(Ψ z).re=u z:=by simp [Ψ]
 refine ⟨Ψ,?_,?_,?_⟩
 ·exact (Complex.continuous_ofReal.comp_continuousOn hu).add
   ((Complex.continuous_ofReal.comp_continuousOn
    ((hw.norm.log (fun z hz=>norm_ne_zero_iff.mpr (hw0 z hz))).neg)).mul_const _)
 ·intro z hz
  rw [him]
  exact neg_nonneg.mpr (Real.log_nonpos (norm_nonneg _) (hw1 z hz))
 ·intro z hz
  apply Complex.ext_norm_arg
  ·rw [pU,him,neg_neg,
    Real.exp_log (norm_pos_iff.mpr (hw0 z hz))]
  ·apply Complex.arg_coe_angle_eq_iff.mp
   apply (AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).injective
   change bS (b6 (Ψ z))=bS (w z)
   rw [qK,hre]
   exact bd z hz
lemma aDa (w:ℂ->ℂ) {z₀:ℂ} {r:ℝ} (hr:0<r) (hw:ContinuousOn w (Metric.ball z₀ r)) (hw0: ∀ z∈Metric.ball z₀ r,w z≠0) (hw1: ∀ z∈Metric.ball z₀ r,‖w z‖ ≤ 1) :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 ∃ Ψ:ℂ->ℂ,ContinuousOn Ψ (Metric.ball z₀ r) ∧
   (∀ z∈Metric.ball z₀ r,0≤(Ψ z).im) ∧
   ∀ z∈Metric.ball z₀ r,b6 (Ψ z)=w z:=by
 intro eR b6
 let:ContractibleSpace (Metric.ball z₀ r):=
  (convex_ball z₀ r).contractibleSpace (Metric.nonempty_ball.mpr hr)
 let:LocallyPathConnectedSpace (Metric.ball z₀ r):=Metric.isOpen_ball.locallyPathConnectedSpace
 exact aC9 w hw hw0 hw1 (Metric.mem_ball_self hr)
end J
section J
open Metric
lemma adK
  {U:Set (ℝ × ℝ)} (hU:IsOpen U) {p:ℝ × ℝ} (hp:p∈U) :
  ∃a b c d:ℝ,a<b∧c<d∧p∈Ioo a b ×ˢ Ioo c d ∧
   Icc a b ×ˢ Icc c d⊆U:=by
 obtain ⟨ε,hε,bV⟩:=Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
 refine ⟨p.1 - ε/2,p.1+ε/2,p.2 - ε/2,p.2+ε/2,
  by linarith,by linarith,⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩,?_⟩
 intro q hq
 apply bV
 rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
 constructor <;> apply abs_lt.mpr
 ·constructor <;> linarith [hq.1.1,hq.1.2]
 ·constructor <;> linarith [hq.2.1,hq.2.2]
end J
lemma xm :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 Continuous cC:=by
 intro bk c4 cC
 exact OnePoint.continuous_coe.comp c4.continuous
lemma Ib {G:Set Sphere} (hG:IsOpen G) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 let fG (G:Set Sphere):Set (EuclideanSpace ℝ (Fin 2)):=cC ⁻¹' G
 IsOpen (fG G):=by
 intro bk c4 cC fG
 exact hG.preimage xm
lemma aEs {p:Sphere} (hp:p≠OnePoint.infty) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 ∃x:(EuclideanSpace ℝ (Fin 2)),cC x=p:=by
 intro bk c4 cC
 cases p using OnePoint.rec with
 | infty=>exact (hp rfl).elim
 | coe z =>
  refine ⟨c4.symm z,?_⟩
  exact congrArg ((↑):ℂ->Sphere) (c4.apply_symm_apply z)
lemma a9r {G:Set Sphere} {a b c d:ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let j4 (a b c e:ℝ):Set ℂ:=
  Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c e)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 let fG (G:Set Sphere):Set (EuclideanSpace ℝ (Fin 2)):=cC ⁻¹' G
 ∀ (aq:bk ⁻¹' (Icc a b ×ˢ Icc c d)⊆fG G),∀z∈j4 a b c d,(z:Sphere)∈G:=by
 intro bk j4 c4 cC fG aq
 rintro z ⟨p,hp,rfl⟩
 have h:=aq (show bk.symm p ∈
   bk ⁻¹' (Icc a b ×ˢ Icc c d) by
  simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hp)
 change cC (bk.symm p)∈G at h
 simpa only [cC,c4,ContinuousLinearEquiv.trans_apply,
  ContinuousLinearEquiv.apply_symm_apply] using h
lemma av3 {a b c d:ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let j4 (a b c e:ℝ):Set ℂ:=
  Complex.equivRealProdCLM.symm '' (Icc a b ×ˢ Icc c e)
 ∀ (eT: ∀x∈bk ⁻¹' (Icc a b ×ˢ Icc c d),
   ∀y∈bk ⁻¹' (Icc a b ×ˢ Icc c d),
    dist (⟨x 0,x 1⟩:ℂ) (⟨y 0,y 1⟩:ℂ)≤1),∀x∈j4 a b c d,
   ∀y∈j4 a b c d,dist x y≤1:=by
 intro bk j4 eT
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 rintro x ⟨p,hp,rfl⟩ y ⟨q,hq,rfl⟩
 have hx:bk.symm p ∈
   bk ⁻¹' (Icc a b ×ˢ Icc c d):=by
  simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hp
 have hy:bk.symm q ∈
   bk ⁻¹' (Icc a b ×ˢ Icc c d):=by
  simpa only [mem_preimage,ContinuousLinearEquiv.apply_symm_apply] using hq
 have h:=eT _ hx _ hy
 change dist (c4 (bk.symm p))
  (c4 (bk.symm q))≤1 at h
 simpa only [c4,ContinuousLinearEquiv.trans_apply,
  ContinuousLinearEquiv.apply_symm_apply] using h
section J
open Metric
set_option maxHeartbeats 480000 in
lemma aDb {D:Set ℂ} (hD:IsOpen D) (w:ℂ->ℂ) (hw:ContinuousOn w D) (hw0: ∀ z∈D,w z≠0) (hw1: ∀ z∈D,‖w z‖ ≤ 1) {x:ℂ} (hx:x∈D) :
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 let bA (I J:Set ℝ):Set ℂ:=
  {z | z.re∈I∧z.im∈J}
 ∃ a₀ a b b₀ c₀ c d d₀:ℝ,∃ Ψ:ℂ->ℂ,
   a₀<a∧a<b∧b<b₀∧c₀<c∧c<d∧d<d₀ ∧
   x∈bA (Ioo a b) (Ioo c d) ∧
   bA (Icc a₀ b₀) (Icc c₀ d₀)⊆D ∧
   ContinuousOn Ψ (bA (Icc a₀ b₀) (Icc c₀ d₀)) ∧
   (∀ z∈bA (Icc a₀ b₀) (Icc c₀ d₀),0≤(Ψ z).im) ∧
   ∀ z∈bA (Icc a₀ b₀) (Icc c₀ d₀),b6 (Ψ z)=w z:=by
 intro eR b6 bA
 obtain ⟨r,hr,hrD⟩:=Metric.isOpen_iff.mp hD x hx
 obtain ⟨Ψ,hΨ,a0,bd⟩:=aDa w hr
  (hw.mono hrD) (fun z hz=>hw0 z (hrD hz)) (fun z hz=>hw1 z (hrD hz))
 have hO:IsOpen (Complex.equivRealProdCLM '' ball x r):=
  Complex.equivRealProdCLM.toHomeomorph.isOpenMap _ isOpen_ball
 obtain ⟨a₀,b₀,c₀,d₀,hab,hcd,hp,gz⟩:=
  adK hO (mem_image_of_mem _ (mem_ball_self hr))
 change x.re∈Ioo a₀ b₀∧x.im∈Ioo c₀ d₀ at hp
 have Mn:bA (Icc a₀ b₀) (Icc c₀ d₀)⊆ball x r:=by
  intro z hz
  have hz':Complex.equivRealProdCLM z∈Icc a₀ b₀ ×ˢ Icc c₀ d₀:=hz
  obtain ⟨y,hy,hyz⟩:=gz hz'
  exact Complex.equivRealProdCLM.injective hyz ▸ hy
 refine ⟨a₀,(a₀+x.re)/2,(x.re+b₀)/2,b₀,
  c₀,(c₀+x.im)/2,(x.im+d₀)/2,d₀,Ψ,?_,?_,?_,?_,?_,?_,?_,
  Mn.trans hrD,hΨ.mono Mn,?_,?_⟩
 ·linarith [hp.1.1]
 ·linarith
 ·linarith [hp.1.2]
 ·linarith [hp.2.1]
 ·linarith
 ·linarith [hp.2.2]
 ·exact ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
   ⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩
 ·exact fun z hz=>a0 z (Mn hz)
 ·exact fun z hz=>bd z (Mn hz)
lemma ay4
  {X:Type} [MetricSpace X] (B:Set X) {c x y:X}
  (hx:x∈ball c (infDist c B/4)) (hy:y∈ball c (infDist c B/4)) :
  dist y x≤ infDist x B:=by
 have hxc:dist c x< infDist c B/4:=by simpa only [mem_ball,dist_comm] using hx
 have hyc:dist y c< infDist c B/4:=hy
 have hi:=infDist_le_infDist_add_dist (x:=c) (y:=x) (s:=B)
 have ht:=dist_triangle y c x
 linarith [infDist_nonneg (x:=c) (s:=B)]
set_option maxHeartbeats 480000 in
lemma aFz {X:Type} [MetricSpace X] {Ω:Set (EuclideanSpace ℝ (Fin 2))} (hΩ:IsOpen Ω) (q:(EuclideanSpace ℝ (Fin 2))->X) (hq:ContinuousOn q Ω) (B:Set X) (hB:IsClosed B) (hne:B.Nonempty) {x:(EuclideanSpace ℝ (Fin 2))} (hx:x∈Ω) (hqx:q x∉B) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 ∃a b c d:ℝ,a<b∧c<d ∧
   bk x∈Ioo a b ×ˢ Ioo c d ∧
   (bk ⁻¹' (Icc a b ×ˢ Icc c d)⊆Ω) ∧
   (∀y∈bk ⁻¹' (Icc a b ×ˢ Icc c d),
    ∀z∈bk ⁻¹' (Icc a b ×ˢ Icc c d),
     dist (q y) (q z)≤ infDist (q z) B) ∧
   (∀y∈bk ⁻¹' (Icc a b ×ˢ Icc c d),
    ∀z∈bk ⁻¹' (Icc a b ×ˢ Icc c d),
     dist (⟨y 0,y 1⟩:ℂ) (⟨z 0,z 1⟩:ℂ)≤1):=by
 intro bk
 let f:(EuclideanSpace ℝ (Fin 2))->ℂ:=fun y=>⟨y 0,y 1⟩
 have hf:Continuous f:=
  Complex.equivRealProdCLM.symm.continuous.comp bk.continuous
 let V:=(Ω∩q ⁻¹' ball (q x) (infDist (q x) B/4))∩f ⁻¹' ball (f x) (1/2)
 have hδ:0< infDist (q x) B/4:=div_pos
  ((hB.notMem_iff_infDist_pos hne).1 hqx) (by norm_num)
 have hV:IsOpen V:=(hq.isOpen_inter_preimage hΩ isOpen_ball).inter (isOpen_ball.preimage hf)
 have hxV:x∈V:=⟨⟨hx,mem_ball_self hδ⟩,mem_ball_self (by norm_num)⟩
 have hVe:IsOpen (bk '' V):=
  bk.toHomeomorph.isOpenMap V hV
 obtain ⟨a,b,c,d,hab,hcd,aO,gz⟩:=adK hVe
  (mem_image_of_mem bk hxV)
 have aq:bk ⁻¹' (Icc a b ×ˢ Icc c d)⊆V:=by
  intro y hy
  obtain ⟨z,hz,heq⟩:=gz hy
  exact bk.injective heq ▸ hz
 refine ⟨a,b,c,d,hab,hcd,aO,(aq.trans inter_subset_left).trans inter_subset_left,?_,?_⟩
 ·intro y hy z hz
  exact ay4 B (aq hz).1.2 (aq hy).1.2
 ·intro y hy z hz
  have h1:dist (f y) (f x)<1/2:=(aq hy).2
  have h2':dist (f z) (f x)<1/2:=(aq hz).2
  have h2:dist (f x) (f z)<1/2:=by simpa only [dist_comm] using h2'
  exact (dist_triangle (f y) (f x) (f z)).trans (by linarith)
end J
section J
open scoped Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)]
lemma Jk (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (z:ℂ) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let mn (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (p:Sphere):ℝ:=by
  classical
  exact if p=OnePoint.infty then 0 else w (c4.symm (finiteCoord p))
 mn w (z:Sphere)=w (c4.symm z):=by
 intro bk c4 mn
 simp [mn,finiteCoord]
end J
section J
open scoped Classical
variable {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)]
lemma apj {w:(EuclideanSpace ℝ (Fin 2))->ℝ} {z:ℂ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let mn (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (p:Sphere):ℝ:=by
  classical
  exact if p=OnePoint.infty then 0 else w (c4.symm (finiteCoord p))
 ∀ (hw:ContinuousAt w (c4.symm z)),ContinuousAt (mn w) (z:Sphere):=by
 intro bk c4 mn hw
 apply OnePoint.continuousAt_coe.mpr
 have he:mn w∘((↑):ℂ->Sphere) =
   w∘c4.symm:=by
  funext z
  exact Jk w z
 rw [he]
 exact hw.comp c4.symm.continuous.continuousAt
lemma bf8 {w:(EuclideanSpace ℝ (Fin 2))->ℝ} {K:Set (EuclideanSpace ℝ (Fin 2))} (hK:IsCompact K) (hw: ∀x∉K,w x=0) :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let mn (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (p:Sphere):ℝ:=by
  classical
  exact if p=OnePoint.infty then 0 else w (c4.symm (finiteCoord p))
 ContinuousAt (mn w) OnePoint.infty:=by
 intro bk c4 mn
 have Jk (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (z:ℂ):mn w (z:Sphere)=w (c4.symm z):=Jk (w:=w) (z:=z)
 apply OnePoint.continuousAt_infty.mpr
 intro S hS
 have hK':IsCompact (c4 '' K):=hK.image c4.continuous
 refine ⟨c4 '' K,hK'.isClosed,hK',?_⟩
 intro z hz
 change mn w (z:Sphere)∈S
 rw [Jk,hw _ ?_]
 ·apply mem_of_mem_nhds
  simpa [mn] using hS
 ·intro hx
  exact hz ⟨c4.symm z,hx,c4.apply_symm_apply z⟩
lemma bf9 {G:Set Sphere} (hG:IsOpen G) {w:(EuclideanSpace ℝ (Fin 2))->ℝ} :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 let fG (G:Set Sphere):Set (EuclideanSpace ℝ (Fin 2)):=cC ⁻¹' G
 let mn (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (p:Sphere):ℝ:=by
  classical
  exact if p=OnePoint.infty then 0 else w (c4.symm (finiteCoord p))
 ∀ (hw:ContinuousOn w (fG G)) {K:Set (EuclideanSpace ℝ (Fin 2))} (hK:IsCompact K) (hzero: ∀x∉K,w x=0),ContinuousOn (mn w) G:=by
 intro bk c4 cC fG mn hw K hK hzero
 intro p hp
 cases p using OnePoint.rec with
 | infty=>exact (bf8 hK hzero).continuousWithinAt
 | coe z =>
  have hx:c4.symm z∈fG G:=by
   change (c4 (c4.symm z):Sphere)∈G
   simpa only [ContinuousLinearEquiv.apply_symm_apply] using hp
  exact (apj
   (hw.continuousAt ((Ib hG).mem_nhds hx))).continuousWithinAt
end J
section J
open Metric
lemma aw4 {X Y:Type} [TopologicalSpace X] [MetricSpace Y] {q:X->Y} (hq:Continuous q) (B:Set Y) (ε:ℝ) :
 let qM {X Y:Type} [MetricSpace Y]
   (q:X->Y) (B:Set Y) (ε:ℝ) (x:X):ℝ:=
  min ε (infDist (q x) B)/2
 Continuous (qM q B ε):=by
 intro qM
 exact (continuous_const.min ((continuous_infDist_pt B).comp hq)).div_const 2
lemma aza {X Y:Type} [MetricSpace Y] (q:X->Y) {B:Set Y} (hB:IsClosed B) (hne:B.Nonempty) {ε:ℝ} (hε:0<ε) {x:X} (hx:q x∉B) :
 let qM {X Y:Type} [MetricSpace Y]
   (q:X->Y) (B:Set Y) (ε:ℝ) (x:X):ℝ:=
  min ε (infDist (q x) B)/2
 0<qM q B ε x:=by
 intro qM
 exact div_pos (lt_min hε ((hB.notMem_iff_infDist_pos hne).mp hx)) (by norm_num)
lemma ada {X Y:Type} [MetricSpace Y] (q:X->Y) (B:Set Y) (ε:ℝ) (x:X) :
 let qM {X Y:Type} [MetricSpace Y]
   (q:X->Y) (B:Set Y) (ε:ℝ) (x:X):ℝ:=
  min ε (infDist (q x) B)/2
 qM q B ε x≤ε/2:=by
 intro qM
 exact div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
lemma azb {X Y:Type} [MetricSpace Y] {l:Filter X} (q:X->Y) (B:Set Y) {s:Y} (hs:s∈B) {ε:ℝ} (hε:0≤ε) (hq:Tendsto q l (𝓝 s)) :
 let qM {X Y:Type} [MetricSpace Y]
   (q:X->Y) (B:Set Y) (ε:ℝ) (x:X):ℝ:=
  min ε (infDist (q x) B)/2
 Tendsto (qM q B ε) l (𝓝 0):=by
 intro qM
 have hd:Tendsto (fun x=> infDist (q x) B) l (𝓝 0):=by
  simpa only [Function.comp_def,infDist_zero_of_mem hs] using
   ((continuous_infDist_pt B).tendsto s).comp hq
 have hc:Tendsto (fun _:X=>ε) l (𝓝 ε):=tendsto_const_nhds
 have ht:=(hc.min hd).div_const (2:ℝ)
 change Tendsto (fun x=> min ε (infDist (q x) B)/2) l (𝓝 0)
 simpa only [min_eq_right hε,zero_div] using ht
end J
section J
open Metric
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aC4 :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ {G U S:Set Sphere} (e:G ≃ₜ U) (hG:IsOpen G) (hS:IsOpen S) (π:Sphere->Sphere) (hπ:Continuous π) (he: ∀ y:G,(e y).val=π y.val) (aL:π OnePoint.infty∉S) (δ:ℝ) (hδ:δ∈Icc 0 1) (r:(EuclideanSpace ℝ (Fin 2))->ℝ),
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 let cC (x:(EuclideanSpace ℝ (Fin 2))):Sphere:=(c4 x:Sphere)
 let qM {X Y:Type} [MetricSpace Y]
   (q:X->Y) (B:Set Y) (ε:ℝ) (x:X):ℝ:=
  min ε (infDist (q x) B)/2
 ∀ (hr:ContinuousOn r (cC ⁻¹' (G∩π ⁻¹' S))) (hbound: ∀ p∈cC ⁻¹' (G∩π ⁻¹' S),
   |r p| ≤ qM (π∘cC) Uᶜ δ p),∃ R:Sphere->ℝ,
   ContinuousOn R (U∩S) ∧
   (∀ p∈cC ⁻¹' (G∩π ⁻¹' S),R (π (cC p))=r p) ∧
   (∀ x,|R x| ≤ qM id Uᶜ δ x) ∧
   (∀ x,|R x| ≤ 1) ∧
   ∀ x∈Uᶜ,Tendsto R (𝓝 x) (𝓝 0):=by
 intro gMet G U S e hG hS π hπ he aL δ hδ r
 intro bk c4 cC qM hr hbound
 have xm:Continuous cC:=@xm
 have ada: ∀ {X Y:Type} [MetricSpace Y] (q:X->Y) (B:Set Y) (ε:ℝ) (x:X),qM q B ε x≤ε/2:=@ada
 have azb: ∀ {X Y:Type} [MetricSpace Y] {l:Filter X} (q:X->Y) (B:Set Y) {s:Y} (hs:s∈B) {ε:ℝ} (hε:0≤ε) (hq:Tendsto q l (𝓝 s)),Tendsto (qM q B ε) l (𝓝 0):=@azb
 let mn (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (p:Sphere):ℝ:=by
  classical
  exact if p=OnePoint.infty then 0 else w (c4.symm (finiteCoord p))
 classical
 let R:Sphere->ℝ:=fun x=> if hx:x∈U∩S then
  mn r (e.symm ⟨x,hx.1⟩).val else 0
 have bn (p:G):π p.val=(e p).val:=(he p).symm
 have aK4 (p:Sphere) (hp:p∈G) (hS':π p∈S) :
   R (π p)=mn r p:=by
  have hx:π p∈U∩S:=⟨(bn ⟨p,hp⟩) ▸ (e ⟨p,hp⟩).property,hS'⟩
  have heq:(⟨π p,hx.1⟩:U)=e ⟨p,hp⟩:=Subtype.ext (bn ⟨p,hp⟩)
  simp only [R,dif_pos hx,heq,Homeomorph.symm_apply_apply]
 have rS (p:(EuclideanSpace ℝ (Fin 2))) (hp:p∈cC ⁻¹' (G∩π ⁻¹' S)) :
   R (π (cC p))=r p:=by
  rw [aK4 (cC p) hp.1 hp.2]
  change mn r (c4 p:Sphere)=r p
  have Jk (w:(EuclideanSpace ℝ (Fin 2))->ℝ) (z:ℂ):mn w (z:Sphere)=w (c4.symm z):=Jk w z
  rw [Jk,ContinuousLinearEquiv.symm_apply_apply]
 have fZ:ContinuousOn (mn r) (G∩π ⁻¹' S):=by
  intro y hy
  cases y using OnePoint.rec with
  | infty=>exact (aL hy.2).elim
  | coe z =>
   have hz:c4.symm z∈cC ⁻¹' (G∩π ⁻¹' S):=by
    change (c4 (c4.symm z):Sphere)∈G∩π ⁻¹' S
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hy
   have eU:=(hG.inter (hS.preimage hπ)).preimage xm
   exact (apj
    (hr.continuousAt (eU.mem_nhds hz))).continuousWithinAt
 have aK0:ContinuousOn R (U∩S):=by
  let q: ↥(U∩S)->G:=fun x=>e.symm ⟨x.val,x.property.1⟩
  have hq:Continuous q:=e.symm.continuous.comp
   (continuous_subtype_val.subtype_mk fun x=>x.property.1)
  have hqs (x: ↥(U∩S)):π (q x).val∈S:=by
   have hx:π (q x).val=x.val:=(he (q x)).symm.trans
    (congrArg Subtype.val (e.apply_symm_apply ⟨x.val,x.property.1⟩))
   rw [hx]
   exact x.property.2
  have hc:=fZ.comp_continuous (continuous_subtype_val.comp hq)
   (fun x=>⟨(q x).property,hqs x⟩)
  apply continuousOn_iff_continuous_domRestrict.mpr
  convert (postTransparency:=.instances) hc using 1
  funext x
  exact dif_pos x.property
 have hb (x:Sphere): |R x| ≤ qM id Uᶜ δ x:=by
  by_cases hx:x∈U∩S
  ·obtain ⟨z,hz,hez⟩:=Od e π he aL x hx
   let p:=c4.symm z
   have hp:p∈cC ⁻¹' (G∩π ⁻¹' S):=by
    change (c4 (c4.symm z):Sphere)∈G∩π ⁻¹' S
    simpa only [ContinuousLinearEquiv.apply_symm_apply,mem_preimage,mem_inter_iff] using hz
   have hpq:π (cC p)=x:=by
    simpa only [p,cC,ContinuousLinearEquiv.apply_symm_apply] using hez
   rw [← hpq,rS p hp]
   exact hbound p hp
  ·simp only [R,dif_neg hx,abs_zero]
   exact div_nonneg (le_min hδ.1 infDist_nonneg) (by norm_num)
 refine ⟨R,aK0,rS,hb,?_,?_⟩
 ·intro x
  exact (hb x).trans ((ada id Uᶜ δ x).trans (by linarith [hδ.2]))
 ·intro x hx
  exact bhM
   (azb id Uᶜ hx hδ.1 tendsto_id)
   (Eventually.of_forall hb)
end J
section J
open al
lemma DE (a:ℝ) {w:ℂ} (hw: ‖w‖ ≤ 1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eZ (a:ℝ) (w:ℂ):ℂ:=
  ((AddCircle.equivIco (1:ℝ) a (bS w):ℝ):ℂ) +
   ((-Real.log ‖w‖: ℝ):ℂ)*Complex.I
 0≤(eZ a w).im:=by
 intro bS eZ
 change 0≤(((AddCircle.equivIco (1:ℝ) a (bS w):ℝ):ℂ) +
  ((-Real.log ‖w‖: ℝ):ℂ)*Complex.I).im
 simpa only [Complex.add_im,Complex.ofReal_im,Complex.mul_im,
  Complex.ofReal_re,Complex.I_im,Complex.I_re,mul_one,mul_zero,add_zero,
  zero_add] using neg_nonneg.mpr (Real.log_nonpos (norm_nonneg w) hw)
lemma A0 (a:ℝ) {w:ℂ} (hw:w≠0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 let eZ (a:ℝ) (w:ℂ):ℂ:=
  ((AddCircle.equivIco (1:ℝ) a (bS w):ℝ):ℂ) +
   ((-Real.log ‖w‖: ℝ):ℂ)*Complex.I
 b6 (eZ a w)=w:=by
 intro bS eR b6 eZ
 have pU: ∀ (z:ℂ),‖b6 z‖ = Real.exp (-z.im):=@pU
 have qK: ∀ (z:ℂ),bS (b6 z)=(z.re:UnitAddCircle):=@qK
 apply Complex.ext_norm_arg
 ·rw [pU]
  simp only [eZ,Complex.add_im,Complex.ofReal_im,
   Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,
   mul_one,mul_zero,add_zero,zero_add,neg_neg]
  exact Real.exp_log (norm_pos_iff.mpr hw)
 ·apply Complex.arg_coe_angle_eq_iff.mp
  apply (AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero).injective
  change bS (b6 (eZ a w)) =
   bS w
  rw [qK]
  simp only [eZ,Complex.add_re,Complex.ofReal_re,
   Complex.mul_re,Complex.I_re,Complex.ofReal_im,Complex.I_im,
   mul_zero,zero_mul,sub_self,add_zero]
  exact AddCircle.coe_equivIco
lemma acn (a:ℝ) {w:ℂ} (hw:w≠0) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eZ (a:ℝ) (w:ℂ):ℂ:=
  ((AddCircle.equivIco (1:ℝ) a (bS w):ℝ):ℂ) +
   ((-Real.log ‖w‖: ℝ):ℂ)*Complex.I
 ∀ (ha:bS w≠(a:UnitAddCircle)),ContinuousAt (eZ a) w:=by
 intro bS eZ ha
 have Sx:=continuous_subtype_val.continuousAt.comp
  ((AddCircle.continuousAt_equivIco (1:ℝ) a ha).comp
   (tX hw))
 exact (Complex.continuous_ofReal.continuousAt.comp Sx).add
  ((Complex.continuous_ofReal.continuousAt.comp
   ((continuous_norm.continuousAt.log (norm_ne_zero_iff.mpr hw)).neg)).mul_const _)
lemma ajL {X:Type} [TopologicalSpace X] (F:X->ℂ) (hF:Continuous F) {S:Set X} (hS:IsOpen S) (h0: ∀ x∈S,F x≠0) (a:ℝ) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let Ik {X:Type} (F:X->ℂ) (S:Set X) (a:ℝ):Set X:=
  {x | x∈S∧bS (F x)≠(a:UnitAddCircle)}
 IsOpen (Ik F S a):=by
 intro bS Ik
 apply isOpen_iff_mem_nhds.mpr
 intro x hx
 have i8:ContinuousAt (fun y=>bS (F y)) x:=
  (tX (h0 x hx.1)).comp hF.continuousAt
 exact inter_mem (hS.mem_nhds hx.1)
  (i8.eventually (isOpen_ne.mem_nhds hx.2))
lemma akr {X:Type} (F:X->ℂ) (S:Set X) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let Ik {X:Type} (F:X->ℂ) (S:Set X) (a:ℝ):Set X:=
  {x | x∈S∧bS (F x)≠(a:UnitAddCircle)}
 S⊆Ik F S 0∪Ik F S (1/2):=by
 intro bS Ik
 intro x hx
 by_cases h:bS (F x)=(0:UnitAddCircle)
 ·right
  refine ⟨hx,?_⟩
  rw [h]
  intro he
  have hh:=(AddCircle.coe_eq_coe_iff_of_mem_Ico
   (show (0:ℝ)∈Ico 0 (0+1) by norm_num)
   (show (1/2:ℝ)∈Ico 0 (0+1) by norm_num)).mp he
  norm_num at hh
 ·exact Or.inl ⟨hx,h⟩
end J
set_option maxHeartbeats 480000 in
lemma aBS :
 let gMet:MetricSpace Sphere:=(onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp)).isEmbedding.comapMetricSpace (onePointEquivSphereOfFinrankEq (V:=ℂ) (ι:=Fin 3) (by simp))
 ∀ (F:C(Sphere,ℂ)) (S:Set Sphere) (hS:IsOpen S) (h0: ∀ x∈S,F x≠0) (h1: ∀ x∈S,‖F x‖ ≤ 1),
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eR (θ:UnitAddCircle):ℂ:=
  (AddCircle.homeomorphCircle (T:=(1:ℝ)) one_ne_zero θ:Circle)
 let b6 (z:ℂ):ℂ:=
  (Real.exp (-z.im):ℂ)*eR (z.re:UnitAddCircle)
 let eZ (a:ℝ) (w:ℂ):ℂ:=
  ((AddCircle.equivIco (1:ℝ) a (bS w):ℝ):ℂ) +
   ((-Real.log ‖w‖: ℝ):ℂ)*Complex.I
 ∃ (T:Set Sphere) (V:Sphere->Set Sphere) (a M:Sphere->ℝ),
   T⊆S∧T.Countable∧S ⊆ ⋃ x∈T,V x ∧
   ∀ x∈T,IsOpen (V x)∧x∈V x∧closure (V x)⊆S ∧
    ContinuousOn (fun y=>eZ (a x) (F y)) (closure (V x)) ∧
    (∀ y∈closure (V x),‖eZ (a x) (F y)‖ ≤ M x) ∧
    (∀ y∈closure (V x),0≤(eZ (a x) (F y)).im) ∧
    (∀ y∈closure (V x),b6 (eZ (a x) (F y))=F y):=by
 intro gMet F S hS h0 h1
 intro bS eR b6 eZ
 let Ik {X:Type} (F:X->ℂ) (S:Set X) (a:ℝ):Set X:=
  {x | x∈S∧bS (F x)≠(a:UnitAddCircle)}
 have cd (x:Sphere) (hx:x∈S) :
   ∃ (V:Set Sphere) (a M:ℝ),IsOpen V∧x∈V∧closure V⊆S ∧
    ContinuousOn (fun y=>eZ a (F y)) (closure V) ∧
    (∀ y∈closure V,‖eZ a (F y)‖ ≤ M) ∧
    (∀ y∈closure V,0≤(eZ a (F y)).im) ∧
    (∀ y∈closure V,b6 (eZ a (F y))=F y):=by
  have ha: ∃ a:ℝ,x∈Ik F S a:=by
   rcases akr F S hx with h | h
   ·exact ⟨0,h⟩
   ·exact ⟨1/2,h⟩
  obtain ⟨a,hxa⟩:=ha
  have hW:=ajL F F.continuous hS h0 a
  obtain ⟨V,hV,hxV,hVW,_⟩:=exists_open_between_and_isCompact_closure
   (isCompact_singleton (x:=x)) hW (singleton_subset_iff.mpr hxa)
  have LI:closure V⊆S:=fun y hy=>(hVW hy).1
  have hΨ:ContinuousOn (fun y=>eZ a (F y)) (closure V):=by
   intro y hy
   exact ((acn a (h0 y (LI hy))
    (hVW hy).2).comp F.continuous.continuousAt).continuousWithinAt
  obtain ⟨M,hM⟩:=(isClosed_closure.isCompact:IsCompact (closure V)).exists_bound_of_continuousOn hΨ
  exact ⟨V,a,M,hV,hxV (mem_singleton x),LI,hΨ,hM,
   fun y hy=>DE a (h1 y (LI hy)),
   fun y hy=>A0 a (h0 y (LI hy))⟩
 have nO (x:Sphere): ∃ (V:Set Sphere) (a M:ℝ),x∈S →
   IsOpen V∧x∈V∧closure V⊆S ∧
    ContinuousOn (fun y=>eZ a (F y)) (closure V) ∧
    (∀ y∈closure V,‖eZ a (F y)‖ ≤ M) ∧
    (∀ y∈closure V,0≤(eZ a (F y)).im) ∧
    (∀ y∈closure V,b6 (eZ a (F y))=F y):=by
  by_cases hx:x∈S
  ·obtain ⟨V,a,M,h⟩:=cd x hx
   exact ⟨V,a,M,fun _=>h⟩
  ·exact ⟨∅,0,0,fun h=>(hx h).elim⟩
 choose V a M hV using nO
 obtain ⟨T,hTS,hTc,ay⟩:=TopologicalSpace.countable_cover_nhdsWithin
  (s:=S) (f:=V) (fun x hx=> mem_nhdsWithin_of_mem_nhds
   ((hV x hx).1.mem_nhds (hV x hx).2.1))
 exact ⟨T,V,a,M,hTS,hTc,ay,fun x hx=>hV x (hTS hx)⟩
lemma a1Z
  {X:Type} (l:Filter X) [NeBot l] (u:X->ℝ) (C:ℝ)
  (hlo:IsBoundedUnder (· ≥ ·) l u) (hhi:IsBoundedUnder (· ≤ ·) l u)
  (eC: ∀ ε:ℝ,0<ε -> ∀ᶠ p:X × X in l ×ˢ l,|u p.1 - u p.2| < C+ε) :
  limsup u l - liminf u l≤C:=by
 by_contra hn
 let ε:=(limsup u l - liminf u l - C)/2
 have hε:0<ε:=by dsimp [ε];linarith
 obtain ⟨P,hP,Q,hQ,hPQ⟩:=eventually_prod_iff.mp (eC ε hε)
 have he: ∀ᶠ y in l,limsup u l - C - ε≤u y:=by
  filter_upwards [hQ] with y hy
  have hb:limsup u l≤u y+C+ε:=by
   apply limsup_le_of_le hlo.isCoboundedUnder_le
   filter_upwards [hP] with x hx
   have hh:=hPQ hx hy
   have ha:=le_abs_self (u x - u y)
   linarith
  linarith
 have hl:=le_liminf_of_le hhi.isCoboundedUnder_ge he
 dsimp [ε] at hl
 linarith
section J
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)]
lemma a3n :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (A:Set C(unitInterval,X)) (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure A) (F:C(X,ℂ)) (f:A->K) (hf:Measurable f) (bn: ∀ γ:A,(f γ).val=F.comp γ.val) (x:X) (hF: ∀ γ:A,InjOn F (range γ.val∪{x})),
 ((η.map hf.aemeasurable:ProbabilityMeasure K):Measure K).real {γ | F x∈range γ.val} =
   (η:Measure A).real {γ | x∈range γ.val}:=by
 intro gMpath gPath A K η F f hf bn x hF
 have hH:MeasurableSet {γ:K | F x∈range γ.val}:=
  (pv (F x)).measurableSet.preimage measurable_subtype_coe
 have he:f ⁻¹' {γ:K | F x∈range γ.val}={γ:A | x∈range γ.val}:=by
  ext γ
  change F x∈range (f γ).val ↔ x∈range γ.val
  rw [bn γ]
  constructor
  ·rintro ⟨t,ht⟩
   exact ⟨t,hF γ (Or.inl (mem_range_self t)) (Or.inr (mem_singleton x)) ht⟩
  ·rintro ⟨t,ht⟩
   exact ⟨t,congrArg F ht⟩
 rw [measureReal_def,ProbabilityMeasure.toMeasure_map,Measure.map_apply hf hH,he,
  measureReal_def]
end J
lemma KD :
 let d6:={z:ℂ // 0≤z.im}
 let mr (z:ℂ):d6:=
  ⟨⟨z.re,max z.im 0⟩,le_max_right _ _⟩
 Continuous mr:=by
 intro d6 mr
 exact (Complex.equivRealProdCLM.symm.continuous.comp
  (Complex.continuous_re.prodMk (Complex.continuous_im.max continuous_const))).subtype_mk _
lemma wY {z:ℂ} (hz:0≤z.im) :
 let d6:={z:ℂ // 0≤z.im}
 let mr (z:ℂ):d6:=
  ⟨⟨z.re,max z.im 0⟩,le_max_right _ _⟩
 (mr z).val=z:=by
 intro d6 mr
 exact Complex.ext rfl (max_eq_left hz)
lemma akn {X:Type} {D V:Set X} {u:X->ℝ} {M:ℝ} (hM:0≤M) (hu: ∀ x∈D∩V,|u x| ≤ M) :
 let DD {X:Type} (V:Set X) (u:X->ℝ):X->ℝ:=V.indicator u
 ∀ x∈D,|DD V u x| ≤ M:=by
 intro DD
 classical
 intro x hx
 by_cases hV:x∈V
 ·simpa only [DD,indicator_of_mem hV] using hu x ⟨hx,hV⟩
 ·simpa only [DD,indicator_of_notMem hV,abs_zero] using hM
lemma ako {X:Type} [TopologicalSpace X] {D V:Set X} {u:X->ℝ} (hu:ContinuousOn u (D∩V)) :
 let DD {X:Type} (V:Set X) (u:X->ℝ):X->ℝ:=V.indicator u
 ContinuousOn (DD V u) (D∩V):=by
 intro DD
 apply hu.congr
 intro x hx
 exact indicator_of_mem hx.2 u
section J
variable {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)]
lemma W0 :
 let gMpath:MeasurableSpace C(unitInterval,ℂ):=borel _
 let gPath:BorelSpace C(unitInterval,ℂ):=⟨rfl⟩
 ∀ (A:Set C(unitInterval,X)) (K:Set C(unitInterval,ℂ)) (η:ProbabilityMeasure A) (F:C(X,ℂ)) (f:A->K) (hf:Measurable f) (bn: ∀ γ:A,(f γ).val=F.comp γ.val) (x:X) (hF: ∀ γ:A,InjOn F (range γ.val∪{x})) (bR: ∀ᵐ γ:A ∂(η:Measure A),x∉range γ.val),
 ∀ᵐ γ:K ∂((η.map hf.aemeasurable:ProbabilityMeasure K):Measure K),F x∉range γ.val:=by
 intro gMpath gPath A K η F f hf bn x hF bR
 rw [ProbabilityMeasure.toMeasure_map]
 apply (ae_map_iff hf.aemeasurable ?_).mpr
 ·filter_upwards [bR] with γ hγ
  rintro ⟨t,ht⟩
  apply hγ
  refine ⟨t,?_⟩
  apply hF γ (Or.inl (mem_range_self t)) (Or.inr (mem_singleton x))
  simpa only [mem_preimage,bn γ,ContinuousMap.comp_apply] using ht
 ·exact ((pv (F x)).measurableSet.preimage measurable_subtype_coe).compl
end J
section J
open scoped ENNReal
lemma a93 (L:(EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ) :
  ‖L‖ ≤ ‖L (EuclideanSpace.single 0 1)‖ + ‖L (EuclideanSpace.single 1 1)‖:=by
 apply L.opNorm_le_bound (add_nonneg (norm_nonneg _) (norm_nonneg _))
 intro x
 have hx:x=(x 0) • EuclideanSpace.single 0 1+(x 1) • EuclideanSpace.single 1 1:=by
  ext i
  fin_cases i <;> simp
 calc
  ‖L x‖ = ‖(x 0) • L (EuclideanSpace.single 0 1) +
    (x 1) • L (EuclideanSpace.single 1 1)‖:=by
   conv_lhs=>rw [hx,map_add,map_smul,map_smul]
  _ ≤ ‖x 0‖ * ‖L (EuclideanSpace.single 0 1)‖ +
    ‖x 1‖ * ‖L (EuclideanSpace.single 1 1)‖:=by
   simpa only [norm_smul] using norm_add_le
    ((x 0) • L (EuclideanSpace.single 0 1)) ((x 1) • L (EuclideanSpace.single 1 1))
  _ ≤ ‖x‖ * ‖L (EuclideanSpace.single 0 1)‖ +
    ‖x‖ * ‖L (EuclideanSpace.single 1 1)‖:=by
   gcongr
   ·exact PiLp.norm_apply_le x 0
   ·exact PiLp.norm_apply_le x 1
  _=_:=by ring
lemma a2q
  {X:Type} [MeasurableSpace X] (μ:Measure X) (L:X->(EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ)
  (h: ∀ i:Fin 2,MemLp (fun x=>L x (EuclideanSpace.single i 1)) 2 μ) :
  (∫⁻ x,ENNReal.ofReal ‖L x‖ ^ 2 ∂μ) < ∞:=by
 let s:X->ℝ:=fun x => ‖L x (EuclideanSpace.single 0 1)‖ +
  ‖L x (EuclideanSpace.single 1 1)‖
 have hs:MemLp s 2 μ:=(h 0).norm.add (h 1).norm
 have bj:=lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
  (by norm_num:(2:ℝ≥0∞)≠0) (by norm_num:(2:ℝ≥0∞) ≠ ∞) hs.eLpNorm_lt_top
 have heq:(fun x => ‖s x‖ₑ ^ (2:ℝ≥0∞).toReal) =
   (fun x=>ENNReal.ofReal (s x) ^ 2):=by
  funext x
  rw [show (2:ℝ≥0∞).toReal=(2:ℝ) by norm_num,ENNReal.rpow_two,
   ← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
 rw [heq] at bj
 apply lt_of_le_of_lt _ bj
 apply lintegral_mono
 intro x
 change ENNReal.ofReal ‖L x‖ ^ 2≤ENNReal.ofReal (s x) ^ 2
 exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (a93 (L x))) 2
end J
section J
open al
open scoped ENNReal
lemma avT :
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 MeasurePreserving c4.symm volume volume:=by
 intro bk c4
 exact Fq.comp
  Complex.volume_preserving_equiv_real_prod
set_option maxHeartbeats 480000 in
lemma bfG {Ω:Set (EuclideanSpace ℝ (Fin 2))} (hΩ:IsOpen Ω) (w:(EuclideanSpace ℝ (Fin 2))->UnitAddCircle) :
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let bk:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℝ × ℝ:=
  (EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)
 let c4:(EuclideanSpace ℝ (Fin 2)) ≃L[ℝ] ℂ:=
  bk.trans Complex.equivRealProdCLM.symm
 ∀ (hw:bZ w Ω) (CX: ∀ i:Fin 2,MemLp
   (fun x=>bL w x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω)),bZ (w∘c4.symm) (c4.symm ⁻¹' Ω) ∧
  (∫⁻ z in c4.symm ⁻¹' Ω,
   ENNReal.ofReal ‖bL (w∘c4.symm) z‖ ^ 2) < ∞:=by
 intro bZ gu iH k0 bL bk c4 hw CX
 let q:=c4.symm
 have BV: ∀ {E H:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] {u:H->UnitAddCircle} {U:Set H} (hU:IsOpen U) (hu:bZ u U) {f:E->H} {x:E} (hf:DifferentiableAt ℝ f x) (hfx:f x∈U),bL (u∘f) x=(bL u (f x)).comp (fderiv ℝ f x):=@BV
 have avT:MeasurePreserving c4.symm volume volume:=@avT
 have hq:MeasurePreserving q volume volume:=avT
 have hmp:=hq.restrict_preimage hΩ.measurableSet
 have aF:=a2q (volume.restrict Ω) (bL w) CX
 have q5:(∫⁻ z,ENNReal.ofReal ‖bL w (q z)‖ ^ 2
   ∂(volume.restrict (q ⁻¹' Ω))) =
   ∫⁻ x,ENNReal.ofReal ‖bL w x‖ ^ 2 ∂(volume.restrict Ω):=
  hmp.lintegral_comp_emb q.toHomeomorph.measurableEmbedding
   (fun x=>ENNReal.ofReal ‖bL w x‖ ^ 2)
 refine ⟨?_,?_⟩
 ·intro z hz a ha
  exact (hw (q z) hz a ha).comp z q.contDiff.contDiffAt
 ·have uq:(∫⁻ z,ENNReal.ofReal ‖q.toContinuousLinearMap‖ ^ 2 *
    ENNReal.ofReal ‖bL w (q z)‖ ^ 2 ∂(volume.restrict (q ⁻¹' Ω))) < ∞:=by
   rw [lintegral_const_mul' _ _ (by finiteness),q5]
   exact ENNReal.mul_lt_top (by finiteness) aF
  apply lt_of_le_of_lt (lintegral_mono_ae ?_) uq
  filter_upwards [ae_restrict_mem (hΩ.preimage q.continuous).measurableSet] with z hz
  rw [BV hΩ hw q.differentiableAt hz,q.fderiv]
  calc
   ENNReal.ofReal ‖(bL w (q z)).comp q.toContinuousLinearMap‖ ^ 2 ≤
     (ENNReal.ofReal ‖bL w (q z)‖ * ENNReal.ofReal ‖q.toContinuousLinearMap‖) ^ 2:=by
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_comp_le _ _)) 2
   _=_:=by rw [mul_pow,mul_comm]
end J
lemma PO {X:Type} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X] [T2Space X] {G:Set X} {u:X->ℝ} {M:ℝ} (hM: ∀x∈G,|u x| ≤ M) {x:X} (hx:x∈closure G) {v:ℝ} (ef:Tendsto u (𝓝[G] x) (𝓝 v)) {t:AddCircle (1:ℝ)} :
 let cx {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ):Set (X × ℝ):=
  closure ((fun x=>(x,f x)) '' G)
 let c0 {X:Type} (K:Set (X × ℝ)):Set (X × ℝ):=
  (fun p:(X × ℝ) × (X × ℝ) × ℝ =>
   (p.1.1,(1 - p.2.2)*p.1.2+p.2.2*p.2.1.2)) ''
    ((K ×ˢ (K ×ˢ Icc 0 1))∩{p | p.1.1=p.2.1.1})
 let bm {X:Type} [TopologicalSpace X] (G:Set X) (f:X->ℝ) :
   Set (X × AddCircle (1:ℝ)):=
  (fun p:X × ℝ=>(p.1,(p.2:AddCircle (1:ℝ)))) ''
   c0 (cx G f)
 (x,t)∈bm G u ↔ (v:AddCircle (1:ℝ))=t:=by
 intro cx c0 bm
 let:NeBot (𝓝[G] x):=mem_closure_iff_nhdsWithin_neBot.mp hx
 have bO: ∀r:ℝ,(x,r)∈c0 (cx G u) ↔ r=v:=by
  intro r
  have he:=rd hM hx
  have hr:=Set.ext_iff.mp he r
  simpa only [mem_ofPred_eq,ef.liminf_eq,ef.limsup_eq,Icc_self,
   mem_singleton_iff] using hr
 constructor
 ·rintro ⟨⟨y,r⟩,hr,heq⟩
  obtain ⟨rfl,ht⟩:=Prod.mk.inj heq
  rwa [(bO r).mp hr] at ht
 ·intro ht
  exact ⟨(x,v),(bO v).mpr rfl,Prod.ext rfl ht⟩
section J
open Classical
open scoped ENNReal
lemma a3b (a:ℝ) {z:ℂ} (h0:z≠0) (h1: ‖z‖ < 1) :
 let bS (z:ℂ):UnitAddCircle:=
  AddCircle.equivAddCircle (2*Real.pi) 1 (by positivity) one_ne_zero (Complex.arg z:Real.Angle)
 let eZ (a:ℝ) (w:ℂ):ℂ:=
  ((AddCircle.equivIco (1:ℝ) a (bS w):ℝ):ℂ) +
   ((-Real.log ‖w‖: ℝ):ℂ)*Complex.I
 0<(eZ a z).im:=by
 intro bS eZ
 have s3:=Real.log_neg (norm_pos_iff.mpr h0) h1
 simpa only [eZ,Complex.add_im,Complex.ofReal_im,
  Complex.mul_im,Complex.ofReal_re,Complex.I_im,Complex.I_re,
  mul_one,mul_zero,add_zero,zero_add] using neg_pos.mpr s3
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma ams (E:Set X) (hE:MeasurableSet E) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX E γ=Measure.count (range γ∩E):=by
 intro aX
 have hs:MeasurableSet (range γ∩E):=
  (isCompact_range γ.continuous).isClosed.measurableSet.inter hE
 unfold aX;rw [Measure.count,Measure.sum_apply _ hs]
 congr 1
 funext x
 rw [Measure.dirac_apply' x hs]
 by_cases hx:x∈range γ∩E <;> simp [hx]
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma a7R (H:Set X) (hH:IsClosed H) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let r6 {X:Type} [MetricSpace X] [MeasurableSpace X] (H:Set X) (γ:C(unitInterval,X)):Measure X:=
  if aX H γ < ∞ then Measure.count.restrict (range γ∩H) else 0
 IsFiniteMeasure (r6 H γ):=by
 intro aX r6
 constructor
 by_cases h:aX H γ < ∞
 ·simpa only [r6,if_pos h,Measure.restrict_apply_univ,
   ← ams H hH.measurableSet γ] using h
 ·simp [r6,h]
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma XT (H:Set X) (hH:IsClosed H) (E:Set X) (hE:MeasurableSet E) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let r6 {X:Type} [MetricSpace X] [MeasurableSpace X] (H:Set X) (γ:C(unitInterval,X)):Measure X:=
  if aX H γ < ∞ then Measure.count.restrict (range γ∩H) else 0
 r6 H γ E =
   if aX H γ < ∞ then aX (H∩E) γ else 0:=by
 intro aX r6
 have ams (E:Set X) (hE:MeasurableSet E) (γ:C(unitInterval,X)):aX E γ=Measure.count (range γ∩E):=ams (E:=E) (hE:=hE) (γ:=γ)
 by_cases h:aX H γ < ∞
 ·unfold r6;rw [if_pos h,if_pos h,Measure.restrict_apply hE]
  rw [ams (H∩E)]
  ·congr 1
   ext x
   simp only [mem_inter_iff,and_comm,and_left_comm,and_assoc]
  ·exact hH.measurableSet.inter hE
 ·simp [r6,h]
lemma Xo (H:Set X) (hH:IsClosed H) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let r6 {X:Type} [MetricSpace X] [MeasurableSpace X] (H:Set X) (γ:C(unitInterval,X)):Measure X:=
  if aX H γ < ∞ then Measure.count.restrict (range γ∩H) else 0
 Measurable (r6 H):=by
 intro aX r6
 have XT (H:Set X) (hH:IsClosed H) (E:Set X) (hE:MeasurableSet E) (γ:C(unitInterval,X)):r6 H γ E=if aX H γ < ∞ then aX (H∩E) γ else 0:=XT (H:=H) (hH:=hH) (E:=E) (hE:=hE) (γ:=γ)
 let: ∀ γ:C(unitInterval,X),IsFiniteMeasure (r6 H γ):=
  a7R H hH
 apply Measurable.measure_of_isPiSystem
  (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed
 ·intro E hE
  simp_rw [XT H hH E hE.measurableSet]
  exact Measurable.ite ((ts hH) measurableSet_Iio)
   (ts (hH.inter hE)) measurable_const
 ·simp_rw [XT H hH univ MeasurableSet.univ,
   inter_univ]
  exact Measurable.ite ((ts hH) measurableSet_Iio)
   (ts hH) measurable_const
lemma akO (H:Set X) (hH:IsClosed H) (μ:Measure C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let r6 {X:Type} [MetricSpace X] [MeasurableSpace X] (H:Set X) (γ:C(unitInterval,X)):Measure X:=
  if aX H γ < ∞ then Measure.count.restrict (range γ∩H) else 0
 let wB {X:Type} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace C(unitInterval,X)] (H:Set X) (μ:Measure C(unitInterval,X)):Measure X:=
  μ.bind (r6 H)
 ∀ (aH:(∫⁻ γ,aX H γ ∂μ) < ∞) (E:Set X) (hE:MeasurableSet E),wB H μ E = ∫⁻ γ,aX (H∩E) γ ∂μ:=by
 intro aX r6 wB aH E hE
 have XT (H:Set X) (hH:IsClosed H) (E:Set X) (hE:MeasurableSet E) (γ:C(unitInterval,X)):r6 H γ E=if aX H γ < ∞ then aX (H∩E) γ else 0:=XT (H:=H) (hH:=hH) (E:=E) (hE:=hE) (γ:=γ)
 unfold wB;rw [
  Measure.bind_apply hE (Xo H hH).aemeasurable]
 apply lintegral_congr_ae
 filter_upwards [ae_lt_top (ts hH) aH.ne] with γ hγ
 rw [XT H hH E hE,if_pos hγ]
lemma a3N (H:Set X) (hH:IsClosed H) (μ:Measure C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let r6 {X:Type} [MetricSpace X] [MeasurableSpace X] (H:Set X) (γ:C(unitInterval,X)):Measure X:=
  if aX H γ < ∞ then Measure.count.restrict (range γ∩H) else 0
 let wB {X:Type} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace C(unitInterval,X)] (H:Set X) (μ:Measure C(unitInterval,X)):Measure X:=
  μ.bind (r6 H)
 ∀ (aH:(∫⁻ γ,aX H γ ∂μ) < ∞),IsFiniteMeasure (wB H μ):=by
 intro aX r6 wB aH
 have akO (H:Set X) (hH:IsClosed H) (μ:Measure C(unitInterval,X)) (aH:(∫⁻ γ,aX H γ ∂μ) < ∞) (E:Set X) (hE:MeasurableSet E):wB H μ E = ∫⁻ γ,aX (H∩E) γ ∂μ:=akO (H:=H) (hH:=hH) (μ:=μ) (aH:=aH) (E:=E) (hE:=hE)
 constructor
 simpa only [akO H hH μ aH univ MeasurableSet.univ,
  inter_univ] using aH
lemma a3M (H:Set X) (hH:IsClosed H) (μ:Measure C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let r6 {X:Type} [MetricSpace X] [MeasurableSpace X] (H:Set X) (γ:C(unitInterval,X)):Measure X:=
  if aX H γ < ∞ then Measure.count.restrict (range γ∩H) else 0
 let wB {X:Type} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace C(unitInterval,X)] (H:Set X) (μ:Measure C(unitInterval,X)):Measure X:=
  μ.bind (r6 H)
 ∀ (aH:(∫⁻ γ,aX H γ ∂μ) < ∞) (E:Set X) (hE:MeasurableSet E) (hEH:E⊆H),wB H μ E = ∫⁻ γ,aX E γ ∂μ:=by
 intro aX r6 wB aH E hE hEH
 rw [akO H hH μ aH E hE,
  inter_eq_right.mpr hEH]
lemma a3O {Y:Type} [MeasurableSpace Y] (μ:Measure Y) (a:Y->C(unitInterval,X)) (ha:Measurable a) (H:Set X) (hH:IsClosed H) (E:Set X) (hE:MeasurableSet E) (bR: ∀ᵐ y ∂μ,Disjoint (range (a y)∩H) E) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let r6 {X:Type} [MetricSpace X] [MeasurableSpace X] (H:Set X) (γ:C(unitInterval,X)):Measure X:=
  if aX H γ < ∞ then Measure.count.restrict (range γ∩H) else 0
 let wB {X:Type} [MetricSpace X] [MeasurableSpace X] [MeasurableSpace C(unitInterval,X)] (H:Set X) (μ:Measure C(unitInterval,X)):Measure X:=
  μ.bind (r6 H)
 wB H (μ.map a) E=0:=by
 intro aX r6 wB
 have hm:Measurable (fun γ=>r6 H γ E):=
  (Measure.measurable_coe hE).comp (Xo H hH)
 unfold wB;rw [Measure.bind_apply hE
  (Xo H hH).aemeasurable,
  lintegral_map hm ha]
 apply lintegral_eq_zero_of_ae_eq_zero
 filter_upwards [bR] with y hy
 by_cases h:aX H (a y) < ∞
 ·unfold r6;rw [if_pos h,Measure.restrict_apply hE]
  have he:E∩(range (a y)∩H) = ∅:=hy.symm.eq_bot
  rw [he,measure_empty]
  rfl
 ·simp [r6,h]
end J
lemma bjm {X:Type} [MetricSpace X] [CompactSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 let NL (X:Type) [TopologicalSpace X]:Set X:=
  {x | (connectedComponent x).Nontrivial}
 ∀ (hbound:lG X) (F:Set X) (w:X->AddCircle (1:ℝ)) (dK: ∀ C:Set X,(∃ x,C=connectedComponent x)->C.Nontrivial →
   volume (w '' (F∩C))=0),volume (w '' (F∩NL X))=0:=by
 intro lG NL hbound F w dK
 let S:Set (Set X):={C | (∃ x,C=connectedComponent x)∧C.Nontrivial}
 have hS:S.Countable:=acG hbound
 have ay:w '' (F∩NL X) ⊆
   ⋃ C∈S,w '' (F∩C):=by
  rintro t ⟨x,hx,rfl⟩
  exact mem_iUnion.mpr ⟨connectedComponent x,
   mem_iUnion.mpr ⟨⟨⟨x,rfl⟩,hx.2⟩,x,⟨hx.1,mem_connectedComponent⟩,rfl⟩⟩
 apply measure_mono_null ay
 exact (measure_biUnion_null_iff hS).mpr (fun C hC=>dK C hC.1 hC.2)
lemma a6n {X:Type} [TopologicalSpace X] (A:Set X) :
 let NL (X:Type) [TopologicalSpace X]:Set X:=
  {x | (connectedComponent x).Nontrivial}
 {x | (connectedComponentIn A x).Nontrivial} =
   Subtype.val '' NL A:=by
 intro NL
 ext x
 constructor
 ·intro hx
  change (connectedComponentIn A x).Nontrivial at hx
  have hxA:x∈A:=by
   by_contra hn
   exact Set.not_nontrivial_empty (connectedComponentIn_eq_empty hn ▸ hx)
  rw [connectedComponentIn_eq_image hxA] at hx
  exact ⟨⟨x,hxA⟩,nontrivial_of_image _ _ hx,rfl⟩
 ·rintro ⟨x,hx,rfl⟩
  change (connectedComponentIn A x.val).Nontrivial
  rw [connectedComponentIn_eq_image x.property]
  exact hx.image Subtype.val_injective
lemma bjl {X:Type} [MetricSpace X] (A:Set X) [CompactSpace A] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 ∀ (hbound:lG A) (F:Set X) (w:X->UnitAddCircle) (dK: ∀ C:Set A,(∃ x,C=connectedComponent x)->C.Nontrivial →
   volume ((fun x:A=>w x) '' ((Subtype.val ⁻¹' F)∩C))=0),volume (w '' (F∩{x | (connectedComponentIn A x).Nontrivial}))=0:=by
 intro lG hbound F w dK
 let NL (X:Type) [TopologicalSpace X]:Set X:=
  {x | (connectedComponent x).Nontrivial}
 have hn:=bjm hbound
  (Subtype.val ⁻¹' F) (fun x:A=>w x) dK
 have heq:w '' (F∩{x | (connectedComponentIn A x).Nontrivial}) =
   (fun x:A=>w x) '' ((Subtype.val ⁻¹' F)∩NL A):=by
  rw [a6n]
  ext t
  constructor
  ·rintro ⟨x,⟨hxF,y,hy,rfl⟩,ht⟩
   exact ⟨y,⟨hxF,hy⟩,ht⟩
  ·rintro ⟨x,⟨hxF,hxC⟩,ht⟩
   exact ⟨x,⟨hxF,x,hxC,rfl⟩,ht⟩
 rwa [heq]
lemma bbl
  {A B:Type} [MeasurableSpace A] [MeasurableSpace B]
  {μ:Measure A} {ν:Measure B} [SFinite μ] [SFinite ν]
  {E:Set (A × B)} (hE:NullMeasurableSet E (μ.prod ν))
  (Hc: ∀ᵐ y ∂ν,μ ((fun x=>(x,y)) ⁻¹' E)=0) :
  (μ.prod ν) E=0:=by
 have kz:=(Measure.measurePreserving_swap (μ:=ν) (ν:=μ))
 have f0:NullMeasurableSet (Prod.swap ⁻¹' E) (ν.prod μ):=
  hE.preimage kz.quasiMeasurePreserving
 have hzero:(ν.prod μ) (Prod.swap ⁻¹' E)=0:=
  bbk f0 Hc
 rw [kz.measure_preimage hE] at hzero
 exact hzero
lemma a6V {X Λ:Type} [MetricSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 let gr:Prop:=
  ∀ (d:ℕ) (E:Set (UnitAddCircle × (Fin d->UnitAddCircle))),
   AnalyticSet E →
    NullMeasurableSet E (volume.prod (Measure.pi (fun _:Fin d=>volume)))
 ∀ (dw:gr) (d:ℕ) {F:Set X} (hF:MeasurableSet F) {Rnew:Set (X × UnitAddCircle)} (fu:IsClosed Rnew) {R:Λ->Set (X × UnitAddCircle)} (hR: ∀ l,IsClosed (R l)) (labels:Fin d->Λ),NullMeasurableSet (dr F Rnew R labels)
   (volume.prod (Measure.pi (fun _:Fin d=>volume))):=by
 intro IJ i6 dr gr dw d F hF Rnew fu R hR labels
 exact dw d _ (asc hF fu hR labels)
set_option maxHeartbeats 480000 in
lemma a5n {X Λ:Type} [MetricSpace X] [CompactSpace X] (F:Set X) (Rnew:Set (X × UnitAddCircle)) (R:Λ->Set (X × UnitAddCircle)) (d:ℕ) (labels:Fin d->Λ) (θ:Fin d->UnitAddCircle) (w:X->UnitAddCircle) (a9: ∀ x∈F,∀ t,(x,t)∈Rnew ↔ w x=t) :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 ∀ (hA:IsClosed {x | (x,θ)∈i6 R labels}) (hbound:lG
   {x | (x,θ)∈i6 R labels}) (dK: ∀ C:Set {x | (x,θ)∈i6 R labels},
   (∃ x,C=connectedComponent x)->C.Nontrivial →
   volume ((fun x:{x | (x,θ)∈i6 R labels}=>w x) ''
    ((Subtype.val ⁻¹' F)∩C))=0),volume ((fun t=>(t,θ)) ⁻¹' dr F Rnew R labels)=0:=by
 intro lG IJ i6 dr hA hbound dK
 let A:={x | (x,θ)∈i6 R labels}
 let:CompactSpace A:=isCompact_iff_compactSpace.mp hA.isCompact
 have ef:=bjl A hbound F w dK
 apply measure_mono_null (t:=w '' (F∩{x | (connectedComponentIn A x).Nontrivial})) _ ef
 intro t ht
 obtain ⟨⟨x,t',θ'⟩,hx,heq⟩:=ht
 cases heq
 exact ⟨x,⟨hx.1,hx.2.2⟩,(a9 x hx.1 t).mp hx.2.1⟩
lemma alA {X Λ:Type} [MetricSpace X] [CompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
 let lG (X:Type) [MetricSpace X]:Prop:=
  ∀ ε:ℝ,0<ε -> ∃ N:ℕ,∀ S:Finset (Set X),
   (∀ C∈S,IsCompact C∧IsConnected C∧ε≤Metric.diam C) →
   (∀ C∈S,∀ D∈S,C≠D->Disjoint C D)->S.card≤N
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 let gr:Prop:=
  ∀ (d:ℕ) (E:Set (UnitAddCircle × (Fin d->UnitAddCircle))),
   AnalyticSet E →
    NullMeasurableSet E (volume.prod (Measure.pi (fun _:Fin d=>volume)))
 ∀ (dw:gr) (d:ℕ) {F:Set X} (hF:MeasurableSet F) {Rnew:Set (X × UnitAddCircle)} (fu:IsClosed Rnew) {R:Λ->Set (X × UnitAddCircle)} (hR: ∀ l,IsClosed (R l)) (labels:Fin d->Λ) (w:X->UnitAddCircle) (a9: ∀ x∈F,∀ t,(x,t)∈Rnew ↔ w x=t) (cj: ∀ᵐ θ ∂Measure.pi (fun _:Fin d=>(volume:Measure UnitAddCircle)),
   lG {x | (x,θ)∈i6 R labels} ∧
   ∀ C:Set {x | (x,θ)∈i6 R labels},
    (∃ x,C=connectedComponent x)->C.Nontrivial →
    volume ((fun x:{x | (x,θ)∈i6 R labels}=>w x) ''
     ((Subtype.val ⁻¹' F)∩C))=0),(volume.prod (Measure.pi (fun _:Fin d=>volume)))
   (dr F Rnew R labels)=0:=by
 intro lG IJ i6 dr gr dw d F hF Rnew fu R hR labels w a9 cj
 apply bbl
  (a6V dw d hF fu hR labels)
 filter_upwards [cj] with θ hθ
 have hA:IsClosed {x | (x,θ)∈i6 R labels}:=
  (M4 hR labels).preimage
   (continuous_id.prodMk continuous_const)
 exact a5n F Rnew R d labels θ w a9 hA hθ.1 hθ.2
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
omit [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)] in
lemma a7M {n:ℕ} (H:Fin n->Set X) (γ:C(unitInterval,X)) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 aX (⋃ i,H i) γ ≤ ∑ i,aX (H i) γ:=by
 intro aX
 have XS (H:Set X) (γ:C(unitInterval,X)):aX H γ=((range γ∩H).encard:ℝ≥0∞):=XS (H:=H) (γ:=γ)
 simpa only [XS,ENNReal.tsum_set_one,← inter_iUnion] using
  (ENNReal.tsum_iUnion_le (fun _:X=>(1:ℝ≥0∞)) (fun i=>range γ∩H i))
set_option maxHeartbeats 480000 in
lemma arj :
 let gProb:IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp [AddCircle.measure_univ]⟩
 ∀ {n:ℕ} (H:Fin n->Set (UnitAddCircle × X)) (hH: ∀ i,IsClosed (H i)) (Free:Set X) {Z:Type} [MeasurableSpace Z] (P:ProbabilityMeasure Z) (γmap:Z->C(unitInterval,X)) (kQ:Measurable γmap),
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 ∀ (cj: ∀ i,∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ z,aX {x | (t,x)∈H i} (γmap z) ∂(P:Measure Z)) < ∞ ∧
   ∀ᵐ z ∂(P:Measure Z),¬ ∃ x∈range (γmap z)∩Free,(t,x)∈H i),∀ᵐ t ∂(Measure.pi (fun _:Fin n=>(volume:Measure UnitAddCircle))),
   (∫⁻ z,aX (⋃ i,{x | (t i,x)∈H i}) (γmap z) ∂(P:Measure Z)) < ∞ ∧
   ∀ᵐ z ∂(P:Measure Z),
    ¬ ∃ x∈range (γmap z)∩Free,x ∈ ⋃ i,{x | (t i,x)∈H i}:=by
 intro gProb n H hH Free Z _ P γmap kQ
 intro aX cj
 have g5: ∀ᵐ t ∂(Measure.pi (fun _:Fin n=>(volume:Measure UnitAddCircle))),
   ∀ i,(∫⁻ z,aX {x | (t i,x)∈H i} (γmap z) ∂(P:Measure Z)) < ∞ ∧
    ∀ᵐ z ∂(P:Measure Z),¬ ∃ x∈range (γmap z)∩Free,(t i,x)∈H i:=
  ae_all_iff.mpr fun i=>(measurePreserving_eval
   (fun _:Fin n=>(volume:Measure UnitAddCircle)) i).quasiMeasurePreserving.ae (cj i)
 filter_upwards [g5] with t ht
 constructor
 ·have hc (i:Fin n):Measurable (fun z=>aX {x | (t i,x)∈H i} (γmap z)):=
   (ts ((hH i).preimage (continuous_const.prodMk continuous_id))).comp kQ
  apply (show (∫⁻ z,aX (⋃ i,{x | (t i,x)∈H i}) (γmap z) ∂(P:Measure Z)) ≤
    ∑ i,∫⁻ z,aX {x | (t i,x)∈H i} (γmap z) ∂(P:Measure Z) from ?_).trans_lt
   (ENNReal.sum_lt_top.mpr fun i _=>(ht i).1)
  calc
   _ ≤ ∫⁻ z,∑ i,aX {x | (t i,x)∈H i} (γmap z) ∂(P:Measure Z):=
    lintegral_mono fun z=>a7M _ (γmap z)
   _=_:=lintegral_finsetSum _ (fun i _=>hc i)
 ·filter_upwards [ae_all_iff.mpr (fun i=>(ht i).2)] with z hz
  rintro ⟨x,hx,bw⟩
  obtain ⟨i,hi⟩:=mem_iUnion.mp bw
  exact hz i ⟨x,hx,hi⟩
end J
section J
open scoped ENNReal
lemma Pt {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞) {S:Set X} (hS:MeasurableSet S) :
 let oa {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞):Measure X:=
  Measure.sum (fun x=> m x • Measure.dirac x)
 oa m S = ∑'x,S.indicator m x:=by
 intro oa
 classical
 unfold oa;rw [Measure.sum_apply _ hS]
 apply tsum_congr
 intro x
 rw [Measure.smul_apply,Measure.dirac_apply' _ hS]
 by_cases hx:x∈S <;> simp [Set.indicator,hx]
lemma asr {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞) {S:Set X} (hS:MeasurableSet S) (hm: ∀x∈S,m x=0) :
 let oa {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞):Measure X:=
  Measure.sum (fun x=> m x • Measure.dirac x)
 oa m S=0:=by
 intro oa
 rw [Pt m hS]
 apply ENNReal.tsum_eq_zero.mpr
 intro x
 by_cases hx:x∈S
 ·simp only [indicator_of_mem hx,hm x hx]
 ·exact indicator_of_notMem hx m
lemma beN {X:Type} [MetricSpace X] [MeasurableSpace X] (γ:C(unitInterval,X)) (hinj:Injective γ) (m:X->ℝ≥0∞) {S:Set X} (hS:MeasurableSet S) (hγ:range γ⊆S) :
 let fW {X:Type} [MetricSpace X] (γ:C(unitInterval,X)) (m:X->ℝ≥0∞):ℝ≥0∞:=
  ∑' t:unitInterval,m (γ t)
 let oa {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞):Measure X:=
  Measure.sum (fun x=> m x • Measure.dirac x)
 fW γ m≤oa m S:=by
 intro fW oa
 unfold fW;rw [Pt m hS]
 calc
  (∑'t,m (γ t)) = ∑'t,S.indicator m (γ t):=by
   apply tsum_congr
   intro t
   rw [indicator_of_mem (hγ (mem_range_self t))]
  _ ≤ ∑'x,S.indicator m x:=ENNReal.tsum_comp_le_tsum_of_injective hinj _
end J
section J
open scoped ENNReal NNReal
lemma adm (a b:ℝ≥0∞):a*b≤a ^ 2+b ^ 2:=by
 by_cases ha:a = ∞
 ·simp [ha]
 by_cases hb:b = ∞
 ·simp [hb]
 lift a to ℝ≥0 using ha
 lift b to ℝ≥0 using hb
 have h:(a:ℝ)*(b:ℝ)≤(a:ℝ) ^ 2+(b:ℝ) ^ 2:=by
  nlinarith [sq_nonneg ((a:ℝ) - (b:ℝ)),sq_nonneg (a:ℝ),sq_nonneg (b:ℝ)]
 exact_mod_cast h
set_option maxHeartbeats 480000 in
lemma bjv :
 let iu (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | f z=t},q z ∂(μH[1]:Measure ℂ)
 let u7 (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞) (t:ℝ):ℝ≥0∞:=
  ∫⁻ z in D∩{z | (f z:UnitAddCircle)=(t:UnitAddCircle)},
   q z ∂(μH[1]:Measure ℂ)
 let sB (D:Set ℂ) (f:ℂ->ℝ)
   (q:ℂ->ℝ≥0∞):Prop:=
  AEMeasurable (iu D f q) volume ∧
   (∫⁻ t,iu D f q t) =
    ∫⁻ z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖
 let dk:Prop:=
  ∀ (D:Set ℂ),IsOpen D -> ∀ (f:ℂ->ℝ),ContDiffOn ℝ 1 f D →
   ∀ (q:ℂ->ℝ≥0∞),Measurable q-> sB D f q
 ∀ (aP:dk) {D:Set ℂ} (hD:IsOpen D) {f:ℂ->ℝ} (hf:ContDiffOn ℝ 1 f D) (q:ℂ->ℝ≥0∞) (hq:Measurable q) (hq2:(∫⁻z in D,q z ^ 2) < ∞) (hf2:(∫⁻z in D,ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)) < ∞),AEMeasurable (u7 D f q) (volume.restrict (Ico (0:ℝ) 1)) ∧
   (∫⁻t in Ico (0:ℝ) 1,u7 D f q t) =
    (∫⁻z in D,q z*ENNReal.ofReal ‖fderiv ℝ f z‖) ∧
   ∀ᵐt ∂volume.restrict (Ico (0:ℝ) 1),u7 D f q t < ∞:=by
 intro iu u7 sB dk aP D hD f hf q hq hq2 hf2
 obtain ⟨ft,heq⟩:=bju hD hf.continuousOn q (aP D hD f hf q hq)
 have aH:(∫⁻t in Ico (0:ℝ) 1,u7 D f q t) < ∞:=by
  rw [heq]
  calc
   _ ≤ ∫⁻z in D,(q z ^ 2+ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2)):=by
    apply lintegral_mono
    intro z
    simpa only [ENNReal.ofReal_pow (norm_nonneg _)] using
     adm (q z) (ENNReal.ofReal ‖fderiv ℝ f z‖)
   _=(∫⁻z in D,q z ^ 2) + ∫⁻z in D,ENNReal.ofReal (‖fderiv ℝ f z‖ ^ 2):=
    lintegral_add_left (hq.pow_const 2) _
   _ < ∞:=ENNReal.add_lt_top.mpr ⟨hq2,hf2⟩
 exact ⟨ft,heq,ae_lt_top' ft aH.ne⟩
end J
section J
open scoped ENNReal Classical
set_option maxHeartbeats 480000 in
lemma arh {X T:Type} [MeasurableSpace X] [MeasurableSpace T] (ν:Measure T) (H:T->Set X) (hH: ∀t,MeasurableSet (H t)) (vS: ∀x,MeasurableSet {t | x∈H t}) (m a:X->ℝ≥0∞) (hm:(∑'x,m x ^ 2) ≠ ∞) (ha:(∑'x,a x ^ 2) ≠ ∞) (TI: ∀x,ν {t | x∈H t}≤a x) :
 let oa {X:Type} [MeasurableSpace X] (m:X->ℝ≥0∞):Measure X:=
  Measure.sum (fun x=> m x • Measure.dirac x)
 ∀ᵐt ∂ν,oa m (H t) < ∞:=by
 intro oa
 have en:(support m).Countable:=by
  simpa only [support,ne_eq,sq_eq_zero_iff] using
   (Summable.countable_support_ennreal hm)
 let:Countable (support m):=en.to_subtype
 let L:T->ℝ≥0∞:=fun t => ∑'x:support m,
  ({t | x.val∈H t}).indicator (fun _=> m x.val) t
 have hL:Measurable L:=Measurable.tsum fun x =>
  measurable_const.indicator (vS x.val)
 have ik (t:T):oa m (H t)=L t:=by
  rw [Pt m (hH t)]
  have he:(∑'x:support m,(H t).indicator m x.val) = ∑'x,(H t).indicator m x:=by
   apply tsum_subtype_eq_of_support_subset
   intro x hx
   by_contra aQ1
   have hz:m x=0:=not_not.mp aQ1
   simp only [mem_support] at hx
   exact hx (by simp [hz])
  rw [← he]
  apply tsum_congr
  intro x
  by_cases hx:x.val∈H t <;> simp [hx]
 have aH:(∫⁻t,L t ∂ν) < ∞:=by
  calc
   _ = ∑'x:support m,m x.val*ν {t | x.val∈H t}:=by
    rw [show (∫⁻t,L t ∂ν) =
     ∫⁻t,∑'x:support m,({t | x.val∈H t}).indicator (fun _=> m x.val) t ∂ν from rfl,
     lintegral_tsum]
    ·exact tsum_congr fun x=>lintegral_indicator_const (vS x.val) _
    ·intro x
     exact (measurable_const.indicator (vS x.val)).aemeasurable
   _ ≤ ∑'x:support m,(m x.val ^ 2+a x.val ^ 2):=by
    apply ENNReal.tsum_le_tsum
    intro x
    exact (mul_le_mul_right (TI x.val) (m x.val)).trans
     (adm (m x.val) (a x.val))
   _=(∑'x:support m,m x.val ^ 2) + ∑'x:support m,a x.val ^ 2:=
    ENNReal.tsum_add
   _≤(∑'x,m x ^ 2) + ∑'x,a x ^ 2:=add_le_add
    (ENNReal.tsum_comp_le_tsum_of_injective
     (f:=fun x:support m=>(x.val:X)) Subtype.val_injective (fun x=> m x ^ 2))
    (ENNReal.tsum_comp_le_tsum_of_injective
     (f:=fun x:support m=>(x.val:X)) Subtype.val_injective (fun x=>a x ^ 2))
   _ < ∞:=ENNReal.add_lt_top.mpr ⟨hm.lt_top,ha.lt_top⟩
 filter_upwards [ae_lt_top hL aH.ne] with t ht
 rwa [ik]
end J
section J
open scoped ENNReal
lemma JR
  {X T J Λ:Type} [MeasurableSpace X] [MeasurableSpace T] [Fintype J]
  (μ:Measure X) (ν:Measure T) [SigmaFinite ν]
  (A:Λ->T->Set X) (g:X->ℝ≥0∞) (labels:J->Λ)
  (aH: ∀l,∀ᵐt ∂ν,(∫⁻x in A l t,g x ∂μ) < ∞) :
  ∀ᵐθ ∂Measure.pi (fun _:J=>ν),
   (∫⁻x in ⋃j,A (labels j) (θ j),g x ∂μ) < ∞:=by
 have sV (j:J): ∀ᵐθ ∂Measure.pi (fun _:J=>ν),
   (∫⁻x in A (labels j) (θ j),g x ∂μ) < ∞:=
  (Measure.quasiMeasurePreserving_eval (fun _:J=>ν) j).ae (aH (labels j))
 filter_upwards [ae_all_iff.mpr sV] with θ hθ
 apply lt_of_le_of_lt (lintegral_iUnion_le _ _)
 rw [tsum_fintype]
 exact ENNReal.sum_lt_top.mpr fun j _=>hθ j
end J
section J
open scoped ENNReal Classical
variable {X:Type} [MetricSpace X]
 [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
set_option maxHeartbeats 480000 in
lemma bgT (μ η:ProbabilityMeasure C(unitInterval,X)) (f:C(unitInterval,X)->C(unitInterval,X)) (hf:AEMeasurable f (μ:Measure C(unitInterval,X))) (hs: ∀ᵐ γ:C(unitInterval,X) ∂(μ:Measure C(unitInterval,X)),range (f γ)⊆range γ) (hη:(η:Measure C(unitInterval,X)) ≤
   (2:ℝ≥0∞) • (μ.map hf:Measure C(unitInterval,X))) {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (U Flags:Set X) (hU:IsSigmaCompact U) (cz:Flags.Countable) (av:Disjoint U Flags) :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 ∀ (pe: ∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ γ,aX {x | (t,x)∈H} γ ∂(μ:Measure C(unitInterval,X))) < ∞ ∧
   ∀ᵐ γ:C(unitInterval,X) ∂(μ:Measure C(unitInterval,X)),
    ¬ ∃ x∈range γ∩(Uᶜ \ Flags),(t,x)∈H),∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ α,aX {x | (t,x)∈H} α ∂(η:Measure C(unitInterval,X))) < ∞ ∧
   ∀ᵐ α:C(unitInterval,X) ∂(η:Measure C(unitInterval,X)),
    ¬ ∃ x∈range α∩(Uᶜ \ Flags),(t,x)∈H:=by
 intro aX pe
 have jn:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX {x | (p.2,x)∈H} p.1):=by
  simpa only [exists_const,Prod.swap_prod_mk,mem_preimage] using
   (DJ
    (H:=fun _:ℕ=>Prod.swap ⁻¹' H) (fun _=>hH.preimage continuous_swap))
 have ea:Measurable (fun p:C(unitInterval,X) × UnitAddCircle =>
   aX (U∩{x | (p.2,x)∈H}) p.1):=
  DM hU (hH.preimage continuous_swap)
 have jv:=DK hH Flags cz
 filter_upwards [pe] with t ht
 have au:IsClosed {x | (t,x)∈H}:=
  hH.preimage (continuous_const.prodMk continuous_id)
 have hm:=jn.comp (measurable_id.prodMk (measurable_const (a:=t)))
 have hd:=ea.comp (measurable_id.prodMk (measurable_const (a:=t)))
 have hb:=jv.comp (measurable_id.prodMk (measurable_const (a:=t)))
 have hp:MeasurableSet {α:C(unitInterval,X) |
   aX {x | (t,x)∈H} α < ∞ ∧
   aX {x | (t,x)∈H} α ≤
    aX (U∩{x | (t,x)∈H}) α +
    aX (Flags∩{x | (t,x)∈H}) α}:=
  (measurableSet_lt hm measurable_const).inter (measurableSet_le hm (hd.add hb))
 have ow: ∀ᵐ γ:C(unitInterval,X) ∂(μ:Measure C(unitInterval,X)),
   aX {x | (t,x)∈H} (f γ) < ∞ ∧
   aX {x | (t,x)∈H} (f γ) ≤
    aX (U∩{x | (t,x)∈H}) (f γ) +
    aX (Flags∩{x | (t,x)∈H}) (f γ):=by
  filter_upwards [hs,ht.2,ae_lt_top hm ht.1.ne] with γ aq dF bj
  have xI: ¬ ∃ x∈range (f γ)∩(Uᶜ \ Flags),(t,x)∈H:=by
   rintro ⟨x,⟨hx,hxf⟩,hxH⟩
   exact dF ⟨x,⟨aq hx,hxf⟩,hxH⟩
  exact ⟨(amw _ aq).trans_lt bj,
   N0 U Flags _ (f γ) xI⟩
 have bn: ∀ᵐ α:C(unitInterval,X) ∂(μ.map hf:Measure C(unitInterval,X)),
   aX {x | (t,x)∈H} α < ∞ ∧
   aX {x | (t,x)∈H} α ≤
    aX (U∩{x | (t,x)∈H}) α +
    aX (Flags∩{x | (t,x)∈H}) α:=by
  rw [ProbabilityMeasure.toMeasure_map]
  exact (ae_map_iff hf hp).mpr ow
 refine ⟨aHO μ η f hf hs hη au ht.1,?_⟩
 filter_upwards [(Measure.absolutelyContinuous_of_le_smul hη).ae_le bn] with α hα
 exact XB U Flags _ av α hα.1 hα.2
lemma mZ.Rx {μ η:ProbabilityMeasure C(unitInterval,X)} :
 let aX {X:Type} [MetricSpace X] (H:Set X) (γ:C(unitInterval,X)):ℝ≥0∞:=
  ∑' x:X,if x∈range γ∩H then (1:ℝ≥0∞) else 0
 let mZ {X:Type} [MetricSpace X] [MeasurableSpace C(unitInterval,X)] [BorelSpace C(unitInterval,X)]
   (μ η:ProbabilityMeasure C(unitInterval,X)):Prop:=
  ∃ f:C(unitInterval,X)->C(unitInterval,X),
   AEMeasurable f (μ:Measure C(unitInterval,X)) ∧
   (∀ᵐ γ ∂(μ:Measure C(unitInterval,X)),range (f γ)⊆range γ) ∧
   (η:Measure C(unitInterval,X))≤(2:ℝ≥0∞) • ((μ:Measure C(unitInterval,X)).map f:Measure C(unitInterval,X))
 ∀ (ly:mZ μ η) {H:Set (UnitAddCircle × X)} (hH:IsClosed H) (U Flags:Set X) (hU:IsSigmaCompact U) (cz:Flags.Countable) (av:Disjoint U Flags) (pe: ∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ γ,aX {x | (t,x)∈H} γ ∂(μ:Measure C(unitInterval,X))) < ∞ ∧
   ∀ᵐ γ:C(unitInterval,X) ∂(μ:Measure C(unitInterval,X)),
    ¬ ∃ x∈range γ∩(Uᶜ \ Flags),(t,x)∈H),∀ᵐ t:UnitAddCircle ∂volume,
   (∫⁻ α,aX {x | (t,x)∈H} α ∂(η:Measure C(unitInterval,X))) < ∞ ∧
   ∀ᵐ α:C(unitInterval,X) ∂(η:Measure C(unitInterval,X)),
    ¬ ∃ x∈range α∩(Uᶜ \ Flags),(t,x)∈H:=by
 intro aX mZ ly H hH U Flags hU cz av pe
 obtain ⟨f,hf,hs,hη⟩:=ly
 exact bgT μ η f hf hs hη hH U Flags hU cz av pe
end J
lemma aIz {X T J Λ:Type} [TopologicalSpace X] (Free S:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) (hs: ∀ x∈Free,∀ t,(x,t)∈Rnew->x∈S) :
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 dr (Free∩S) Rnew R labels =
   dr Free Rnew R labels:=by
 intro IJ i6 dr
 apply Subset.antisymm
 ·rintro p ⟨⟨x,q⟩,h,rfl⟩
  exact ⟨(x,q),⟨h.1.1,h.2⟩,rfl⟩
 ·rintro p ⟨⟨x,q⟩,h,rfl⟩
  exact ⟨(x,q),⟨⟨h.1,hs x h.1 q.1 h.2.1⟩,h.2⟩,rfl⟩
namespace al
section J
open ProbabilityTheory
lemma aqX {T:Type} [MeasurableSpace T] :
  ∀ (n:ℕ) (μ ν:Fin n->Measure T) [∀ i,SigmaFinite (μ i)] [∀ i,SigmaFinite (ν i)],
   (∀ i,μ i ≪ ν i)->Measure.pi μ ≪ Measure.pi ν:=by
 intro n
 induction n with
 | zero =>
   intro μ ν _ _ _
   rw [Measure.pi_of_empty μ,Measure.pi_of_empty ν]
 | succ n ih =>
   intro μ ν _ _ h
   let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>T) 0
   have hμ:=measurePreserving_piFinSuccAbove μ (0:Fin (n+1))
   have hν:=measurePreserving_piFinSuccAbove ν (0:Fin (n+1))
   have cI:=ih (fun i=>μ ((0:Fin (n+1)).succAbove i))
    (fun i=>ν ((0:Fin (n+1)).succAbove i))
    (fun i=>h ((0:Fin (n+1)).succAbove i))
   have pj:=(h 0).prod cI
   have vw:=pj.map e.symm.measurable
   rw [← hμ.map_eq,← hν.map_eq] at vw
   change ((Measure.pi μ).map e).map e.symm ≪ ((Measure.pi ν).map e).map e.symm at vw
   have aOw:e.symm∘e=id:=by funext x;exact e.symm_apply_apply x
   simpa only [Measure.map_map e.symm.measurable e.measurable,aOw,Measure.map_id] using vw
lemma bbx {h:ℝ} (_hh:0<h) (bh:h≤1) (c:ℝ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 Measure.QuasiMeasurePreserving (fun θ:ℝ=>((θ+c:ℝ):UnitAddCircle))
   (f3 h) volume:=by
 intro f3
 have Oz: ∀ (h:ℝ),f3 h=(ENNReal.ofReal h)⁻¹ • volume.restrict (Icc 0 h):=@Oz
 have hle:volume.restrict (Icc (0:ℝ) h)≤volume.restrict (Icc (0:ℝ) 1):=
  Measure.restrict_mono (Icc_subset_Icc_right bh) le_rfl
 have hac:f3 h ≪ volume.restrict (Ioc (0:ℝ) (0+1)):=by
  rw [Oz,zero_add,restrict_Ioc_eq_restrict_Icc]
  exact (Measure.absolutelyContinuous_of_le hle).smul_left _
 have xP:=(AddCircle.measurePreserving_mk (T:=(1:ℝ)) 0).quasiMeasurePreserving.mono_left hac
 have US:=(measurePreserving_add_right (volume:Measure UnitAddCircle)
  (c:UnitAddCircle)).quasiMeasurePreserving
 convert (postTransparency:=.instances) US.comp xP using 1
 ext θ
 simp only [Function.comp_apply,AddCircle.coe_add]
lemma bbw {n:ℕ} {h:ℝ} (hh:0<h) (bh:h≤1) (c:Fin n->ℝ) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 Measure.QuasiMeasurePreserving
  (fun θ:Fin n->ℝ=>fun i=>((θ i+c i:ℝ):UnitAddCircle))
  (Measure.pi (fun _:Fin n=>f3 h))
  (Measure.pi (fun _:Fin n=>volume)):=by
 intro f3
 let:=yC hh
 have hf i:=bbx hh bh (c i)
 refine ⟨measurable_pi_iff.mpr (fun i=>(hf i).measurable.comp (measurable_pi_apply i)),?_⟩
 rw [Measure.pi_map_pi (fun i=>(hf i).aemeasurable)]
 exact aqX n _ _ (fun i=>(hf i).absolutelyContinuous)
lemma a5k {m n:ℕ} {h:ℝ} (hh:0<h) (labels:Fin n->Fin m) (hinj:Injective labels) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 MeasurePreserving (fun θ:Fin m->ℝ=>fun j=>θ (labels j))
   (Measure.pi (fun _:Fin m=>f3 h))
   (Measure.pi (fun _:Fin n=>f3 h)):=by
 intro f3
 let:=yC hh
 have vI:=(iIndepFun_pi (μ:=fun _:Fin m=>f3 h)
  (X:=fun _=> id) (fun _=>aemeasurable_id)).precomp hinj
 refine ⟨measurable_pi_iff.mpr (fun j=> measurable_pi_apply (labels j)),?_⟩
 have bn:=vI.map_fun_eq_pi_map (fun j=>(measurable_pi_apply (labels j)).aemeasurable)
 simpa only [(measurePreserving_eval (fun _:Fin m=>f3 h) _).map_eq] using bn
lemma arn {m d:ℕ} {h:ℝ} (hh:0<h) (bh:h≤1) (labels:Fin (d+1)->Fin m) (hinj:Injective labels) (c:Fin (d+1)->ℝ) (E:Set (UnitAddCircle × (Fin d->UnitAddCircle))) (hE:(volume.prod (Measure.pi (fun _:Fin d=>volume))) E=0) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 ∀ᵐ θ ∂Measure.pi (fun _:Fin m=>f3 h),
   (((θ (labels 0)+c 0:ℝ):UnitAddCircle),
    fun i:Fin d=>((θ (labels i.succ)+c i.succ:ℝ):UnitAddCircle))∉E:=by
 intro f3
 let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>UnitAddCircle) 0
 have he:=(measurePreserving_piFinSuccAbove
  (fun _:Fin (d+1)=>(volume:Measure UnitAddCircle)) 0).quasiMeasurePreserving
 have hq:=he.comp ((bbw hh bh c).comp
  (a5k hh labels hinj).quasiMeasurePreserving)
 have hn:=hq.preimage_null hE
 change (Measure.pi (fun _:Fin m=>f3 h))
  {θ | (((θ (labels 0)+c 0:ℝ):UnitAddCircle),
   fun i:Fin d=>((θ (labels ((0:Fin (d+1)).succAbove i)) +
    c ((0:Fin (d+1)).succAbove i):ℝ):UnitAddCircle))∈E}=0 at hn
 apply ae_iff.mpr
 simpa only [not_not,ofPred_mem_eq,Fin.succAbove_zero] using hn
end J
lemma aq9 {m:ℕ} {h:ℝ} (hh:0<h) (bh:h≤1) (E:(d:ℕ)->(Fin (d+1)->Fin m) →
   Set (UnitAddCircle × (Fin d->UnitAddCircle))) (hE: ∀ d labels,Injective labels →
   (volume.prod (Measure.pi (fun _:Fin d=>volume))) (E d labels)=0) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 ∀ᵐ θ ∂Measure.pi (fun _:Fin m=>f3 h),
   ∀ (d:ℕ) (labels:Fin (d+1)->Fin m),Injective labels →
   ∀ k:Fin (d+1)->ℤ,
    (((θ (labels 0)+(k 0:ℝ)*h:ℝ):UnitAddCircle),
     fun i:Fin d =>
      ((θ (labels i.succ)+(k i.succ:ℝ)*h:ℝ):UnitAddCircle)) ∉
     E d labels:=by
 intro f3
 apply ae_all_iff.mpr
 intro d
 apply ae_all_iff.mpr
 intro labels
 by_cases hi:Injective labels
 ·have g5:=ae_all_iff.mpr (fun k:Fin (d+1)->ℤ =>
   arn hh bh labels hi
    (fun i=>(k i:ℝ)*h) (E d labels) (hE d labels hi))
  exact g5.mono (fun _ hθ _=>hθ)
 ·exact Filter.Eventually.of_forall (fun _ h=>False.elim (hi h))
lemma arA {m:ℕ} (N:ℕ) (E:(d:ℕ)->(Fin (d+1)->Fin m) →
   Set (UnitAddCircle × (Fin d->UnitAddCircle))) (hE: ∀ d labels,Injective labels →
   (volume.prod (Measure.pi (fun _:Fin d=>volume))) (E d labels)=0) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 ∀ᵐ θ ∂jC m N,
   ∀ (d:ℕ) (labels:Fin (d+1)->Fin m),Injective labels →
   ∀ k:Fin (d+1)->ℤ,
    (((θ (labels 0)+(k 0:ℝ)*aY N:ℝ):UnitAddCircle),
     fun i:Fin d=>((θ (labels i.succ) +
      (k i.succ:ℝ)*aY N:ℝ):UnitAddCircle))∉E d labels:=by
 intro f3 aY jC
 exact aq9 (ir N)
  (Ol N) E hE
end al
section J
open TopologicalSpace
set_option maxHeartbeats 480000 in
lemma aBe
  {X:Type} [TopologicalSpace X] [T2Space X] {B:Set X}
  (hB:IsCompact B) (hTD:IsTotallyDisconnected B)
  (V:B->Set X) (hV: ∀ b,IsOpen (V b)) (hbV: ∀ b,b.val∈V b) :
  ∃ (n:ℕ) (A:Fin n->Set X) (b:Fin n->B),
   (∀ i,IsCompact (A i)∧A i⊆B∧A i⊆V (b i)∧IsClosed (B \ A i)) ∧
   Pairwise (Disjoint on A)∧(⋃ i,A i)=B:=by
 classical
 let:CompactSpace B:=isCompact_iff_compactSpace.mp hB
 let:TotallyDisconnectedSpace B:=totallyDisconnectedSpace_subtype_iff.mpr hTD
 let O:B->Opens B:=fun b=>⟨Subtype.val ⁻¹' V b,
  (hV b).preimage continuous_subtype_val⟩
 have hO:IsOpenCover O:=by
  apply IsOpenCover.of_sets
  apply Set.eq_univ_of_forall
  intro b
  exact mem_iUnion.mpr ⟨b,hbV b⟩
 obtain ⟨n,C,hC,ay,av⟩:=hO.exists_finite_nonempty_disjoint_clopen_cover
 choose b hb using fun i=>(hC i).2
 let A:Fin n->Set X:=fun i=>Subtype.val '' (C i:Set B)
 have hAB (i):A i⊆B:=by
  rintro _ ⟨x,_,rfl⟩
  exact x.property
 have gl (i):B \ A i=Subtype.val '' ((C i:Set B)ᶜ):=by
  ext x
  constructor
  ·rintro ⟨hx,hxA⟩
   exact ⟨⟨x,hx⟩,fun h=>hxA ⟨⟨x,hx⟩,h,rfl⟩,rfl⟩
  ·rintro ⟨x,hx,rfl⟩
   refine ⟨x.property,?_⟩
   rintro ⟨y,hy,hyx⟩
   exact hx (Subtype.ext hyx ▸ hy)
 refine ⟨n,A,b,?_,?_,?_⟩
 ·intro i
  refine ⟨(C i).isClosed.isCompact.image continuous_subtype_val,hAB i,?_,?_⟩
  ·rintro _ ⟨x,hx,rfl⟩
   exact hb i hx
  ·rw [gl]
   exact hB.isClosed.isClosedMap_subtype_val _ (C i).isOpen.isClosed_compl
 ·intro i j hij
  apply Set.disjoint_left.mpr
  rintro x ⟨u,hu,rfl⟩ ⟨v,hv,hvu⟩
  have bkC:v=u:=Subtype.ext hvu
  subst v
  exact Set.disjoint_left.mp (Clopens.coe_disjoint.mpr (av hij)) hu hv
 ·apply Set.Subset.antisymm (iUnion_subset hAB)
  intro x hx
  obtain ⟨i,hi⟩:=mem_iUnion.mp (ay (mem_univ (⟨x,hx⟩:B)))
  exact mem_iUnion.mpr ⟨i,⟨x,hx⟩,hi,rfl⟩
end J
section J
open scoped Manifold ContDiff
lemma aBr
  {X:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F T V:Set X} (hF:IsClosed F) (hT:IsCompact T) (hTF:T⊆F)
  (Gr: ∀ x∈T,connectedComponentIn F x={x})
  (hV:IsOpen V) (hTV:T⊆V) :
  ∃ A:Set X,IsCompact A∧T⊆A∧A⊆F∧A⊆V∧IsClosed (F \ A):=by
 classical
 choose C hCc hxC hCF hCV hFC using fun x:T =>
  QZ hF (hTF x.property)
   (Gr x x.property) hV (hTV x.property)
 obtain ⟨s,hs⟩:=hT.elim_finite_subcover (fun x:T=>(F \ C x)ᶜ)
  (fun x=>(hFC x).isOpen_compl) (by
   intro x hx
   refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
   exact fun h=>h.2 (hxC ⟨x,hx⟩))
 let A:=⋃ x∈s,C x
 have gl:F \ A=F ∩ ⋂ x∈s,(F \ C x):=by
  ext z
  simp only [A,Set.mem_sdiff,mem_iUnion,mem_inter_iff,mem_iInter,not_exists]
  constructor
  ·rintro ⟨hzF,hzC⟩
   exact ⟨hzF,fun x hx=>⟨hzF,hzC x hx⟩⟩
  ·rintro ⟨hzF,hzC⟩
   exact ⟨hzF,fun x hx=>(hzC x hx).2⟩
 refine ⟨A,s.isCompact_biUnion (fun x _=>hCc x),?_,?_,?_,?_⟩
 ·intro x hx
  obtain ⟨y,hy,hxy⟩:=mem_iUnion₂.mp (hs hx)
  have aUV:x∈C y:=by
   by_contra h
   exact hxy ⟨hTF hx,h⟩
  exact mem_iUnion₂.mpr ⟨y,hy,aUV⟩
 ·exact iUnion₂_subset fun x _=>hCF x
 ·exact iUnion₂_subset fun x _=>hCV x
 ·rw [gl]
  exact hF.inter (isClosed_biInter (fun x _=>hFC x))
end J
lemma bbF
  {I X:Type} (π:Sphere->X) (ar:Surjective π)
  (U:I->Set ℂ) {A:Set X} (aU:π OnePoint.infty∉A)
  (ay:(fun z:ℂ=>π (z:Sphere)) ⁻¹' A ⊆ ⋃ i,U i) :
  A ⊆ ⋃ i,π '' (((↑):ℂ->Sphere) '' U i):=by
 intro x hx
 obtain ⟨p,rfl⟩:=ar x
 cases p using OnePoint.rec with
 | infty=>exact (aU hx).elim
 | coe z =>
  obtain ⟨i,hi⟩:=mem_iUnion.mp (ay hx)
  exact mem_iUnion.mpr ⟨i,_,⟨z,hi,rfl⟩,rfl⟩
lemma azd {I X:Type} (π:Sphere->X) (H:I->ℂ ≃ₜ ℂ) {B:Set X} :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ i z,z∈frontier (ag (H i))->π (z:Sphere)∉B),B∩(⋃ i,π '' (((↑):ℂ->Sphere) '' closure (ag (H i)))) =
   B∩(⋃ i,π '' (((↑):ℂ->Sphere) '' ag (H i))):=by
 intro ag aV
 have b2: ∀ (H:ℂ ≃ₜ ℂ),IsOpen (ag H):=@b2
 apply Set.Subset.antisymm
 ·rintro x ⟨hxB,hx⟩
  obtain ⟨i,p,hp,hpx⟩:=mem_iUnion.mp hx
  obtain ⟨z,hz,rfl⟩:=hp
  have hzU:z∈ag (H i):=by
   by_contra hzU
   have i1:z∈frontier (ag (H i)):=by
    rw [(b2 (H i)).frontier_eq]
    exact ⟨hz,hzU⟩
   exact aV i z i1 (hpx.symm ▸ hxB)
  exact ⟨hxB,mem_iUnion.mpr ⟨i,_,⟨z,hzU,rfl⟩,hpx⟩⟩
 ·exact inter_subset_inter_right _ (iUnion_mono fun _=> image_mono (image_mono subset_closure))
set_option maxHeartbeats 480000 in
lemma abO {I:Type} [Finite I] (G:Set Sphere) (π:Sphere->Sphere) (hπ:Continuous π) (au:IsClosedMap π) (ar:Surjective π) (hr: ∀ x y,π x=π y ↔
   x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x)) (H:I->ℂ ≃ₜ ℂ) {B A:Set Sphere} (hB:IsClosed B) (hA:IsCompact A) (hAB:A⊆B) (hBA:IsClosed (B \ A)) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 ∀ (aV: ∀ i z,z∈frontier (ag (H i)) →
   (z:Sphere)∈G∧π (z:Sphere)∉B),let U:=⋃ i,π '' (((↑):ℂ->Sphere) '' ag (H i))
  let C:=⋃ i,π '' (((↑):ℂ->Sphere) '' closure (ag (H i)))
  IsCompact (A \ U)∧(A \ U)⊆B∧IsClosed (B \ (A \ U))∧Disjoint (A \ U) C:=by
 intro ag aV
 dsimp only
 let U:=⋃ i,π '' (((↑):ℂ->Sphere) '' ag (H i))
 let C:=⋃ i,π '' (((↑):ℂ->Sphere) '' closure (ag (H i)))
 have hU:IsOpen U:=isOpen_iUnion fun i =>
  AX G π hπ au ar hr (H i)
   (fun z hz=>(aV i z hz).1)
 have hC:IsClosed C:=isClosed_iUnion_of_finite fun i =>
  (((fM (H i)).image OnePoint.continuous_coe).image hπ).isClosed
 have heq:B∩C=B∩U:=
  azd π H (fun i z hz=>(aV i z hz).2)
 have gl:B \ (A \ U)=(B \ A)∪(B∩C):=by
  rw [heq]
  ext x
  simp only [Set.mem_sdiff,mem_union,mem_inter_iff]
  tauto
 refine ⟨hA.diff hU,(fun _ hx=>hAB hx.1),?_,?_⟩
 ·rw [gl]
  exact hBA.union (hB.inter hC)
 ·apply Set.disjoint_left.mpr
  intro x hx hxC
  have hxU:x∈B∩U:=heq ▸ ⟨hAB hx.1,hxC⟩
  exact hx.2 hxU.2
lemma bde
  {X:Type} {A J U:Set X} (ay:A∩J⊆U) :
  Disjoint (A \ U) J:=by
 exact Set.disjoint_left.mpr fun _ hx hxJ=>hx.2 (ay ⟨hx.1,hxJ⟩)
section J
open scoped Classical
set_option maxHeartbeats 480000 in
lemma awd
  {X I J:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [Fintype I] [Fintype J] [Nonempty J]
  (H:I->J->Set X) (hH: ∀ i j,IsClosed (H i j)) {x:X}
  (hx:x ∈ ⋃ i,⋃ j,H i j)
  (c2: ∀ i j k,x∈H i j->x∈H i k->j=k)
  (cX: ∀ (A:Finset I) (k:I->J),
   ¬ (connectedComponentIn (⋃ i∈A,H i (k i)) x).Nontrivial) :
  connectedComponentIn (⋃ i,⋃ j,H i j) x={x}:=by
 classical
 let A:Finset I:=Finset.univ.filter (fun i => ∃ j,x∈H i j)
 let k:I->J:=fun i =>
  if hi: ∃ j,x∈H i j then Classical.choose hi else Classical.choice inferInstance
 have hk (i:I) (hi:i∈A):x∈H i (k i):=by
  have hi': ∃ j,x∈H i j:=(Finset.mem_filter.mp hi).2
  simpa only [k,dif_pos hi'] using Classical.choose_spec hi'
 have Ug:(⋃ p∈(Finset.univ:Finset (I × J)),
   ⋃ (_:x∈H p.1 p.2),H p.1 p.2) = ⋃ i∈A,H i (k i):=by
  ext y
  constructor
  ·intro hy
   obtain ⟨⟨i,j⟩,_,Mx,aVa⟩:=by
    simpa only [mem_iUnion,exists_prop] using hy
   have hi:i∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,Mx⟩⟩
   have heq:j=k i:=c2 i j (k i) Mx (hk i hi)
   exact mem_iUnion₂.mpr ⟨i,hi,heq ▸ aVa⟩
  ·intro hy
   obtain ⟨i,hi,hyi⟩:=mem_iUnion₂.mp hy
   exact mem_iUnion₂.mpr ⟨(i,k i),Finset.mem_univ _,mem_iUnion.mpr ⟨hk i hi,hyi⟩⟩
 have hxA:x ∈ ⋃ i∈A,H i (k i):=by
  obtain ⟨i,j,Mx⟩:=by simpa only [mem_iUnion] using hx
  have hi:i∈A:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,⟨j,Mx⟩⟩
  exact mem_iUnion₂.mpr ⟨i,hi,hk i hi⟩
 have gm:connectedComponentIn (⋃ i∈A,H i (k i)) x={x}:=
  (Set.not_nontrivial_iff.mp (cX A k)).eq_singleton_of_mem
   (mem_connectedComponentIn hxA)
 have jn:(⋃ p∈(Finset.univ:Finset (I × J)),H p.1 p.2) =
   ⋃ i,⋃ j,H i j:=by
  ext y
  simp only [mem_iUnion,exists_prop,Finset.mem_univ,true_and,Prod.exists]
 rw [← jn]
 apply Qb Finset.univ (fun p:I × J=>H p.1 p.2)
  (fun p _=>hH p.1 p.2)
 ·rwa [jn]
 ·rwa [Ug]
end J
lemma awf
  {X I J:Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [Fintype I] [Fintype J] [Nonempty J]
  (H:I->J->Set X) (hH: ∀ i j,IsClosed (H i j))
  {B:Set X} (hB:IsClosed B) (hTD:IsTotallyDisconnected B)
  {x:X} (hxB:x∈B)
  (c2: ∀ i j k,x∈H i j->x∈H i k->j=k)
  (cX: ∀ (A:Finset I) (k:I->J),
   ¬ (connectedComponentIn (⋃ i∈A,H i (k i)) x).Nontrivial) :
  connectedComponentIn ((⋃ i,⋃ j,H i j)∪B) x={x}:=by
 apply Qc
  (isClosed_iUnion_of_finite (fun i=> isClosed_iUnion_of_finite (hH i)))
  hB hTD (Or.inr hxB)
 intro hx
 exact awd H hH hx c2 cX
namespace al
section J
open scoped Manifold ContDiff
lemma bcR (θ:ℝ) (N:ℕ) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 Injective (fun k:Fin (N+1) =>
   ((θ+(k.val:ℝ)*aY N:ℝ):UnitAddCircle)):=by
 intro aY
 intro k l hkl
 obtain ⟨m,hm⟩:=(ll 1 _ _).mp hkl
 have hh:=ir N
 have iJ:=YB N
 have hbound (i:Fin (N+1)):0≤(i.val:ℝ)*aY N ∧
   (i.val:ℝ)*aY N<1:=by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hh.le,?_⟩
  have hi:(i.val:ℝ)<(N:ℝ)+1:=by exact_mod_cast i.isLt
  nlinarith [mul_pos (sub_pos.mpr hi) hh]
 have bkn:(-1:ℤ)< m:=by
  have:(-1:ℝ)<(m:ℝ):=by linarith [(hbound k).1,(hbound l).2]
  exact_mod_cast this
 have bkm:m<(1:ℤ):=by
  have:(m:ℝ)<1:=by linarith [(hbound k).2,(hbound l).1]
  exact_mod_cast this
 have hm0:m=0:=by omega
 subst m
 simp only [Int.cast_zero,zero_mul,add_zero] at hm
 apply Fin.ext
 have hk:(k.val:ℝ)=(l.val:ℝ):=by nlinarith
 exact_mod_cast hk
end J
lemma ajw {R:Set (Sphere × UnitAddCircle)} (hR:IsClosed R) (θ:ℝ) (N:ℕ) (k:Fin (N+1)) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let mm (R:Set (Sphere × UnitAddCircle))
   (θ:ℝ) (N:ℕ) (k:Fin (N+1)):Set Sphere:=
  {x | (x,((θ+(k.val:ℝ)*aY N:ℝ):UnitAddCircle))∈R}
 IsClosed (mm R θ N k):=by
 intro aY mm
 exact hR.preimage (continuous_id.prodMk continuous_const)
section J
open scoped Classical
set_option maxHeartbeats 480000 in
lemma aru {S:Type} {n:ℕ} (R:Fin n->Set (Sphere × UnitAddCircle)) (B:Set Sphere) (σ:S->Sphere) :
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 let IJ {X T:Type} [TopologicalSpace X]
   (R:Set (X × T)):Set (X × T):=
  {p | (connectedComponentIn {x | (x,p.2)∈R} p.1).Nontrivial}
 let i6 {X T J Λ:Type} (R:Λ->Set (X × T))
   (labels:J->Λ):Set (X × (J->T)):=
  ⋃ j,(fun p:X × (J->T)=>(p.1,p.2 j)) ⁻¹' R (labels j)
 let dr {X T J Λ:Type} [TopologicalSpace X]
   (F:Set X) (Rnew:Set (X × T)) (R:Λ->Set (X × T)) (labels:J->Λ) :
   Set (T × (J->T)):=
  Prod.snd '' {p:X × (T × (J->T)) |
   p.1∈F∧(p.1,p.2.1)∈Rnew ∧
    (p.1,p.2.2)∈IJ (i6 R labels)}
 let mm (R:Set (Sphere × UnitAddCircle))
   (θ:ℝ) (N:ℕ) (k:Fin (N+1)):Set Sphere:=
  {x | (x,((θ+(k.val:ℝ)*aY N:ℝ):UnitAddCircle))∈R}
 let yW {S:Type} {n:ℕ}
   (R:Fin n->Set (Sphere × UnitAddCircle)) (θ:Fin n->ℝ) (N:ℕ)
   (A:Set Sphere) (σ:S->Sphere):Prop:=
  ∀ x∈A,x∉range σ -> ∀ j:Fin n,
   x ∈ ⋃ k,mm (R j) (θ j) N k →
   ∀ I:Finset (Fin n),(∀ i∈I,i.val<j.val) -> ∀ k:Fin n->Fin (N+1),
    ¬ (connectedComponentIn
     (⋃ i∈I,mm (R i) (θ i) N (k i)) x).Nontrivial
 ∀ (dK: ∀ (j:Fin n) (d:ℕ) (labels:Fin d->Fin n),
   (∀ i,(labels i).val<j.val) →
   (volume.prod (Measure.pi (fun _:Fin d=>(volume:Measure UnitAddCircle))))
    (dr (B \ range σ) (R j)
     R labels)=0) (N:ℕ),∀ᵐ θ ∂jC n N,yW R θ N B σ:=by
 intro f3 aY jC IJ i6 dr mm yW dK N
 classical
 let E (d:ℕ) (labels:Fin (d+1)->Fin n) :
   Set (UnitAddCircle × (Fin d->UnitAddCircle)):=
  if h: ∀ i:Fin d,(labels i.succ).val<(labels 0).val then
   dr (B \ range σ) (R (labels 0))
    R (fun i=>labels i.succ)
  else ∅
 have hE (d:ℕ) (labels:Fin (d+1)->Fin n) (_:Injective labels) :
   (volume.prod (Measure.pi (fun _:Fin d=>(volume:Measure UnitAddCircle))))
    (E d labels)=0:=by
  dsimp only [E]
  split_ifs with h
  ·exact dK _ _ _ h
  ·exact measure_empty
 filter_upwards [arA N E hE] with θ hθ
 intro x hxB aU0 j hxj I hIj k vK
 obtain ⟨kj,hxj⟩:=mem_iUnion.mp hxj
 let e:=I.orderEmbOfFin rfl
 have bw (i:Fin I.card):e i∈I:=I.orderEmbOfFin_mem rfl i
 have Mb (l:Fin n) (hl:l∈I): ∃ i:Fin I.card,e i=l:=by
  let l':I:=⟨l,hl⟩
  exact ⟨(I.orderIsoOfFin rfl).symm l',
   congrArg Subtype.val ((I.orderIsoOfFin rfl).apply_symm_apply l')⟩
 let labels:Fin (I.card+1)->Fin n:=Fin.cons j e
 have aQa:j∉range e:=by
  rintro ⟨i,hi⟩
  have hh:=hIj (e i) (bw i)
  rw [hi] at hh
  exact (lt_irrefl _ hh)
 have xO:Injective labels:=Fin.cons_injective_of_injective aQa e.injective
 let offsets:Fin (I.card+1)->ℤ:=Fin.cons (kj.val:ℤ) (fun i=>(k (e i)).val)
 let t:UnitAddCircle:=((θ j+(kj.val:ℝ)*aY N:ℝ):UnitAddCircle)
 let τ:Fin I.card->UnitAddCircle:=fun i =>
  ((θ (e i)+((k (e i)).val:ℝ)*aY N:ℝ):UnitAddCircle)
 have hlt: ∀ i:Fin I.card,(labels i.succ).val<(labels 0).val:=by
  intro i
  simpa only [labels,Fin.cons_succ,Fin.cons_zero] using hIj (e i) (bw i)
 have hav:=hθ I.card labels xO offsets
 have hnot:(t,τ)∉dr (B \ range σ) (R j)
   R e:=by
  simpa only [E,dif_pos hlt,labels,offsets,Fin.cons_zero,Fin.cons_succ,
   Int.cast_natCast,t,τ] using hav
 apply hnot
 refine ⟨(x,t,τ),⟨⟨hxB,aU0⟩,hxj,?_⟩,rfl⟩
 change (connectedComponentIn
  {z | (z,τ)∈i6 R e} x).Nontrivial
 have iM:{z | (z,τ)∈i6 R e} =
   ⋃ i∈I,mm (R i) (θ i) N (k i):=by
  ext z
  simp only [i6,mem_iUnion,mem_preimage,mem_ofPred_eq]
  constructor
  ·rintro ⟨i,hi⟩
   exact ⟨e i,bw i,hi⟩
  ·rintro ⟨l,hl,hz⟩
   obtain ⟨i,rfl⟩:=Mb l hl
   exact ⟨i,hz⟩
 rwa [iM]
end J
section J
open scoped Manifold ContDiff
lemma bcP {R:Set (Sphere × UnitAddCircle)} {x:Sphere} {θ:ℝ} {N:ℕ} (ef:{t:UnitAddCircle | (x,t)∈R}.Subsingleton) {k l:Fin (N+1)} :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let mm (R:Set (Sphere × UnitAddCircle))
   (θ:ℝ) (N:ℕ) (k:Fin (N+1)):Set Sphere:=
  {x | (x,((θ+(k.val:ℝ)*aY N:ℝ):UnitAddCircle))∈R}
 ∀ (hk:x∈mm R θ N k) (hl:x∈mm R θ N l),k=l:=by
 intro aY mm hk hl
 exact bcR θ N (ef hk hl)
lemma Nj {R:Set (Sphere × UnitAddCircle)} {x:Sphere} {θ a b:ℝ} {N:ℕ} (bO:{t:UnitAddCircle | (x,t)∈R} ⊆
   ((↑):ℝ->UnitAddCircle) '' Icc a b) {k:Fin (N+1)} :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let mm (R:Set (Sphere × UnitAddCircle))
   (θ:ℝ) (N:ℕ) (k:Fin (N+1)):Set Sphere:=
  {x | (x,((θ+(k.val:ℝ)*aY N:ℝ):UnitAddCircle))∈R}
 ∀ (hk:x∈mm R θ N k),θ∈wu (aY N) a b:=by
 intro aY wu mm hk
 obtain ⟨r,hr,heq⟩:=bO hk
 obtain ⟨m,hm⟩:=(ll 1 _ _).mp heq
 refine ⟨(k.val:ℤ)+m*(N+1),?_⟩
 have iJ:((N:ℝ)+1)*aY N=1:=by
  simpa only [mul_comm] using YB N
 have fL:θ+(((k.val:ℤ)+m*(N+1):ℤ):ℝ)*aY N=r:=by
  push_cast
  calc
   _=θ+(k.val:ℝ)*aY N +
    (m:ℝ)*(((N:ℝ)+1)*aY N):=by ring
   _=r:=by rw [iJ];simpa only [mul_one] using hm.symm
 exact fL.symm ▸ hr
set_option maxHeartbeats 480000 in
lemma a6d {n N:ℕ} {P S:Type} (R:Fin n->Set (Sphere × UnitAddCircle)) (σ:S->Sphere) (a b:Fin n->S->ℝ) (θ:Fin n->ℝ) (pairs:P->Fin n × Fin n) (iZ: ∀ i j:Fin n,i≠j -> ∃ p,pairs p=(i,j)∨pairs p=(j,i)) (F:Set S) (bO: ∀ i s,{t:UnitAddCircle | (σ s,t)∈R i} ⊆
   ((↑):ℝ->UnitAddCircle) '' Icc (a i s) (b i s)) {s:S} :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let gG {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):Set S:=
  F∪{s | ∃ p,θ∈DW h
   (a (pairs p).1 s) (b (pairs p).1 s)
   (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
 let mm (R:Set (Sphere × UnitAddCircle))
   (θ:ℝ) (N:ℕ) (k:Fin (N+1)):Set Sphere:=
  {x | (x,((θ+(k.val:ℝ)*aY N:ℝ):UnitAddCircle))∈R}
 ∀ (hs:s∉gG F (aY N) pairs a b θ) {i j:Fin n} (hij:i≠j) (hi:σ s ∈ ⋃ k,mm (R i) (θ i) N k) (hj:σ s ∈ ⋃ k,mm (R j) (θ j) N k),False:=by
 intro aY wu DW gG mm hs i j hij hi hj
 obtain ⟨p,hp⟩:=iZ i j hij
 obtain ⟨k,hk⟩:=mem_iUnion.mp hi
 obtain ⟨l,hl⟩:=mem_iUnion.mp hj
 apply hs
 right
 refine ⟨p,?_⟩
 change θ (pairs p).1∈wu _ _ _ ∧
  θ (pairs p).2∈wu _ _ _
 rcases hp with hp | hp
 ·rw [hp]
  exact ⟨Nj (bO i s) hk,
   Nj (bO j s) hl⟩
 ·rw [hp]
  exact ⟨Nj (bO j s) hl,
   Nj (bO i s) hk⟩
end J
section J
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 480000 in
lemma a3h {n N:ℕ} {P S:Type} (R:Fin n->Set (Sphere × UnitAddCircle)) (hR: ∀ i,IsClosed (R i)) (σ:S->Sphere) (a b:Fin n->S->ℝ) (θ:Fin n->ℝ) (pairs:P->Fin n × Fin n) (iZ: ∀ i j:Fin n,i≠j -> ∃ p,pairs p=(i,j)∨pairs p=(j,i)) (F:Set S) (bO: ∀ i s,{t:UnitAddCircle | (σ s,t)∈R i} ⊆
   ((↑):ℝ->UnitAddCircle) '' Icc (a i s) (b i s)) {B A:Set Sphere} (hB:IsClosed B) (hTD:IsTotallyDisconnected B) (hAB:A⊆B) :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let gG {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):Set S:=
  F∪{s | ∃ p,θ∈DW h
   (a (pairs p).1 s) (b (pairs p).1 s)
   (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
 let mm (R:Set (Sphere × UnitAddCircle))
   (θ:ℝ) (N:ℕ) (k:Fin (N+1)):Set Sphere:=
  {x | (x,((θ+(k.val:ℝ)*aY N:ℝ):UnitAddCircle))∈R}
 let yW {S:Type} {n:ℕ}
   (R:Fin n->Set (Sphere × UnitAddCircle)) (θ:Fin n->ℝ) (N:ℕ)
   (A:Set Sphere) (σ:S->Sphere):Prop:=
  ∀ x∈A,x∉range σ -> ∀ j:Fin n,
   x ∈ ⋃ k,mm (R j) (θ j) N k →
   ∀ I:Finset (Fin n),(∀ i∈I,i.val<j.val) -> ∀ k:Fin n->Fin (N+1),
    ¬ (connectedComponentIn
     (⋃ i∈I,mm (R i) (θ i) N (k i)) x).Nontrivial
 ∀ (G0:Disjoint A (σ '' gG F (aY N) pairs a b θ)) (dF: ∀ x∈A,x∉range σ -> ∀ i,
   {t:UnitAddCircle | (x,t)∈R i}.Subsingleton) (cX:yW R θ N A σ) (j:Fin n) {x:Sphere} (hx:x∈A ∩ ⋃ k,mm (R j) (θ j) N k),connectedComponentIn
   (B ∪ ⋃ i:Fin n,⋃ (_:i.val<j.val),⋃ k,
    mm (R i) (θ i) N k) x={x}:=by
 intro aY wu DW gG mm yW G0 dF cX j x hx
 let L:Fin n->Fin (N+1)->Set Sphere:=fun i k =>
  mm (R i) (θ i) N k
 have hL (i:Fin n) (k:Fin (N+1)):IsClosed (L i k):=
  ajw (hR i) (θ i) N k
 by_cases jv:x∈range σ
 ·obtain ⟨s,rfl⟩:=jv
  have hs:s∉gG F (aY N) pairs a b θ:=by
   intro hs
   exact Set.disjoint_left.mp G0 hx.1 ⟨s,hs,rfl⟩
  have gH:σ s ∉ ⋃ i:Fin n,⋃ (_:i.val<j.val),⋃ k,L i k:=by
   intro h
   obtain ⟨i,hi⟩:=mem_iUnion.mp h
   obtain ⟨hij,hi⟩:=mem_iUnion.mp hi
   exact a6d R σ a b θ pairs iZ F bO hs
    (fun heq=>(ne_of_lt hij) (congrArg Fin.val heq)) hi hx.2
  rw [union_comm]
  apply Qc
   (isClosed_iUnion_of_finite (fun i=> isClosed_iUnion_of_finite
    (fun _=> isClosed_iUnion_of_finite (hL i)))) hB hTD (Or.inr (hAB hx.1))
  exact fun h=>(gH h).elim
 ·let e:Fin j.val->Fin n:=fun i=>⟨i.val,i.isLt.trans j.isLt⟩
  have heq:(⋃ i:Fin j.val,⋃ k,L (e i) k) =
    ⋃ i:Fin n,⋃ (_:i.val<j.val),⋃ k,L i k:=by
   ext y
   constructor
   ·rintro ⟨_,⟨i,hi,rfl⟩,hy⟩
    exact mem_iUnion₂.mpr ⟨e i,i.isLt,hy⟩
   ·intro hy
    obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp hy
    exact mem_iUnion.mpr ⟨⟨i.val,hi⟩,hy⟩
  have v3:connectedComponentIn ((⋃ i:Fin j.val,⋃ k,L (e i) k)∪B) x={x}:=by
   apply awf (fun i k=>L (e i) k)
    (fun i k=>hL (e i) k) hB hTD (hAB hx.1)
   ·intro i k l hk hl
    exact bcP (dF x hx.1 jv (e i)) hk hl
   ·intro I k vK
    let k':Fin n->Fin (N+1):=fun i=> if hi:i.val<j.val then k ⟨i.val,hi⟩ else 0
    have bh: ∀ i∈I.image e,i.val<j.val:=by
     intro i hi
     obtain ⟨r,_,rfl⟩:=Finset.mem_image.mp hi
     exact r.isLt
    apply cX x hx.1 jv j hx.2 (I.image e) bh k'
    apply vK.mono (connectedComponentIn_mono x ?_)
    intro y hy
    obtain ⟨i,hi,hy⟩:=mem_iUnion₂.mp hy
    apply mem_iUnion₂.mpr
    refine ⟨e i,Finset.mem_image.mpr ⟨i,hi,rfl⟩,?_⟩
    simpa only [k',e,dif_pos i.isLt] using hy
  rw [union_comm,← heq]
  exact v3
end J
lemma aHn {I J:Type} {C:Set Sphere} {π:Sphere->Sphere} (T:I->ℂ ≃ₜ ℂ) (F:J->ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let EV {I:Type} (π:Sphere->Sphere) (T:I->ℂ ≃ₜ ℂ):Set Sphere:=
  ⋃ i,π '' (((↑):ℂ->Sphere) '' closure (ag (T i)))
 ∀ (hF: ∀ j,closure (ag (F j)) ⊆
   (fun z:ℂ=>π (z:Sphere)) ⁻¹' ((π '' C)ᶜ∩(EV π T)ᶜ)),(∀ j,Disjoint (((↑):ℂ->Sphere) '' closure (ag (F j))) C) ∧
   ∀ i j,Disjoint (closure (ag (T i))) (closure (ag (F j))):=by
 intro ag EV hF
 constructor
 ·intro j
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ hc
  exact (hF j hz).1 ⟨(z:Sphere),hc,rfl⟩
 ·intro i j
  apply Set.disjoint_left.mpr
  intro z hzT hzF
  exact (hF j hzF).2 (mem_iUnion.mpr ⟨i,(z:Sphere),⟨z,hzT,rfl⟩,rfl⟩)
lemma aEY {N:ℕ} {θ r:ℝ} :
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 ∀ (hr:r∈lC (aY N) θ),∃ j:Fin (N+1),(r:UnitAddCircle) =
   ((θ+(j.val:ℝ)*aY N:ℝ):UnitAddCircle):=by
 intro aY lC hr
 have YB: ∀ (N:ℕ),aY N*((N:ℝ)+1)=1:=@YB
 obtain ⟨k,rfl⟩:=hr
 have hm0:0≤k % (N+1:ℤ):=Int.emod_nonneg _ (by omega)
 have hmN:k % (N+1:ℤ)<N+1:=Int.emod_lt_of_pos _ (by omega)
 let j:Fin (N+1):=⟨(k % (N+1:ℤ)).toNat,by omega⟩
 have hj:(j.val:ℤ)=k % (N+1:ℤ):=Int.toNat_of_nonneg hm0
 have hki:k=(j.val:ℤ)+(k/(N+1:ℤ))*(N+1:ℤ):=by
  rw [hj]
  nlinarith [Int.emod_add_mul_ediv k (N+1:ℤ)]
 have hk:(k:ℝ)=(j.val:ℝ)+((k/(N+1:ℤ):ℤ):ℝ)*((N:ℝ)+1):=by
  exact_mod_cast hki
 refine ⟨j,(ll 1 _ _).mpr ⟨k/(N+1:ℤ),?_⟩⟩
 calc
  θ+aY N*(k:ℝ)=θ+(j.val:ℝ)*aY N +
    ((k/(N+1:ℤ):ℤ):ℝ)*(aY N*((N:ℝ)+1)):=by
   rw [hk]
   ring
  _=_:=by rw [YB]
lemma aAx
  {n:ℕ} (hn:0<n) (P:Fin n->Prop)
  (hP: ∃ k:ℕ,∀ i:Fin n,i.val≠k->P i) :
  ∃ a:Fin n,∀ i,i≠a->P i:=by
 obtain ⟨k,hk⟩:=hP
 by_cases hkn:k<n
 ·refine ⟨⟨k,hkn⟩,fun i hi=>hk i ?_⟩
  exact fun heq=>hi (Fin.ext heq)
 ·exact ⟨⟨0,hn⟩,fun i _=>hk i (by omega)⟩
section J
open scoped ContDiff
lemma qP (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 frontier (de H) =
   Complex.equivRealProdCLM '' frontier (ag H):=by
 intro ag de
 exact (Complex.equivRealProdCLM.toHomeomorph.image_frontier _).symm
end J
end al
lemma aA9
  {J:Type} [Finite J] (I:J->Type) (U:Set Sphere)
  (M:J->Set Sphere) (hM: ∀ j,IsClosed (M j))
  (aV: ∀ j,frontier (M j)⊆U)
  (b:J->Sphere) (V: ∀ j,I j->Set Sphere)
  (hV: ∀ j i,IsOpen (V j i))
  (ay: ∀ j,M j \ {b j} ⊆ ⋃ i,V j i)
  {x:Sphere} (hx:x∉U) (hxb: ∀ j,x≠b j) :
  ∃ N:Set Sphere,IsOpen N∧x∈N ∧
   ∀ j,Disjoint N (M j) ∨ ∃ i,N⊆interior (M j)∩V j i:=by
 classical
 have cd (j:J): ∃ N:Set Sphere,IsOpen N∧x∈N ∧
   (Disjoint N (M j) ∨ ∃ i,N⊆interior (M j)∩V j i):=by
  by_cases hxm:x∈M j
  ·have hxi:x∈interior (M j):=
    (mem_interior_iff_notMem_frontier hxm).mpr (fun h=>hx (aV j h))
   obtain ⟨i,hi⟩:=mem_iUnion.mp (ay j ⟨hxm,hxb j⟩)
   exact ⟨interior (M j)∩V j i,isOpen_interior.inter (hV j i),
    ⟨hxi,hi⟩,Or.inr ⟨i,Subset.rfl⟩⟩
  ·exact ⟨(M j)ᶜ,(hM j).isOpen_compl,hxm,Or.inl disjoint_compl_left⟩
 choose N hNo hxN nO using cd
 refine ⟨⋂ j,N j,isOpen_iInter_of_finite hNo,mem_iInter.mpr hxN,?_⟩
 intro j
 have aq:(⋂ k,N k)⊆N j:=iInter_subset N j
 rcases nO j with hd | ⟨i,hi⟩
 ·exact Or.inl (hd.mono_left aq)
 ·exact Or.inr ⟨i,aq.trans hi⟩
lemma aBa
  {X J:Type} [TopologicalSpace X] [Finite J] (I:J->Type)
  (C:Set X) (M:J->Set X) (hM: ∀ j,IsClosed (M j))
  (V: ∀ j,I j->Set X) (hV: ∀ j i,IsOpen (V j i))
  (nO: ∀ j,Disjoint C (M j) ∨ ∃ i,C⊆interior (M j)∩V j i) :
  ∃ N:Set X,IsOpen N∧C⊆N ∧
   ∀ j,Disjoint N (M j) ∨ ∃ i,N⊆interior (M j)∩V j i:=by
 have cd (j:J): ∃ N:Set X,IsOpen N∧C⊆N ∧
   (Disjoint N (M j) ∨ ∃ i,N⊆interior (M j)∩V j i):=by
  rcases nO j with hd | ⟨i,hi⟩
  ·exact ⟨(M j)ᶜ,(hM j).isOpen_compl,hd.subset_compl_right,
    Or.inl disjoint_compl_left⟩
  ·exact ⟨interior (M j)∩V j i,isOpen_interior.inter (hV j i),
    hi,Or.inr ⟨i,Subset.rfl⟩⟩
 choose N hNo hCN aNc using cd
 refine ⟨⋂ j,N j,isOpen_iInter_of_finite hNo,
  fun x hx=> mem_iInter.mpr (fun j=>hCN j hx),?_⟩
 intro j
 have aq:(⋂ k,N k)⊆N j:=iInter_subset N j
 rcases aNc j with hd | ⟨i,hi⟩
 ·exact Or.inl (hd.mono_left aq)
 ·exact Or.inr ⟨i,aq.trans hi⟩
namespace al
lemma y2 {X:Type} (A B:Set X) (u v:X->ℝ × ℝ) (z:X) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 |cG (A.indicator u z) (B.indicator v z)| =
   (A∩B).indicator (fun z => |cG (u z) (v z)|) z:=by
 intro cG
 by_cases ha:z∈A <;> by_cases hb:z∈B <;>
  simp [ha,hb,cG]
lemma aYU {X:Type} [MeasurableSpace X] (μ:Measure X) {A B:Set X} (hA:MeasurableSet A) (hB:MeasurableSet B) (u v:X->ℝ × ℝ) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 (∫ z,|cG (A.indicator u z) (B.indicator v z)| ∂μ) =
  ∫ z in A∩B,|cG (u z) (v z)| ∂μ:=by
 intro cG
 have y2: ∀ {X:Type} (A B:Set X) (u v:X->ℝ × ℝ) (z:X),|cG (A.indicator u z) (B.indicator v z)| = (A∩B).indicator (fun z => |cG (u z) (v z)|) z:=@y2
 simp_rw [y2]
 exact integral_indicator (hA.inter hB)
set_option maxHeartbeats 480000 in
lemma a3v {X P:Type} [MeasurableSpace X] [Fintype P] (μ:Measure X) {n:ℕ} (pairs:P->Fin n × Fin n) (M:Fin n->Set X) (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ) (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (θ:Fin n->ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 let apw {X:Type} [MeasurableSpace X]
   (μ:Measure X) {n:ℕ} (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (i j:Fin n) (θ:Fin n->ℝ):ℝ:=
  ∫ z,|cG
   (iQ h δ (χ z) (θ i) (x i z) (u i z) (c z))
   (iQ h δ (χ z) (θ j) (x j z) (u j z) (c z))| ∂μ
 let A1 {X P:Type} [MeasurableSpace X] [Fintype P]
   (μ:Measure X) {n:ℕ} (pairs:P->Fin n × Fin n) (M:Fin n->Set X)
   (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (θ:Fin n->ℝ):ℝ:=
  ∑ p,apw (μ.restrict (M (pairs p).1∩M (pairs p).2))
   u c x χ h δ (pairs p).1 (pairs p).2 θ
 0≤A1 μ pairs M u c x χ h δ θ:=by
 intro kg b9 cG iQ apw A1
 exact Finset.sum_nonneg (fun _ _=> integral_nonneg (fun _=>abs_nonneg _))
lemma aYM {X P:Type} [MeasurableSpace X] [Fintype P] {μ:Measure X} [SFinite μ] {n:ℕ} (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (M:Fin n->Set X) (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ) (x:Fin n->X->ℝ) (χ:X->ℝ) (hu: ∀ i,Measurable (u i)) (hc:Measurable c) (hx: ∀ i,Measurable (x i)) (hχ:Measurable χ) (hu2: ∀ i,MemLp (u i) 2 (μ.restrict (M i))) (hc2:MemLp c 2 μ) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 let apw {X:Type} [MeasurableSpace X]
   (μ:Measure X) {n:ℕ} (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (i j:Fin n) (θ:Fin n->ℝ):ℝ:=
  ∫ z,|cG
   (iQ h δ (χ z) (θ i) (x i z) (u i z) (c z))
   (iQ h δ (χ z) (θ j) (x j z) (u j z) (c z))| ∂μ
 let A1 {X P:Type} [MeasurableSpace X] [Fintype P]
   (μ:Measure X) {n:ℕ} (pairs:P->Fin n × Fin n) (M:Fin n->Set X)
   (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (θ:Fin n->ℝ):ℝ:=
  ∑ p,apw (μ.restrict (M (pairs p).1∩M (pairs p).2))
   u c x χ h δ (pairs p).1 (pairs p).2 θ
 Integrable (A1 μ pairs M u c x χ h δ)
    (Measure.pi (fun _:Fin n=>f3 h)) ∧
   (∫ θ,A1 μ pairs M u c x χ h δ θ
    ∂Measure.pi (fun _:Fin n=>f3 h)) ≤
    (∑ p,∫ z in M (pairs p).1∩M (pairs p).2,
     |cG (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ) +
     h*(∑ p,∫ z in M (pairs p).1∩M (pairs p).2,
      |cG (u (pairs p).1 z) (c z)| +
       |cG (c z) (u (pairs p).2 z)| ∂μ):=by
 intro kg b9 cG f3 iQ apw A1
 let ν:P->Measure X:=fun p=>μ.restrict (M (pairs p).1∩M (pairs p).2)
 have hui p:MemLp (u (pairs p).1) 2 (ν p):=
  (hu2 _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
 have huj p:MemLp (u (pairs p).2) 2 (ν p):=
  (hu2 _).mono_measure (Measure.restrict_mono inter_subset_right le_rfl)
 have hci p:MemLp c 2 (ν p):=hc2.mono_measure Measure.restrict_le_self
 have lM p:=x3 (hui p) (huj p)
 have f9 p:=(x3 (hui p) (hci p)).add
  (x3 (hci p) (huj p))
 have hb p:=(lM p).add ((f9 p).const_mul h)
 have hi p:=aYQ u c x χ hu hc hx hχ
  hh hδ c5 kR kS (iZ p) (hb p)
 refine ⟨integrable_finsetSum _ (fun p _=>hi p),?_⟩
 unfold A1
 rw [integral_finsetSum _ (fun p _=>hi p)]
 calc
  _ ≤ ∑ p,∫ z,|cG (u (pairs p).1 z) (u (pairs p).2 z)| +
    h*(|cG (u (pairs p).1 z) (c z)| +
     |cG (c z) (u (pairs p).2 z)|) ∂ν p:=by
   apply Finset.sum_le_sum
   intro p _
   exact aGR (iZ p)
    (u (pairs p).1) (u (pairs p).2) c (x (pairs p).1) (x (pairs p).2) χ
    hh hδ c5 kR kS
    (ai3 _ _ _ _ _ _
     (hu _) (hu _) hc (hx _) (hx _) hχ hh hδ c5 kR kS (hb p)) (hb p)
  _=(∑ p,((∫ z,|cG (u (pairs p).1 z) (u (pairs p).2 z)| ∂ν p) +
    h*(∫ z,|cG (u (pairs p).1 z) (c z)| +
     |cG (c z) (u (pairs p).2 z)| ∂ν p))):=by
   apply Finset.sum_congr rfl
   intro p _
   exact (integral_add (lM p) ((f9 p).const_mul h)).trans
    (congrArg (fun t=>(∫ z,|cG (u (pairs p).1 z) (u (pairs p).2 z)| ∂ν p)+t)
     (integral_const_mul h _))
  _=_:=by rw [Finset.sum_add_distrib,← Finset.mul_sum]
set_option maxHeartbeats 480000 in
lemma aCD {X P S:Type} [MeasurableSpace X] [Fintype P] [Countable S] {μ:Measure X} [SFinite μ] {n:ℕ} (pairs:P->Fin n × Fin n) (iZ: ∀ p,(pairs p).1≠(pairs p).2) (M:Fin n->Set X) (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ) (x:Fin n->X->ℝ) (χ:X->ℝ) (hu: ∀ i,Measurable (u i)) (hc:Measurable c) (hx: ∀ i,Measurable (x i)) (hχ:Measurable χ) (hu2: ∀ i,MemLp (u i) 2 (μ.restrict (M i))) (hc2:MemLp c 2 μ) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) (F:Set S) (hF:F.Finite) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) (Q:ℕ->(Fin n->ℝ)->Prop) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let gG {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):Set S:=
  F∪{s | ∃ p,θ∈DW h
   (a (pairs p).1 s) (b (pairs p).1 s)
   (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
 let fC (h:ℝ) (k:ℕ):ℝ:=
  h/8*aY k
 let apw {X:Type} [MeasurableSpace X]
   (μ:Measure X) {n:ℕ} (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (i j:Fin n) (θ:Fin n->ℝ):ℝ:=
  ∫ z,|cG
   (iQ h δ (χ z) (θ i) (x i z) (u i z) (c z))
   (iQ h δ (χ z) (θ j) (x j z) (u j z) (c z))| ∂μ
 let A1 {X P:Type} [MeasurableSpace X] [Fintype P]
   (μ:Measure X) {n:ℕ} (pairs:P->Fin n × Fin n) (M:Fin n->Set X)
   (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (θ:Fin n->ℝ):ℝ:=
  ∑ p,apw (μ.restrict (M (pairs p).1∩M (pairs p).2))
   u c x χ h δ (pairs p).1 (pairs p).2 θ
 ∀ (hQ: ∀ N,∀ᵐ θ ∂jC n N,Q N θ) {η ρ:ℝ} (hη:0<η) (hρ:0<ρ) (bh:(∑ p,∫ z in M (pairs p).1∩M (pairs p).2,
   |cG (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ)<η/4),∃ (N:ℕ) (θ:Fin n->ℝ),aY N<ρ∧Q N θ ∧
   (gG F (aY N) pairs a b θ).Finite ∧
   aY N *
    Real.sqrt ((gG F (aY N) pairs a b θ).ncard:ℝ)<η ∧
   ∃ᶠ k in atTop,A1 μ pairs M u c x χ (aY N)
    (fC (aY N) k) θ<η:=by
 intro kg b9 cG f3 aY jC wu iQ DW gG fC apw A1 hQ η ρ hη hρ bh
 let W:ℕ->ℕ->(Fin n->ℝ)->ℝ:=fun N k =>
  A1 μ pairs M u c x χ (aY N)
   (fC (aY N) k)
 have LQ N k:=aYM pairs iZ
  M u c x χ hu hc hx hχ hu2 hc2 (ir N)
  (OL (ir N) k)
  (Zj (ir N) k) kR kS
 have agW:=((Bi.mul_const
  (∑ p,∫ z in M (pairs p).1∩M (pairs p).2,
   |cG (u (pairs p).1 z) (c z)| +
    |cG (c z) (u (pairs p).2 z)| ∂μ)).const_add
   (∑ p,∫ z in M (pairs p).1∩M (pairs p).2,
    |cG (u (pairs p).1 z) (u (pairs p).2 z)| ∂μ))
 simp only [zero_mul,add_zero] at agW
 have kv: ∀ᶠ N in atTop,∀ k,(∫ θ,W N k θ ∂jC n N)<η/4:=by
  filter_upwards [agW.eventually_lt_const bh] with N hN k
  exact (LQ N k).2.trans_lt hN
 exact aCE F hF pairs iZ a b
  ec i0 W Q hη hρ (fun N k=>(LQ N k).1)
  (fun N k=>Filter.Eventually.of_forall
   (a3v μ pairs M u c x χ _ _)) hQ kv
section J
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma a3w {n:ℕ} {G K:Set (ℝ × ℝ)} (hG:IsOpen G) (hK:MeasurableSet K) (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,MeasurableSet (M i)) (aV: ∀ i,frontier (M i)⊆K) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (χ:(ℝ × ℝ)->ℝ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 let apw {X:Type} [MeasurableSpace X]
   (μ:Measure X) {n:ℕ} (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (i j:Fin n) (θ:Fin n->ℝ):ℝ:=
  ∫ z,|cG
   (iQ h δ (χ z) (θ i) (x i z) (u i z) (c z))
   (iQ h δ (χ z) (θ j) (x j z) (u j z) (c z))| ∂μ
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 let g3 {n:ℕ} (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
   Fin n->(ℝ × ℝ)->UnitAddCircle:=
  fun i=>pR (f i) χ (b9 (aY N) δ (θ i))
 let A1 {X P:Type} [MeasurableSpace X] [Fintype P]
   (μ:Measure X) {n:ℕ} (pairs:P->Fin n × Fin n) (M:Fin n->Set X)
   (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (θ:Fin n->ℝ):ℝ:=
  ∑ p,apw (μ.restrict (M (pairs p).1∩M (pairs p).2))
   u c x χ h δ (pairs p).1 (pairs p).2 θ
 ∀ (hf: ∀ i,bZ (f i) (G∩interior (M i))) (hmf: ∀ i,Measurable (f i)) (hdf: ∀ i,Measurable (a7 (f i))) (hf2: ∀ i,MemLp (a7 (f i)) 2
   ((volume.restrict (G \ K)).restrict (M i))) (hχ:ContDiff ℝ ∞ χ) (LM:Measurable (cK χ)) (x1:MemLp (cK χ) 2 (volume.restrict (G \ K))) (N:ℕ) {δ:ℝ} (hδ:0<δ) (c5:δ<aY N/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) (θ:Fin n->ℝ),IntegrableOn (eQ M (g3 f χ N δ θ)) (G \ K) ∧
   (∫ z in G \ K,eQ M (g3 f χ N δ θ) z) =
    A1 (volume.restrict (G \ K)) c8 M
     (fun i=>a7 (f i)) (cK χ)
     (fun i z=>gu (f i z)) χ (aY N) δ θ:=by
 intro kH kg b9 cG cK aY iQ apw n8 c8 bZ gu iH k0 bL a7 pR eQ g3 A1 hf hmf hdf hf2 hχ LM x1 N δ hδ c5 kR kS θ
 let μ:=volume.restrict (G \ K)
 let d:n8 n->(ℝ × ℝ)->ℝ:=fun p z => |cG
  (iQ (aY N) δ (χ z) (θ (c8 p).1)
   (gu (f (c8 p).1 z)) (a7 (f (c8 p).1) z)
   (cK χ z))
  (iQ (aY N) δ (χ z) (θ (c8 p).2)
   (gu (f (c8 p).2 z)) (a7 (f (c8 p).2) z)
   (cK χ z))|
 let e:n8 n->(ℝ × ℝ)->ℝ:=fun p z => |cG
  ((M (c8 p).1).indicator (a7 (g3 f χ N δ θ (c8 p).1)) z)
  ((M (c8 p).2).indicator (a7 (g3 f χ N δ θ (c8 p).2)) z)|
 have ir: ∀ (N:ℕ),0<aY N:=@ir
 have aYS: ∀ {X:Type} [MeasurableSpace X] {μ:Measure X} (u v c:X->ℝ × ℝ) (x y χ:X->ℝ) (hu:Measurable u) (hv:Measurable v) (hc:Measurable c) (hx:Measurable x) (hy:Measurable y) (hχ:Measurable χ) (hu2:MemLp u 2 μ) (hv2:MemLp v 2 μ) (hc2:MemLp c 2 μ) {h δ:ℝ} (hh:0<h) (hδ:0<δ) (c5:δ<h/4) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) (θ φ:ℝ),Integrable (fun z => |cG (iQ h δ (χ z) θ (x z) (u z) (c z)) (iQ h δ (χ z) φ (y z) (v z) (c z))|) μ:=@aYS
 have nL: ∀ {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X),(iH f a x:UnitAddCircle)=f x:=@nL
 have tV: ∀ {X:Type} (f:X->UnitAddCircle) (x:X),f x≠(k0 f x:UnitAddCircle):=@tV
 have at7: ∀ {f:(ℝ × ℝ)->UnitAddCircle} {u χ:(ℝ × ℝ)->ℝ} {x:ℝ × ℝ} (hf:ContinuousAt f x) (hu:ContDiffAt ℝ ∞ u x) (hχ:ContDiffAt ℝ ∞ χ x) (bd:(fun y=>(u y:UnitAddCircle))=ᶠ[𝓝 x] f) (N:ℕ) {δ:ℝ} (hδ:0<δ) (c5:δ<aY N/4) (θ:ℝ),a7 (pR f χ (b9 (aY N) δ θ)) x=iQ (aY N) δ (χ x) θ (gu (f x)) (a7 f x) (cK χ x):=@at7
 have Nt:Measurable gu:=@Nt
 have y2: ∀ {X:Type} (A B:Set X) (u v:X->ℝ × ℝ) (z:X),|cG (A.indicator u z) (B.indicator v z)| = (A∩B).indicator (fun z => |cG (u z) (v z)|) z:=@y2
 have xH (z:ℝ × ℝ) (hz:z∈G \ K) (i:Fin n) (hzM:z∈M i) :
   a7 (g3 f χ N δ θ i) z =
    iQ (aY N) δ (χ z) (θ i)
     (gu (f i z)) (a7 (f i) z) (cK χ z):=by
  have hzi:z∈interior (M i):=
   (mem_interior_iff_notMem_frontier hzM).mpr (fun hb=>hz.2 (aV i hb))
  exact at7
   ((_root_.OMA.S_arxiv_2603_15098.al.bZ.continuousOn (hf i)).continuousAt ((hG.inter isOpen_interior).mem_nhds ⟨hz.1,hzi⟩))
   (hf i z ⟨hz.1,hzi⟩ _ (tV (f i) z)) hχ.contDiffAt
   (Filter.Eventually.of_forall (nL (f i) (k0 (f i) z)))
   N hδ c5 (θ i)
 have heq (p:n8 n):e p=ᵐ[μ] (M (c8 p).1∩M (c8 p).2).indicator (d p):=by
  filter_upwards [ae_restrict_mem (hG.measurableSet.diff hK)] with z hz
  dsimp only [e]
  rw [y2]
  by_cases hm:z∈M (c8 p).1∩M (c8 p).2
  ·simp only [indicator_of_mem hm]
   rw [xH z hz _ hm.1,xH z hz _ hm.2]
  ·simp only [indicator_of_notMem hm]
 have hi (p:n8 n):Integrable (d p)
   (μ.restrict (M (c8 p).1∩M (c8 p).2)):=by
  apply aYS _ _ _ _ _ _
   (hdf _) (hdf _) LM (Nt.comp (hmf _))
   (Nt.comp (hmf _)) hχ.continuous.measurable
   ((hf2 _).mono_measure (Measure.restrict_mono inter_subset_left le_rfl))
   ((hf2 _).mono_measure (Measure.restrict_mono inter_subset_right le_rfl))
   (x1.mono_measure Measure.restrict_le_self)
   (ir N) hδ c5 kR kS
 have hei (p:n8 n):Integrable (e p) μ:=
  ((integrable_indicator_iff ((hM _).inter (hM _))).2 (hi p)).congr (heq p).symm
 refine ⟨integrable_finsetSum _ (fun p _=>hei p),?_⟩
 change (∫ z,∑ p,e p z ∂μ) = ∑ p,∫ z,d p z ∂μ.restrict (M (c8 p).1∩M (c8 p).2)
 rw [integral_finsetSum _ (fun p _=>hei p)]
 apply Finset.sum_congr rfl
 intro p _
 rw [integral_congr_ae (heq p),integral_indicator ((hM _).inter (hM _))]
lemma aCC {n:ℕ} {S:Type} [Countable S] {G K:Set (ℝ × ℝ)} (hG:IsOpen G) (hK:MeasurableSet K) (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,MeasurableSet (M i)) (aV: ∀ i,frontier (M i)⊆K) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (χ:(ℝ × ℝ)->ℝ) :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let gG {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):Set S:=
  F∪{s | ∃ p,θ∈DW h
   (a (pairs p).1 s) (b (pairs p).1 s)
   (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
 let fC (h:ℝ) (k:ℕ):ℝ:=
  h/8*aY k
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 let g3 {n:ℕ} (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
   Fin n->(ℝ × ℝ)->UnitAddCircle:=
  fun i=>pR (f i) χ (b9 (aY N) δ (θ i))
 ∀ (hf: ∀ i,bZ (f i) (G∩interior (M i))) (hmf: ∀ i,Measurable (f i)) (hdf: ∀ i,Measurable (a7 (f i))) (hf2: ∀ i,MemLp (a7 (f i)) 2
   ((volume.restrict (G \ K)).restrict (M i))) (hχ:ContDiff ℝ ∞ χ) (LM:Measurable (cK χ)) (x1:MemLp (cK χ) 2 (volume.restrict (G \ K))) (kR: ∀ z,0≤χ z) (kS: ∀ z,χ z≤1) (F:Set S) (hF:F.Finite) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) (P:ℕ->(Fin n->ℝ)->Prop) (hP: ∀ N,∀ᵐ θ ∂jC n N,P N θ) {η ρ:ℝ} (hη:0<η) (hρ:0<ρ) (bh:(∑ p:n8 n,∫ z in M (c8 p).1∩M (c8 p).2,
   |cG (a7 (f (c8 p).1) z)
    (a7 (f (c8 p).2) z)| ∂volume.restrict (G \ K))<η/4),∃ (N:ℕ) (θ:Fin n->ℝ),aY N<ρ∧P N θ ∧
   (gG F (aY N) c8 a b θ).Finite ∧
   aY N *
    Real.sqrt ((gG F (aY N) c8 a b θ).ncard:ℝ)<η ∧
   (∀ k,IntegrableOn (eQ M (g3 f χ N
    (fC (aY N) k) θ)) (G \ K)) ∧
   ∃ᶠ k in atTop,(∫ z in G \ K,eQ M (g3 f χ N
    (fC (aY N) k) θ) z)<η:=by
 intro kH kg b9 cG cK f3 aY jC wu DW gG fC n8 c8 bZ gu iH k0 bL a7 pR eQ g3 hf hmf hdf hf2 hχ LM x1 kR kS F hF a b ec i0 P hP η ρ hη hρ bh
 let iQ (h δ χ θ x:ℝ) (u c:ℝ × ℝ):ℝ × ℝ:=
  ((1 - χ)+χ*deriv (b9 h δ θ) x) • u +
   (b9 h δ θ x - x) • c
 let apw {X:Type} [MeasurableSpace X]
   (μ:Measure X) {n:ℕ} (u:Fin n->X->ℝ × ℝ) (c:X->ℝ × ℝ)
   (x:Fin n->X->ℝ) (χ:X->ℝ) (h δ:ℝ) (i j:Fin n) (θ:Fin n->ℝ):ℝ:=
  ∫ z,|cG
   (iQ h δ (χ z) (θ i) (x i z) (u i z) (c z))
   (iQ h δ (χ z) (θ j) (x j z) (u j z) (c z))| ∂μ
 obtain ⟨N,θ,hN,Sf,bj,k6,cj⟩:=
  aCD c8 ZK M
   (fun i=>a7 (f i)) (cK χ)
   (fun i z=>gu (f i z)) χ hdf LM
   (fun i=>Nt.comp (hmf i)) hχ.continuous.measurable
   hf2 x1 kR kS F hF a b ec i0 P hP hη hρ bh
 have bE (k:ℕ):=a3w hG hK M hM aV
  f χ hf hmf hdf hf2 hχ LM x1 N (OL (ir N) k)
   (Zj (ir N) k) kR kS θ
 refine ⟨N,θ,hN,Sf,bj,k6,fun k=>(bE k).1,?_⟩
 exact cj.mono (fun k hk=>(bE k).2.trans_lt hk)
end J
section J
open Finset
open scoped ContDiff
lemma aYL {μ:Measure (ℝ × ℝ)} {n:ℕ} (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,MeasurableSet (M i)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 ∀ (hf: ∀ i,MemLp (a7 (f i)) 2 (μ.restrict (M i))),Integrable (eQ M f) μ:=by
 intro cG n8 c8 gu iH k0 bL a7 eQ hf
 have hi (i:Fin n):MemLp ((M i).indicator (a7 (f i))) 2 μ:=
  (memLp_indicator_iff_restrict (hM i)).mpr (hf i)
 exact integrable_finsetSum univ (fun p _ =>
  x3 (hi (c8 p).1) (hi (c8 p).2))
lemma W2 {n:ℕ} (M:Fin n->Set (ℝ × ℝ)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 0≤eQ M f z:=by
 intro cG n8 c8 gu iH k0 bL a7 eQ
 exact sum_nonneg (fun _ _=>abs_nonneg _)
set_option maxHeartbeats 480000 in
lemma aE9 :
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 ∀ (aD:bt) {G K₀:Set (ℝ × ℝ)} (hG:IsOpen G) (hGc:IsCompact Gᶜ) (o6:IsClosed K₀) (o7:K₀⊆G) {n:ℕ} (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,MeasurableSet (M i)) (SK: ∀ i,frontier (M i)⊆G) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (hf: ∀ i,MemLp (a7 (f i)) 2 ((volume.restrict G).restrict (M i))) {η:ℝ} (hη:0<η),∃ (ψ:(ℝ × ℝ)->ℝ) (t:ℝ) (K:Set (ℝ × ℝ)) (χ:(ℝ × ℝ)->ℝ),
   ContDiff ℝ ∞ ψ∧HasCompactSupport ψ∧t∈Set.Ioo 0 1 ∧
   (∀ z,ψ z=t->fderiv ℝ ψ z≠0)∧K={z | ψ z≤t} ∧
   IsClosed K∧K₀⊆interior K∧K⊆G∧IsCompact (closure Kᶜ) ∧
   (∀ i,frontier (M i)⊆interior K) ∧
   (∫ z in G \ K,eQ M f z)<η ∧
   ContDiff ℝ ∞ χ∧HasCompactSupport χ∧(∀ z,χ z∈Set.Icc 0 1) ∧
   (∀ᶠ z in 𝓝ˢ K,χ z=0)∧(∀ᶠ z in 𝓝ˢ Gᶜ,χ z=1) ∧
   MemLp (cK χ) 2 volume:=by
 intro bt cG cK n8 c8 gu iH k0 bL a7 eQ aD G K₀ hG hGc o6 o7 n M hM SK f hf η hη
 let A:=K₀ ∪ ⋃ i,frontier (M i)
 have hA:IsClosed A:=o6.union (isClosed_iUnion_of_finite fun _=> isClosed_frontier)
 have hAG:A⊆G:=union_subset o7 (iUnion_subset SK)
 obtain ⟨ψ,t,K,hψ,AU,ht,fF,R6,hK,hAK,hKG,hKc,cI⟩:=
  aE4 aD hG hGc hA hAG
   (aYL M hM f hf) (W2 M f) hη
 obtain ⟨χ,hχ,Dq,wk,me,jP,x1⟩:=
  aB0 hGc hK hKG
 refine ⟨ψ,t,K,χ,hψ,AU,ht,fF,R6,hK,
  subset_union_left.trans hAK,hKG,hKc,?_,cI,
  hχ,Dq,wk,me,jP,x1⟩
 intro i
 exact (subset_iUnion_of_subset i (Subset.refl _)).trans (subset_union_right.trans hAK)
lemma aZh {μ:Measure (ℝ × ℝ)} {n:ℕ} (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,MeasurableSet (M i)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 ∀ (hf: ∀ i,MemLp (a7 (f i)) 2 (μ.restrict (M i))),(∫ z,eQ M f z ∂μ) =
   ∑ p:n8 n,∫ z in M (c8 p).1∩M (c8 p).2,
    |cG (a7 (f (c8 p).1) z)
     (a7 (f (c8 p).2) z)| ∂μ:=by
 intro cG n8 c8 gu iH k0 bL a7 eQ hf
 have hi (i:Fin n):MemLp ((M i).indicator (a7 (f i))) 2 μ:=
  (memLp_indicator_iff_restrict (hM i)).mpr (hf i)
 unfold eQ
 rw [integral_finsetSum _ (fun p _ =>
  x3 (hi (c8 p).1) (hi (c8 p).2))]
 apply sum_congr rfl
 intro p _
 exact aYU μ (hM _) (hM _) _ _
set_option maxHeartbeats 480000 in
lemma aFa :
 let kH {X:Type} (u χ:X->ℝ) (P:ℝ->ℝ) (x:X):ℝ:=
  u x+χ x*(P (u x) - u x)
 let bt:Prop:=
  ∀ f:ℂ->ℝ,ContDiff ℝ (⊤: ℕ∞) f->HasCompactSupport f →
   volume (f '' {z | fderiv ℝ f z=0})=0
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let f3 (h:ℝ):Measure ℝ:=ProbabilityTheory.cond volume (Icc 0 h)
 let aY (N:ℕ):ℝ:=1/((N:ℝ)+1)
 let jC (n N:ℕ):Measure (Fin n->ℝ):=
  Measure.pi (fun _:Fin n=>f3 (aY N))
 let wu (h a b:ℝ):Set ℝ:=
  {θ | ∃ k:ℤ,θ+(k:ℝ)*h∈Icc a b}
 let DW {n:ℕ} (h a b c d:ℝ) (i j:Fin n) :
   Set (Fin n->ℝ):=
  {θ | θ i∈wu h a b∧θ j∈wu h c d}
 let gG {n:ℕ} {P S:Type} (F:Set S)
   (h:ℝ) (pairs:P->Fin n × Fin n) (a b:Fin n->S->ℝ)
   (θ:Fin n->ℝ):Set S:=
  F∪{s | ∃ p,θ∈DW h
   (a (pairs p).1 s) (b (pairs p).1 s)
   (a (pairs p).2 s) (b (pairs p).2 s) (pairs p).1 (pairs p).2}
 let fC (h:ℝ) (k:ℕ):ℝ:=
  h/8*aY k
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let pR {X:Type} (f:X->UnitAddCircle) (χ:X->ℝ) (P:ℝ->ℝ)
   (x:X):UnitAddCircle:=
  (kH (fun y=>gu (f y)) χ P x:UnitAddCircle)
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 let g3 {n:ℕ} (f:Fin n->(ℝ × ℝ)->UnitAddCircle)
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (δ:ℝ) (θ:Fin n->ℝ) :
   Fin n->(ℝ × ℝ)->UnitAddCircle:=
  fun i=>pR (f i) χ (b9 (aY N) δ (θ i))
 ∀ (aD:bt) {G K₀:Set (ℝ × ℝ)} (hG:IsOpen G) (hGc:IsCompact Gᶜ) (o6:IsClosed K₀) (o7:K₀⊆G) {n:ℕ} {S:Type} [Countable S] (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,MeasurableSet (M i)) (SK: ∀ i,frontier (M i)⊆G) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (hf: ∀ i,bZ (f i) (G∩interior (M i))) (hmf: ∀ i,Measurable (f i)) (hdf: ∀ i,Measurable (a7 (f i))) (hf2: ∀ i,MemLp (a7 (f i)) 2 ((volume.restrict G).restrict (M i))) (F:Set S) (hF:F.Finite) (a b:Fin n->S->ℝ) (ec: ∀ i s,0≤b i s - a i s) (i0: ∀ i,Summable (fun s=>(b i s - a i s) ^ 2)) (P:ℕ->(Fin n->ℝ)->Prop) (hP: ∀ N,∀ᵐ θ ∂jC n N,P N θ) {η ρ:ℝ} (hη:0<η) (hρ:0<ρ),∃ (ψ:(ℝ × ℝ)->ℝ) (t:ℝ) (K:Set (ℝ × ℝ))
   (χ:(ℝ × ℝ)->ℝ) (N:ℕ) (θ:Fin n->ℝ),
   ContDiff ℝ ∞ ψ∧HasCompactSupport ψ∧t∈Set.Ioo 0 1 ∧
   (∀ z,ψ z=t->fderiv ℝ ψ z≠0)∧K={z | ψ z≤t} ∧
   IsClosed K∧K₀⊆interior K∧K⊆G∧IsCompact (closure Kᶜ) ∧
   (∀ i,frontier (M i)⊆interior K) ∧
   ContDiff ℝ ∞ χ∧HasCompactSupport χ∧(∀ z,χ z∈Set.Icc 0 1) ∧
   (∀ᶠ z in 𝓝ˢ K,χ z=0)∧(∀ᶠ z in 𝓝ˢ Gᶜ,χ z=1) ∧
   aY N<ρ∧P N θ ∧
   (gG F (aY N) c8 a b θ).Finite ∧
   aY N *
    Real.sqrt ((gG F (aY N) c8 a b θ).ncard:ℝ)<η ∧
   (∀ k,IntegrableOn (eQ M (g3 f χ N
    (fC (aY N) k) θ)) (G \ K)) ∧
   ∃ᶠ k in atTop,(∫ z in G \ K,eQ M (g3 f χ N
    (fC (aY N) k) θ) z)<η:=by
 intro kH bt kg b9 cG f3 aY jC wu DW gG fC n8 c8 bZ gu iH k0 bL a7 pR eQ g3 aD G K₀ hG hGc o6 o7 n S _ M hM SK f hf hmf hdf hf2 F hF a b ec i0 P hP η ρ hη hρ
 have aZh: ∀ {μ:Measure (ℝ × ℝ)} {n:ℕ} (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,MeasurableSet (M i)) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (hf: ∀ i,MemLp (a7 (f i)) 2 (μ.restrict (M i))),(∫ z,eQ M f z ∂μ) = ∑ p:n8 n,∫ z in M (c8 p).1∩M (c8 p).2,|cG (a7 (f (c8 p).1) z) (a7 (f (c8 p).2) z)| ∂μ:=@aZh
 obtain ⟨ψ,t,K,χ,hψ,AU,ht,fF,R6,hK,zV,hKG,hKc,
   hbd,bh,hχ,Dq,wk,me,jP,x1⟩:=
  aE9 aD hG hGc o6 o7 M hM SK f hf2
   (η:=η/4) (div_pos hη (by norm_num))
 have agF (i:Fin n):MemLp (a7 (f i)) 2
   ((volume.restrict (G \ K)).restrict (M i)):=
  (hf2 i).mono_measure (Measure.restrict_mono_measure
   (Measure.restrict_mono_set volume Set.sdiff_subset) (M i))
 have hsum:(∑ p:n8 n,∫ z in M (c8 p).1∩M (c8 p).2,
   |cG (a7 (f (c8 p).1) z)
    (a7 (f (c8 p).2) z)| ∂volume.restrict (G \ K))<η/4:=by
  rw [← aZh M hM f agF]
  exact bh
 obtain ⟨N,θ,hN,Sf,bj,k6,hvi,cj⟩:=
  aCC hG hK.measurableSet M hM
   (fun i=>(hbd i).trans interior_subset) f χ hf hmf hdf agF hχ
   (a4W χ) (x1.mono_measure Measure.restrict_le_self)
   (fun z=>(wk z).1) (fun z=>(wk z).2)
   F hF a b ec i0 P hP hη hρ hsum
 exact ⟨ψ,t,K,χ,N,θ,hψ,AU,ht,fF,R6,hK,zV,hKG,hKc,hbd,
  hχ,Dq,wk,me,jP,hN,Sf,bj,k6,hvi,cj⟩
end J
lemma abv (H:ℂ ≃ₜ ℂ) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 closure (de H)=Complex.equivRealProdCLM '' closure (ag H):=by
 intro ag de
 exact (Complex.equivRealProdCLM.toHomeomorph.image_closure _).symm
set_option maxHeartbeats 480000 in
lemma aEQ {I:Type} {n:ℕ} (H:I->ℂ ≃ₜ ℂ) (q:ℂ->Sphere) (hq:Continuous q) (L:Fin n->Type) (M:Fin n->Set Sphere) (hM: ∀ l,IsClosed (M l)) (P: ∀ l,L l->Set Sphere) (hP: ∀ l a,IsOpen (P l a)) :
 let ag (H:ℂ ≃ₜ ℂ):Set ℂ:=H '' Metric.ball (0:ℂ) 1
 let de (H:ℂ ≃ₜ ℂ):Set (ℝ × ℝ):=
  Complex.equivRealProdCLM '' ag H
 ∀ (mE: ∀ i l,Disjoint (closure (ag (H i))) (q ⁻¹' M l) ∨
   ∃ a,closure (ag (H i))⊆q ⁻¹' (interior (M l)∩P l a)),∃ N:I->Set (ℝ × ℝ),
   (∀ i,IsOpen (N i)∧frontier (de (H i))⊆N i) ∧
   ∀ i l,Disjoint (N i) ((q∘Complex.equivRealProdCLM.symm) ⁻¹' M l) ∨
    ∃ a,N i⊆interior ((q∘Complex.equivRealProdCLM.symm) ⁻¹' M l) ∩
     ((q∘Complex.equivRealProdCLM.symm) ⁻¹' P l a):=by
 intro ag de mE
 have abv: ∀ (H:ℂ ≃ₜ ℂ),closure (de H)=Complex.equivRealProdCLM '' closure (ag H):=@abv
 have hqr:Continuous (q∘Complex.equivRealProdCLM.symm):=
  hq.comp Complex.equivRealProdCLM.symm.continuous
 have cd (i:I): ∃ N:Set (ℝ × ℝ),IsOpen N ∧
   closure (de (H i))⊆N ∧
   ∀ l,Disjoint N ((q∘Complex.equivRealProdCLM.symm) ⁻¹' M l) ∨
    ∃ a,N⊆interior ((q∘Complex.equivRealProdCLM.symm) ⁻¹' M l) ∩
     ((q∘Complex.equivRealProdCLM.symm) ⁻¹' P l a):=by
  apply aBa L _ _
   (fun l=>(hM l).preimage hqr) _ (fun l a=>(hP l a).preimage hqr)
  intro l
  rcases mE i l with hd | ⟨a,ha⟩
  ·left
   apply Set.disjoint_left.mpr
   intro p hp hm
   rw [abv] at hp
   obtain ⟨z,hz,rfl⟩:=hp
   exact Set.disjoint_left.mp hd hz (by simpa only [mem_preimage,Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply] using hm)
  ·right
   refine ⟨a,?_⟩
   intro p hp
   rw [abv] at hp
   obtain ⟨z,hz,rfl⟩:=hp
   have hm:=ha hz
   refine ⟨preimage_interior_subset_interior_preimage hqr ?_,?_⟩
   ·simpa only [mem_preimage,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hm.1
   ·simpa only [mem_preimage,Function.comp_apply,ContinuousLinearEquiv.symm_apply_apply] using hm.2
 choose N hN hCN nO using cd
 exact ⟨N,fun i=>⟨hN i,frontier_subset_closure.trans (hCN i)⟩,nO⟩
section J
open scoped ContDiff Classical
lemma bfu {I:Type} [Fintype I] (D:I->Set (ℝ × ℝ)) (hD: ∀ i,IsOpen (D i)) (av:Pairwise (Disjoint on D)) {Ω:Set (ℝ × ℝ)} (f:(ℝ × ℝ)->UnitAddCircle) :
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 ∀ (hf:bZ f (Ω \ ⋃ i,D i)) (g:I->(ℝ × ℝ)->ℝ) (hg: ∀ i,ContDiff ℝ ∞ (g i)) (m9: ∀ i x,x∈Ω∩frontier (D i) →
   (fun y=>(g i y:UnitAddCircle))=ᶠ[𝓝 x] f),bZ (lY D (fun i x=>(g i x:UnitAddCircle)) f) Ω:=by
 intro lY bZ hf g hg m9
 apply sh.mpr
 intro x hx
 by_cases hm: ∃ i,x∈D i
 ·obtain ⟨i,hi⟩:=hm
  exact ⟨g i,(hg i).contDiffAt,
   (NV D (fun i x=>(g i x:UnitAddCircle))
    f hD av hi).symm⟩
 ·have T8:=NW D
   (fun i x=>(g i x:UnitAddCircle)) f hD (not_exists.mp hm)
   (fun i hi=> m9 i x ⟨hx,hi⟩)
  obtain ⟨u,hu,bd⟩:=sh.mp hf x
   ⟨hx,fun hi=>hm (mem_iUnion.mp hi)⟩
  exact ⟨u,hu,bd.trans T8.symm⟩
lemma abg {I:Type} (D:I->Set (ℝ × ℝ)) (hD: ∀ i,IsOpen (D i)) (av:Pairwise (Disjoint on D)) (f:(ℝ × ℝ)->UnitAddCircle) (g:I->(ℝ × ℝ)->ℝ) (hg: ∀ i,ContDiff ℝ ∞ (g i)) {i:I} {x:ℝ × ℝ} (hx:x∈D i) :
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 a7 (lY D (fun i x=>(g i x:UnitAddCircle)) f) x =
   cK (g i) x:=by
 intro cK lY gu iH k0 bL a7
 have heq:=NV D
  (fun i x=>(g i x:UnitAddCircle)) f hD av hx
 have hc:ContinuousAt (lY D (fun i x=>(g i x:UnitAddCircle)) f) x:=
  (((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp
   (hg i).continuous.continuousAt).congr heq.symm)
 exact Kh hc (hg i).continuous.continuousAt heq.symm
set_option maxHeartbeats 480000 in
lemma auk {I L:Type} (D:I->Set (ℝ × ℝ)) (hD: ∀ i,IsOpen (D i)) (av:Pairwise (Disjoint on D)) (f:L->(ℝ × ℝ)->UnitAddCircle) (g:I->L->(ℝ × ℝ)->ℝ) (hg: ∀ i l,ContDiff ℝ ∞ (g i l)) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let lY {X Y I:Type}
   (D:I->Set X) (g:I->X->Y) (f:X->Y) (x:X):Y:=by
  classical
  exact if h: ∃ i,x∈D i then g (Classical.choose h) x else f x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 ∀ (hzero: ∀ i l m,l≠m -> ∀ x∈D i,
   cG (cK (g i l) x) (cK (g i m) x)=0) {i:I} {x:ℝ × ℝ} (hx:x∈D i) (l m:L) (hlm:l≠m),cG
   (a7 (lY D (fun i x=>(g i l x:UnitAddCircle)) (f l)) x)
   (a7 (lY D (fun i x=>(g i m x:UnitAddCircle)) (f m)) x)=0:=by
 intro cG cK lY gu iH k0 bL a7 hzero i x hx l m hlm
 have abg: ∀ {I:Type} (D:I->Set (ℝ × ℝ)) (hD: ∀ i,IsOpen (D i)) (av:Pairwise (Disjoint on D)) (f:(ℝ × ℝ)->UnitAddCircle) (g:I->(ℝ × ℝ)->ℝ) (hg: ∀ i,ContDiff ℝ ∞ (g i)) {i:I} {x:ℝ × ℝ} (hx:x∈D i),a7 (lY D (fun i x=>(g i x:UnitAddCircle)) f) x=cK (g i) x:=@abg
 rw [abg D hD av (f l) (fun i=>g i l)
   (fun i=>hg i l) hx,
  abg D hD av (f m) (fun i=>g i m)
   (fun i=>hg i m) hx]
 exact hzero i l m hlm x hx
end J
section J
open scoped ContDiff
set_option maxHeartbeats 480000 in
lemma az5 {I L:Type} [Fintype I] [Fintype L] (D:I->Set (ℝ × ℝ)) (pX: ∀ i,IsCompact (frontier (D i))) (pd: ∀ i,IsConnected (frontier (D i))) (O:I->Set (ℝ × ℝ)) (hO: ∀ i,IsOpen (O i)) (hDO: ∀ i,frontier (D i)⊆O i) (u:I->L->(ℝ × ℝ)->ℝ) (hu: ∀ i l,ContDiffOn ℝ ∞ (u i l) (O i)) (active:I->L) {h:ℝ} (hh:0<h) (θ:L->ℝ) :
 let kg (h δ x:ℝ):ℝ:=
  h*((⌊x/h⌋: ℝ)+Real.smoothTransition
   ((x - h*(⌊x/h⌋: ℝ) - (h/2 - δ))/(2*δ)))
 let b9 (h δ θ x:ℝ):ℝ:=
  kg h δ ((x+h/2) - θ)+θ - h/2
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let cK (f:(ℝ × ℝ)->ℝ) (x:ℝ × ℝ):ℝ × ℝ:=
  (fderiv ℝ f x (1,0),fderiv ℝ f x (0,1))
 let lC (h θ:ℝ):Set ℝ:=Set.range (fun k:ℤ=>θ+h*k)
 ∀ (cv: ∀ i l,l≠active i →
   Disjoint (u i l '' frontier (D i)) (lC h (θ l))),∀ᶠ δ:ℝ in 𝓝[>] 0,∃ g:I->L->(ℝ × ℝ)->ℝ,
   (∀ i l,ContDiff ℝ ∞ (g i l)) ∧
   (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,
    g i l x=b9 h δ (θ l) (u i l x)) ∧
   ∀ i l m,l≠m -> ∀ x,
    cG (cK (g i l) x) (cK (g i m) x)=0:=by
 intro kg b9 cG cK lC cv
 classical
 choose C hCc zP afz hCO aJB using fun i =>
  aCL (pX i) (pd i) (hO i) (hDO i)
   (u i) (hu i) (active i) hh θ (cv i)
 choose z hz using fun i=>(pd i).nonempty
 have hzC (i:I):z i∈C i:=subset_of_mem_nhdsSet (afz i) (hz i)
 have hconst: ∀ᶠ δ:ℝ in 𝓝[>] 0,∀ i l,l≠active i →
   ∀ x∈C i,b9 h δ (θ l) (u i l x) =
    b9 h δ (θ l) (u i l (z i)):=by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro l
  by_cases hl:l=active i
  ·exact Filter.Eventually.of_forall (fun _ h=>(h hl).elim)
  ·exact (azX (hCc i) (zP i).isPreconnected
    (u i l) ((hu i l).continuousOn.mono (hCO i)) hh (aJB i l hl)).mono
    (fun δ hδ _ x hx=>hδ.2 x hx (z i) (hzC i))
 have bh: ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ∧δ<h/4:=by
  exact (show ∀ᶠ δ:ℝ in 𝓝[>] 0,0<δ from self_mem_nhdsWithin).and
   ((eventually_lt_nhds (by positivity:(0:ℝ)<h/4)).filter_mono nhdsWithin_le_nhds)
 filter_upwards [hconst,bh] with δ hδ wd
 have cd (i:I): ∃ g:L->(ℝ × ℝ)->ℝ,
   (∀ l,ContDiff ℝ ∞ (g l)) ∧
   (∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,
    g l x=b9 h δ (θ l) (u i l x)) ∧
   ∀ l m,l≠m -> ∀ x,
    cG (cK (g l) x) (cK (g m) x)=0:=by
  have aO6:frontier (D i)⊆interior (C i):=
   subset_interior_iff_mem_nhdsSet.mpr (afz i)
  let w:L->(ℝ × ℝ)->ℝ:=fun l x=>b9 h δ (θ l) (u i l x)
  have hw:ContDiffOn ℝ ∞ (w (active i)) (interior (C i)):=
   (xk hh wd.1 wd.2 (θ (active i))).comp_contDiffOn
    ((hu i (active i)).mono (interior_subset.trans (hCO i)))
  obtain ⟨g,hg,hgw,_,hzero⟩:=aEM (active i)
   isOpen_interior isClosed_frontier aO6 w (fun l=>w l (z i)) hw
   (fun l hl x hx=>hδ i l hl x (interior_subset hx))
  exact ⟨g,hg,hgw,hzero⟩
 choose g hg m9 hzero using cd
 exact ⟨g,hg,m9,hzero⟩
end J
section J
open Finset
open scoped ContDiff Matrix.Norms.Elementwise
set_option maxHeartbeats 480000 in
lemma qu.xy {I L:Type} [Fintype I] {D:I->Set (ℝ × ℝ)} {Ω:Set (ℝ × ℝ)} {v F:L->(ℝ × ℝ)->UnitAddCircle} :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let qu {I L:Type}
   (D:I->Set (ℝ × ℝ)) (Ω:Set (ℝ × ℝ))
   (v F:L->(ℝ × ℝ)->UnitAddCircle):Prop:=
  (∀ l,bZ (F l) Ω) ∧
  (∀ l x,(∀ i,x∉D i)->F l x=v l x) ∧
  (∀ i,∀ᶠ x in 𝓝ˢ (frontier (D i)),∀ l,F l x=v l x) ∧
  ∀ i l m,l≠m -> ∀ x∈D i,
   cG (a7 (F l) x) (a7 (F m) x)=0
 ∀ (hF:qu D Ω v F) (hD: ∀ i,IsOpen (D i)) {x:ℝ × ℝ} (hx: ∀ i,x∉D i) (l:L),F l=ᶠ[𝓝 x] v l:=by
 intro cG bZ gu iH k0 bL a7 qu hF hD x hx l
 by_cases hb: ∃ i,x∈frontier (D i)
 ·obtain ⟨i,hi⟩:=hb
  exact ((hF.2.2.1 i).filter_mono (nhds_le_nhdsSet hi)).mono (fun _ h=>h l)
 ·have hc (i:I):x∉closure (D i):=by
   intro hi
   apply hb
   refine ⟨i,?_⟩
   rw [(hD i).frontier_eq]
   exact ⟨hi,hx i⟩
  have hn: ∀ᶠ y in 𝓝 x,∀ i,y∉closure (D i):=
   eventually_all.mpr (fun i=> isClosed_closure.isOpen_compl.mem_nhds (hc i))
  filter_upwards [hn] with y hy
  exact hF.2.1 l y (fun i hi=>hy i (subset_closure hi))
lemma aGe {n:ℕ} {Ω Q K:Set (ℝ × ℝ)} (hΩ:IsOpen Ω) (hQ:IsClosed Q) (hK:IsClosed K) (hKc:IsCompact (closure Kᶜ)) (cI:Q∩closure Kᶜ⊆Ω) (M:Fin n->Set (ℝ × ℝ)) (hM: ∀ i,IsClosed (M i)) (aV: ∀ i,frontier (M i)⊆interior K) (f:Fin n->(ℝ × ℝ)->UnitAddCircle) :
 let cG (v w:ℝ × ℝ):ℝ:=v.1*w.2 - v.2*w.1
 let gF (v:Fin 2->ℝ) (g:(Matrix (Fin 2) (Fin 2) ℝ)):ℝ:=
  dotProduct v (Matrix.mulVec g⁻¹ v)*Real.sqrt g.det
 let bT (z:ℝ × ℝ):ℝ:=
  4/(1+z.1 ^ 2+z.2 ^ 2) ^ 2
 let n8 (n:ℕ):=(j:Fin n) × Fin j.val
 let c8 {n:ℕ} (p:n8 n):Fin n × Fin n:=
  (⟨p.2.val,p.2.isLt.trans p.1.isLt⟩,p.1)
 let bZ {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (U:Set E):Prop:=
  ∀ x∈U,∀ a:ℝ,f x≠(a:UnitAddCircle) →
   ContDiffAt ℝ (⊤: ℕ∞) (fun y=>(AddCircle.equivIco (1:ℝ) a (f y):ℝ)) x
 let gu (t:UnitAddCircle):ℝ:=AddCircle.equivIco 1 0 t
 let iH {X:Type} (f:X->UnitAddCircle) (a:ℝ) (x:X):ℝ:=
  AddCircle.equivIco 1 a (f x)
 let k0 {X:Type} (f:X->UnitAddCircle) (x:X):ℝ:=
  gu (f x) - 1/2
 let bL {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
   (f:E->UnitAddCircle) (x:E):E →L[ℝ] ℝ:=
  fderiv ℝ (iH f (k0 f x)) x
 let a7 (f:(ℝ × ℝ)->UnitAddCircle) (x:ℝ × ℝ):ℝ × ℝ:=
  (bL f x (1,0),bL f x (0,1))
 let cq (v:(ℝ × ℝ)->ℝ × ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)) (z:ℝ × ℝ):ℝ:=
  gF ![(v z).1,(v z).2] (g z)
 let eQ {n:ℕ} (M:Fin n->Set (ℝ × ℝ))
   (f:Fin n->(ℝ × ℝ)->UnitAddCircle) (z:ℝ × ℝ):ℝ:=
  ∑ p:n8 n,|cG
   ((M (c8 p).1).indicator (a7 (f (c8 p).1)) z)
   ((M (c8 p).2).indicator (a7 (f (c8 p).2)) z)|
 ∀ (hf: ∀ i,bZ (f i) (Ω∩interior (M i))) {ε:ℝ} (dE:(∫ z in Q \ K,2*eQ M f z)<ε),∃ (R:ℝ) (g:(ℝ × ℝ)->(Matrix (Fin 2) (Fin 2) ℝ)),0<R∧ContDiff ℝ ∞ g ∧
   (∀ z,(g z).PosDef) ∧
   (∀ᶠ z in 𝓝ˢ K,g z=bT z • 1) ∧
   (∀ z∉Metric.closedBall 0 R,g z=bT z • 1) ∧
   (∑ i:Fin n,∫ z in (Q \ K)∩M i,cq (a7 (f i)) g z)<ε:=by
 intro cG gF bT n8 c8 bZ gu iH k0 bL a7 cq eQ hf ε dE
 have hC:IsCompact (Q∩closure Kᶜ):=
  hKc.of_isClosed_subset (hQ.inter isClosed_closure) inter_subset_right
 have heq:(Q∩closure Kᶜ) \ K=Q \ K:=by
  ext z
  constructor
  ·exact fun hz=>⟨hz.1.1,hz.2⟩
  ·exact fun hz=>⟨⟨hz.1,subset_closure hz.2⟩,hz.2⟩
 obtain ⟨R,g,hR,hg,hPD,d0,dM,aF⟩:=
  aeH hΩ hC cI hK M hM aV f hf
   (heq.symm ▸ dE)
 exact ⟨R,g,hR,hg,hPD,d0,dM,by simpa only [heq] using aF⟩
end J
section J
open scoped ContDiff Classical
lemma akC {X:Type} [TopologicalSpace X] (M:Set X) (f:X->UnitAddCircle) {x:X} (hx:x∈interior M) :
 let wA {X:Type} (M:Set X) (f:X->UnitAddCircle) (x:X):UnitAddCircle:=by
  classical
  exact if x∈M then f x else 0
 wA M f=ᶠ[𝓝 x] f:=by
 intro wA
 filter_upwards [isOpen_interior.mem_nhds hx] with y hy
 simp only [wA,if_pos (interior_subset hy)]
lemma akD {X:Type} [TopologicalSpace X] {M:Set X} (hM:IsClosed M) (f:X->UnitAddCircle) {x:X} (hx:x∉M) :
 let wA {X:Type} (M:Set X) (f:X->UnitAddCircle) (x:X):UnitAddCircle:=by
  classical
  exact if x∈M then f x else 0
 wA M f=ᶠ[𝓝 x] fun _=>0:=by
 intro wA
 filter_upwards [hM.isOpen_compl.mem_nhds hx] with y hy
 simp only [wA,if_neg hy]
end J
end OMA.S_arxiv_2603_15098.al
end Work

namespace OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1
open Set Function MeasureTheory OMA.S_arxiv_2603_15098
open scoped ENNReal NNReal
open Metric
set_option maxHeartbeats 480000 in
def H1 : Prop :=
  let w : Sphere := OnePoint.infty
  (∀f:ℂ→ℝ,ContDiff ℝ (⊤:ℕ∞) f→HasCompactSupport f→volume (f '' {z | fderiv ℝ f z=0})=0)→
  (∀(A Z:Type) [MeasurableSpace A] [StandardBorelSpace A] [TopologicalSpace Z] [PolishSpace Z]
 [MeasurableSpace Z] [BorelSpace Z] (K:A→FiniteMeasure Z),Measurable K→
 ∀σ:Measure Z,IsFiniteMeasure σ→∀c:ℝ≥0,0<c→
 (c:ℝ≥0∞)<(⨅ (h:Z→ℝ≥0∞) (_:Measurable h) (_:∀a,1≤∫⁻ z,h z ∂(K a:Measure Z)),∫⁻ z,h z ^ 2 ∂σ)→
 ∃(η:ProbabilityMeasure (FiniteMeasure Z)) (q:Z→ℝ≥0∞),Measurable q∧
 (∀ᵐ v ∂(η:Measure (FiniteMeasure Z)),v∈range K)∧
 (∀E,MeasurableSet E→(∫⁻ v,(v:Measure Z) E ∂(η:Measure (FiniteMeasure Z)))=σ.withDensity q E)∧
 (∫⁻ z,q z ^ 2 ∂σ)≤(c:ℝ≥0∞)⁻¹) →
  (∀γ:Circle→ℂ,Continuous γ→Injective γ→
 ∃H:ℂ≃ₜℂ,∀z:Circle,H (z:ℂ)=γ z)→
 (∀(n:ℕ) (H:Fin n→ℂ≃ₜℂ),
 let K :=fun i=> closure (H i '' Metric.ball (0:ℂ) 1)
 Pairwise (Disjoint on K)→∀e:Sphere≃ₜSphere,
 ∃V f,IsCircleDomain V∧IsConformalEquivalence f
 (e '' (⋃ i,((↑):ℂ→Sphere) '' K i)ᶜ) V)→
 ∀G:Set Sphere,IsOpen G→IsConnected G→w∈G→
 (∃p∈Gᶜ,connectedComponentIn Gᶜ p≠{p})→
 ∀π:Sphere→Sphere,Continuous π→IsClosedMap π→Surjective π→
 (∀x y,π x=π y↔x=y∨(x∈Gᶜ∧y∈connectedComponentIn Gᶜ x))→
 π w=w→w∈π '' G→IsOpen (π '' G)→
 (∃e:G≃ₜ(π '' G),∀x,(e x).val=π x.val)→IsTotallyDisconnected (π '' G)ᶜ→
 ∃f:Sphere→Sphere,IsConformalOn f G∧InjOn f G∧f w=w∧
 ∀p∈(f '' G)ᶜ,(∃q,connectedComponentIn (f '' G)ᶜ p={q})∨
 ∃(c:ℂ) (r:ℝ),0≤r∧((↑):ℂ→Sphere) '' Metric.closedBall c r=
 connectedComponentIn (f '' G)ᶜ p
def H2 : Prop :=
  ∀ f : ℂ → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → volume (f '' {z | fderiv ℝ f z = 0}) = 0
theorem main : H1 → H2 → OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1.H1 := by
  intro h a
  exact h a
end OMA.R_arxiv_2603_15098_R2_H4_R1_H1_R1_H1_R1
