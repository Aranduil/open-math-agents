import OMAReductions.R_mo_78026_R3_H3_R1_H4_R1
/- Apache-2.0. Adapted from mo-78026.R1 (laurilehtinen), mo-78026.R2, openai/math and sphere-eversion.
See mo-78026.R3 for the full attribution and shallow-tree reorganization. -/

noncomputable section
namespace OAI
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace WE
variable {E F G H:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
lemma WB.comp {U:Set E} {V:Set F} (hU:UniqueDiffOn ℝ U) (hV:UniqueDiffOn ℝ V)
    {s C D:ℝ} {m:ℕ} {f:E→ F} {g:F→ G} (hs:0 < s) (hC:1≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g V) (hUV:MapsTo f U V)
    (hbf:WB U s m C f)
    (hbg: ∀ j≤ m,∀ x∈ U,‖iteratedFDerivWithin ℝ j g V (f x)‖ ≤ D):
    WB U s m ((m.factorial:ℝ) * D * C ^ m) (g ∘ f):=by
  have hC0:0≤ C:=le_trans zero_le_one hC
  intro j hj x hx
  have hi (i:ℕ) (hi1:1≤ i) (hij:i≤ j):
      ‖iteratedFDerivWithin ℝ i f U x‖ ≤ (C / s) ^ i:=by
    have hp:C≤ C ^ i:=by
      simpa only [pow_one] using pow_le_pow_right₀ hC hi1
    calc
      _≤ C / s ^ i:=hbf.zgn hs (hij.trans hj) hx
      _≤ C ^ i / s ^ i:=div_le_div_of_nonneg_right hp (pow_nonneg hs.le _)
      _=_:=(div_pow C s i).symm
  have hn:(j:ℕ∞ω)≤ ∞ :=by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤)
  have hh:=norm_iteratedFDerivWithin_comp_le hg hf hn hV hU hUV hx
    (fun i hij=>hbg i (hij.trans hj) x hx) hi
  calc
    _≤ s ^ j * ((j.factorial:ℝ) * D * (C / s) ^ j):=
      mul_le_mul_of_nonneg_left hh (pow_nonneg hs.le _)
    _=(j.factorial:ℝ) * D * C ^ j:=by
      rw [div_pow]
      field_simp
    _≤ _:=by
      gcongr
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace WE
open Set
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WB.zeO {U:Set E} (hU:IsOpen U) {f:E→ F}
    (hfs:tsupport f ⊆ U) {s C:ℝ} {m:ℕ} (hC:0≤ C)
    (hb:WB U s m C f):WB univ s m C f:=by
  intro j hj x hx
  rw [iteratedFDerivWithin_univ]
  by_cases hxU:x∈ U
  · rw [← iteratedFDerivWithin_of_isOpen j hU hxU]
    exact hb j hj x hxU
  · have hz:f=ᶠ[nhds x] 0:=notMem_tsupport_iff_eventuallyEq.mp (fun hh=>hxU (hfs hh))
    rw [(hz.iteratedFDeriv ℝ j).self_of_nhds]
    simpa using hC
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zav (zh6)
public def zgR {n:ℕ} (F U:RField n) (v w p:Base):ℝ:=
  zaa v F p ⬝ᵥ zaa w U p + zaa w F p ⬝ᵥ zaa v U p
lemma ZNz {n:ℕ} {F U:RField n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hU:DifferentiableAt ℝ U p) (v w:Base):
    zaq (fun q=>F q + U q) v w p=
      zaq F v w p + zgR F U v w p + zaq U v w p:=by
  unfold zaq zgR
  rw [partial_add hF hU v,partial_add hF hU w]
  simp only [add_dotProduct,dotProduct_add]
  rw [dotProduct_comm (zaa v U p)]
  ring
public def zbA {n:ℕ} (F U:RField n):Base→ Fin 3→ ℝ:=
  fun p=> ![zgR F U dx dx p,zgR F U dx dy p,
    zgR F U dy dy p]
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zae (zbV zbW)
lemma zme {n:ℕ} (F U:RField n) (p:Base) (i:Fin 3):
    zbA F U p i=zgR F U (zbV i) (zbW i) p:=by
  fin_cases i <;> rfl
end RM
end SR
namespace SR
namespace WE
open Set
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma WB.mul_real {U:Set E} (hU:UniqueDiffOn ℝ U) {s C D:ℝ} {m:ℕ}
    {f g:E→ ℝ} (hs:0≤ s) (hC:0≤ C) (hD:0≤ D)
    (hf:ContDiffOn ℝ ∞ f U) (hg:ContDiffOn ℝ ∞ g U)
    (hbf:WB U s m C f) (hbg:WB U s m D g):
    WB U s m (2 ^ m * C * D) (fun x=>f x * g x):=by
  intro j hj x hx
  calc
    _≤ s ^ j * (∑ i∈ Finset.range (j + 1),(j.choose i:ℝ) *
        ‖iteratedFDerivWithin ℝ i f U x‖ * ‖iteratedFDerivWithin ℝ (j - i) g U x‖):=by
      gcongr
      exact norm_iteratedFDerivWithin_mul_le (n:=j) (N:= ∞) hf hg hU hx
        (by exact_mod_cast (le_top:(j:ℕ∞)≤ ⊤))
    _≤ 2 ^ j * C * D:=zB6 hs hC hD j _ _
      (fun _=>norm_nonneg _) (fun _=>norm_nonneg _)
      (fun i hi=>hbf i (hi.trans hj) x hx) (fun i hi=>hbg i (hi.trans hj) x hx)
    _≤ _:=by gcongr; norm_num
end WE
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zae
lemma zWk {n:ℕ} (F X:RField n) (p v w:Base):
    evaluate (zbA F X p) v w=zgR F X v w p:=by
  simp only [zgR,zwn F p v,
    zwn F p w,zwn X p v,
    zwn X p w]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  unfold evaluate
  simp only [zme,zbV,zbW,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val,zgR]
  ring
end RM
end SR
end
section
open Set Complex Bundle Manifold
open scoped ContDiff Matrix Topology Manifold BigOperators
namespace SR
namespace RM
open SR.SM SR.WE
open SR.zae (zbV zbW)
lemma zqI {n:ℕ} {F X:RField n} {p:Base}
    (hF:DifferentiableAt ℝ F p) (hX:DifferentiableAt ℝ X p):
    za7 (fun q=>F q + X q) p=
      za7 F p + zbA F X p + za7 X p:=by
  ext i
  simp only [Pi.add_apply,zmg,zme,
    ZNz hF hX]
end RM
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open WE
lemma ZCF (G:Base→ Space) (v:Fin 2) (w:List (Fin 2)) (a:Fin 4) (p:Base):
    jet G (v::w) a p=fderiv ℝ (jet G w a) p (cvV v):=rfl
lemma ZEd (J:LowJet):J= ∑ i:zlI,J i • zn9 i:=by
  ext i
  simp [zn9,Pi.single_apply]
lemma ZnV {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) {c:LowJet→ E}
    (v:Fin 2) (p:Base) (hc:DifferentiableAt ℝ c (lowJet G p)):
    fderiv ℝ (fun q=>c (lowJet G q)) p (cvV v)=
      ∑ i:zlI,(zgM G v p i) • fderiv ℝ c (lowJet G p) (zn9 i):=by
  have hQ:=(zep hG).differentiable (by simp) p
  change fderiv ℝ (c ∘ lowJet G) p (cvV v)=_
  rw [fderiv_comp p hc hQ,ContinuousLinearMap.comp_apply,zuo hG]
  conv_lhs=>rw [ZEd (zgM G v p),map_sum]
  simp only [map_smul]
end JP
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable [CompactSpace M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
omit [CompactSpace M] in
lemma zL6 (i j:A.centers) (h:Base→ V):
    localize (i:M) (A.weight i) (restore (j:M) (A.outer j) h)=
      fun x=>A.zpa i j x • h (transition (i:M) (j:M) x):=by
  funext x
  by_cases hi:x∈ (chart (i:M)).target
  · by_cases hj:(chart (i:M)).symm x∈ (chart (j:M)).source
    · simp only [localize,restore,zpa,indicator_of_mem hi,indicator_of_mem hj]
      rw [smul_smul]
      rfl
    · have hz:A.outer j ((chart (i:M)).symm x)=0:=
        image_eq_zero_of_notMem_tsupport (fun hp=>hj (A.outer_support j hp))
      simp only [localize,restore,zpa,indicator_of_mem hi,indicator_of_notMem hj,
        hz,smul_zero,zero_smul]
  · simp only [localize,zpa,indicator_of_notMem hi,zero_smul]
lemma Zbv (i j:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ h→ WE.WB Set.univ s m C h→
      WE.WB Set.univ s m (D * C)
        (localize (i:M) (A.weight i) (restore (j:M) (A.outer j) h)):=by
  obtain ⟨D,hD,hb⟩:=zC3 (V:=V)
    (transition (i:M) (j:M)).open_source (A.zxb i j)
    (A.zxc i j) (A.zFl i j) (A.zFm i j)
    (zjd (i:M) (j:M)) m
  refine ⟨D,hD,?_⟩
  intro h s C hs hs1 hC hh hbh
  rw [A.zL6]
  exact hb h s C hs hs1 hC hh hbh
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold WE
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable [CompactSpace M]
lemma zxB (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (h:A.centers→ Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (h i))→
      (∀ i,WE.WB Set.univ s m C (h i))→
      A.WB s m (D * C) (∑ i:A.centers,restore (i:M) (A.outer i) (h i)):=by
  classical
  choose D hD hbound using fun i j:A.centers=>A.Zbv (V:=V) i j m
  refine ⟨∑ i:A.centers,∑ j:A.centers,D i j,
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>hD i j)),?_⟩
  intro h s C hs hs1 hC hh hb i
  have hf (j:A.centers):ContDiff ℝ ∞
      (localize (i:M) (A.weight i) (restore (j:M) (A.outer j) (h j))):=
    zdf (i:M) (A.weight_smooth i) (A.weight_support i)
      (ze2 (j:M) (A.outer_smooth j) (A.outer_support j) (hh j))
  have hsum:=WE.WB.finset_sum uniqueDiffOn_univ hs.le
    (Finset.univ:Finset A.centers) (fun j=>D i j * C)
    (fun j=>localize (i:M) (A.weight i) (restore (j:M) (A.outer j) (h j)))
    (fun j _=>(hf j).contDiffOn)
    (fun j _=>hbound i j (h j) s C hs hs1 hC (hh j) (hb j))
  rw [zul]
  apply hsum.mono_const
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ hC
  exact Finset.single_le_sum
    (fun k _=>Finset.sum_nonneg (fun j _=>hD k j)) (Finset.mem_univ i)
end SmoothingAtlas
end FS
end SR
end
section
namespace SR
namespace JP
open WE
lemma Zwz (w:List (Fin 2)) (hw:w.length≤ 2):
    ∃ i:Fin 7,lowWord i=w:=by
  cases w with
  | nil=>exact ⟨0,rfl⟩
  | cons a w=>
    cases w with
    | nil=>
      fin_cases a
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
    | cons b w=>
      have he:w=[]:=List.eq_nil_of_length_eq_zero (by
        simp only [List.length_cons] at hw
        omega)
      subst w
      fin_cases a <;> fin_cases b
      · exact ⟨3,rfl⟩
      · exact ⟨4,rfl⟩
      · exact ⟨5,rfl⟩
      · exact ⟨6,rfl⟩
lemma ZSB (w:List (Fin 2)):
    ∃ v:List (Fin 2),∃ i:Fin 7,w=v ++ lowWord i∧v.length=w.length - 2:=by
  obtain ⟨i,hi⟩:=Zwz (w.drop (w.length - 2)) (by
    rw [List.length_drop]
    omega)
  refine ⟨w.take (w.length - 2),i,?_,?_⟩
  · rw [hi,List.take_append_drop]
  · rw [List.length_take,Nat.min_eq_left (Nat.sub_le _ _)]
lemma ZCe {A E:Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v w:List A) (f:A→ E):
    zcw (v ++ w) f=zcw v (zcw w f):=by
  induction v with
  | nil=>rfl
  | cons a v ih=>
    simp only [List.cons_append,zcw,ih]
lemma ZCE (w:List (Fin 2)) (a:Fin 4):
    ∃ v:List (Fin 2),∃ i:Fin 7,v.length=w.length - 2∧
      ∀ (G:Base→ Space),jet G w a=
        zcw (v.map cvV) (fun p=>lowJet G p (Sum.inr (i,a))):=by
  obtain ⟨v,i,hw,hv⟩:=ZSB w
  refine ⟨v,i,hv,?_⟩
  intro G
  change zcw (w.map cvV) (fun p=>G p a)=_
  rw [hw,List.map_append,ZCe]
  rfl
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zB5 {U:Set Base} (hU:IsOpen U) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) {s B:ℝ} (hs:0 < s) (hB:0≤ B)
    (m:ℕ) (w:List (Fin 2)) (a:Fin 4)
    (hb:WB U s (m + (w.length - 2)) B (lowJet G)):
    WB U s m (B / s ^ (w.length - 2)) (jet G w a):=by
  obtain ⟨v,i,hv,he⟩:=ZCE w a
  rw [he G]
  have hQ:=(zep hG).contDiffOn (s:=U)
  have hcomp:=hb.component hU.uniqueDiffOn hs.le hB hQ (Sum.inr (i,a))
  have hf:ContDiffOn ℝ ∞ (fun p=>lowJet G p (Sum.inr (i,a))) U:=
    (contDiff_pi.mp (zep hG) (Sum.inr (i,a))).contDiffOn
  have hvnorm: ∀ x∈ v.map cvV,‖x‖ ≤ 1:=by
    intro x hx
    obtain ⟨j,_,rfl⟩:=List.mem_map.mp hx
    exact zsq j
  have hcomp':WB U s (m + (v.map cvV).length) B
      (fun p=>lowJet G p (Sum.inr (i,a))):=by
    simpa only [List.length_map,hv] using hcomp
  have hd:=hcomp'.zcw hU hs hB hf (v.map cvV) hvnorm m
  simpa only [List.length_map,hv] using hd
end JP
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle
open JP (Base)
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {E:M→ Type*} [∀ x,TopologicalSpace (E x)]
  [∀ x,AddCommGroup (E x)] [∀ x,Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable (e:A.centers→ Trivialization F (TotalSpace.proj:TotalSpace F E→ M))
  [∀ i,MemTrivializationAtlas (e i)]
lemma zvJ (i:A.centers) (f g:Base→ F):
    A.zaL e i (f + g)=A.zaL e i f + A.zaL e i g:=by
  funext x
  simp only [zaL,Pi.add_apply,map_add,smul_add]
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma zyh {A B F:Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e:A ≃ₗᵢ[ℝ] B) {U:Set B} (hU:IsOpen U) {f:B→ F}
    (hf:ContDiff ℝ ∞ f) {s C:ℝ} {m:ℕ}
    (hb:WB U s m C f):
    WB (e ⁻¹' U) s m C (f ∘ e):=by
  intro j hj x hx
  rw [iteratedFDerivWithin_of_isOpen j (hU.preimage e.continuous) hx]
  change s ^ j * ‖iteratedFDeriv ℝ j
    (f ∘ (e.toContinuousLinearEquiv.toContinuousLinearMap:A→ B)) x‖ ≤ C
  rw [e.toContinuousLinearEquiv.toContinuousLinearMap.iteratedFDeriv_comp_right hf x (by first | simp | exact WithTop.coe_le_coe.mpr le_top),
    ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]
  change s ^ j * ‖iteratedFDeriv ℝ j f (e x)‖ ≤ C
  have hh:=hb j hj (e x) hx
  rw [iteratedFDerivWithin_of_isOpen j hU hx] at hh
  exact hh
end JP
end SR
end
section
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open Set Manifold Bundle zae WE RM
open JP (Base pI zeF)
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable [CompactSpace M]
lemma zk3 (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:A.centers→ SM.Base→ Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ (∀ i,ContDiff ℝ ∞ (f i))→
      (∀ i,SR.WE.WB univ s m C (f i))→
      A.TW s m (D*C) (A.zba f):=by
  obtain ⟨D,hD,hd⟩:=A.zCN A.zap A.zb1 m
  refine ⟨D * ‖zaU‖,mul_nonneg hD (norm_nonneg _),?_⟩
  intro f s C hs hs1 hC hf hb
  have hh:=hd (fun i y=>zaU (f i (pI y))) s
    (‖zaU‖ * C) hs hs1 (mul_nonneg (norm_nonneg _) hC)
    (fun i=>zaU.contDiff.comp ((hf i).comp pI.contDiff))
    (fun i=>(zeF pI (hf i) (hb i)).linear
      uniqueDiffOn_univ hs.le ((hf i).comp pI.contDiff).contDiffOn zaU)
  have hout:A.TW s m (D * (‖zaU‖ * C))
      (A.zba f):=hh
  convert hout using 1
  ring
end SmoothingAtlas
end FS
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
lemma zBb {f:ℝ→ E} (hf:Continuous f) (x:ℝ):
    HasDerivAt (zit f) (f x) x:=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
lemma zxs {f:ℝ→ E} (hf:Continuous f):
    Continuous (zit f):=
  (show Differentiable ℝ (zit f) from
    fun x=>(zBb hf x).differentiableAt).continuous
lemma zFV {f:ℝ→ E} (hf:Continuous f) (x:ℝ):
    HasDerivAt (primitive f) (f x) x:=
  (zBb hf x).sub_const _
lemma zuS {f:ℝ→ E} (hf:Continuous f):
    (∫ t in 0..1,primitive f t)=0:=by
  unfold primitive
  rw [intervalIntegral.integral_sub
    ((zxs hf).intervalIntegrable 0 1) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const,sub_zero,one_smul,sub_self]
end zbT
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zbT
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma zF0 (x:ℝ):primitive (fun _:ℝ=>(0:E)) x=0:=by
  simp [primitive,zit]
end zbT
end SR
end
section
open MeasureTheory Set Filter Metric
open scoped ContDiff Topology
universe u
namespace SR
namespace zfg
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma ZAL {F:P × ℝ→ E} {S:Set P} (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ F (S ×ˢ univ)) (a b:ℝ) {p:P} (hp:p∈ S):
    HasFDerivAt (fun q=> ∫ t in a..b,F (q,t))
      (∫ t in a..b,zkO F (p,t)) p:=by
  obtain ⟨G,hG,he⟩:=zEa hS hF hp
  have hd:(fun t=>zkO G (p,t))=
      fun t=>zkO F (p,t):=by
    funext t
    have he':G=ᶠ[𝓝 (p,t)] F:=by
      filter_upwards [(continuous_fst.continuousAt:
        Tendsto Prod.fst (𝓝 (p,t)) (𝓝 p)).eventually he] with z hz
      exact hz z.2
    simp only [zkO,he'.fderiv_eq]
  have h:=zzQ hG a b p
  rw [hd] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [he] with q hq
  exact intervalIntegral.integral_congr (fun t _=>(hq t).symm)
end zfg
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zaR
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
lemma Zlt (f:Period→ ℝ) (v:E):
    average (fun t=>f t • v)=average f • v:=integral_smul_const f v
lemma zCC {f:Period→ E} (hf:Continuous f) (m:E):
    average (fun t=>inner ℝ (f t) m)=inner ℝ (average f) m:=by
  calc
    _=average (fun t=>inner ℝ m (f t)):=by
      congr 1
      funext t
      exact real_inner_comm _ _
    _=inner ℝ m (average f):=by
      simpa only [average,innerSL_apply_apply] using
        (innerSL ℝ m).integral_comp_comm (zn3 hf)
    _=_:=real_inner_comm _ _
public def zii (V:Period→ E) (v:E) (q:ℝ)
    (r:Period→ ℝ) (m:E):Period→ ℝ:=
  fun t=>r t + inner ℝ (V t - v) m / q
public def znN (V:Period→ E) (v:E) (q:ℝ)
    (r:Period→ ℝ) (m:E):Period→ E:=
  fun t=>q⁻¹ • (zii V v q r m t • V t - m)
lemma zRx {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) (m:E):
    average (fun t=>inner ℝ (V t - v) m)=0:=by
  rw [zCC (f:=fun t=>V t - v) (hV.sub continuous_const),
    znA (f:=V) (g:=fun _=>v) hV continuous_const,
    average_const,hv,sub_self,inner_zero_left]
lemma Zlr {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) (m:E):
    average (fun t=>inner ℝ (V t - v) m • V t)=covariance V v m:=by
  have hi:Continuous (fun t=>inner ℝ (V t - v) m):=
    (hV.sub continuous_const).inner continuous_const
  calc
    _=average (fun t=>inner ℝ (V t - v) m • (V t - v) +
          inner ℝ (V t - v) m • v):=by
      congr 1
      funext t
      rw [← smul_add,sub_add_cancel]
    _=covariance V v m + average (fun t=>inner ℝ (V t - v) m • v):=
      zlM (hi.smul (hV.sub continuous_const)) (hi.smul continuous_const)
    _=covariance V v m:=by
      rw [Zlt,zRx hV hv,zero_smul,add_zero]
lemma Zlu {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {r:Period→ ℝ} (hr:Continuous r)
    (q:ℝ) (m:E)
    (hsolve:m - q⁻¹ • covariance V v m=average (fun t=>r t • V t)):
    average (fun t=>zii V v q r m t • V t)=m:=by
  have hi:Continuous (fun t=>inner ℝ (V t - v) m):=
    (hV.sub continuous_const).inner continuous_const
  calc
    _=average (fun t=>r t • V t +
          q⁻¹ • (inner ℝ (V t - v) m • V t)):=by
      congr 1
      funext t
      simp only [zii,add_smul,div_eq_mul_inv,smul_smul]
      rw [mul_comm]
    _=average (fun t=>r t • V t) +
          q⁻¹ • average (fun t=>inner ℝ (V t - v) m • V t):=by
      rw [zlM (f:=fun t=>r t • V t)
          (g:=fun t=>q⁻¹ • (inner ℝ (V t - v) m • V t))
          (hr.smul hV) (continuous_const.smul (hi.smul hV)),
        zpH]
    _=average (fun t=>r t • V t) + q⁻¹ • covariance V v m:=by
      rw [Zlr hV hv]
    _=m:=(sub_eq_iff_eq_add.mp hsolve).symm
lemma zCA {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {r:Period→ ℝ} (hr:Continuous r)
    (q:ℝ) (m:E)
    (hsolve:m - q⁻¹ • covariance V v m=average (fun t=>r t • V t)):
    average (znN V v q r m)=0:=by
  have hh:Continuous (zii V v q r m):=
    hr.add (((hV.sub continuous_const).inner continuous_const).div_const q)
  change average (fun t=>q⁻¹ • (zii V v q r m t • V t - m))=0
  rw [zpH,
    znA (f:=fun t=>zii V v q r m t • V t)
      (g:=fun _=>m) (hh.smul hV) continuous_const,average_const,
    Zlu hV hv hr q m hsolve,sub_self,smul_zero]
omit [CompleteSpace E] in
lemma zDx (V:Period→ E)
    (v:E) {r:Period→ ℝ} (hr:Continuous r) (hr0:average r=0)
    {q:ℝ} (hq:q≠ 0) (hcircle: ∀ t,inner ℝ (V t) (V t)=q) (m:E):
    fluctuation (fun t=>inner ℝ (V t) (znN V v q r m t))=r:=by
  have he: ∀ t,inner ℝ (V t) (znN V v q r m t)=
      r t - inner ℝ v m / q:=by
    intro t
    simp only [znN,zii,inner_smul_right,inner_sub_right,
      inner_sub_left,hcircle t]
    field_simp [hq]
    ring
  have hav:average (fun t=>inner ℝ (V t) (znN V v q r m t))=
      -inner ℝ v m / q:=by
    simp_rw [he]
    rw [znA hr continuous_const,average_const,hr0]
    ring
  funext t
  rw [fluctuation,he,hav]
  ring
lemma ZqC {a:Period→ ℝ} (ha:Continuous a)
    (hsq: ∀ t,a t ^ 2=a 0 ^ 2):a=fun _=>a 0:=by
  have hfinite:(Set.range a).Finite:=by
    apply ((Set.finite_singleton (-a 0)).insert (a 0)).subset
    rintro _ ⟨t,rfl⟩
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq t))
  have hsub:(Set.range a).Subsingleton:=
    (isPreconnected_range ha).isDiscrete_iff_subsingleton.mp hfinite.isDiscrete
  funext t
  exact hsub ⟨t,rfl⟩ ⟨0,rfl⟩
lemma ZsE {V:Period→ E} (hV:Continuous V) (v m:E):
    inner ℝ (covariance V v m) m=average (fun t=>(inner ℝ (V t - v) m) ^ 2):=by
  rw [covariance,← zCC
    (f:=fun t=>inner ℝ (V t - v) m • (V t - v))
    (((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const)) m]
  congr 1
  funext t
  rw [real_inner_smul_left,pow_two]
lemma Zlq {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) (m:E):
    average (fun t=>(inner ℝ (V t - v) m) ^ 2)=
      average (fun t=>(inner ℝ (V t) m) ^ 2) - (inner ℝ v m) ^ 2:=by
  let a:Period→ ℝ:=fun t=>inner ℝ (V t) m
  let c:ℝ:=inner ℝ v m
  have ha:Continuous a:=hV.inner continuous_const
  have hav:average a=c:=(zCC hV m).trans (congrArg (fun w=>inner ℝ w m) hv)
  have he:(fun t=>(inner ℝ (V t - v) m) ^ 2)=
      (fun t=>a t ^ 2 - (2 * c) * a t + c ^ 2):=by
    funext t
    dsimp [a,c]
    rw [inner_sub_left]
    ring
  have hasq:Continuous (fun t=>a t ^ 2):=by fun_prop
  have hscale:Continuous (fun t=>(2 * c) * a t):=continuous_const.mul ha
  have hscaled:average (fun t=>(2 * c) * a t)=(2 * c) * average a:=by
    simpa only [smul_eq_mul] using zpH (2 * c) a
  rw [he,zlM (f:=fun t=>a t ^ 2 - (2 * c) * a t)
      (g:=fun _=>c ^ 2) (hasq.sub hscale) continuous_const,
    znA (f:=fun t=>a t ^ 2) (g:=fun t=>(2 * c) * a t)
      hasq hscale,hscaled,average_const,hav]
  change average (fun t=>a t ^ 2) - (2 * c) * c + c ^ 2=
    average (fun t=>a t ^ 2) - c ^ 2
  ring
lemma zZ5 {V:Period→ E} (hV:Continuous V)
    {v:E} (hv:average V=v) {q:ℝ} (hq:0 < q)
    (hcircle: ∀ t,inner ℝ (V t) (V t)=q)
    (m:E) (hm:ziP V hV v q m=0):m=0:=by
  let a:Period→ ℝ:=fun t=>inner ℝ (V t) m
  let c:ℝ:=inner ℝ v m
  let gap:Period→ ℝ:=fun t=>q * inner ℝ m m - a t ^ 2
  have ha:Continuous a:=hV.inner continuous_const
  have hgap:Continuous gap:=continuous_const.sub (ha.pow 2)
  have hgapnonneg: ∀ t,0≤ gap t:=by
    intro t
    have hcauchy:=real_inner_mul_inner_self_le (V t) m
    rw [hcircle t] at hcauchy
    dsimp [gap,a]
    nlinarith only [hcauchy]
  have hmean:average gap=q * inner ℝ m m - average (fun t=>a t ^ 2):=by
    exact (znA (f:=fun _=>q * inner ℝ m m)
      (g:=fun t=>a t ^ 2) continuous_const (by fun_prop)).trans (by rw [average_const])
  have hkernel:inner ℝ (covariance V v m) m=q * inner ℝ m m:=by
    have he:=congrArg (fun w=>inner ℝ w m) hm
    simp only [ZEC,inner_sub_left,real_inner_smul_left,inner_zero_left] at he
    have hi:q⁻¹ * inner ℝ (covariance V v m) m=inner ℝ m m:=by linarith
    have he':=congrArg (fun x:ℝ=>q * x) hi
    simpa only [← mul_assoc,mul_inv_cancel₀ hq.ne',one_mul] using he'
  have hvariance:=(ZsE hV v m).trans (Zlq hV hv m)
  have hsum:average gap + c ^ 2=0:=by
    dsimp [c,a] at hmean ⊢
    linarith [hmean,hkernel,hvariance]
  have hnonneg:0≤ average gap:=integral_nonneg hgapnonneg
  have havzero:average gap=0:=by nlinarith [sq_nonneg c]
  have hczero:c=0:=by nlinarith [sq_nonneg c]
  have hae:gap=ᵐ[AddCircle.haarAddCircle] 0:=
    (integral_eq_zero_iff_of_nonneg hgapnonneg (zn3 hgap)).mp havzero
  have hgapzero:gap=0:=
    (hgap.ae_eq_iff_eq AddCircle.haarAddCircle continuous_zero).mp hae
  have hsq: ∀ t,a t ^ 2=q * inner ℝ m m:=by
    intro t
    have h:=congrFun hgapzero t
    dsimp [gap] at h
    linarith
  have haconst:a=fun _=>a 0:=
    ZqC ha (fun t=>(hsq t).trans (hsq 0).symm)
  have hav:average a=c:=
    (zCC hV m).trans (congrArg (fun w=>inner ℝ w m) hv)
  have ha0:a 0=0:=by
    rw [haconst,average_const,hczero] at hav
    exact hav
  have hmm:inner ℝ m m=0:=by
    have he:=hsq 0
    rw [ha0,zero_pow (by decide:2≠ 0)] at he
    exact (mul_eq_zero.mp he.symm).resolve_left hq.ne'
  exact (inner_self_eq_zero.mp hmm)
end zaR
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zha
open zaR zbT zCj
variable {A E:Type u} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma zzq (F:A→ C(Period,E))
    (hF:ContDiff ℝ ∞ (fun z:A × ℝ=>F z.1 (z.2:Period))) (p:A) (t:ℝ):
    HasDerivAt (fun s:ℝ=>F p (s:Period)) (zrS F hF p (t:Period)) t:=
  zji hF p t
end zha
end SR
end
section
open MeasureTheory
open scoped ContDiff Topology
namespace SR
namespace zeT
open zaR zha
variable {P E:Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zkt (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    {p:P} (hp:p∈ S) (hz:F p=0):angleOn F S hS hF p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  have hd:=zCv F S hS hF hp t
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const t (0:E))
lemma ZfV (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    {O:Set P} (hO:IsOpen O) (hz: ∀ p∈ O,F p=0) (v:P)
    {p:P} (hp:p∈ S) (hpO:p∈ O):slowOn F S hS hF v p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  rw [zBD F S hS hF v hp,← ziL hS hF hp]
  have he:(fun q=>F q (t:Period))=ᶠ[𝓝 p] fun _=>(0:E):=by
    filter_upwards [hO.mem_nhds hpO] with q hq
    rw [hz q hq]
    rfl
  rw [he.fderiv_eq,fderiv_const_apply,zero_apply]
  rfl
variable [FiniteDimensional ℝ P] [CompleteSpace E]
lemma zog (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S) (t:ℝ):
    zm9 F S hS hF hm p (t:Period)=
      zbT.primitive (fun s=>F p (s:Period)) t:=
  ztu _ _ _ _ _ hp t
lemma zNJ (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S) (t:ℝ):
    HasDerivAt (fun s:ℝ=>zm9 F S hS hF hm p (s:Period)) (F p (t:Period)) t:=by
  simp only [zog F S hS hF hm hp]
  exact zbT.zFV ((F p).continuous.comp (AddCircle.continuous_mk' 1)) t
lemma zFR (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S):
    average (zm9 F S hS hF hm p)=0:=by
  rw [zaR.average,← zbT.zfJ]
  simp only [zog F S hS hF hm hp]
  exact zbT.zuS
    ((F p).continuous.comp (AddCircle.continuous_mk' 1))
lemma zFT (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) {p:P} (hp:p∈ S) (hz:F p=0):
    zm9 F S hS hF hm p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro t
  rw [zog F S hS hF hm hp,hz]
  exact zbT.zF0 t
omit [CompleteSpace E] in
lemma ZfT (F:P→ C(Period,E)) (S:Set P) (hS:IsOpen S)
    (hF:ContDiffOn ℝ ∞ (fun z:P × ℝ=>F z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hm: ∀ p∈ S,average (F p)=0) (v:P) {p:P} (hp:p∈ S):
    average (slowOn F S hS hF v p)=0:=by
  let f:P × ℝ→ E:=fun z=>F z.1 (z.2:Period)
  have hzero:(fun q=> ∫ t in 0..1,f (q,t))=ᶠ[𝓝 p] fun _=>(0:E):=by
    filter_upwards [hS.mem_nhds hp] with q hq
    exact (zbT.zfJ (F q)).trans (hm q hq)
  have hd:=(zfg.ZAL hS hF 0 1 hp).fderiv
  change fderiv ℝ (fun q=> ∫ t in 0..1,f (q,t)) p=_ at hd
  rw [hzero.fderiv_eq,fderiv_const_apply] at hd
  have he:=congrArg (fun L:P→L[ℝ] E=>L v) hd.symm
  have hi:=ContinuousLinearMap.intervalIntegral_apply (μ:=volume)
    (φ:=fun t=>zfg.zkO f (p,t))
    ((zjb hS (hF.fderiv_of_isOpen (hS.prod isOpen_univ) (by simp)) hp).continuous
      |>.clm_comp continuous_const |>.intervalIntegrable 0 1) v
  rw [zaR.average,← zbT.zfJ]
  simp only [zBD F S hS hF v hp]
  exact hi.symm.trans he
end zeT
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
public def order:Expression→ ℕ
  | .coeff _=>2
  | .atom w _ e=>max w.length e.order
  | .add e f=>max e.order f.order
public def loss:Expression→ ℕ
  | .coeff _=>0
  | .atom w _ e=>(w.length - 2) + e.loss
  | .add e f=>max e.loss f.loss
lemma zKL (e:Expression) (G:Base→ Space) (c:LowJet × ℝ→ ℝ)
    (z:Base × ℝ):
    (e.mapCoeff (fun d x=>c x * d x)).eval G z=c (lowJet G z.1,z.2) * e.eval G z:=by
  induction e with
  | coeff d=>rfl
  | atom w a e ih=>simp only [mapCoeff,eval,ih]; ring
  | add e f ihe ihf=>simp only [mapCoeff,eval,ihe,ihf]; ring
lemma eval_mul (e f:Expression) (G:Base→ Space) (z:Base × ℝ):
    (e.mul f).eval G z=e.eval G z * f.eval G z:=by
  induction e with
  | coeff c=>exact zKL f G c z
  | atom w a e ih=>simp only [mul,eval,ih]; ring
  | add e g ihe ihg=>simp only [mul,eval,ihe,ihg]; ring
@[simp] lemma zsx (e:Expression) (f):(e.mapCoeff f).order=e.order:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [mapCoeff,order,ih]
  | add e g ihe ihg=>simp only [mapCoeff,order,ihe,ihg]
@[simp] lemma zsl (e:Expression) (f):(e.mapCoeff f).loss=e.loss:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [mapCoeff,loss,ih]
  | add e g ihe ihg=>simp only [mapCoeff,loss,ihe,ihg]
lemma zsy (e f:Expression):(e.mul f).order≤ max e.order f.order:=by
  induction e with
  | coeff c=>simp only [mul,zsx,order]; exact le_max_right _ _
  | atom w a e ih=>simp only [mul,order] at *; omega
  | add e g ihe ihg=>simp only [mul,order] at *; omega
lemma zun (e f:Expression):(e.mul f).loss≤ e.loss + f.loss:=by
  induction e with
  | coeff c=>simp only [mul,zsl,loss,zero_add,le_refl]
  | atom w a e ih=>simp only [mul,loss] at *; omega
  | add e g ihe ihg=>simp only [mul,loss] at *; omega
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
lemma zwW {ι:Type*} (l:List ι) (f:ι→ zbi) (N:ℕ)
    (h: ∀ i∈ l,(f i).loss≤ N):(sumList l f).loss≤ N:=by
  induction l with
  | nil=>exact Nat.zero_le _
  | cons i l ih=>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
end zbi
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbi
public def order:zbi→ ℕ
  | .coeff _=>2
  | .atom _ w _ e=>max w.length e.order
  | .add e f=>max e.order f.order
lemma zw9 {ι:Type*} (l:List ι) (f:ι→ zbi) (N:ℕ)
    (hN:2≤ N) (h: ∀ i∈ l,(f i).order≤ N):(sumList l f).order≤ N:=by
  induction l with
  | nil=>exact hN
  | cons i l ih=>
    exact max_le (h i (List.mem_cons_self ..))
      (ih (fun j hj=>h j (List.mem_cons_of_mem _ hj)))
end zbi
end JP
end SR
end
section
open Set Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP JP.Perturbation
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZeK (i:A.centers) (f:SM.Base→ V)
    (hf:tsupport f ⊆ (zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source)
    (hd:DifferentiableAt ℝ f (pI (chart (i:M) p))):
    mfderiv pM 𝓘(ℝ,V)
      (restore (i:M) (A.outer i) (f ∘ pI)) p=
    (fderiv ℝ f (pI (chart (i:M) p))).comp
      (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p)):=by
  have he:restore (i:M) (A.outer i) (f ∘ pI)=ᶠ[𝓝 p]
      (f ∘ pI) ∘ chart (i:M):=by
    filter_upwards [(chart (i:M)).open_source.mem_nhds hp] with x hx
    exact A.zOy i f hf hx
  have hc:=((chart_smooth (i:M)) p hp).contMDiffAt
    ((chart (i:M)).open_source.mem_nhds hp)
  have hfc:DifferentiableAt ℝ (f ∘ pI) (chart (i:M) p):=
    hd.comp _ pI.differentiableAt
  rw [he.mfderiv_eq]
  change mfderiv pM 𝓘(ℝ,V) ((f ∘ pI) ∘ chart (i:M)) p=_
  rw [mfderiv_comp p hfc.mdifferentiableAt (hc.mdifferentiableAt (by simp))]
  rw [mfderiv_eq_fderiv]
  change (fderiv ℝ (f ∘ pI) (chart (i:M) p)).comp
    (mfderiv pM 𝓘(ℝ,JP.Base) (chart (i:M)) p)=_
  have heq:fderiv ℝ (f ∘ pI) (chart (i:M) p)=
      (fderiv ℝ f (pI (chart (i:M) p))).comp
        pI.toContinuousLinearEquiv.toContinuousLinearMap:=by
    exact (hd.hasFDerivAt.comp _ pI.toContinuousLinearEquiv.hasFDerivAt).fderiv
  rw [heq]
  exact ContinuousLinearMap.comp_assoc _ _ _
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology BigOperators
namespace SR
variable {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
public def zg3 (F U:M→ V) (p:M) (v w:TangentSpace pM p):ℝ:=
  inner ℝ (zbB F p v) (zbB U p w) +
  inner ℝ (zbB U p v) (zbB F p w)
lemma zPi {F U:M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p):
    zbB (F+U) p=zbB F p + zbB U p:=
  mfderiv_add hF hU
lemma ZBi {F U:M→ V} {p:M}
    (hF:MDifferentiableAt pM 𝓘(ℝ,V) F p)
    (hU:MDifferentiableAt pM 𝓘(ℝ,V) U p) (v w:TangentSpace pM p):
    zcy (F+U) p v w - zcy F p v w=
      zg3 F U p v w + zcy U p v w:=by
  unfold zcy zg3
  rw [zPi hF hU]
  simp only [add_apply,inner_add_left,inner_add_right]
  ring
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Topology Manifold BigOperators
namespace SR
open FS JP
lemma zGY
    {M V:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (F:M→ V) {p:M}
    (hp:p ∉ tsupport F):zbB F p=0:=by
  have he:F=ᶠ[𝓝 p] (fun _=>(0:V)):=notMem_tsupport_iff_eventuallyEq.mp hp
  unfold zbB
  rw [he.mfderiv_eq,mfderiv_const]
  ext v; rfl
namespace FS
namespace SmoothingAtlas
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
variable (A:SmoothingAtlas M)
lemma ZPj (i:A.centers) (f:SM.Base→ Space)
    (hf:tsupport f ⊆ (Perturbation.zad (A.zan i):Set SM.Base))
    {p:M} (hp:p∈ (chart (i:M)).source)
    (hd:DifferentiableAt ℝ f (pI (chart (i:M) p)))
    (v w:TangentSpace pM p):
    zcy (restore (i:M) (A.outer i) (f ∘ pI)) p v w=
      zae.evaluate
        (RM.za7 (sC ∘ f)
          (pI (chart (i:M) p)))
        (pI (zbB (chart (i:M)) p v))
        (pI (zbB (chart (i:M)) p w)):=by
  rw [zzv f hd]
  unfold zcy
  have he:=A.ZeK i f hf hp hd
  change zbB (restore (i:M) (A.outer i) (f ∘ pI)) p=_ at he
  rw [he]
  rfl
lemma ZPi (i:A.centers) (f:SM.Base→ Space)
    (hf:tsupport f ⊆ (Perturbation.zad (A.zan i):Set SM.Base))
    {p:M} (hp:p ∉ tsupport (A.weight i)) (v w:TangentSpace pM p):
    zcy (restore (i:M) (A.outer i) (f ∘ pI)) p v w=0:=by
  have hzero:=zGY
    (restore (i:M) (A.outer i) (f ∘ pI))
    (fun h=>hp (A.zqN i f hf h))
  simp only [zcy,hzero,zero_apply,inner_zero_right]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
local instance (p:M):NormedAddCommGroup (TangentSpace pM p):=
  inferInstanceAs (NormedAddCommGroup Plane)
local instance (p:M):NormedSpace ℝ (TangentSpace pM p):=
  inferInstanceAs (NormedSpace ℝ Plane)
local instance XsZ: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
public def zbN (F U:M→ Space) (p:M):CT p:=
  zmZ F U p + zmZ U F p
lemma zEz (F:M→ Space) (p:M) (v w:TangentSpace pM p):
    zaA F p v w=zcy F p v w:=rfl
lemma zLZ (F U:M→ Space) (p:M) (v w:TangentSpace pM p):
    zbN F U p v w=zg3 F U p v w:=rfl
lemma zwI {F U:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (hU:ContMDiff pM sM ∞ U):
    zaA (F+U)=zaA F + zbN F U + zaA U:=by
  funext p
  ext v w
  have h:=ZBi ((hF p).mdifferentiableAt (by simp))
    ((hU p).mdifferentiableAt (by simp)) v w
  change zcy (F+U) p v w=zcy F p v w +
    zg3 F U p v w + zcy U p v w
  linarith
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation
local instance XC3:NormedAddCommGroup TF:=inferInstance
local instance XC4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XC1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma zOA (i:A.centers) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>
        zaU (RM.za7 (sC ∘ f) (pI y))):=by
  funext p
  ext v w
  by_cases hp:p∈ (chart (i:M)).source
  · rw [zEz,A.ZPj i f hsp hp
      (hf.differentiable (by simp) _),A.zoq i _ hp,
      zlY]
    have hd:=A.zFH i hp
    have hv:=congrArg (fun L=>L v) hd
    have hw:=congrArg (fun L=>L w) hd
    change pI (zbB (chart (i:M)) p v)=_ at hv
    change pI (zbB (chart (i:M)) p w)=_ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    rw [hv,hw]
    by_cases hs:p∈ tsupport (A.weight i)
    · rw [A.outer_one i p hs,one_mul]
      rfl
    · have hn:pI (chart (i:M) p) ∉ tsupport f:=by
        intro hh
        exact hs (A.zw0 i hp (hsp hh))
      simp only [zzv f (hf.differentiable (by simp) _),
        fderiv_of_notMem_tsupport ℝ hn,zero_apply,inner_zero_right,mul_zero]
  · have hs:p ∉ tsupport (A.weight i):=fun h=>hp (A.weight_support i h)
    rw [zEz,A.ZPi i f hsp hs]
    have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zaL,ho,zero_smul,zero_apply]
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
lemma Zvi (F U:SM.Base→ Space)
    {y:SM.Base} (hF:DifferentiableAt ℝ F y) (hU:DifferentiableAt ℝ U y)
    (v w:SM.Base):
    zae.evaluate (RM.zbA (sC ∘ F) (sC ∘ U) y) v w=
      inner ℝ (fderiv ℝ F y v) (fderiv ℝ U y w) +
        inner ℝ (fderiv ℝ U y v) (fderiv ℝ F y w):=by
  rw [RM.zWk]
  simp only [RM.zgR,SM.zaa]
  rw [(sC.hasFDerivAt.comp y hF.hasFDerivAt).fderiv,
    (sC.hasFDerivAt.comp y hU.hasFDerivAt).fderiv]
  simp only [ContinuousLinearMap.comp_apply]
  change sC (fderiv ℝ F y v) ⬝ᵥ sC (fderiv ℝ U y w) +
    sC (fderiv ℝ F y w) ⬝ᵥ sC (fderiv ℝ U y v)=_
  rw [zeQ,zeQ]
  congr 1
  exact real_inner_comm _ _
namespace FS
open JP JP.Perturbation
local instance XCR:NormedAddCommGroup TF:=inferInstance
local instance XCS:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XCP: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZeN (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zbN F (restore (i:M) (A.outer i) (f ∘ pI))=
      A.zaL A.zap i (fun y=>zaU
        (RM.zbA (sC ∘ A.zab i F)
          (sC ∘ f) (pI y))):=by
  funext p
  ext v w
  by_cases hp:p∈ (chart (i:M)).source
  · rw [zLZ,A.zoq i _ hp,zlY]
    have hd:=A.zFH i hp
    have hv:=congrArg (fun L=>L v) hd
    have hw:=congrArg (fun L=>L w) hd
    change pI (zbB (chart (i:M)) p v)=_ at hv
    change pI (zbB (chart (i:M)) p w)=_ at hw
    simp only [ContinuousLinearMap.comp_apply] at hv hw
    change pI.toContinuousLinearEquiv.toContinuousLinearMap
      (zbB (chart (i:M)) p v)=_ at hv
    change pI.toContinuousLinearEquiv.toContinuousLinearMap
      (zbB (chart (i:M)) p w)=_ at hw
    rw [Zvi _ _
      ((A.zbl i hF).differentiable (by simp) _) (hf.differentiable (by simp) _)]
    have hu:=A.ZeK i f hsp hp (hf.differentiable (by simp) _)
    change zbB (restore (i:M) (A.outer i) (f ∘ pI)) p=
      (fderiv ℝ f (pI (chart (i:M) p))).comp
        (pI.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (zbB (chart (i:M)) p)) at hu
    unfold zg3
    rw [hu]
    by_cases hs:p∈ tsupport (A.weight i)
    · rw [A.zB3 i hF hs,A.outer_one i p hs,one_mul]
      simp only [ContinuousLinearMap.comp_apply,hv,hw]
      rfl
    · have hn:pI (chart (i:M) p) ∉ tsupport f:=by
        intro hh
        exact hs (A.zw0 i hp (hsp hh))
      rw [fderiv_of_notMem_tsupport ℝ hn]
      simp only [ContinuousLinearMap.zero_comp,zero_apply,inner_zero_left,inner_zero_right,add_zero,mul_zero]
  · have hs:p ∉ tsupport (A.weight i):=fun h=>hp (A.weight_support i h)
    have hu:=zGY
      (restore (i:M) (A.outer i) (f ∘ pI))
      (fun h=>hs (A.zqN i f hsp h))
    have ho:A.outer i p=0:=image_eq_zero_of_notMem_tsupport
      (fun h=>hp (A.outer_support i h))
    simp only [zLZ,zg3,hu,zero_apply,inner_zero_left,
      inner_zero_right,add_zero,zaL,ho,zero_smul]
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
public def zfk {n:ℕ} (P:Fin 3→ Fin n→ Expression) (ε:ℝ)
    (G:Base→ Space):SM.Base→ zae.Tensor:=
  RM.za7 (G ∘ pI.symm) + zb5 P ε G 0
end Perturbation
end JP
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace VF
open NF RM
public def zx9 (J:zlJ):Vec:=zaQ (J 0) (J 1) (J 2)
lemma zTM {J:zlJ}
    (hJ:gramDet (J 0) (J 1)≠ 0):ContDiffAt ℝ ∞ zx9 J:=by
  have hslot (i:Fin 3):ContDiffAt ℝ ∞ (fun K:zlJ=>K i) J:=
    (ContinuousLinearMap.proj i:zlJ→L[ℝ] Vec).contDiff.contDiffAt
  exact zgI (hslot 0) (hslot 1) (hslot 2) hJ
public def ZaY (c:ℝ):Set zlJ:=
  {J | gramDet (J 0) (J 1)≠ 0∧c < ‖zx9 J‖}
lemma ZCc (c:ℝ):IsOpen (ZaY c):=by
  apply isOpen_iff_mem_nhds.mpr
  intro J hJ
  have hd:Continuous (fun K:zlJ=>gramDet (K 0) (K 1)):=by
    unfold gramDet dotProduct
    fun_prop
  exact (hd.continuousAt.eventually_ne hJ.1).and
    ((zTM hJ.1).continuousAt.norm.eventually
      (lt_mem_nhds hJ.2))
lemma Zpf {K:Set zlJ}
    (hK:IsCompact K)
    (hD: ∀ J∈ K,gramDet (J 0) (J 1)≠ 0)
    (hN: ∀ J∈ K,zx9 J≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ J∈ K,∀ H:zlJ,
      ‖H-J‖ < ε→ gramDet (H 0) (H 1)≠ 0∧c < ‖zx9 H‖ :=by
  rcases K.eq_empty_or_nonempty with hzero | hne
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    simp [hzero]
  have hc:ContinuousOn (fun J=>‖zx9 J‖) K:=
    fun J hJ=>((zTM (hD J hJ)).continuousAt.norm).continuousWithinAt
  obtain ⟨J₀,hJ₀,hmin⟩:=hK.exists_isMinOn hne hc
  let c:=‖zx9 J₀‖/2
  have hcpos:0 < c:=half_pos (norm_pos_iff.mpr (hN J₀ hJ₀))
  have hsub:K ⊆ ZaY c:=by
    intro J hJ
    exact ⟨hD J hJ,lt_of_lt_of_le (by have hh:=hcpos; dsimp [c] at hh ⊢; linarith) (hmin hJ)⟩
  obtain ⟨ε,hε,he⟩:=hK.exists_thickening_subset_open
    (ZCc c) hsub
  refine ⟨ε,c,hε,hcpos,?_⟩
  intro J hJ H hHJ
  apply he
  exact Metric.mem_thickening_iff.mpr ⟨J,hJ,by simpa only [dist_eq_norm] using hHJ⟩
lemma Zo5 {E:Type*} [TopologicalSpace E]
    {K:Set E} (hK:IsCompact K) {X Y C V:E→ Vec}
    (hX:ContinuousOn X K) (hY:ContinuousOn Y K)
    (hC:ContinuousOn C K) (hV:ContinuousOn V K)
    (hD: ∀ p∈ K,gramDet (Y p) (C p)≠ 0)
    (hYV: ∀ p∈ K,Y p ⬝ᵥ V p=0)
    (hCV: ∀ p∈ K,C p ⬝ᵥ V p=0)
    (hV0: ∀ p∈ K,V p≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ p∈ K,∀ H:zlJ,
      ‖H-![zg2 (X p) (Y p) (C p) (V p),Y p,C p]‖ < ε→
      gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  let J:E→ zlJ:=fun p=>
    ![zg2 (X p) (Y p) (C p) (V p),Y p,C p]
  have hT:ContinuousOn (fun p=>zg2 (X p) (Y p) (C p) (V p)) K:=by
    intro p hp
    have hn:ContinuousAt (fun q:Vec × Vec × Vec=>
        zaQ q.1 q.2.1 q.2.2) (Y p,C p,X p):=
      (zgI (E:=Vec × Vec × Vec)
        (X:=fun q=>q.1) (Y:=fun q=>q.2.1) (W:=fun q=>q.2.2)
        (p:=(Y p,C p,X p)) (by fun_prop) (by fun_prop) (by fun_prop) (hD p hp)).continuousAt
    exact ((hX p hp).sub
      (hn.comp_continuousWithinAt (f:=fun q:E=>(Y q,C q,X q))
        ((hY p hp).prodMk ((hC p hp).prodMk (hX p hp))))).add (hV p hp)
  have hJ:ContinuousOn J K:=by
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hT
    · exact hY
    · exact hC
  obtain ⟨ε,c,hε,hc,hh⟩:=Zpf (hK.image_of_continuousOn hJ)
    (by rintro _ ⟨p,hp,rfl⟩; exact (zwQ (hD p hp) (hYV p hp) (hCV p hp) (hV0 p hp)).1)
    (by rintro _ ⟨p,hp,rfl⟩; exact (zwQ (hD p hp) (hYV p hp) (hCV p hp) (hV0 p hp)).2)
  exact ⟨ε,c,hε,hc,fun p hp H hH=>hh (J p) (mem_image_of_mem J hp) H hH⟩
end VF
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zeH
open zaR zCj
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
lemma zxT (Y C:E) (hD:gramDet Y C≠ 0) (a:ℝ × ℝ):
    inner ℝ Y (zeq Y C a)=a.1∧
      inner ℝ C (zeq Y C a)=a.2:=by
  change inner ℝ Y (_ • Y + _ • C)=a.1∧
    inner ℝ C (_ • Y + _ • C)=a.2
  have hc:inner ℝ C Y=inner ℝ Y C:=(real_inner_comm C Y).symm
  simp only [inner_add_right,real_inner_smul_right,hc]
  constructor
  · calc
      _=a.1 * gramDet Y C / gramDet Y C:=by unfold gramDet; ring
      _=a.1:=mul_div_cancel_right₀ _ hD
  · calc
      _=a.2 * gramDet Y C / gramDet Y C:=by unfold gramDet; ring
      _=a.2:=mul_div_cancel_right₀ _ hD
lemma zRy (Y C:E) {H K:Period→ ℝ}
    (hH:Continuous H) (hK:Continuous K)
    (hmH:average H=0) (hmK:average K=0):
    average (fun t=>zeq Y C (H t,K t))=0:=by
  have hi:=zn3 (hH.prodMk hK)
  have he:=(zeq Y C).integral_comp_comm hi
  have hm:(∫ t,(H t,K t) ∂AddCircle.haarAddCircle)=(0,0):=by
    apply Prod.ext
    · have hx:=(ContinuousLinearMap.fst ℝ ℝ ℝ).integral_comp_comm hi
      change (∫ t,H t ∂AddCircle.haarAddCircle)=
        (∫ t,(H t,K t) ∂AddCircle.haarAddCircle).1 at hx
      exact hx.symm.trans hmH
    · have hx:=(ContinuousLinearMap.snd ℝ ℝ ℝ).integral_comp_comm hi
      change (∫ t,K t ∂AddCircle.haarAddCircle)=
        (∫ t,(H t,K t) ∂AddCircle.haarAddCircle).2 at hx
      exact hx.symm.trans hmK
  change (∫ t,zeq Y C (H t,K t) ∂AddCircle.haarAddCircle)=0
  rw [he,hm]
  exact (zeq Y C).map_zero
lemma zCB {r:Period→ ℝ} (hr:Continuous r):
    average (fluctuation r)=0:=by
  change zaR.average (fun t=>r t - zaR.average r)=0
  rw [znA hr continuous_const,zaR.average_const,sub_self]
end zeH
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zaR
section PeriodicMaps
variable {E F G:Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable [CompleteSpace E]
omit [CompleteSpace E] in
@[simp] theorem Zlp (f:C(Period,E)):
    zrl f= ∫ t,f t ∂AddCircle.haarAddCircle:=rfl
end PeriodicMaps
variable {E P:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zDA (V:C(Period,E)) (m:E):
    zwl V m=covariance V (average V) m:=by
  unfold zwl
  rw [Zlp]
  change (∫ t,zuF (InnerProductSpace.rankOne ℝ)
    (ztv V) (ztv V) t ∂AddCircle.haarAddCircle) m=_
  rw [ContinuousLinearMap.integral_apply (zn3
    (zuF (InnerProductSpace.rankOne ℝ)
      (ztv V) (ztv V)).continuous)]
  rfl
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zZ3 (V:C(Period,E)) (q:ℝ) (m:E):
    meanCLM V q m=m - q⁻¹ • covariance V (average V) m:=by
  simp only [meanCLM,sub_apply,ContinuousLinearMap.id_apply,
    smul_apply,zDA]
lemma zAg {V:C(Period,E)} {q:ℝ} (hq:0 < q)
    (hcircle: ∀ t,inner ℝ (V t) (V t)=q):(meanCLM V q).IsInvertible:=by
  have hinj:Function.Injective (meanCLM V q):=by
    intro m n he
    apply sub_eq_zero.mp
    apply zZ5 V.continuous rfl hq hcircle
    change (m - n) - q⁻¹ • covariance V (average V) (m - n)=0
    rw [← zZ3,map_sub,he,sub_self]
  have hsurj:Function.Surjective (meanCLM V q):=
    LinearMap.surjective_of_injective (f:=(meanCLM V q).toLinearMap) hinj
  refine ⟨(LinearEquiv.ofBijective (meanCLM V q).toLinearMap ⟨hinj,hsurj⟩).toContinuousLinearEquiv,?_⟩
  rfl
public def ziJ (V:C(Period,E)) (r:C(Period,ℝ)) (q:ℝ):E:=
  (meanCLM V q).inverse (zvs V r)
lemma zJ6 {V:C(Period,E)} (r:C(Period,ℝ))
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    ziJ V r q - q⁻¹ • covariance V (average V) (ziJ V r q)=
      average (fun t=>r t • V t):=by
  rw [← zZ3]
  exact (zAg hq hcircle).self_apply_inverse _
public def zhS (V:P→ C(Period,E)) (r:P→ C(Period,ℝ))
    (q:P→ ℝ) (x:P):Period→ E:=
  znN (V x) (average (V x)) (q x) (r x)
    (ziJ (V x) (r x) (q x))
end zaR
end SR
end
section
open MeasureTheory
namespace SR
namespace zaR
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zCD (P:Submodule ℝ E) {f:Period→ E}
    (hf:Continuous f) (hm: ∀ t,f t∈ P):average f∈ P:=
  P.convex.integral_mem P.closed_of_finiteDimensional
    (Filter.Eventually.of_forall hm) (zn3 hf)
lemma ZsF (P:Submodule ℝ E) {V:Period→ E}
    (hV:Continuous V) (hmem: ∀ t,V t∈ P) {v:E} (hv:v∈ P) (m:E):
    covariance V v m∈ P:=by
  apply zCD P
  · exact ((hV.sub continuous_const).inner continuous_const).smul (hV.sub continuous_const)
  · intro t
    exact P.smul_mem _ (P.sub_mem (hmem t) hv)
lemma zUR (P:Submodule ℝ E)
    (V:C(Period,E)) (r:C(Period,ℝ)) (hmem: ∀ t,V t∈ P)
    {q:ℝ} (hq:0 < q) (hcircle: ∀ t,inner ℝ (V t) (V t)=q):
    ziJ V r q∈ P:=by
  have hv:=zCD P V.continuous hmem
  have hc:=ZsF P V.continuous hmem hv (ziJ V r q)
  have hr:average (fun t=>r t • V t)∈ P:=
    zCD P (r.continuous.smul V.continuous)
      (fun t=>P.smul_mem _ (hmem t))
  have he:=zJ6 r hq hcircle
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  exact P.add_mem hr (P.smul_mem _ hc)
end zaR
end SR
namespace SR
namespace zbT
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
lemma zLJ (P:Submodule ℝ E) {f:ℝ→ E}
    (hf:Continuous f) (hm: ∀ t,f t∈ P) (a b:ℝ):
    (∫ t in a..b,f t)∈ P:=by
  let g:ℝ→ P:=fun t=>⟨f t,hm t⟩
  have hg:Continuous g:=hf.subtype_mk _
  change (∫ t in a..b,P.subtypeL (g t))∈ P
  rw [P.subtypeL.intervalIntegral_comp_comm (hg.intervalIntegrable a b)]
  exact (∫ t in a..b,g t).property
lemma zFW (P:Submodule ℝ E) {f:ℝ→ E}
    (hf:Continuous f) (hm: ∀ t,f t∈ P) (x:ℝ):primitive f x∈ P:=by
  apply P.sub_mem (zLJ P hf hm 0 x)
  exact zLJ P (zxs hf)
    (fun t=>zLJ P hf hm 0 t) 0 1
end zbT
end SR
end
section
open MeasureTheory
open scoped ContDiff
universe u
namespace SR
namespace zaR
open zbT
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [FiniteDimensional ℝ E] in
lemma zM0 {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {p:P}
    (hr: ∀ t,r p t=0) (t:Period):zhS V r q p t=0:=by
  have hz:r p=0:=by ext s; exact hr s
  have hm:ziJ (V p) (r p) (q p)=0:=by
    rw [ziJ]
    have hw:zvs (V p) (r p)=0:=by
      rw [ZXg]
      simp only [hr,zero_smul]
      exact average_const 0
    rw [hw,map_zero]
  simp only [zhS,znN,zii,hm,hr,
    inner_zero_right,zero_div,add_zero,zero_smul,sub_zero,smul_zero]
end zaR
end SR
end
section
open scoped ContDiff
universe u
namespace SR
namespace zeH
open zaR zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
public def zUP (V:A→ C(Period,E)) (r:A→ C(Period,ℝ)) (q:A→ ℝ):
    A→ C(Period,E):=fun p=>
  ⟨zhS V r q p,by
    unfold zhS znN zii
    exact continuous_const.smul ((((r p).continuous.add
      ((((V p).continuous.sub continuous_const).inner continuous_const).div_const _)).smul
        (V p).continuous).sub continuous_const)⟩
end zeH
end SR
end
section
open scoped ContDiff
universe u
namespace SR
namespace zaR
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
lemma zTP {V:P→ C(Period,E)} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>zwl (V p)) S:=by
  have hc:=hV.sub ((zy1 hS hV).comp contDiffOn_fst (fun _ hz=>hz.1))
  rw [contDiffOn_clm_apply]
  intro m
  simp_rw [zDA]
  have hi:=zfg.zy2 hS
    ((hc.inner ℝ (contDiffOn_const (c:=m))).smul hc) 0 1
  convert hi using 1
  funext p
  exact (zbT.zfJ
    (fun t=>inner ℝ (V p t - average (V p)) m • (V p t - average (V p)))).symm
omit [FiniteDimensional ℝ E] in
lemma Zq1 {V:P→ C(Period,E)} {r:P→ C(Period,ℝ)}
    {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hr:ContDiffOn ℝ ∞ (fun z:P × ℝ=>r z.1 (z.2:Period)) (S ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>zvs (V p) (r p)) S:=by
  have hi:=zfg.zy2 hS (hr.smul hV) 0 1
  convert hi using 1
  funext p
  exact (zbT.zfJ (fun t=>r p t • V p t)).symm
lemma ZqT {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hr:ContDiffOn ℝ ∞ (fun z:P × ℝ=>r z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q S) (hqpos: ∀ p∈ S,0 < q p)
    (hcircle: ∀ p∈ S,∀ t,inner ℝ (V p t) (V p t)=q p):
    ContDiffOn ℝ ∞ (fun p=>ziJ (V p) (r p) (q p)) S:=by
  have hM:ContDiffOn ℝ ∞ (fun p=>meanCLM (V p) (q p)) S:=
    contDiffOn_const.sub ((hq.inv (fun p hp=>(hqpos p hp).ne')).smul
      (zTP hS hV))
  have hi:ContDiffOn ℝ ∞ (fun p=>(meanCLM (V p) (q p)).inverse) S:=by
    apply hS.contDiffOn_iff.mpr
    intro p hp
    exact (zAg (hqpos p hp) (hcircle p hp)).contDiffAt_map_inverse.comp p
      (hM.contDiffAt (hS.mem_nhds hp))
  exact hi.clm_apply (Zq1 hS hV hr)
lemma zTS {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} {S:Set P} (hS:IsOpen S)
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hr:ContDiffOn ℝ ∞ (fun z:P × ℝ=>r z.1 (z.2:Period)) (S ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q S) (hqpos: ∀ p∈ S,0 < q p)
    (hcircle: ∀ p∈ S,∀ t,inner ℝ (V p t) (V p t)=q p):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zhS V r q z.1 (z.2:Period))
      (S ×ˢ Set.univ):=by
  have hm:ContDiffOn ℝ ∞ (fun z:P × ℝ=>
      ziJ (V z.1) (r z.1) (q z.1)) (S ×ˢ Set.univ):=
    (ZqT hS hV hr hq hqpos hcircle).comp
    contDiffOn_fst (fun _ hz=>hz.1)
  have hv:ContDiffOn ℝ ∞ (fun z:P × ℝ=>average (V z.1)) (S ×ˢ Set.univ):=
    (zy1 hS hV).comp contDiffOn_fst (fun _ hz=>hz.1)
  have hi:ContDiffOn ℝ ∞ (fun z:P × ℝ=>(q z.1)⁻¹) (S ×ˢ Set.univ):=
    (hq.comp contDiffOn_fst (fun _ hz=>hz.1)).inv (fun z hz=>(hqpos z.1 hz.1).ne')
  have hs:ContDiffOn ℝ ∞ (fun z:P × ℝ=>
      zii (V z.1) (average (V z.1)) (q z.1) (r z.1)
        (ziJ (V z.1) (r z.1) (q z.1)) (z.2:Period)) (S ×ˢ Set.univ):=by
    simpa only [zii,div_eq_mul_inv] using
      hr.add (((hV.sub hv).inner ℝ hm).mul hi)
  exact hi.smul ((hs.smul hV).sub hm)
end zaR
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace zaR
variable {E P:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNv (V:C(Period,E)) (q:ℝ) {f g:ℝ→ ℝ}
    (hf:Continuous f) (hg:Continuous g):
    zmf V q (fun t=>f t + g t)=
      zmf V q f + zmf V q g:=by
  unfold zmf zGg
  simp only [add_smul]
  have hfi:IntervalIntegrable (fun t:ℝ=>f t • V (t:Period)) volume 0 1:=
    (hf.smul (V.continuous.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  have hgi:IntervalIntegrable (fun t:ℝ=>g t • V (t:Period)) volume 0 1:=
    (hg.smul (V.continuous.comp (AddCircle.continuous_mk' 1))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add hfi hgi,map_add]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNw (V:C(Period,E)) (q a:ℝ) (f:ℝ→ ℝ):
    zmf V q (fun t=>a * f t)=a • zmf V q f:=by
  unfold zmf zGg
  simp only [mul_smul,intervalIntegral.integral_smul,map_smul]
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNm (V:C(Period,E)) (q:ℝ) {f g:ℝ→ ℝ}
    (hf:Continuous f) (hg:Continuous g) (t:ℝ):
    zls V q (fun s=>f s + g s) t=zls V q f t + zls V q g t:=by
  simp only [zls,ZNv V q hf hg,inner_add_right,add_div]
  module
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZNo (V:C(Period,E)) (q a:ℝ) (f:ℝ→ ℝ) (t:ℝ):
    zls V q (fun s=>a * f s) t=a • zls V q f t:=by
  simp only [zls,ZNw,inner_smul_right]
  have ha:a * f t + a * inner ℝ (V (t:Period) - average V) (zmf V q f) / q=
      a * (f t + inner ℝ (V (t:Period) - average V) (zmf V q f) / q):=by ring
  rw [ha]
  module
omit [CompleteSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup P]
  [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma ZdY (V:P→ C(Period,E)) (q:P→ ℝ)
    (r:P→ C(Period,ℝ)) (p:P) (t:ℝ):
    zls (V p) (q p) (fun s=>r p (s:Period)) t=
      zhS V r q p (t:Period):=by
  have hm:zGg (V p) (fun s=>r p (s:Period))=zvs (V p) (r p):=by
    exact zbT.zfJ (fun s=>r p s • V p s)
  simp only [zls,zmf,hm,zhS,
    znN,zii,ziJ]
lemma ZqZ {O:Set P} (hO:IsOpen O)
    {V:P→ C(Period,E)} {q:P→ ℝ} {c:P × ℝ→ ℝ}
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun p=>zmf (V p) (q p) (fun t=>c (p,t))) O:=by
  have hM:ContDiffOn ℝ ∞ (fun p=>meanCLM (V p) (q p)) O:=
    contDiffOn_const.sub ((hq.inv (fun p hp=>(hqpos p hp).ne')).smul
      (zTP hO hV))
  have hi:ContDiffOn ℝ ∞ (fun p=>(meanCLM (V p) (q p)).inverse) O:=by
    apply hO.contDiffOn_iff.mpr
    intro p hp
    exact (zAg (hqpos p hp) (hcircle p hp)).contDiffAt_map_inverse.comp p
      (hM.contDiffAt (hO.mem_nhds hp))
  exact hi.clm_apply (zfg.zy2 hO (hc.smul hV) 0 1)
lemma ZqY {O:Set P} (hO:IsOpen O)
    {V:P→ C(Period,E)} {q:P→ ℝ} {c:P × ℝ→ ℝ}
    (hV:ContDiffOn ℝ ∞ (fun z:P × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)):
    ContDiffOn ℝ ∞ (fun z:P × ℝ=>zls (V z.1) (q z.1)
      (fun t=>c (z.1,t)) z.2) (O ×ˢ Set.univ):=by
  have hm:ContDiffOn ℝ ∞ (fun z:P × ℝ=>
      zmf (V z.1) (q z.1) (fun t=>c (z.1,t))) (O ×ˢ Set.univ):=
    (ZqZ hO hV hq hqpos hcircle hc).comp
    contDiffOn_fst (fun _ hz=>hz.1)
  have hv:ContDiffOn ℝ ∞ (fun z:P × ℝ=>average (V z.1)) (O ×ˢ Set.univ):=
    (zy1 hO hV).comp contDiffOn_fst (fun _ hz=>hz.1)
  have hq':ContDiffOn ℝ ∞ (fun z:P × ℝ=>q z.1) (O ×ˢ Set.univ):=
    hq.comp contDiffOn_fst (fun _ hz=>hz.1)
  have hi:=hq'.inv (fun z hz=>(hqpos z.1 hz.1).ne')
  exact hi.smul (((hc.add (((hV.sub hv).inner ℝ hm).div hq'
    (fun z hz=>(hqpos z.1 hz.1).ne'))).smul hV).sub hm)
end zaR
end SR
end
section
open MeasureTheory
namespace SR
namespace JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zyx (Y C X₀:E) (V:C(Period,E))
    (h K e:ℝ→ ℝ) (t:ℝ):ℝ:=
  let a:=fun s:ℝ=>inner ℝ (X₀ + V (s:Period)) (zeq Y C (h s,deriv K s))
  e t - (a t - ∫ s in 0..1,a s)
public def zyw (Y C X₀:E) (V:C(Period,E)) (q:ℝ)
    (h K e:ℝ→ ℝ) (t:ℝ):E:=
  zeq Y C (zbT.primitive h t,K t) +
    zbT.primitive (zls V q (zyx Y C X₀ V h K e)) t
end JP
end SR
end
section
open scoped ContDiff
universe u
namespace SR
namespace zaR
variable {P E:Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZHP {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} (p:P)
    (hr:average (r p)=0) (hq:0 < q p)
    (hcircle: ∀ t,inner ℝ (V p t) (V p t)=q p):
    fluctuation (fun t=>inner ℝ (V p t) (zhS V r q p t))=r p:=
  zDx (V p) (average (V p)) (r p).continuous hr hq.ne' hcircle _
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
lemma ZHM {V:P→ C(Period,E)}
    {r:P→ C(Period,ℝ)} {q:P→ ℝ} (p:P) (hq:0 < q p)
    (hcircle: ∀ t,inner ℝ (V p t) (V p t)=q p):
    average (zhS V r q p)=0:=
  zCA (V p).continuous rfl (r p).continuous (q p)
    (ziJ (V p) (r p) (q p))
    (zJ6 (r p) hq hcircle)
omit [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [CompleteSpace E] in
lemma ZHN (N:Submodule ℝ E)
    (V:P→ C(Period,E)) (r:P→ C(Period,ℝ)) (q:P→ ℝ) (p:P)
    (hmem: ∀ t,V p t∈ N) (hq:0 < q p)
    (hcircle: ∀ t,inner ℝ (V p t) (V p t)=q p) (t:Period):
    zhS V r q p t∈ N:=by
  apply N.smul_mem
  apply N.sub_mem
  · exact N.smul_mem _ (hmem t)
  · exact zUR N (V p) (r p) hmem hq hcircle
end zaR
end SR
end
section
open scoped ContDiff
namespace SR
namespace zeH
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zy5 {O:Set A} {Y C:A→ E} {a:A→ ℝ × ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O)
    (ha:ContDiffOn ℝ ∞ a O) (hD: ∀ p∈ O,gramDet (Y p) (C p)≠ 0):
    ContDiffOn ℝ ∞ (fun p=>zeq (Y p) (C p) (a p)) O:=by
  have hd:ContDiffOn ℝ ∞ (fun p=>gramDet (Y p) (C p)) O:=
    ((hY.inner ℝ hY).mul (hC.inner ℝ hC)).sub ((hY.inner ℝ hC).pow 2)
  change ContDiffOn ℝ ∞ (fun p=>
    ((inner ℝ (C p) (C p) * (a p).1 - inner ℝ (Y p) (C p) * (a p).2) /
      gramDet (Y p) (C p)) • Y p +
    ((inner ℝ (Y p) (Y p) * (a p).2 - inner ℝ (Y p) (C p) * (a p).1) /
      gramDet (Y p) (C p)) • C p) O
  exact ((((hC.inner ℝ hC).mul ha.fst).sub ((hY.inner ℝ hC).mul ha.snd)).div hd hD).smul hY |>.add
    (((((hY.inner ℝ hY).mul ha.snd).sub ((hY.inner ℝ hC).mul ha.fst)).div hd hD).smul hC)
lemma Zgq (O:Set A) (hO:IsOpen O) (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX₀:ContDiffOn ℝ ∞ X₀ O)
    (hdet: ∀ p∈ O,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p∈ O,∀ t,V p t∈ S p)
    (hV:ContDiffOn ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (q:A→ ℝ) (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (h K e:A→ C(Period,ℝ))
    (hhs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hKs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>K z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hes:ContDiffOn ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hmh: ∀ p∈ O,average (h p)=0) (hmK: ∀ p∈ O,average (K p)=0)
    (hme: ∀ p∈ O,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      (∀ p∈ O,average (U p)=0)∧
      (∀ p∈ O,∀ (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period)) (D p (t:Period)) t)∧
      (∀ p∈ O,∀ t,inner ℝ (C p) (U p t)=K p t∧inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p∈ O,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ p∈ O,∀ (t:ℝ),inner ℝ (Y p) (U p (t:Period))=
        zbT.primitive (fun s:ℝ=>h p (s:Period)) t)∧
      (∀ p∈ O,h p=0→ K p=0→ e p=0→ U p=0)∧
      (∀ p∈ O,∀ t:ℝ,U p (t:Period)=
        JP.zyw (Y p) (C p) (X₀ p) (V p) (q p)
          (fun s=>h p (s:Period)) (fun s=>K p (s:Period))
          (fun s=>e p (s:Period)) t):=by
  let H:A→ C(Period,ℝ):=zm9 h O hO hhs hmh
  let K':A→ C(Period,ℝ):=angleOn K O hO hKs
  have hHs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>H z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zFS h O hO hhs hmh
  have hK's:ContDiffOn ℝ ∞ (fun z:A × ℝ=>K' z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zRe K O hO hKs
  let T:A→ C(Period,E):=fun p=>
    ⟨fun t=>zeq (Y p) (C p) (H p t,K p t),
      (zeq (Y p) (C p)).continuous.comp ((H p).continuous.prodMk (K p).continuous)⟩
  let T':A→ C(Period,E):=fun p=>
    ⟨fun t=>zeq (Y p) (C p) (h p t,K' p t),
      (zeq (Y p) (C p)).continuous.comp ((h p).continuous.prodMk (K' p).continuous)⟩
  have hTs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>T z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zy5 (hY.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hC.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hHs.prodMk hKs) (fun z hz=>hdet z.1 hz.1)
  have hT's:ContDiffOn ℝ ∞ (fun z:A × ℝ=>T' z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zy5 (hY.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hC.comp contDiffOn_fst (fun _ hz=>hz.1))
      (hhs.prodMk hK's) (fun z hz=>hdet z.1 hz.1)
  have hTd (p:A) (hp:p∈ O) (t:ℝ):HasDerivAt (fun s:ℝ=>T p (s:Period)) (T' p (t:Period)) t:=
    (zeq (Y p) (C p)).hasFDerivAt.comp_hasDerivAt t
      ((zNJ h O hO hhs hmh hp t).prodMk (zCv K O hO hKs hp t))
  let X:A→ C(Period,E):=fun p=>ContinuousMap.const Period (X₀ p) + V p
  have hXs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>X z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    (hX₀.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV
  let a:A→ C(Period,ℝ):=fun p=>
    ⟨fun t=>inner ℝ (X p t) (T' p t),(X p).continuous.inner (T' p).continuous⟩
  have has:ContDiffOn ℝ ∞ (fun z:A × ℝ=>a z.1 (z.2:Period)) (O ×ˢ Set.univ):=hXs.inner ℝ hT's
  let r:A→ C(Period,ℝ):=fun p=>e p - (a p - ContinuousMap.const Period (average (a p)))
  have hrs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>r z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    hes.sub (has.sub ((zy1 hO has).comp contDiffOn_fst (fun _ hz=>hz.1)))
  have hr0 (p:A) (hp:p∈ O):average (r p)=0:=by
    change average (fun t=>e p t - fluctuation (a p) t)=0
    rw [znA (f:=e p) (g:=fluctuation (a p)) (e p).continuous
      ((a p).continuous.sub continuous_const),hme p hp,zCB (a p).continuous,sub_self]
  let W:A→ C(Period,E):=zUP V r q
  have hWs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>W z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zTS hO hV hrs hq hqpos hcircle
  have hW0 (p:A) (hp:p∈ O):average (W p)=0:=ZHM p (hqpos p hp) (hcircle p hp)
  let Z:A→ C(Period,E):=zm9 W O hO hWs hW0
  have hZs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>Z z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zFS W O hO hWs hW0
  have hWmem (p:A) (hp:p∈ O) (t:Period):W p t∈ S p:=
    ZHN (S p) V r q p (hVmem p hp) (hqpos p hp) (hcircle p hp) t
  have hZmem (p:A) (hp:p∈ O) (t:Period):Z p t∈ S p:=by
    refine Quotient.inductionOn' t ?_
    intro x
    rw [zog W O hO hWs hW0 hp]
    exact zbT.zFW (S p)
      ((W p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s=>hWmem p hp (s:Period)) x
  let U:A→ C(Period,E):=fun p=>T p + Z p
  let D:A→ C(Period,E):=fun p=>T' p + W p
  have hU0 (p:A) (hp:p∈ O):average (U p)=0:=by
    change average (fun t=>T p t + Z p t)=0
    rw [zlM (f:=T p) (g:=Z p) (T p).continuous (Z p).continuous]
    have ht0:=zRy (Y p) (C p) (H p).continuous (K p).continuous
      (zFR h O hO hhs hmh hp) (hmK p hp)
    change average (T p)=0 at ht0
    rw [ht0,zero_add]
    exact zFR W O hO hWs hW0 hp
  refine ⟨U,D,hTs.add hZs,hT's.add hWs,hU0,?_,?_,?_,?_,?_,?_⟩
  · intro p hp t
    exact (hTd p hp t).add (zNJ W O hO hWs hW0 hp t)
  · intro p hp t
    have hy:=hPY p hp (W p t) (hWmem p hp t)
    have hc:=hPC p hp (Z p t) (hZmem p hp t)
    change inner ℝ (C p) (T p t + Z p t)=_∧inner ℝ (Y p) (T' p t + W p t)=_
    rw [inner_add_right,hc,add_zero,inner_add_right,hy,add_zero]
    exact ⟨(zxT (Y p) (C p) (hdet p hp) _).2,
      (zxT (Y p) (C p) (hdet p hp) _).1⟩
  · intro p hp
    have hs:=ZHP p (hr0 p hp) (hqpos p hp) (hcircle p hp)
    have heq:(fun t=>inner ℝ (X₀ p + V p t) (D p t))=
        (fun t=>a p t + inner ℝ (V p t) (W p t)):=by
      funext t
      change inner ℝ (X₀ p + V p t) (T' p t + W p t)=
        inner ℝ (X₀ p + V p t) (T' p t) + inner ℝ (V p t) (W p t)
      simp only [inner_add_right,inner_add_left,hPX p hp _ (hWmem p hp t),zero_add]
    rw [heq]
    change (fun t=>a p t + inner ℝ (V p t) (W p t) -
      average (fun s=>a p s + inner ℝ (V p s) (W p s)))=e p
    rw [zlM (a p).continuous ((V p).continuous.inner (W p).continuous)]
    funext t
    have ht:=congrFun hs t
    change inner ℝ (V p t) (W p t) - average (fun s=>inner ℝ (V p s) (W p s))=
      e p t - (a p t - average (a p)) at ht
    linarith
  · intro p hp t
    change inner ℝ (Y p) (T p (t:Period) + Z p (t:Period))=_
    rw [inner_add_right,hPY p hp _ (hZmem p hp (t:Period)),add_zero]
    exact (zxT (Y p) (C p) (hdet p hp) (H p (t:Period),K p (t:Period))).1.trans
      (zog h O hO hhs hmh hp t)
  · intro p hp hh hK he
    have hHp:H p=0:=zFT h O hO hhs hmh hp hh
    have hK'p:K' p=0:=Zkt K O hO hKs hp hK
    have hTp:T p=0:=by
      ext t
      change zeq (Y p) (C p) (H p t,K p t)=0
      rw [hHp,hK]
      exact (zeq (Y p) (C p)).map_zero
    have hT'p:T' p=0:=by
      ext t
      change zeq (Y p) (C p) (h p t,K' p t)=0
      rw [hh,hK'p]
      exact (zeq (Y p) (C p)).map_zero
    have hap:a p=0:=by
      ext t
      change inner ℝ (X p t) (T' p t)=0
      rw [hT'p]
      exact inner_zero_right _
    have hrp:r p=0:=by
      ext t
      change e p t - (a p t - average (a p))=0
      rw [he,hap]
      change (0:ℝ) - (0 - average (fun _=>(0:ℝ)))=0
      rw [average_const,sub_self,sub_self]
    have hWp:W p=0:=by
      ext t
      exact zM0 (fun s=>congrArg (fun f:C(Period,ℝ)=>f s) hrp) t
    have hZp:Z p=0:=zFT W O hO hWs hW0 hp hWp
    change T p + Z p=0
    rw [hTp,hZp,add_zero]
  · intro p hp t
    have hk (s:ℝ):K' p (s:Period)=deriv (fun u:ℝ=>K p (u:Period)) s:=
      (zCv K O hO hKs hp s).deriv.symm
    have hr (s:ℝ):r p (s:Period)=
        JP.zyx (Y p) (C p) (X₀ p) (V p)
          (fun u=>h p (u:Period)) (fun u=>K p (u:Period))
          (fun u=>e p (u:Period)) s:=by
      have havg:average (a p)= ∫ u in 0..1,a p (u:Period):=
        (zbT.zfJ (a p)).symm
      change e p (s:Period) - (a p (s:Period) - average (a p))=_
      rw [havg]
      change e p (s:Period) -
        (inner ℝ (X₀ p + V p (s:Period))
          (zeq (Y p) (C p) (h p (s:Period),K' p (s:Period))) -
          ∫ u in 0..1,inner ℝ (X₀ p + V p (u:Period))
            (zeq (Y p) (C p) (h p (u:Period),K' p (u:Period))))=_
      simp only [JP.zyx,hk]
    change T p (t:Period) + Z p (t:Period)=_
    rw [zog W O hO hWs hW0 hp]
    change zeq (Y p) (C p) (H p (t:Period),K p (t:Period)) + _=_
    rw [zog h O hO hhs hmh hp]
    unfold JP.zyw
    congr 1
    congr 1
    funext s
    change zhS V r q p (s:Period)=_
    rw [← ZdY V q r p s]
    congr 1
    exact funext hr
end zeH
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace zeH
open zaR zeT
open zha (ziT)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zVQ {O:Set A} (hO:IsOpen O) {Y U:A→ E}
    {H:A→ ℝ} {p v:A} (hp:p∈ O) {C:E} {j:ℝ}
    (hY:DifferentiableAt ℝ Y p) (hU:DifferentiableAt ℝ U p)
    (hH:DifferentiableAt ℝ H p) (he: ∀ q∈ O,inner ℝ (Y q) (U q)=H q)
    (hC:fderiv ℝ Y p v=C)
    (hK:inner ℝ C (U p)=fderiv ℝ H p v - j):
    inner ℝ (Y p) (fderiv ℝ U p v)=j:=by
  have hd:=hY.hasFDerivAt.inner ℝ hU.hasFDerivAt
  have hid:(fun q=>inner ℝ (Y q) (U q))=ᶠ[𝓝 p] H:=by
    filter_upwards [hO.mem_nhds hp] with q hq
    exact he q hq
  have hv:=congrArg (fun L:A→L[ℝ] ℝ=>L v)
    ((hd.congr_of_eventuallyEq hid.symm).unique hH.hasFDerivAt)
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.prod_apply,
    fderivInnerCLM_apply] at hv
  rw [hC] at hv
  linarith
public def zzM (v:A) (Y C X₀:A→ E) (V:A→ C(Period,E))
    (q:A→ ℝ) (h j e:A→ C(Period,ℝ)) (z:A × ℝ):E:=
  JP.zyw (Y z.1) (C z.1) (X₀ z.1) (V z.1) (q z.1)
    (fun t=>h z.1 (t:Period))
    (fun t=>fderiv ℝ (fun p=>zbT.primitive
      (fun s:ℝ=>h p (s:Period)) t) z.1 v - j z.1 (t:Period))
    (fun t=>e z.1 (t:Period)) z.2
lemma Zgp (O:Set A) (hO:IsOpen O) (v:A) (S:A→ Submodule ℝ E) (Y C X₀:A→ E)
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX₀:ContDiffOn ℝ ∞ X₀ O)
    (hYC: ∀ p∈ O,fderiv ℝ Y p v=C p)
    (hdet: ∀ p∈ O,gramDet (Y p) (C p)≠ 0)
    (hPY: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (Y p) w=0)
    (hPC: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (C p) w=0)
    (hPX: ∀ p∈ O,∀ w,w∈ S p→ inner ℝ (X₀ p) w=0)
    (V:A→ C(Period,E)) (hVmem: ∀ p∈ O,∀ t,V p t∈ S p)
    (hV:ContDiffOn ℝ ∞ (fun z:A × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (q:A→ ℝ) (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ p∈ O,0 < q p)
    (hcircle: ∀ p∈ O,∀ t,inner ℝ (V p t) (V p t)=q p)
    (h j e:A→ C(Period,ℝ))
    (hhs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>h z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hjs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>j z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hes:ContDiffOn ℝ ∞ (fun z:A × ℝ=>e z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hmh: ∀ p∈ O,average (h p)=0) (hmj: ∀ p∈ O,average (j p)=0)
    (hme: ∀ p∈ O,average (e p)=0):
    ∃ U D:A→ C(Period,E),
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>U z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      ContDiffOn ℝ ∞ (fun z:A × ℝ=>D z.1 (z.2:Period)) (O ×ˢ Set.univ)∧
      (∀ p∈ O,average (U p)=0)∧
      (∀ p∈ O,∀ (t:ℝ),HasDerivAt (fun s:ℝ=>U p (s:Period))
        (D p (t:Period)) t)∧
      (∀ p∈ O,∀ t,inner ℝ (Y p) (D p t)=h p t)∧
      (∀ p∈ O,∀ (t:ℝ),inner ℝ (Y p)
        (ziT (fun z:A × ℝ=>U z.1 (z.2:Period)) v (p,t))=j p (t:Period))∧
      (∀ p∈ O,fluctuation (fun t=>inner ℝ (X₀ p + V p t) (D p t))=e p)∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,h p=0)→
        (∀ p∈ Z,j p=0)→ (∀ p∈ Z,e p=0)→ ∀ p∈ Z,U p=0)∧
      (∀ p∈ O,∀ t:ℝ,U p (t:Period)=zzM v Y C X₀ V q h j e (p,t)):=by
  let H:=zm9 h O hO hhs hmh
  have hHs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>H z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    zFS h O hO hhs hmh
  have hH0: ∀ p∈ O,average (H p)=0:=fun p hp=>zFR h O hO hhs hmh hp
  let Hᵥ:=slowOn H O hO hHs v
  have hHᵥs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>Hᵥ z.1 (z.2:Period)) (O ×ˢ Set.univ):=
    ZfU H O hO hHs v
  let K:A→ C(Period,ℝ):=fun p=>Hᵥ p - j p
  have hKs:ContDiffOn ℝ ∞ (fun z:A × ℝ=>K z.1 (z.2:Period)) (O ×ˢ Set.univ):=hHᵥs.sub hjs
  have hK0 (p:A) (hp:p∈ O):average (K p)=0:=by
    have hv0:average (Hᵥ p)=0:=ZfT H O hO hHs hH0 v hp
    change average (fun t=>Hᵥ p t - j p t)=0
    rw [znA (f:=Hᵥ p) (g:=j p) (Hᵥ p).continuous (j p).continuous,
      hv0,hmj p hp,sub_self]
  obtain ⟨U,D,hUs,hDs,hU0,hUd,hpair,hfluc,hUH,hzero,hformula⟩:=
    Zgq O hO S Y C X₀ hY hC hX₀ hdet hPY hPC hPX V hVmem hV
      q hq hqpos hcircle h K e hhs hKs hes hmh hK0 hme
  refine ⟨U,D,hUs,hDs,hU0,hUd,fun p hp t=>(hpair p hp t).2,?_,hfluc,?_,?_⟩
  · intro p hp t
    have hUt:ContDiffAt ℝ ∞ (fun q=>U q (t:Period)) p:=
      (hUs.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have hHt:ContDiffAt ℝ ∞ (fun q=>H q (t:Period)) p:=
      (hHs.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt
    have he: ∀ q∈ O,inner ℝ (Y q) (U q (t:Period))=H q (t:Period):=by
      intro q hq
      exact (hUH q hq t).trans (zog h O hO hhs hmh hq t).symm
    have hK:inner ℝ (C p) (U p (t:Period))=
        fderiv ℝ (fun q=>H q (t:Period)) p v - j p (t:Period):=by
      rw [zeT.ziL hO hHs hp]
      have hk:=(hpair p hp (t:Period)).1
      change inner ℝ (C p) (U p (t:Period))=Hᵥ p (t:Period) - j p (t:Period) at hk
      rw [zBD H O hO hHs v hp] at hk
      exact hk
    have hd:=zVQ hO hp
      ((hY.contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp))
      (hUt.differentiableAt (by simp)) (hHt.differentiableAt (by simp)) he (hYC p hp) hK
    rwa [zeT.ziL hO hUs hp] at hd
  · intro Z hZ hZO hhZ hjZ heZ p hp
    have hHZ: ∀ q∈ Z,H q=0:=
      fun q hq=>zFT h O hO hhs hmh (hZO hq) (hhZ q hq)
    have hHvp:Hᵥ p=0:=ZfV H O hO hHs hZ hHZ v (hZO hp) hp
    have hKp:K p=0:=by
      change Hᵥ p - j p=0
      rw [hHvp,hjZ p hp,sub_self]
    exact hzero p (hZO hp) (hhZ p hp) hKp (heZ p hp)
  · intro p hp t
    have hK:(fun s:ℝ=>K p (s:Period))=fun s:ℝ=>
        fderiv ℝ (fun q=>zbT.primitive (fun u:ℝ=>h q (u:Period)) s)
          p v - j p (s:Period):=by
      funext s
      change Hᵥ p (s:Period) - j p (s:Period)=_
      rw [zBD H O hO hHs v hp,← ziL hO hHs hp]
      have heq:(fun q=>H q (s:Period))=ᶠ[𝓝 p]
          (fun q=>zbT.primitive (fun u:ℝ=>h q (u:Period)) s):=by
        filter_upwards [hO.mem_nhds hp] with q hq
        exact zog h O hO hhs hmh hq s
      rw [heq.fderiv_eq]
    rw [hformula p hp t,hK]
    rfl
end zeH
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbm
open zaR zeT
variable {A:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable (O:TopologicalSpace.Opens A) (E:Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public instance:AddCommGroup (Family O E):=inferInstanceAs (AddCommGroup ↥(zu9 O E))
public instance:Module ℝ (Family O E):=inferInstanceAs (Module ℝ ↥(zu9 O E))
variable {O E}
namespace Family
lemma ext {F G:Family O E} (h: ∀ p∈ O,∀ t,F.val p t=G.val p t):F=G:=by
  apply Subtype.ext
  funext p
  by_cases hp:p∈ O
  · exact ContinuousMap.ext (h p hp)
  · exact (F.outside hp).trans (G.outside hp).symm
variable [FiniteDimensional ℝ A] [CompleteSpace E]
lemma Zdl (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0):
    (F.primitive hm).angle=F:=by
  apply ext; intro p hp t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd:=(F.primitive hm).zji hp x
  have he:(fun s:ℝ=>(F.primitive hm).val p (s:Period))=
      fun s:ℝ=>zm9 F.val O O.isOpen F.smooth hm p (s:Period):=by
    funext s
    exact zj2 _ _ hp _
  rw [he] at hd
  exact hd.unique (zNJ _ _ _ _ _ hp x)
lemma zuS (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0)
    {p:A} (hp:p∈ O):average ((F.primitive hm).val p)=0:=by
  have he:(F.primitive hm).val p=zm9 F.val O O.isOpen F.smooth hm p:=by
    ext t
    exact zj2 _ _ hp t
  rw [he]
  exact zFR _ _ _ _ _ hp
end Family
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbm
namespace Family
open zaR zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O:TopologicalSpace.Opens A}
lemma zlX (U:Family O E) (ℓ:A→L[ℝ] ℝ) (z:ℝ):
    ContDiffOn ℝ ∞ (U.zbc ℓ z) O:=
  U.smooth.comp (contDiffOn_id.prodMk (ℓ.contDiff.div_const z).contDiffOn)
    (fun _ hp=>⟨hp,Set.mem_univ _⟩)
lemma zEb (U:Family O E) (ℓ:A→L[ℝ] ℝ) (z:ℝ)
    {p:A} (hp:p∈ O) (v:A):
    fderiv ℝ (U.zbc ℓ z) p v=
      (U.slow v).val p ((ℓ p / z:ℝ):Period) +
        (ℓ v / z) • U.angle.val p ((ℓ p / z:ℝ):Period):=by
  let T:A→L[ℝ] A × ℝ:=(ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT (p:A):T p=(p,ℓ p / z):=by simp [T,div_eq_mul_inv,mul_comm]
  have hEq:U.zbc ℓ z=
      (fun w:A × ℝ=>U.val w.1 (w.2:Period)) ∘ T:=by
    funext p
    simp only [Function.comp_apply,hT,zbc]
  have hd:DifferentiableAt ℝ (fun w:A × ℝ=>U.val w.1 (w.2:Period)) (T p):=by
    rw [hT]
    exact (U.smooth.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds
      ⟨hp,Set.mem_univ _⟩)).differentiableAt (by simp)
  rw [hEq,fderiv_comp p hd T.differentiableAt]
  simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,hT]
  change fderiv ℝ (fun w:A × ℝ=>U.val w.1 (w.2:Period)) (p,ℓ p / z) (v,ℓ v / z)=_
  have hv:(v,ℓ v / z)=(v,0) + (ℓ v / z) • ((0:A),(1:ℝ)):=by simp
  rw [hv,map_add,map_smul,zmj _ _ hp,ztp _ hp]
  rfl
end Family
end zbm
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O:TopologicalSpace.Opens A}
lemma zK5 {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiffOn ℝ ∞ (zbp F U ℓ L z) O:=
  hF.add (ContDiffOn.sum fun i _=>contDiffOn_const.smul ((U i).zlX ℓ z))
lemma zK4 {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {p:A} (hp:p∈ O) (v:A):
    fderiv ℝ (zbp F U ℓ L z) p v=fderiv ℝ F p v +
      ∑ i∈ Finset.range L,z ^ (i + 1) •
        (((U i).slow v).val p ((ℓ p / z:ℝ):Period) +
          (ℓ v / z) • (U i).angle.val p ((ℓ p / z:ℝ):Period)):=by
  have hd (i:ℕ):DifferentiableAt ℝ ((U i).zbc ℓ z) p:=
    (((U i).zlX ℓ z).contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)
  have hterm (i:ℕ):DifferentiableAt ℝ
      (fun q=>z ^ (i + 1) • (U i).zbc ℓ z q) p:=(hd i).const_smul _
  have hsum:DifferentiableAt ℝ
      (fun q=> ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z q) p:=
    DifferentiableAt.fun_sum (fun i _=>hterm i)
  unfold zbp
  rw [fderiv_fun_add ((hF.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp)) hsum]
  rw [fderiv_fun_sum (fun i _=>hterm i)]
  simp only [add_apply,sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [fderiv_fun_const_smul (hd i),smul_apply,
    Family.zEb _ _ _ hp]
end zbm
end SR
end
section
namespace SR
namespace zbm
namespace Family
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {O:TopologicalSpace.Opens A} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma inner_add_right (F G H:Family O E):F.inner (G + H)=F.inner G + F.inner H:=by
  apply ext; intro p hp t
  simp only [inner_apply,add_apply,_root_.inner_add_right]
lemma Zkw (F:Family O E) {p:A} (hp:p∈ O) (hz:F.val p=0):
    F.angle.val p=0:=by
  ext t
  refine Quotient.inductionOn' t ?_
  intro x
  have hd:=F.zji hp x
  rw [hz] at hd
  exact hd.unique (hasDerivAt_const x 0)
lemma zxO (F:Family O E) {Z:Set A} (hZ:IsOpen Z)
    (hz: ∀ p∈ Z,F.val p=0) (v:A) {p:A} (hp:p∈ O) (hpZ:p∈ Z):
    (F.slow v).val p=0:=by
  have he:(F.slow v).val p=slowOn F.val O O.isOpen F.smooth v p:=by
    ext t
    exact zj2 _ _ hp _
  rw [he]
  exact ZfV _ _ _ _ hZ hz v hp hpZ
variable [FiniteDimensional ℝ A] [CompleteSpace E]
lemma ZLS (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0)
    {p:A} (hp:p∈ O) (hz:F.val p=0):(F.primitive hm).val p=0:=by
  have he:(F.primitive hm).val p=zm9 F.val O O.isOpen F.smooth hm p:=by
    ext t
    exact zj2 _ _ hp _
  rw [he]
  exact zFT _ _ _ _ _ hp hz
lemma ZLN (F:Family O E) (hm: ∀ p∈ O,average (F.val p)=0)
    [FiniteDimensional ℝ E] (S:A→ Submodule ℝ E)
    (hS: ∀ p∈ O,∀ t,F.val p t∈ S p) {p:A} (hp:p∈ O) (t:Period):
    (F.primitive hm).val p t∈ S p:=by
  rw [primitive,zj2 _ _ hp]
  refine Quotient.inductionOn' t ?_
  intro x
  rw [zog _ _ _ _ _ hp]
  exact zbT.zFW (S p)
    ((F.val p).continuous.comp (AddCircle.continuous_mk' 1)) (fun s=>hS p hp (s:Period)) x
end Family
end zbm
end SR
namespace SR
namespace zbm
namespace Family
open zaR
variable {A:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {O:TopologicalSpace.Opens A}
lemma zzH (F:Family O ℝ) (p:A):average (F.fluct.val p)=0:=by
  change average (fun t=>F.fluct.val p t)=0
  simp only [zoV]
  exact zeH.zCB (F.val p).continuous
lemma zMg (F G:Family O ℝ):(F + G).mean=F.mean + G.mean:=by
  apply ext; intro p hp t
  simp only [zus,add_apply]
  exact zlM (F.val p).continuous (G.val p).continuous
lemma zMj (c:ℝ) (F:Family O ℝ):(c • F).mean=c • F.mean:=by
  apply ext; intro p hp t
  simp only [zus,smul_apply]
  exact zpH c (F.val p)
lemma zt4 (F G:Family O ℝ):(F + G).fluct=F.fluct + G.fluct:=by
  simp only [fluct,zMg]
  abel
lemma zqc (c:ℝ) (F:Family O ℝ):(c • F).fluct=c • F.fluct:=by
  simp only [fluct,zMj,smul_sub]
lemma zzG (F:Family O ℝ):F.fluct.fluct=F.fluct:=by
  have hm:F.fluct.mean=0:=by
    apply ext; intro p hp t
    simpa only [zus,zero_apply] using F.zzH p
  rw [fluct,hm,sub_zero]
lemma zXw (F:Family O ℝ) {p:A} (hz:F.val p=0):F.fluct.val p=0:=by
  ext t
  simp only [zoV,fluctuation,hz]
  change (0:ℝ) - average (fun _=>(0:ℝ))=0
  rw [average_const,sub_self]
end Family
end zbm
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace zbm
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
public def transverse:Family O E:=Family.constant g.Y g.smoothY
end Geometry
end zbm
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbm
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
public def zgd (dx:A) (U:ℕ→ Family O E) (i:ℕ):Family O E:=
  (U (i - 1)).slow dx + (U i).angle
public def zeG (dy:A) (U:ℕ→ Family O E) (i:ℕ):Family O E:=
  (U (i - 1)).slow dy
public def zjI (dx:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  ∑ i∈ Finset.Ico 1 r,(zgd dx U i).inner (zgd dx U (r - i))
public def zkl (dx dy:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  ∑ i∈ Finset.Ico 1 r,(zgd dx U i).inner (zeG dy U (r - i))
public def zhW (dy:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  ∑ i∈ Finset.Ico 1 r,(zeG dy U i).inner (zeG dy U (r - i))
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
public def zfB (dx:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  (2:ℝ) • g.longitudinal.inner (zgd dx U r) + zjI dx U r
public def zfs (dx:A) (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  g.longitudinal.inner (zeG dy U r) +
  g.transverse.inner (zgd dx U r) + zkl dx dy U r
public def zdT (U:ℕ→ Family O E) (r:ℕ):Family O ℝ:=
  (2:ℝ) • g.transverse.inner (zeG dy U r) + zhW dy U r
end Geometry
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zCe {dx:A} {U W:ℕ→ Family O E} {i:ℕ}
    (h₁:U (i - 1)=W (i - 1)) (h₂:U i=W i):
    zgd dx U i=zgd dx W i:=by
  simp only [zgd,h₁,h₂]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zvz {dy:A} {U W:ℕ→ Family O E} {i:ℕ}
    (h:U (i - 1)=W (i - 1)):zeG dy U i=zeG dy W i:=by
  simp only [zeG,h]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQC {dx:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i < r,U i=W i):zjI dx U r=zjI dx W r:=by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  rw [zCe (h _ (by omega)) (h _ hir),
    zCe (h _ (by omega)) (h _ (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQD {dx dy:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i < r,U i=W i):zkl dx dy U r=zkl dx dy W r:=by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  rw [zCe (h _ (by omega)) (h _ hir),
    zvz (h _ (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQH {dy:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i < r - 1,U i=W i):zhW dy U r=zhW dy W r:=by
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  rw [zvz (h _ (by omega)),zvz (h _ (by omega))]
end zbm
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbm
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
variable {Z:Set A} (hO:IsOpen Z) (hZO:Z ⊆ O) (U:ℕ→ Family O E)
  (hU: ∀ i p,p∈ Z→ (U i).val p=0)
include hO hU hZO
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjm (dx:A) (i:ℕ) {p:A} (hp:p∈ Z):
    (zgd dx U i).val p=0:=by
  have hs:=(U (i - 1)).zxO hO (hU (i - 1)) dx (hZO hp) hp
  have ha:=(U i).Zkw (hZO hp) (hU i p hp)
  ext t
  change ((U (i - 1)).slow dx).val p t + (U i).angle.val p t=0
  rw [hs,ha]
  simp only [ContinuousMap.zero_apply,add_zero]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQE (dy:A) (i:ℕ) {p:A} (hp:p∈ Z):
    (zeG dy U i).val p=0:=
  (U (i - 1)).zxO hO (hU (i - 1)) dy (hZO hp) hp
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjo (dx:A) (r:ℕ) {p:A} (hp:p∈ Z):
    (zjI dx U r).val p=0:=by
  ext t
  simp only [zjI,Family.sum_apply,Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Zjm hO hZO U hU dx i hp]
  exact inner_zero_left _
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjq (dx dy:A) (r:ℕ) {p:A} (hp:p∈ Z):
    (zkl dx dy U r).val p=0:=by
  ext t
  simp only [zkl,Family.sum_apply,Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [Zjm hO hZO U hU dx i hp]
  exact inner_zero_left _
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjr (dy:A) (r:ℕ) {p:A} (hp:p∈ Z):
    (zhW dy U r).val p=0:=by
  ext t
  simp only [zhW,Family.sum_apply,Family.inner_apply]
  apply Finset.sum_eq_zero
  intro i hi
  rw [zQE hO hZO U hU dy i hp]
  exact inner_zero_left _
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbm
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
omit [FiniteDimensional ℝ E] in
lemma zYL {p:A} (hp:p∈ O):average (g.initial.val p)=0:=
  Family.zuS _ _ hp
omit [FiniteDimensional ℝ E] in
lemma zYF:g.initial.angle=g.V - g.V.zte:=
  Family.Zdl _ _
lemma zYM {p:A} (hp:p∈ O) (t:Period):g.initial.val p t∈ g.plane p:=by
  apply Family.ZLN _ _ _ _ hp
  intro q hq s
  simp only [Family.sub_apply,Family.zvp]
  exact (g.plane q).sub_mem (g.V_mem q hq s)
    (zCD (g.plane q) (g.V.val q).continuous (g.V_mem q hq))
lemma zYN {p:A} (hp:p∈ O) (t:Period):
    inner ℝ (g.Y p) (g.initial.val p t)=0∧
      inner ℝ (g.C p) (g.initial.val p t)=0:=
  ⟨g.perpY p hp _ (g.zYM hp t),g.perpC p hp _ (g.zYM hp t)⟩
lemma zYQ:g.transverse.inner (g.initial.slow v)=0:=by
  apply Family.ext; intro p hp t
  refine Quotient.inductionOn' t ?_
  intro x
  simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,
    Family.zmj _ _ hp,Family.zero_apply]
  have hUt:ContDiffAt ℝ ∞ (fun q=>g.initial.val q (x:Period)) p:=
    (g.initial.smooth.contDiffAt ((O.isOpen.prod isOpen_univ).mem_nhds
      ⟨hp,Set.mem_univ x⟩)).comp p (contDiff_id.prodMk contDiff_const).contDiffAt
  have hd:=zeH.zVQ O.isOpen hp
    ((g.smoothY.contDiffAt (O.isOpen.mem_nhds hp)).differentiableAt (by simp))
    (hUt.differentiableAt (by simp)) (differentiableAt_const (c:=(0:ℝ)))
    (fun q hq=>(g.zYN hq (x:Period)).1) (g.derivativeY p hp)
    (show inner ℝ (g.C p) (g.initial.val p (x:Period))=
        fderiv ℝ (fun _:A=>(0:ℝ)) p v - 0 by
      simpa using (g.zYN hp (x:Period)).2)
  rwa [ziL O.isOpen g.initial.smooth hp] at hd
end Geometry
end zbm
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjn {dx:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i≤ r,U i=W i):g.zfB dx U r=g.zfB dx W r:=by
  unfold zfB
  rw [zCe (h _ (by omega)) (h _ le_rfl),
    zQC (fun i hi=>h i (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zjp {dx:A} {U W:ℕ→ Family O E} {r:ℕ}
    (h: ∀ i≤ r,U i=W i):g.zfs dx U r=g.zfs dx W r:=by
  unfold zfs
  rw [zCe (h _ (by omega)) (h _ le_rfl),
    zvz (h _ (by omega)),zQD (fun i hi=>h i (by omega))]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zHT {U W:ℕ→ Family O E} {r:ℕ}
    (hr:0 < r) (h: ∀ i < r,U i=W i):g.zdT U r=g.zdT W r:=by
  unfold zdT
  rw [zvz (h _ (by omega)),zQH (fun i hi=>h i (by omega))]
end Geometry
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbz
open zaR zha
variable (A E:Type) [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public instance:AddCommGroup (Family A E):=
  inferInstanceAs (AddCommGroup ↥(zu9 A E))
public instance:Module ℝ (Family A E):=
  inferInstanceAs (Module ℝ ↥(zu9 A E))
variable {A E}
namespace Family
lemma ext {F G:Family A E} (h: ∀ p t,F.val p t=G.val p t):F=G:=by
  apply Subtype.ext
  funext p
  exact ContinuousMap.ext (h p)
end Family
namespace Family
variable [FiniteDimensional ℝ A]
lemma zzH (F:Family A ℝ) (p:A):average (F.fluct.val p)=0:=
  zeH.zCB (F.val p).continuous
lemma zMg (F G:Family A ℝ):(F + G).mean=F.mean + G.mean:=by
  apply ext; intro p t
  exact zlM (F.val p).continuous (G.val p).continuous
lemma zMj (c:ℝ) (F:Family A ℝ):(c • F).mean=c • F.mean:=by
  apply ext; intro p t
  exact zpH c (F.val p)
lemma zt4 (F G:Family A ℝ):(F + G).fluct=F.fluct + G.fluct:=by
  simp only [fluct,zMg]
  abel
lemma zqc (c:ℝ) (F:Family A ℝ):(c • F).fluct=c • F.fluct:=by
  simp only [fluct,zMj,smul_sub]
lemma zzG (F:Family A ℝ):F.fluct.fluct=F.fluct:=by
  have hm:F.fluct.mean=0:=by
    apply ext; intro p t
    exact F.zzH p
  rw [fluct,hm,sub_zero]
end Family
end zbz
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zoT {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family O E) {K:Set A} (hK:IsClosed K) (hKO:K ⊆ O)
    (hz: ∀ i p,p∈ O→ p ∉ K→ (U i).val p=0)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiff ℝ ∞ (zbp F U ℓ L z):=by
  apply hF.add
  apply ContDiff.sum
  intro i _
  exact contDiff_const.smul (((U i).zGL hK hKO (hz i)).comp
    (contDiff_id.prodMk (ℓ.contDiff.div_const z)))
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zax
lemma zH3:ContDiff ℝ ∞ (fun z:ℝ × ℝ=>angle z.1 z.2):=
  zIh.comp (contDiff_fst.prodMk zzX)
end zax
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zaR
open zbm zeT
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
lemma Zvh {J:LowJet} (hJ:J∈ O):
    average (l.ziK J)=zaE.toEuclidean (normal J):=by
  rw [average,← zbT.zfJ]
  simp only [l.zrX hJ]
  have hi:IntervalIntegrable (fun t=>l.velocity (J,t)) MeasureTheory.volume 0 1:=
    (zjb O.isOpen l.smoothVelocity hJ).continuous.intervalIntegrable 0 1
  exact (zaE.toEuclidean.toContinuousLinearMap.intervalIntegral_comp_comm hi).trans
    (congrArg zaE.toEuclidean (l.mean J hJ))
end Loop
end SV
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbz
open zaR zha
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Family
public def zbc (U:Family A E) (ℓ:A→L[ℝ] ℝ) (z:ℝ) (p:A):E:=
  U.val p ((ℓ p / z:ℝ):Period)
lemma zlX (U:Family A E) (ℓ:A→L[ℝ] ℝ) (z:ℝ):
    ContDiff ℝ ∞ (U.zbc ℓ z):=
  U.smooth.comp (contDiff_id.prodMk (ℓ.contDiff.div_const z))
lemma zEb (U:Family A E) (ℓ:A→L[ℝ] ℝ) (z:ℝ) (p v:A):
    fderiv ℝ (U.zbc ℓ z) p v=
      (U.slow v).val p ((ℓ p / z:ℝ):Period) +
        (ℓ v / z) • U.angle.val p ((ℓ p / z:ℝ):Period):=by
  let T:A→L[ℝ] A × ℝ:=(ContinuousLinearMap.id ℝ A).prod (z⁻¹ • ℓ)
  have hT (p:A):T p=(p,ℓ p / z):=by
    simp [T,div_eq_mul_inv,mul_comm]
  have hEq:U.zbc ℓ z=
      (fun w:A × ℝ=>U.val w.1 (w.2:Period)) ∘ T:=by
    funext p
    simp only [Function.comp_apply,hT,zbc]
  rw [hEq,fderiv_comp p (U.smooth.differentiable (by simp) (T p)) T.differentiableAt]
  simp only [ContinuousLinearMap.fderiv,ContinuousLinearMap.comp_apply,hT]
  change fderiv ℝ (fun w:A × ℝ=>U.val w.1 (w.2:Period)) (p,ℓ p / z) (v,ℓ v / z)=_
  have hv:(v,ℓ v / z)=(v,0) + (ℓ v / z) • ((0:A),(1:ℝ)):=by
    simp
  rw [hv,map_add,map_smul]
  rfl
end Family
end zbz
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zbp (F:A→ E) (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p:A):E:=
  F p + ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z p
lemma zK5 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiff ℝ ∞ (zbp F U ℓ L z):=
  hF.add (ContDiff.sum fun i _=>contDiff_const.smul ((U i).zlX ℓ z))
end zbz
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zbz
open zaR WE
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zcl (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p:A):E:=
  ∑ i∈ Finset.range L,z^i • (U i).zbc ℓ z p
lemma zAN (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ):ContDiff ℝ ∞ (zcl U ℓ L z):=
  ContDiff.sum fun i _=>contDiff_const.smul ((U i).zlX ℓ z)
lemma zNk (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (L:ℕ) (z:ℝ) (p v:A):
    fderiv ℝ (zcl U ℓ L z) p v=
      zcl (fun i=>(U i).slow v) ℓ L z p +
        (ℓ v/z) • zcl (fun i=>(U i).angle) ℓ L z p:=by
  have hd (i:ℕ):=((U i).zlX ℓ z).differentiable (by simp) p
  change (fderiv ℝ (fun q:A=> ∑ i∈ Finset.range L,
    z^i • (U i).zbc ℓ z q) p) v=_
  rw [fderiv_fun_sum (A:=fun i (q:A)=>z^i • (U i).zbc ℓ z q)
    (u:=Finset.range L) (fun i _=>(hd i).const_smul (z^i))]
  have hterm (i:ℕ):
      fderiv ℝ (fun q:A=>z^i • (U i).zbc ℓ z q) p v=
        z^i • (((U i).slow v).zbc ℓ z p+
          (ℓ v/z) • (U i).angle.zbc ℓ z p):=by
    rw [fderiv_fun_const_smul (f:=(U i).zbc ℓ z) (hd i) (z^i),
      smul_apply,Family.zEb]
    simp only [Family.zbc]
  simp only [sum_apply,hterm,smul_add,Finset.sum_add_distrib]
  congr 1
  rw [zcl,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change z^i • ((ℓ v/z) • (U i).angle.zbc ℓ z p)=
    (ℓ v/z) • (z^i • (U i).angle.zbc ℓ z p)
  exact smul_comm _ _ _
lemma Zxz (F:A→ E) (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    zbp F U ℓ L z=fun p=>F p+z • zcl U ℓ L z p:=by
  funext p
  simp only [zbp,zcl,Finset.smul_sum,pow_succ,smul_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
lemma zwv {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ)
    {z:ℝ} (hz:z≠ 0) (v:A):
    zaM (zbp F U ℓ L z) v=fun p=>
      zaM F v p + z • zcl (fun i=>(U i).slow v) ℓ L z p +
        ℓ v • zcl (fun i=>(U i).angle) ℓ L z p:=by
  funext p
  have hS:=(zAN U ℓ L z).differentiable (by simp) p
  have hderiv:fderiv ℝ (fun q:A=>F q+z • zcl U ℓ L z q) p=
      fderiv ℝ F p+z • fderiv ℝ (zcl U ℓ L z) p:=by
    rw [fderiv_fun_add (f:=F) (g:=fun q:A=>z • zcl U ℓ L z q)
      (hF.differentiable (by simp) p) (hS.const_smul z),
      fderiv_fun_const_smul (f:=zcl U ℓ L z) hS z]
  rw [zaM,Zxz,hderiv]
  simp only [add_apply,smul_apply,zNk,smul_add,smul_smul]
  rw [show z*(ℓ v/z)=ℓ v by field_simp]
  simp only [zaM,add_assoc]
lemma zVR (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ) {v:A} (hv:ℓ v=0):
    zaM (zcl U ℓ L z) v=
      zcl (fun i=>(U i).slow v) ℓ L z:=by
  funext p
  simp only [zaM,zNk,hv,zero_div,zero_smul,add_zero]
private lemma Zcf (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) {z:ℝ} (hz:z≠ 0) (v p:A):
    z • zaM (zcl U ℓ L z) v p=
      z • zcl (fun i=>(U i).slow v) ℓ L z p +
        ℓ v • zcl (fun i=>(U i).angle) ℓ L z p:=by
  simp only [zaM,zNk,smul_add,smul_smul]
  rw [show z*(ℓ v/z)=ℓ v by field_simp]
private lemma zVL {F G:A→ E}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (v:A):
    zaM (fun p=>F p+G p) v=
      fun p=>zaM F v p+zaM G v p:=by
  funext p
  simp only [zaM,fderiv_fun_add
    (hF.differentiable (by simp) p) (hG.differentiable (by simp) p),add_apply]
private lemma zVM {F:A→ E}
    (hF:ContDiff ℝ ∞ F) (c:ℝ) (v:A):
    zaM (fun p=>c • F p) v=
      fun p=>c • zaM F v p:=by
  funext p
  simp only [zaM,fderiv_fun_const_smul
    (hF.differentiable (by simp) p),smul_apply]
private lemma zVN {F G H:A→ E}
    (hF:ContDiff ℝ ∞ F) (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (c d:ℝ) (v:A):
    zaM (fun p=>F p+c • G p+d • H p) v=
      fun p=>zaM F v p+c • zaM G v p+
        d • zaM H v p:=by
  have hc:ContDiff ℝ ∞ (fun p:A=>c • G p):=contDiff_const.smul hG
  have hd:ContDiff ℝ ∞ (fun p:A=>d • H p):=contDiff_const.smul hH
  rw [zVL (F:=fun p:A=>F p+c • G p)
    (G:=fun p:A=>d • H p) (hF.add hc) hd,
    zVL (F:=F) (G:=fun p:A=>c • G p) hF hc,
    zVM hG c v,zVM hH d v]
lemma zEf {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ)
    {z:ℝ} (hz:z≠ 0) (v:A) {w:A} (hw:ℓ w=0):
    zaM (zaM (zbp F U ℓ L z) v) w=fun p=>
      zaM (zaM F v) w p +
        z • zcl (fun i=>((U i).slow v).slow w) ℓ L z p +
        ℓ v • zcl (fun i=>(U i).angle.slow w) ℓ L z p:=by
  rw [zwv hF U ℓ L hz v,
    zVN (ztV hF v)
      (zAN (fun i=>(U i).slow v) ℓ L z)
      (zAN (fun i=>(U i).angle) ℓ L z) z (ℓ v) w,
    zVR _ ℓ L z hw,
    zVR _ ℓ L z hw]
lemma zWQ {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ)
    {z:ℝ} (hz:z≠ 0) {v:A} (hv:ℓ v=1) (p:A):
    z • zaM (zaM (zbp F U ℓ L z) v) v p=
      z • (zaM (zaM F v) v p +
        z • zcl (fun i=>((U i).slow v).slow v) ℓ L z p +
        zcl (fun i=>((U i).slow v).angle) ℓ L z p +
        zcl (fun i=>(U i).angle.slow v) ℓ L z p) +
        zcl (fun i=>(U i).angle.angle) ℓ L z p:=by
  rw [zwv hF U ℓ L hz v,
    zVN (ztV hF v)
      (zAN (fun i=>(U i).slow v) ℓ L z)
      (zAN (fun i=>(U i).angle) ℓ L z) z (ℓ v) v]
  simp only [hv,one_smul,smul_add]
  rw [Zcf _ ℓ L hz v p,
    Zcf _ ℓ L hz v p,hv,one_smul]
  module
lemma Zce (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ)
    (n:ℕ) (z:ℝ) (p:A):
    zcl U ℓ (n+1) z p=
      (U 0).zbc ℓ z p+z • zcl (fun i=>U (i+1)) ℓ n z p:=by
  rw [zcl,Finset.sum_range_succ']
  simp only [pow_zero,one_smul,zcl,Finset.smul_sum,pow_succ,smul_smul]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_comm]
end zbz
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbz
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
public def zkj (n:ℕ) (a:ℕ→ E) (z:ℝ):E:=
  ∑ i∈ Finset.range (n + 1),z ^ i • a i
public def zio (n:ℕ) (a b:ℕ→ E):Polynomial ℝ:=
  ∑ i∈ Finset.range (n + 1),∑ j∈ Finset.range (n + 1),
    Polynomial.monomial (i + j) (inner ℝ (a i) (b j))
lemma ZE8 (n:ℕ) (a b:ℕ→ E) (z:ℝ):
    (zio n a b).eval z=
      inner ℝ (zkj n a z) (zkj n b z):=by
  simp only [zio,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
    zkj,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right]
  conv_rhs=>rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add]
  ring
lemma zuw {n r:ℕ} (hr:r≤ n) (a b:ℕ→ E):
    (zio n a b).coeff r=
      ∑ i∈ Finset.range (r + 1),inner ℝ (a i) (b (r - i)):=by
  simp only [zio,Polynomial.finsetSum_coeff]
  have hrow (i:ℕ):
      (∑ j∈ Finset.range (n + 1),(Polynomial.monomial (i + j) (inner ℝ (a i) (b j))).coeff r)=
        if i≤ r then inner ℝ (a i) (b (r - i)) else 0:=by
    by_cases hi:i≤ r
    · rw [if_pos hi]
      have hc:(Polynomial.monomial (i + (r - i))
          (inner ℝ (a i) (b (r - i)))).coeff r=inner ℝ (a i) (b (r - i)):=by
        simp [Nat.add_sub_of_le hi]
      rw [← hc]
      apply Finset.sum_eq_single (r - i)
      · intro j hj hne
        rw [Polynomial.coeff_monomial]
        split_ifs with he
        · omega
        · rfl
      · intro hn
        exfalso
        apply hn
        exact Finset.mem_range.mpr (by omega)
    · rw [if_neg hi]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Polynomial.coeff_monomial]
      split_ifs with he
      · omega
      · rfl
  simp_rw [hrow]
  have hsub:Finset.range (r + 1) ⊆ Finset.range (n + 1):=Finset.range_mono (by omega)
  calc
    _= ∑ i∈ Finset.range (r + 1),
        if i≤ r then inner ℝ (a i) (b (r - i)) else 0:=by
      symm
      apply Finset.sum_subset hsub
      intro i hin hir
      exact if_neg (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hir)
    _=_:=by
      apply Finset.sum_congr rfl
      intro i hi
      exact if_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
lemma zsn {n r:ℕ} (hr:r≤ n) (hpos:0 < r)
    (a b:ℕ→ E):
    (zio n a b).coeff r=inner ℝ (a 0) (b r) + inner ℝ (a r) (b 0) +
      ∑ i∈ Finset.Ico 1 r,inner ℝ (a i) (b (r - i)):=by
  rw [zuw hr,Finset.sum_range_succ,
    ← Finset.sum_range_add_sum_Ico (fun i=>inner ℝ (a i) (b (r - i))) hpos]
  simp only [Finset.sum_range_one,Nat.sub_zero,Nat.sub_self]
  ring
lemma ZE7 (n:ℕ) (a b:ℕ→ E):
    (zio n a b).natDegree≤ 2 * n:=by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  simp only [zio,Polynomial.finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_range] at hi hj
  rw [Polynomial.coeff_monomial]
  exact if_neg (by omega)
lemma zso (n k:ℕ) (hk:k≤ 2 * n + 1)
    (a b:ℕ→ E) (z:ℝ):
    inner ℝ (zkj n a z) (zkj n b z)=
      (∑ i∈ Finset.range k,(zio n a b).coeff i * z ^ i) +
      ∑ i∈ Finset.Ico k (2 * n + 1),(zio n a b).coeff i * z ^ i:=by
  rw [← ZE8]
  conv_lhs=>rw [(zio n a b).as_sum_range' (2 * n + 1)
    (by have h:=ZE7 n a b; omega)]
  simp only [Polynomial.eval_finsetSum,Polynomial.eval_monomial]
  exact (Finset.sum_range_add_sum_Ico _ hk).symm
end zbz
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbz
variable {E:Type*} [AddCommGroup E] [Module ℝ E]
lemma zxJ (z:ℝ) (a b:ℕ→ E) (n:ℕ):
    (∑ i∈ Finset.range (n + 1),(z ^ (i + 1) • a i + z ^ i • b i))=
      b 0 + (∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (a (i - 1) + b i)) +
        z ^ (n + 1) • a n:=by
  induction n with
  | zero=>simp [add_comm]
  | succ n ih=>
    rw [Finset.sum_range_succ,ih,Finset.sum_Ico_succ_top (by omega:1≤ n + 1)]
    simp only [Nat.add_sub_cancel,smul_add]
    abel
lemma zpy (z:ℝ) (a:ℕ→ E) (n:ℕ):
    (∑ i∈ Finset.range (n + 1),z ^ i • a i)=
      a 0 + ∑ i∈ Finset.Ico 1 (n + 1),z ^ i • a i:=by
  rw [← Finset.sum_range_add_sum_Ico (fun i=>z ^ i • a i) (by omega:1≤ n + 1)]
  simp
lemma zyl (z:ℝ) (a:ℕ→ E) (n:ℕ):
    (∑ i∈ Finset.range (n + 2),z ^ i • a i)=
      a 0 + (∑ i∈ Finset.Ico 1 (n + 1),z ^ i • a i) + z ^ (n + 1) • a (n + 1):=by
  rw [Finset.sum_range_succ,zpy]
end zbz
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbm
open zaR
open SR.zbz (zio zsn zuw zso zkj zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
public def zge (dx:A) (U:ℕ→ Family O E) (L i:ℕ):Family O E:=
  if i=0 then g.longitudinal else
  if i=L then (U (i - 1)).slow dx else zgd dx U i
public def zgz (U:ℕ→ Family O E) (i:ℕ):Family O E:=
  if i=0 then g.transverse else zeG dy U i
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma zHP (dx:A) (U:ℕ→ Family O E) (L:ℕ):
    g.zge dx U L 0=g.longitudinal:=by simp [zge]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma zHS (U:ℕ→ Family O E):g.zgz U 0=g.transverse:=by
  simp [zgz]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zyn (dx:A) (U:ℕ→ Family O E) {L i:ℕ}
    (hi:0 < i) (hL:i < L):g.zge dx U L i=zgd dx U i:=by
  simp only [zge,ne_of_gt hi,ne_of_lt hL,ite_false]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zyo (U:ℕ→ Family O E) {i:ℕ} (hi:0 < i):
    g.zgz U i=zeG dy U i:=by
  simp only [zgz,ne_of_gt hi,ite_false]
public def zQA (dx:A) (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period):Polynomial ℝ:=
  zio L (fun i=>(g.zge dx U L i).val p t)
    (fun i=>(g.zge dx U L i).val p t)
public def zHQ (dx:A) (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period):Polynomial ℝ:=
  zio L (fun i=>(g.zge dx U L i).val p t)
    (fun i=>(g.zgz U i).val p t)
public def zQF (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period):Polynomial ℝ:=
  zio L (fun i=>(g.zgz U i).val p t)
    (fun i=>(g.zgz U i).val p t)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQB (dx:A) (U:ℕ→ Family O E) {L r:ℕ}
    (hr:0 < r) (hL:r < L) (p:A) (t:Period):
    (g.zQA dx U L p t).coeff r=(g.zfB dx U r).val p t:=by
  unfold zQA
  rw [zsn (Nat.le_of_lt hL) hr,
    g.zHP,g.zyn dx U hr hL]
  have hs:(∑ i∈ Finset.Ico 1 r,
      inner ℝ ((g.zge dx U L i).val p t) ((g.zge dx U L (r - i)).val p t))=
      (zjI dx U r).val p t:=by
    simp only [zjI,Family.sum_apply,Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
    rw [g.zyn dx U (by omega) (by omega),
      g.zyn dx U (by omega) (by omega)]
  rw [hs]
  simp only [zfB,Family.add_apply,Family.smul_apply,Family.inner_apply,smul_eq_mul]
  rw [real_inner_comm ((zgd dx U r).val p t) (g.longitudinal.val p t)]
  ring
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zHR (dx:A) (U:ℕ→ Family O E) {L r:ℕ}
    (hr:0 < r) (hL:r < L) (p:A) (t:Period):
    (g.zHQ dx U L p t).coeff r=(g.zfs dx U r).val p t:=by
  unfold zHQ
  rw [zsn (Nat.le_of_lt hL) hr,
    g.zHP,g.zyn dx U hr hL,g.zHS,g.zyo U hr]
  have hs:(∑ i∈ Finset.Ico 1 r,
      inner ℝ ((g.zge dx U L i).val p t) ((g.zgz U (r - i)).val p t))=
      (zkl dx dy U r).val p t:=by
    simp only [zkl,Family.sum_apply,Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
    rw [g.zyn dx U (by omega) (by omega),g.zyo U (by omega)]
  rw [hs]
  simp only [zfs,Family.add_apply,Family.inner_apply]
  rw [real_inner_comm ((zgd dx U r).val p t) (g.transverse.val p t)]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zQG (U:ℕ→ Family O E) {L r:ℕ}
    (hr:0 < r) (hL:r≤ L) (p:A) (t:Period):
    (g.zQF U L p t).coeff r=(g.zdT U r).val p t:=by
  unfold zQF
  rw [zsn hL hr,g.zHS,g.zyo U hr]
  have hs:(∑ i∈ Finset.Ico 1 r,
      inner ℝ ((g.zgz U i).val p t) ((g.zgz U (r - i)).val p t))=
      (zhW dy U r).val p t:=by
    simp only [zhW,Family.sum_apply,Family.inner_apply]
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
    rw [g.zyo U (by omega),g.zyo U (by omega)]
  rw [hs]
  simp only [zdT,Family.add_apply,Family.smul_apply,Family.inner_apply,smul_eq_mul]
  rw [real_inner_comm ((zeG dy U r).val p t) (g.transverse.val p t)]
  ring
end Geometry
end zbm
end SR
end
section
open scoped BigOperators ContDiff
namespace SR
namespace zbm
open zaR
open SR.zbz (zio zsn zuw zso zkj zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZYc (dx:A) (U:ℕ→ Family O E) (n:ℕ) (p:A) (t:Period) (z:ℝ):
    zkj (n + 1) (fun i=>(g.zge dx U (n + 1) i).val p t) z=
      g.longitudinal.val p t +
        (∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (zgd dx U i).val p t) +
          z ^ (n + 1) • ((U n).slow dx).val p t:=by
  rw [zkj,zyl,g.zHP]
  have he:(∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (g.zge dx U (n + 1) i).val p t)=
      ∑ i∈ Finset.Ico 1 (n + 1),z ^ i • (zgd dx U i).val p t:=by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hi,hil⟩:=Finset.mem_Ico.mp hi
    rw [g.zyn dx U (by omega) hil]
  rw [he]
  simp only [zge,Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,ite_false,
    ite_true,Nat.add_sub_cancel]
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZYd (U:ℕ→ Family O E) (L:ℕ) (p:A) (t:Period) (z:ℝ):
    zkj L (fun i=>(g.zgz U i).val p t) z=
      g.transverse.val p t + ∑ i∈ Finset.range L,z ^ (i + 1) • ((U i).slow dy).val p t:=by
  rw [zkj,zpy,g.zHS]
  congr 1
  have he:=Finset.sum_Ico_add' (fun i=>z ^ i • (g.zgz U i).val p t) 0 L 1
  simp only [zero_add,Nat.Ico_zero_eq_range] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro i hi
  rw [g.zyo U (by omega)]
  simp only [zeG,Nat.add_sub_cancel]
omit [FiniteDimensional ℝ E] in
lemma ZxC {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (hinit:U 0=g.initial)
    (ℓ:A→L[ℝ] ℝ) (dx:A) (hℓ:ℓ dx=1)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p + average (g.V.val p))
    (n:ℕ) (z:ℝ) (hz:z≠ 0) {p:A} (hp:p∈ O):
    fderiv ℝ (zbp F U ℓ (n + 1) z) p dx=
      zkj (n + 1)
        (fun i=>(g.zge dx U (n + 1) i).val p ((ℓ p / z:ℝ):Period)) z:=by
  let t:Period:=((ℓ p / z:ℝ):Period)
  have hs:(∑ i∈ Finset.range (n + 1),z ^ (i + 1) •
      (((U i).slow dx).val p t + (ℓ dx / z) • (U i).angle.val p t))=
      ∑ i∈ Finset.range (n + 1),
        (z ^ (i + 1) • ((U i).slow dx).val p t + z ^ i • (U i).angle.val p t):=by
    apply Finset.sum_congr rfl
    intro i hi
    rw [smul_add,smul_smul,hℓ]
    congr 1
    congr 1
    field_simp
    ring
  rw [zK4 hF U ℓ _ _ hp,hs,
    zxJ z (fun i=>((U i).slow dx).val p t)
      (fun i=>(U i).angle.val p t) n,g.ZYc]
  have hlead:fderiv ℝ F p dx + (U 0).angle.val p t=g.longitudinal.val p t:=by
    rw [hinit,g.zYF,hX p hp]
    simp only [Family.sub_apply,Family.zvp,longitudinal,
      Family.add_apply,Family.zjp _ _ hp]
    abel
  simp only [← add_assoc,hlead]
  rfl
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZxD {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (ℓ:A→L[ℝ] ℝ) (hℓ:ℓ dy=0)
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p) (L:ℕ) (z:ℝ) {p:A} (hp:p∈ O):
    fderiv ℝ (zbp F U ℓ L z) p dy=
      zkj L
        (fun i=>(g.zgz U i).val p ((ℓ p / z:ℝ):Period)) z:=by
  rw [zK4 hF U ℓ _ _ hp,g.ZYd,hY p hp]
  simp only [hℓ,zero_div,zero_smul,add_zero,transverse,Family.zjp _ _ hp]
end Geometry
end zbm
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace zbm
open zaR
open zbz (zaM)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O:TopologicalSpace.Opens A}
public def zqf (U:ℕ→ Family O E)
    (hU: ∀ i,ContDiff ℝ ∞ (fun y:A × ℝ=>(U i).val y.1 (y.2:Period))):
    ℕ→ zbz.Family A E:=fun i=>⟨(U i).val,hU i⟩
lemma zzN (F:A→ E) (U:ℕ→ Family O E)
    (hU: ∀ i,ContDiff ℝ ∞ (fun y:A × ℝ=>(U i).val y.1 (y.2:Period)))
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    zbz.zbp F (zqf U hU) ℓ L z=
      zbp F U ℓ L z:=rfl
lemma zwG (W:zbz.Family A E) (U:Family O E)
    (hW:W.val=U.val) {p:A} (hp:p∈ O) (t:Period):
    W.angle.val p t=U.angle.val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.ztp,Family.ztp U hp,hW]
namespace Geometry
variable [FiniteDimensional ℝ A] [CompleteSpace E]
  {dy:A} (g:Geometry (E:=E) O dy)
lemma zYI (W:zbz.Family A E)
    (hW:W.val=g.initial.val) {p:A} (hp:p∈ O) (t:Period):
    W.angle.val p t=g.V.val p t-average (g.V.val p):=by
  rw [zwG W g.initial hW hp,g.zYF]
  simp only [Family.sub_apply,Family.zvp]
lemma zEB {F:A→ E} (W:zbz.Family A E)
    (hW:W.val=g.initial.val) (dx:A)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p+average (g.V.val p))
    {p:A} (hp:p∈ O) (t:Period):
    zaM F dx p+W.angle.val p t=g.longitudinal.val p t:=by
  rw [g.zYI W hW hp]
  change fderiv ℝ F p dx+(g.V.val p t-average (g.V.val p))=_
  rw [hX p hp]
  simp only [longitudinal,Family.add_apply,Family.zjp _ _ hp]
  abel
lemma zYJ (W:zbz.Family A E)
    (hW:W.val=g.initial.val) {p:A} (hp:p∈ O) (t:Period):
    W.angle.angle.val p t=g.V.angle.val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  have hd:=zha.zzq
    W.angle.val W.angle.smooth p s
  change HasDerivAt (fun r:ℝ=>W.angle.val p (r:Period))
    (W.angle.angle.val p (s:Period)) s at hd
  have he:(fun r:ℝ=>W.angle.val p (r:Period))=
      fun r:ℝ=>g.V.val p (r:Period)-average (g.V.val p):=
    funext (fun r=>g.zYI W hW hp (r:Period))
  rw [he] at hd
  exact hd.unique ((g.V.zji hp s).sub_const _)
lemma zYK {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (W:zbz.Family A E) (hW:W.val=g.initial.val) (dx:A)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p+average (g.V.val p))
    {p:A} (hp:p∈ O) (s:ℝ):
    zaM (zaM F dx) dy p+
      (W.angle.slow dy).val p (s:Period)=
        (g.longitudinal.slow dy).val p (s:Period):=by
  have he:(fun q:A=>zaM F dx q+W.angle.val q (s:Period))=ᶠ[𝓝 p]
      fun q:A=>g.longitudinal.val q (s:Period):=by
    filter_upwards [O.isOpen.mem_nhds hp] with q hq
    exact g.zEB W hW dx hX hq _
  have hd:=congrArg (fun L:A→L[ℝ] E=>L dy) he.fderiv_eq
  have hs:ContDiff ℝ ∞ (fun q:A=>W.angle.val q (s:Period)):=
    W.angle.smooth.comp (contDiff_id.prodMk contDiff_const)
  rw [fderiv_fun_add (f:=zaM F dx)
    (g:=fun q:A=>W.angle.val q (s:Period))
    ((zbz.ztV hF dx).differentiable (by simp) p)
    (hs.differentiable (by simp) p)] at hd
  simp only [add_apply] at hd
  rw [zbz.Family.zmj,Family.zmj _ _ hp,
    ← zha.ziL W.angle.smooth,
    ← zeT.ziL O.isOpen g.longitudinal.smooth hp]
  exact hd
end Geometry
end zbm
end SR
end
section
open Set
open scoped ContDiff Topology Matrix
namespace SR
namespace VF
open NF RM zaR
variable {A:Type} [TopologicalSpace A]
lemma ZbK {K:Set A} (hK:IsCompact K)
    {X Y C:A→ Vec} (hX:Continuous X) (hY:Continuous Y) (hC:Continuous C)
    (V:A→ C(Period,Vec))
    (hVs:Continuous (fun p:A × ℝ=>V p.1 (p.2:Period)))
    (hD: ∀ p∈ K,gramDet (Y p) (C p)≠ 0)
    (hYV: ∀ p∈ K,∀ θ:Period,Y p ⬝ᵥ V p θ=0)
    (hCV: ∀ p∈ K,∀ θ:Period,C p ⬝ᵥ V p θ=0)
    (hV0: ∀ p∈ K,∀ θ:Period,V p θ≠ 0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ p∈ K,∀ t:ℝ,∀ H:zlJ,
      ‖H-![zg2 (X p) (Y p) (C p) (V p (t:Period)),Y p,C p]‖ < ε→
      gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  obtain ⟨ε,c,hε,hc,hh⟩:=Zo5
    (hK.prod (isCompact_Icc:IsCompact (Icc (0:ℝ) 1)))
    (hX.comp continuous_fst).continuousOn (hY.comp continuous_fst).continuousOn
    (hC.comp continuous_fst).continuousOn hVs.continuousOn
    (fun p hp=>hD p.1 hp.1) (fun p hp=>hYV p.1 hp.1 (p.2:Period))
    (fun p hp=>hCV p.1 hp.1 (p.2:Period))
    (fun p hp=>hV0 p.1 hp.1 (p.2:Period))
  refine ⟨ε,c,hε,hc,?_⟩
  intro p hp t H hH
  let a:ℝ:=AddCircle.equivIco 1 0 (t:Period)
  have ha:a∈ Ico (0:ℝ) 1:=by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 (t:Period)).property
  have he:(a:Period)=(t:Period):=AddCircle.coe_equivIco
  apply hh (p,a) ⟨hp,ha.1,ha.2.le⟩ H
  simpa only [he,Function.comp_apply] using hH
end VF
end SR
end
section
open Set
open scoped ContDiff Topology Matrix
namespace SR
namespace SV
namespace Loop
open RM JP zaE zaR NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zSV {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ J∈ Q,∀ t:ℝ,∀ H:VF.zlJ,
      ‖H-![VF.zg2 (slot 1 J) (slot 2 J) (slot 6 J)
        (l.velocity (J,t)),slot 2 J,slot 6 J]‖ < ε→
      gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  let:CompactSpace Q:=isCompact_iff_compactSpace.mp hQ
  let X:Q→ NF.Vec:=fun J=>slot 1 J
  let Y:Q→ NF.Vec:=fun J=>slot 2 J
  let C:Q→ NF.Vec:=fun J=>slot 6 J
  let V:Q→ C(Period,NF.Vec):=fun J=>
    ⟨fun t=>sC (l.ziK J t),
      sC.continuous.comp (l.ziK J).continuous⟩
  have hX:Continuous X:=(zjG 1).continuous.comp continuous_subtype_val
  have hY:Continuous Y:=(zjG 2).continuous.comp continuous_subtype_val
  have hC:Continuous C:=(zjG 6).continuous.comp continuous_subtype_val
  have hV:Continuous (fun p:Q × ℝ=>V p.1 (p.2:Period)):=by
    have hi:Continuous (fun p:Q × ℝ=>((p.1:LowJet),p.2)):=
      (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    exact sC.continuous.comp
      (l.zp6.continuousOn.comp_continuous hi
        (fun p=>⟨hQO p.1.property,mem_univ _⟩))
  have hVeq (J:Q) (t:ℝ):V J (t:Period)=l.velocity (J,t):=by
    change sC (l.ziK J (t:Period))=_
    rw [l.zrX (hQO J.property)]
    exact sC.apply_symm_apply _
  have hYV: ∀ J∈ (univ:Set Q),∀ t:Period,Y J ⬝ᵥ V J t=0:=by
    intro J _ t
    refine Quotient.inductionOn' t ?_
    intro t
    rw [hVeq]
    exact l.perpY J (hQO J.property) t
  have hCV: ∀ J∈ (univ:Set Q),∀ t:Period,C J ⬝ᵥ V J t=0:=by
    intro J _ t
    refine Quotient.inductionOn' t ?_
    intro t
    rw [hVeq]
    exact l.perpC J (hQO J.property) t
  have hV0: ∀ J∈ (univ:Set Q),∀ t:Period,V J t≠ 0:=by
    intro J _ t ht
    change sC (l.ziK J t)=0 at ht
    have he:l.ziK J t=0:=sC.injective
      (by simpa only [map_zero] using ht)
    have hh:=l.zzu (hQO J.property) t
    rw [he,inner_zero_left] at hh
    exact (ne_of_gt (l.q_pos (hQO J.property))) hh.symm
  obtain ⟨ε,c,hε,hc,hh⟩:=VF.ZbK
    (isCompact_univ:IsCompact (univ:Set Q)) hX hY hC V hV
    (fun J _=>l.gram_ne J (hQO J.property)) hYV hCV hV0
  refine ⟨ε,c,hε,hc,?_⟩
  intro J hJ t H hH
  apply hh ⟨J,hJ⟩ (mem_univ _) t H
  simpa only [X,Y,C,hVeq] using hH
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
open RM JP zaE zaR
open zbm
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
lemma ZC4 {J:LowJet} (hJ:J∈ O):
    inner ℝ (zaE.toEuclidean (tangent J)) (zaE.toEuclidean (tangent J)) + l.q J=
      inner ℝ (zaE.toEuclidean (slot 1 J)) (zaE.toEuclidean (slot 1 J)) + l.amplitude J ^ 2:=by
  have hp:=zgb (slot 2 J) (slot 6 J) (slot 1 J) (l.gram_ne J hJ)
  have ht:tangent J ⬝ᵥ normal J=0:=Zhk _ _ _ _ hp.1 hp.2
  have hx:slot 1 J=tangent J + normal J:=by dsimp [tangent]; abel
  simp only [zsa,q]
  conv_rhs=>rw [hx]
  simp only [add_dotProduct,dotProduct_add,ht,dotProduct_comm (normal J) (tangent J)]
  ring
include l in
lemma zZr {J:LowJet} (hJ:J∈ O):
    inner ℝ (zaE.toEuclidean (tangent J)) (zaE.toEuclidean (slot 2 J))=
      inner ℝ (zaE.toEuclidean (slot 1 J)) (zaE.toEuclidean (slot 2 J)):=by
  have hp:=zgb (slot 2 J) (slot 6 J) (slot 1 J) (l.gram_ne J hJ)
  simp only [zsa,tangent,sub_dotProduct]
  rw [dotProduct_comm (normal J) (slot 2 J),show slot 2 J ⬝ᵥ normal J=0 from hp.1,sub_zero]
variable {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O)
lemma zXV {p:JP.Base} (hp:p∈ S):
    average ((l.geometry G hG hGO).V.val p)=zaE.toEuclidean (normal (lowJet G p)):=by
  rw [l.zr4 hG hGO hp]
  exact l.Zvh (hGO hp)
lemma zEn {p:JP.Base} (hp:p∈ S):
    fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p (cvV 0)=
      (l.geometry G hG hGO).X₀ p + average ((l.geometry G hG hGO).V.val p):=by
  rw [zrY hG,l.zXV hG hGO hp]
  change zaE.toEuclidean (slot 1 (lowJet G p))=zaE.toEuclidean (tangent (lowJet G p)) + zaE.toEuclidean (normal (lowJet G p))
  rw [← map_add]
  congr 1
  dsimp [tangent]
  abel
lemma zXT (p:JP.Base):
    fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p (cvV 1)=(l.geometry G hG hGO).Y p:=
  zrY hG 1 p
lemma ZzO {p:JP.Base} (hp:p∈ S)
    (hz: ∀ t,l.velocity (lowJet G p,t)=normal (lowJet G p)):
    (l.geometry G hG hGO).initial.val p=0:=by
  apply Family.ZLS _ _ hp
  apply ContinuousMap.ext
  intro t
  rw [Family.sub_apply,Family.zvp,l.zXV hG hGO hp,
    l.zr4 hG hGO hp]
  refine Quotient.inductionOn' t ?_
  intro t
  rw [l.zrX (hGO hp),hz,sub_self]
  rfl
end Loop
end SV
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
public def zKi (e:Expression) (χ:LowJet→ ℝ):Expression:=
  e.mapCoeff (fun c z=>χ z.1 * c z)
lemma ZtS {e:Expression} {O:Set LowJet} (hO:IsOpen O)
    (he:e.zam O) {χ:LowJet→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hs:tsupport χ ⊆ O):(e.zKi χ).zam Set.univ:=by
  induction e with
  | coeff c=>
    have hc:=zfg.zT3 hO he hχ hs
    change ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>χ z.1 * c z) (Set.univ ×ˢ Set.univ)
    exact hc.contDiffOn
  | atom w a e ih=>exact ih he
  | add e f ihe ihf=>exact ⟨ihe he.1,ihf he.2⟩
lemma ZtR (e:Expression) (χ:LowJet→ ℝ) (G:Base→ Space) (z:Base × ℝ):
    (e.zKi χ).eval G z=χ (lowJet G z.1) * e.eval G z:=
  e.zKL G (fun x=>χ x.1) z
lemma zWv {e:Expression} {O Q:Set LowJet}
    (hO:IsOpen O) (he:e.zam O) (hQ:IsCompact Q) (hQO:Q ⊆ O):
    ∃ e':Expression,e'.zam Set.univ∧e'.order=e.order∧e'.loss=e.loss∧
      ∀ (G:Base→ Space) (z:Base × ℝ),lowJet G z.1∈ Q→ e'.eval G z=e.eval G z:=by
  obtain ⟨χ,hχ,_,_,hs,hχone⟩:=zax.zky hQ hO hQO
  refine ⟨e.zKi χ,ZtS hO he hχ hs,?_,?_,?_⟩
  · exact e.zsx _
  · exact e.zsl _
  · intro G z hz
    rw [ZtR,hχone _ hz,one_mul]
end Expression
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
open zha
namespace Expression
lemma ztX {ι:Type*} (l:List ι) (f:ι→ Expression) (G:Base→ Space)
    (z:Base × ℝ):(sumList l f).eval G z=(l.map (fun i=>(f i).eval G z)).sum:=by
  induction l with
  | nil=>rfl
  | cons i l ih=>simp only [sumList,eval,List.map_cons,List.sum_cons,ih]
lemma zw9 {ι:Type*} (l:List ι) (f:ι→ Expression) (N:ℕ)
    (hN:2≤ N) (hf: ∀ i∈ l,(f i).order≤ N):(sumList l f).order≤ N:=by
  induction l with
  | nil=>exact hN
  | cons i l ih=>
    exact max_le (hf i (List.mem_cons_self ..))
      (ih (fun j hj=>hf j (List.mem_cons_of_mem _ hj)))
lemma zwW {ι:Type*} (l:List ι) (f:ι→ Expression) (N:ℕ)
    (hf: ∀ i∈ l,(f i).loss≤ N):(sumList l f).loss≤ N:=by
  induction l with
  | nil=>exact Nat.zero_le _
  | cons i l ih=>
    exact max_le (hf i (List.mem_cons_self ..))
      (ih (fun j hj=>hf j (List.mem_cons_of_mem _ hj)))
lemma Zvx (v:Fin 2) (i:zlI) (G:Base→ Space) (z:Base × ℝ):
    (zo5 v i).eval G z=zgM G v z.1 i:=by
  cases i with
  | inl i=>rfl
  | inr i=>simp [zo5,eval,zgM]
lemma ZG9 (v:Fin 2) (i:zlI):(zo5 v i).order≤ 3:=by
  cases i with
  | inl i=>simp [zo5,order]
  | inr i=>
    obtain ⟨w,a⟩:=i
    have h:(lowWord w).length≤ 2:=by fin_cases w <;> simp [lowWord]
    simp only [zo5,order,List.length_cons]
    omega
lemma ZD8 (v:Fin 2) (i:zlI):(zo5 v i).loss≤ 1:=by
  cases i with
  | inl i=>simp [zo5,loss]
  | inr i=>
    obtain ⟨w,a⟩:=i
    have h:(lowWord w).length≤ 2:=by fin_cases w <;> simp [lowWord]
    simp only [zo5,loss,List.length_cons]
    omega
lemma zm2 (v:Fin 2) (e:Expression):
    (e.slow v).order≤ max 3 (e.order + 1):=by
  induction e with
  | coeff c=>
    apply zw9 _ _ _ (by simp [order])
    intro i _
    exact (zsy _ _).trans (max_le (ZG9 v i) (by simp [order]))
  | atom w a e ih=>simp only [slow,order,List.length_cons] at *; omega
  | add e f ihe ihf=>simp only [slow,order] at *; omega
lemma zEU (v:Fin 2) (e:Expression):(e.slow v).loss≤ e.loss + 1:=by
  induction e with
  | coeff c=>
    apply zwW
    intro i _
    exact (zun _ _).trans (by simpa only [loss,add_zero] using ZD8 v i)
  | atom w a e ih=>simp only [slow,loss,List.length_cons] at *; omega
  | add e f ihe ihf=>simp only [slow,loss] at *; omega
lemma ZnW {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) {c:LowJet × ℝ→ ℝ}
    (hc:ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)) (v:Fin 2) (p:Base)
    (hp:lowJet G p∈ O) (t:ℝ):
    fderiv ℝ (fun q=>c (lowJet G q,t)) p (cvV v)=
      ∑ i:zlI,zgM G v p i * ziT c (zn9 i) (lowJet G p,t):=by
  have hs:DifferentiableAt ℝ (fun Q:LowJet=>c (Q,t)) (lowJet G p):=
    ((hc.contDiffAt ((hO.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp _
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  simpa only [smul_eq_mul,zeT.ziL hO hc hp] using
    ZnV hG v p hs
lemma zD7 {O:Set LowJet} {S:Set Base} (hO:IsOpen O) (hS:IsOpen S)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (v:Fin 2) {e:Expression} (he:e.zam O) {p:Base} (hp:p∈ S) (t:ℝ):
    (e.slow v).eval G (p,t)=fderiv ℝ (fun q=>e.eval G (q,t)) p (cvV v):=by
  induction e with
  | coeff c=>
    rw [slow,ztX,← List.sum_toFinset _ Finset.univ.nodup_toList,
      Finset.toList_toFinset]
    simp only [eval_mul,Zvx,eval]
    exact (ZnW hO hG he v p (hQ hp) t).symm
  | atom w a e ih=>
    have hj:=(zim hG w a).differentiable (by simp) p
    have he':DifferentiableAt ℝ (fun q=>e.eval G (q,t)) p:=
      (((zmJ hG hQ (e:=e) he).contDiffAt
        ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    simp only [slow,eval,ih he]
    rw [fderiv_fun_mul hj he']
    simp only [add_apply,smul_apply,smul_eq_mul,
      ZCF]
    ring
  | add e f ihe ihf=>
    have hd (g:Expression) (hg:g.zam O):
        DifferentiableAt ℝ (fun q=>g.eval G (q,t)) p:=
      (((zmJ hG hQ hg).contDiffAt
        ((hS.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
        (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
    simpa only [slow,eval,fderiv_fun_add (hd e he.1) (hd f he.2),
      add_apply] using congrArg₂ (· + ·) (ihe he.1) (ihf he.2)
end Expression
end JP
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace JP
open zha
namespace Expression
lemma zoS {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O):
    ContDiff ℝ ∞ (fun t=>e.eval G (p,t)):=by
  induction e with
  | coeff c=>exact zeT.zjb hO he hp
  | atom w a e ih=>
    change ContDiff ℝ ∞ (fun t=>jet G w a p * e.eval G (p,t))
    exact contDiff_const.mul (ih he)
  | add e f ihe ihf=>exact (ihe he.1).add (ihf he.2)
lemma zGH {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.angle.zam O:=
  zu7 e _ (fun _ hc=>zeT.zH3 hO hc) he
lemma Zf3 {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.mean.zam O:=by
  apply zu7 e _ _ he
  intro c hc
  exact (zfg.zy2 hO hc 0 1).comp contDiffOn_fst
    (fun _ hz=>hz.1)
lemma zBE {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.primitive.zam O:=
  zu7 e _ (fun _ hc=>zbT.zJC hO hc) he
@[simp] lemma zMQ (e:Expression):e.angle.order=e.order:=zsx _ _
@[simp] lemma ZD2 (e:Expression):e.angle.loss=e.loss:=zsl _ _
@[simp] lemma Zbl (e:Expression):e.mean.order=e.order:=zsx _ _
@[simp] lemma ZD9 (e:Expression):e.mean.loss=e.loss:=zsl _ _
@[simp] lemma zMS (e:Expression):e.primitive.order=e.order:=zsx _ _
@[simp] lemma zZX (e:Expression):e.primitive.loss=e.loss:=zsl _ _
lemma zWf {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.angle.eval G (p,t)=deriv (fun s=>e.eval G (p,s)) t:=by
  induction e with
  | coeff c=>exact (zeT.zji hO he hp t).deriv.symm
  | atom w a e ih=>
    change jet G w a p * e.angle.eval G (p,t)=
      deriv (fun s=>jet G w a p * e.eval G (p,s)) t
    rw [deriv_const_mul _ ((zoS hO (e:=e) he G hp).differentiable (by simp) t),
      ih he]
  | add e f ihe ihf=>
    change e.angle.eval G (p,t) + f.angle.eval G (p,t)=
      deriv (fun s=>e.eval G (p,s) + f.eval G (p,s)) t
    rw [deriv_fun_add ((zoS hO he.1 G hp).differentiable (by simp) t)
      ((zoS hO he.2 G hp).differentiable (by simp) t),ihe he.1,ihf he.2]
lemma zKM {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.mean.eval G (p,t)= ∫ s in 0..1,e.eval G (p,s):=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>
    change jet G w a p * e.mean.eval G (p,t)= ∫ s in 0..1,jet G w a p * e.eval G (p,s)
    rw [intervalIntegral.integral_const_mul,ih he]
  | add e f ihe ihf=>
    change e.mean.eval G (p,t) + f.mean.eval G (p,t)=
      ∫ s in 0..1,(e.eval G (p,s) + f.eval G (p,s))
    rw [intervalIntegral.integral_add
      ((zoS hO he.1 G hp).continuous.intervalIntegrable 0 1)
      ((zoS hO he.2 G hp).continuous.intervalIntegrable 0 1),ihe he.1,ihf he.2]
lemma ZGA (c:ℝ) (f:ℝ→ ℝ) (t:ℝ):
    zbT.primitive (fun s=>c * f s) t=c * zbT.primitive f t:=by
  simp only [zbT.primitive,zbT.zit,
    intervalIntegral.integral_const_mul,mul_sub]
lemma ZGz {f g:ℝ→ ℝ} (hf:Continuous f) (hg:Continuous g) (t:ℝ):
    zbT.primitive (fun s=>f s + g s) t=
      zbT.primitive f t + zbT.primitive g t:=by
  have hi (s:ℝ):zbT.zit (fun x=>f x + g x) s=
      zbT.zit f s + zbT.zit g s:=
    intervalIntegral.integral_add (hf.intervalIntegrable 0 s) (hg.intervalIntegrable 0 s)
  simp only [zbT.primitive,hi]
  rw [intervalIntegral.integral_add
    ((zbT.zxs hf).intervalIntegrable 0 1)
    ((zbT.zxs hg).intervalIntegrable 0 1)]
  ring
lemma zD5 {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.primitive.eval G (p,t)=zbT.primitive (fun s=>e.eval G (p,s)) t:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>
    change jet G w a p * e.primitive.eval G (p,t)=
      zbT.primitive (fun s=>jet G w a p * e.eval G (p,s)) t
    rw [ZGA,ih he]
  | add e f ihe ihf=>
    change e.primitive.eval G (p,t) + f.primitive.eval G (p,t)=
      zbT.primitive (fun s=>e.eval G (p,s) + f.eval G (p,s)) t
    rw [ZGz (zoS hO he.1 G hp).continuous
      (zoS hO he.2 G hp).continuous,ihe he.1,ihf he.2]
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
lemma ZRu {O:Set LowJet} {T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ}
    (hT: ∀ c:LowJet × ℝ→ ℝ,ContDiffOn ℝ ∞ c (O ×ˢ Set.univ)→
      ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>T z.1 (fun t=>c (z.1,t)) z.2)
        (O ×ˢ Set.univ)) {e:Expression} (he:e.zam O):
    (e.zsg T).zam O:=zu7 e _ hT he
@[simp] lemma ZG8 (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ) (e:Expression):
    (e.zsg T).order=e.order:=zsx _ _
@[simp] lemma ZD7 (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ) (e:Expression):
    (e.zsg T).loss=e.loss:=zsl _ _
lemma Zvw {O:Set LowJet} (hO:IsOpen O)
    (T:LowJet→ (ℝ→ ℝ)→ ℝ→ ℝ)
    (hadd: ∀ Q∈ O,∀ f g:ℝ→ ℝ,Continuous f→ Continuous g→ ∀ t,
      T Q (fun s=>f s + g s) t=T Q f t + T Q g t)
    (hsmul: ∀ Q∈ O,∀ a:ℝ,∀ f:ℝ→ ℝ,∀ t,
      T Q (fun s=>a * f s) t=a * T Q f t)
    {e:Expression} (he:e.zam O) (G:Base→ Space)
    {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (e.zsg T).eval G (p,t)=T (lowJet G p) (fun s=>e.eval G (p,s)) t:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>
    change jet G w a p * (e.zsg T).eval G (p,t)=
      T (lowJet G p) (fun s=>jet G w a p * e.eval G (p,s)) t
    rw [hsmul _ hp,ih he]
  | add e f ihe ihf=>
    change (e.zsg T).eval G (p,t) + (f.zsg T).eval G (p,t)=
      T (lowJet G p) (fun s=>e.eval G (p,s) + f.eval G (p,s)) t
    rw [hadd _ hp _ _ (zoS hO he.1 G hp).continuous
      (zoS hO he.2 G hp).continuous,ihe he.1,ihf he.2]
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
open zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
lemma Zf2 {O:Set LowJet} (hO:IsOpen O)
    {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hq:ContDiffOn ℝ ∞ q O) (hqpos: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) {e:Expression} (he:e.zam O):
    (e.covariance V q L).zam O:=by
  apply ZRu _ he
  intro c hc
  exact L.contDiff.comp_contDiffOn (ZqY hO hV hq hqpos hcircle hc)
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma ZG7 (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ)
    (L:E→L[ℝ] ℝ) (e:Expression):(e.covariance V q L).order=e.order:=
  ZG8 _ _
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma ZD4 (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ)
    (L:E→L[ℝ] ℝ) (e:Expression):(e.covariance V q L).loss=e.loss:=
  ZD7 _ _
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zWg {O:Set LowJet} (hO:IsOpen O)
    (V:LowJet→ C(Period,E)) (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ)
    {e:Expression} (he:e.zam O) (G:Base→ Space)
    {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (e.covariance V q L).eval G (p,t)=
      L (zls (V (lowJet G p)) (q (lowJet G p)) (fun s=>e.eval G (p,s)) t):=by
  apply Zvw hO _ _ _ he G hp t
  · intro Q _ f g hf hg s
    rw [ZNm _ _ hf hg,map_add]
  · intro Q _ a f s
    rw [ZNo,map_smul,smul_eq_mul]
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace Expression
@[simp] lemma eval_neg (e:Expression) (G:Base→ Space) (z:Base × ℝ):
    e.neg.eval G z= -e.eval G z:=by
  induction e with
  | coeff c=>rfl
  | atom w a e ih=>simp only [neg,mapCoeff,eval] at *; rw [ih]; ring
  | add e f ihe ihf=>simp only [neg,mapCoeff,eval] at *; rw [ihe,ihf]; ring
@[simp] lemma eval_sub (e f:Expression) (G:Base→ Space) (z:Base × ℝ):
    (e.sub f).eval G z=e.eval G z - f.eval G z:=by
  simp only [sub,eval,eval_neg,sub_eq_add_neg]
@[simp] lemma order_neg (e:Expression):e.neg.order=e.order:=zsx _ _
@[simp] lemma ZEa (e:Expression):e.neg.loss=e.loss:=zsl _ _
@[simp] lemma zMT (e f:Expression):(e.sub f).order=max e.order f.order:=by
  simp only [sub,order,order_neg]
@[simp] lemma zL7 (e f:Expression):(e.sub f).loss=max e.loss f.loss:=by
  simp only [sub,loss,ZEa]
@[simp] lemma zAu (e:Expression):e.fluct.order=e.order:=by
  simp only [fluct,zMT,Zbl,max_self]
@[simp] lemma ZD5 (e:Expression):e.fluct.loss=e.loss:=by
  simp only [fluct,zL7,ZD9,max_self]
lemma ZRw {O:Set LowJet} {e:Expression} (he:e.zam O):
    e.neg.zam O:=zu7 e _ (fun _ hc=>hc.neg) he
lemma zGJ {O:Set LowJet} {e f:Expression}
    (he:e.zam O) (hf:f.zam O):(e.sub f).zam O:=
  ⟨he,ZRw hf⟩
lemma zqT {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O):e.fluct.zam O:=
  zGJ he (Zf3 hO he)
lemma zWi {O:Set LowJet} (hO:IsOpen O) {e:Expression}
    (he:e.zam O) (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    e.fluct.eval G (p,t)=e.eval G (p,t) - ∫ s in (0:ℝ)..1,e.eval G (p,s):=by
  rw [fluct,eval_sub,zKM hO he G hp]
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
namespace Expression
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZRx {O:Set LowJet} {Y C:LowJet→ E}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O)
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0) (L:E→L[ℝ] ℝ)
    {H K:Expression} (hH:H.zam O) (hK:K.zam O):
    (zom Y C L H K).zam O:=by
  have hb (b:ℝ × ℝ):ContDiffOn ℝ ∞ (zGP Y C L b) (O ×ˢ Set.univ):=
    (L.contDiff.comp_contDiffOn (zy5 hY hC contDiffOn_const hd)).comp
      contDiffOn_fst (fun _ hz=>hz.1)
  exact ⟨zlA (hb (1,0)) hH,zlA (hb (0,1)) hK⟩
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma Zf1 {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O)
    (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    {h K e:Expression} (hh:h.zam O) (hK:K.zam O)
    (he:e.zam O):(zox Y C X₀ V h K e).zam O:=by
  have hb (b:ℝ × ℝ):ContDiffOn ℝ ∞ (zmX Y C X₀ V b) (O ×ˢ Set.univ):=
    ((hX.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV).inner ℝ
      ((zy5 hY hC contDiffOn_const hd).comp contDiffOn_fst (fun _ hz=>hz.1))
  exact zGJ he (zqT hO
    ⟨zlA (hb (1,0)) hh,zlA (hb (0,1)) (zGH hO hK)⟩)
lemma ZRt {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) (v:Fin 2) {h j e:Expression}
    (hh:h.zam O) (hj:j.zam O) (he:e.zam O):
    (zt8 Y C X₀ V q L v h j e).zam O:=by
  have hH:=zBE hO hh
  have hK:=zGJ (zlB hO v hH) hj
  exact ⟨ZRx hY hC hd L hH hK,
    zBE hO (Zf2 hO hV hq hqp hcircle L
      (Zf1 hO hY hC hX hV hd hh hK he))⟩
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZHc (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression):
    (zom Y C L H K).order≤ max 2 (max H.order K.order):=by
  exact max_le ((zsy _ _).trans (by simp only [order]; omega))
    ((zsy _ _).trans (by simp only [order]; omega))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZEb (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression):
    (zom Y C L H K).loss≤ max H.loss K.loss:=by
  exact max_le ((zun _ _).trans (by simp only [loss,zero_add]; omega))
    ((zun _ _).trans (by simp only [loss,zero_add]; omega))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZG6 (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K e:Expression):
    (zox Y C X₀ V h K e).order≤ max 2 (max h.order (max K.order e.order)):=by
  unfold zox
  rw [zMT,zAu]
  exact max_le (by omega) (max_le
    ((zsy _ _).trans (by simp only [order]; omega))
    ((zsy _ _).trans (by simp only [order,zMQ]; omega)))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZD3 (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K e:Expression):
    (zox Y C X₀ V h K e).loss≤ max h.loss (max K.loss e.loss):=by
  unfold zox
  rw [zL7,ZD5]
  exact max_le (by omega) (max_le
    ((zun _ _).trans (by simp only [loss,zero_add]; omega))
    ((zun _ _).trans (by simp only [loss,zero_add,ZD2]; omega)))
omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZzF (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (q:LowJet→ ℝ) (L:E→L[ℝ] ℝ) (v:Fin 2) (h j e:Expression)
    (N R:ℕ) (hN:2≤ N) (hh:h.order≤ N) (hj:j.order≤ N) (he:e.order≤ N)
    (lh:h.loss≤ R) (lj:j.loss≤ R) (le:e.loss≤ R):
    (zt8 Y C X₀ V q L v h j e).order≤ N + 1∧
      (zt8 Y C X₀ V q L v h j e).loss≤ R + 1:=by
  have ho:=zm2 v h.primitive
  have hl:=zEU v h.primitive
  have hos:=ZHc Y C L h.primitive ((h.primitive.slow v).sub j)
  have hls:=ZEb Y C L h.primitive ((h.primitive.slow v).sub j)
  have hor:=ZG6 Y C X₀ V h ((h.primitive.slow v).sub j) e
  have hlr:=ZD3 Y C X₀ V h ((h.primitive.slow v).sub j) e
  simp only [zMS,zMT,zZX,zL7] at ho hl hos hls hor hlr
  constructor
  · change max (zom Y C L h.primitive ((h.primitive.slow v).sub j)).order _≤ _
    rw [zMS,ZG7]
    omega
  · change max (zom Y C L h.primitive ((h.primitive.slow v).sub j)).loss _≤ _
    rw [zZX,ZD4]
    omega
end Expression
end JP
end SR
end
section
open MeasureTheory Filter
open scoped ContDiff Topology
namespace SR
namespace JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma Zgs (Y C:E) (a b:ℝ):
    zeq Y C (a,b)=a • zeq Y C (1,0) + b • zeq Y C (0,1):=by
  have hp:(a,b)=a • ((1,0):ℝ × ℝ) + b • ((0,1):ℝ × ℝ):=by
    ext <;> simp
  conv_lhs=>rw [hp,map_add,map_smul,map_smul]
namespace Expression
lemma ZvC (Y C:LowJet→ E) (L:E→L[ℝ] ℝ) (H K:Expression)
    (G:Base→ Space) (p:Base) (t:ℝ):
    (zom Y C L H K).eval G (p,t)=
      L (zeq (Y (lowJet G p)) (C (lowJet G p)) (H.eval G (p,t),K.eval G (p,t))):=by
  conv_rhs=>rw [Zgs]
  simp only [zom,eval,eval_mul,zGP,
    map_add,map_smul,smul_eq_mul]
  ring
lemma Zvy (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    (h K:Expression) (G:Base→ Space) (p:Base) (t:ℝ):
    (Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
      ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K)).eval G (p,t)=
    inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (t:Period))
      (zeq (Y (lowJet G p)) (C (lowJet G p)) (h.eval G (p,t),K.eval G (p,t))):=by
  conv_rhs=>rw [Zgs]
  simp only [eval,eval_mul,zmX,
    inner_add_right,inner_smul_right]
  ring
lemma Zvs {O:Set LowJet} (hO:IsOpen O)
    (Y C X₀:LowJet→ E) (V:LowJet→ C(Period,E))
    {h K e:Expression} (hh:h.zam O) (hK:K.zam O)
    (hb: ∀ b:ℝ × ℝ,ContDiffOn ℝ ∞ (zmX Y C X₀ V b) (O ×ˢ Set.univ))
    (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (zox Y C X₀ V h K e).eval G (p,t)=
      let a:=fun s:ℝ=>inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (s:Period))
        (zeq (Y (lowJet G p)) (C (lowJet G p))
          (h.eval G (p,s),deriv (fun u=>K.eval G (p,u)) s))
      e.eval G (p,t) - (a t - ∫ s in 0..1,a s):=by
  let f:Expression:=Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
    ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K.angle)
  have hf:f.zam O:=
    ⟨zlA (hb (1,0)) hh,zlA (hb (0,1)) (zGH hO hK)⟩
  have ha (s:ℝ):f.eval G (p,s)=
      inner ℝ (X₀ (lowJet G p) + V (lowJet G p) (s:Period))
        (zeq (Y (lowJet G p)) (C (lowJet G p))
          (h.eval G (p,s),deriv (fun u=>K.eval G (p,u)) s)):=by
    rw [show f=Expression.add ((Expression.coeff (zmX Y C X₀ V (1,0))).mul h)
      ((Expression.coeff (zmX Y C X₀ V (0,1))).mul K.angle) from rfl,
      Zvy,zWf hO hK G hp]
  change (e.sub f.fluct).eval G (p,t)=_
  rw [eval_sub]
  rw [zWi hO hf G hp,ha]
  simp only [ha]
lemma ZvE {O:Set LowJet} {S:Set Base} (hO:IsOpen O) (hS:IsOpen S)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (v:Fin 2) {h j:Expression} (hh:h.zam O) {p:Base} (hp:p∈ S) (t:ℝ):
    ((h.primitive.slow v).sub j).eval G (p,t)=
      fderiv ℝ (fun x=>zbT.primitive (fun s=>h.eval G (x,s)) t)
        p (cvV v) - j.eval G (p,t):=by
  rw [eval_sub,zD7 hO hS hG hQ v (zBE hO hh) hp]
  have heq:(fun x=>h.primitive.eval G (x,t))=ᶠ[nhds p]
      (fun x=>zbT.primitive (fun s=>h.eval G (x,s)) t):=by
    filter_upwards [hS.mem_nhds hp] with x hx
    exact zD5 hO hh G (hQ hx) t
  rw [heq.fderiv_eq]
end Expression
end JP
end SR
end
section
open MeasureTheory
open scoped ContDiff
namespace SR
namespace JP
open zeH zaR
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZNn (V:C(Period,E)) (q:ℝ) {f:ℝ→ ℝ}
    (hf:Continuous f):Continuous (zls V q f):=by
  have hv:Continuous (fun t:ℝ=>V (t:Period)):=
    V.continuous.comp (AddCircle.continuous_mk' 1)
  exact continuous_const.smul ((hf.add (((hv.sub continuous_const).inner continuous_const).div_const q)).smul hv
    |>.sub continuous_const)
variable [CompleteSpace E]
lemma Zdm (L:E→L[ℝ] ℝ) {f:ℝ→ E} (hf:Continuous f) (t:ℝ):
    L (zbT.primitive f t)=zbT.primitive (fun s=>L (f s)) t:=by
  have hr (s:ℝ):L (zbT.zit f s)=
      zbT.zit (fun u=>L (f u)) s:=
    (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 s)).symm
  simp only [zbT.primitive,map_sub,hr]
  rw [← L.intervalIntegral_comp_comm
    ((zbT.zxs hf).intervalIntegrable 0 1)]
  simp only [hr]
variable [FiniteDimensional ℝ E]
namespace Expression
lemma Zvr {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) {h K e:Expression}
    (hh:h.zam O) (hK:K.zam O) (he:e.zam O)
    (G:Base→ Space) {p:Base} (hp:lowJet G p∈ O) (t:ℝ):
    (Expression.add (zom Y C L h.primitive K)
      ((zox Y C X₀ V h K e).covariance V q L).primitive).eval G (p,t)=
    L (zyw (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
      (V (lowJet G p)) (q (lowJet G p))
      (fun s=>h.eval G (p,s)) (fun s=>K.eval G (p,s)) (fun s=>e.eval G (p,s)) t):=by
  let r:=zox Y C X₀ V h K e
  have hr:r.zam O:=Zf1 hO hY hC hX hV hd hh hK he
  have hw:=Zf2 hO hV hq hqp hcircle L hr
  have hb (b:ℝ × ℝ):ContDiffOn ℝ ∞ (zmX Y C X₀ V b) (O ×ˢ Set.univ):=
    ((hX.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV).inner ℝ
      ((zy5 hY hC contDiffOn_const hd).comp contDiffOn_fst (fun _ hz=>hz.1))
  have hs (s:ℝ):r.eval G (p,s)=
      zyx (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
        (V (lowJet G p)) (fun u=>h.eval G (p,u)) (fun u=>K.eval G (p,u))
        (fun u=>e.eval G (p,u)) s:=
    Zvs hO Y C X₀ V hh hK hb G hp s
  have hf:Continuous (fun s=>r.eval G (p,s)):=(zoS hO hr G hp).continuous
  have hW:=ZNn (V (lowJet G p)) (q (lowJet G p)) hf
  change (zom Y C L h.primitive K).eval G (p,t) +
    (r.covariance V q L).primitive.eval G (p,t)=_
  rw [ZvC,zD5 hO hh G hp,zD5 hO hw G hp]
  simp only [zyw,map_add]
  have heq:(fun s=>r.eval G (p,s))=
      zyx (Y (lowJet G p)) (C (lowJet G p)) (X₀ (lowJet G p))
        (V (lowJet G p)) (fun u=>h.eval G (p,u)) (fun u=>K.eval G (p,u))
        (fun u=>e.eval G (p,u)):=funext hs
  rw [← heq,Zdm L hW]
  congr 1
  congr 1
  funext s
  exact zWg hO V q L hr G hp s
end Expression
end JP
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace JP
namespace Expression
open zaR zeH
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
lemma Zvv {O:Set LowJet} {S:Set Base} (hO:IsOpen O) (hS:IsOpen S)
    {Y C X₀:LowJet→ E} {V:LowJet→ C(Period,E)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (L:E→L[ℝ] ℝ) (v:Fin 2) {h j e:Expression}
    (hh:h.zam O) (hj:j.zam O) (he:e.zam O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hf jf ef:Base→ C(Period,ℝ))
    (hhr: ∀ p∈ S,∀ t:ℝ,h.eval G (p,t)=hf p (t:Period))
    (hjr: ∀ p∈ S,∀ t:ℝ,j.eval G (p,t)=jf p (t:Period))
    (her: ∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=ef p (t:Period))
    {p:Base} (hp:p∈ S) (t:ℝ):
    (zt8 Y C X₀ V q L v h j e).eval G (p,t)=
      L (zzM (cvV v) (fun x=>Y (lowJet G x))
        (fun x=>C (lowJet G x)) (fun x=>X₀ (lowJet G x))
        (fun x=>V (lowJet G x)) (fun x=>q (lowJet G x)) hf jf ef (p,t)):=by
  let K:=(h.primitive.slow v).sub j
  have hK:K.zam O:=
    zGJ (zlB hO v (zBE hO hh)) hj
  have hk:(fun s=>K.eval G (p,s))=fun s:ℝ=>
      fderiv ℝ (fun x=>zbT.primitive (fun u:ℝ=>hf x (u:Period)) s)
        p (cvV v) - jf p (s:Period):=by
    funext s
    rw [show K=(h.primitive.slow v).sub j from rfl,
      ZvE hO hS hG hQ v hh hp,hjr p hp s]
    have heq:(fun x=>zbT.primitive (fun u=>h.eval G (x,u)) s)=ᶠ[𝓝 p]
        (fun x=>zbT.primitive (fun u:ℝ=>hf x (u:Period)) s):=by
      filter_upwards [hS.mem_nhds hp] with x hx
      rw [show (fun u=>h.eval G (x,u))=(fun u:ℝ=>hf x (u:Period)) from
        funext (hhr x hx)]
    rw [heq.fderiv_eq]
  have hhp:(fun s=>h.eval G (p,s))=(fun s:ℝ=>hf p (s:Period)):=
    funext (hhr p hp)
  have hep:(fun s=>e.eval G (p,s))=(fun s:ℝ=>ef p (s:Period)):=
    funext (her p hp)
  change (Expression.add (zom Y C L h.primitive K)
    ((zox Y C X₀ V h K e).covariance V q L).primitive).eval G (p,t)=_
  rw [Zvr hO hY hC hX hV hd hq hqp hcircle L hh hK he G (hQ hp),
    hhp,hep,hk]
  rfl
end Expression
end JP
end SR
end
section
open scoped ContDiff Topology BigOperators
namespace SR
namespace JP
open zbm zha
namespace zaD
public def zam (O:Set LowJet) (R:zaD):Prop:=
  ∀ i,(R i).zam O
public def mean (R:zaD):zaD:=fun i=>(R i).mean
public def primitive (R:zaD):zaD:=fun i=>(R i).primitive
lemma zu6 {O:Set LowJet} {R T:zaD}
    (hR:R.zam O) (hT:T.zam O):(R.dot T).zam O:=by
  apply Expression.zxP
  intro i _
  exact Expression.zlA (hR i) (hT i)
lemma zuD {R T:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ i,(R i).order≤ N) (hT: ∀ i,(T i).order≤ N):(R.dot T).order≤ N:=by
  apply Expression.zw9 _ _ _ hN
  intro i _
  exact (Expression.zsy _ _).trans (max_le (hR i) (hT i))
lemma zm2 {R:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ i,(R i).order≤ N) (v:Fin 2): ∀ i,(R.slow v i).order≤ N + 1:=by
  intro i
  have hi:=hR i
  exact (Expression.zm2 v (R i)).trans (by omega)
lemma zBn {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:Represents G R U)
    (hT:Represents G T W):Represents G (R.add T) (U + W):=by
  intro i p hp t
  simp only [add,Expression.eval,hR i p hp t,hT i p hp t,Family.add_apply]
  rfl
lemma Zvu {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:Represents G R U)
    (hT:Represents G T W) {p:Base} (hp:p∈ S) (t:ℝ):
    (R.dot T).eval G (p,t)=inner ℝ (U.val p (t:zaR.Period))
      (W.val p (t:zaR.Period)):=by
  rw [dot,Expression.ztX,← List.sum_toFinset _ Finset.univ.nodup_toList,
    Finset.toList_toFinset]
  simp only [Expression.eval_mul,hR _ p hp t,hT _ p hp t]
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  change (∑ i:Fin 4,U.val p (t:zaR.Period) i *
    W.val p (t:zaR.Period) i)=
    ∑ i:Fin 4,W.val p (t:zaR.Period) i * U.val p (t:zaR.Period) i
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
lemma zqM {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U) (v:Fin 2):Represents G (R.slow v) (U.slow (cvV v)):=by
  intro i p hp t
  rw [slow,Expression.zD7 hO S.isOpen hG hQ v (hRs i) hp]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  have heq:(fun x=>(R i).eval G (x,t))=ᶠ[𝓝 p]
      (fun x=>L (U.val x (t:zaR.Period))):=by
    filter_upwards [S.isOpen.mem_nhds hp] with x hx
    exact hR i x hx t
  rw [heq.fderiv_eq]
  have hU:DifferentiableAt ℝ (fun x=>U.val x (t:zaR.Period)) p:=
    ((U.smooth.contDiffAt ((S.isOpen.prod isOpen_univ).mem_nhds ⟨hp,Set.mem_univ t⟩)).comp p
      (contDiff_id.prodMk contDiff_const).contDiffAt).differentiableAt (by simp)
  change fderiv ℝ (L ∘ fun x=>U.val x (t:zaR.Period)) p
    (cvV v)=_
  rw [(L.hasFDerivAt.comp p hU.hasFDerivAt).fderiv]
  rw [Family.zmj U (cvV v) hp t,
    ← zeT.ziL S.isOpen U.smooth hp]
  rfl
lemma Zey {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U):Represents G R.angle U.angle:=by
  intro i p hp t
  rw [angle,Expression.zWf hO (hRs i) G (hQ hp)]
  have heq:(fun s=>(R i).eval G (p,s))=
      (fun s:ℝ=>U.val p (s:zaR.Period) i):=funext (hR i p hp)
  rw [heq]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  exact (L.hasFDerivAt.comp_hasDerivAt t (U.zji hp t)).deriv
lemma ZOO {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U):Represents G R.mean U.zte:=by
  intro i p hp t
  rw [mean,Expression.zKM hO (hRs i) G (hQ hp)]
  simp only [hR i p hp,Family.zvp]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  change (∫ s in (0:ℝ)..1,L (U.val p (s:zaR.Period)))=
    L (zaR.average (U.val p))
  have hInt:IntervalIntegrable (fun s:ℝ=>U.val p (s:zaR.Period))
      MeasureTheory.volume 0 1:=
    ((U.val p).continuous.comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1
  rw [L.intervalIntegral_comp_comm hInt,zbT.zfJ]
  rfl
lemma ZOQ {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O)
    (hR:Represents G R U) (hm: ∀ p∈ S,zaR.average (U.val p)=0):
    Represents G R.primitive (U.primitive hm):=by
  intro i p hp t
  rw [primitive,Expression.zD5 hO (hRs i) G (hQ hp)]
  have heq:(fun s=>(R i).eval G (p,s))=
      (fun s:ℝ=>U.val p (s:zaR.Period) i):=funext (hR i p hp)
  rw [heq,Family.primitive,Family.zj2 _ _ hp,
    zeT.zog _ _ _ _ _ hp]
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj i
  exact (Zdm L ((U.val p).continuous.comp (AddCircle.continuous_mk' 1)) t).symm
end zaD
end JP
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace zbm
open zaR zeT
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {v:A} (g:Geometry (E:=E) O v)
lemma Zxa (h j e:Family O ℝ)
    (hh: ∀ p∈ O,average (h.val p)=0) (hj: ∀ p∈ O,average (j.val p)=0)
    (he: ∀ p∈ O,average (e.val p)=0):
    ∃ U:Family O E,(∀ p∈ O,average (U.val p)=0)∧
      g.transverse.inner U.angle=h∧
      g.transverse.inner (U.slow v)=j∧
      (g.longitudinal.inner U.angle).fluct=e∧
      (∀ Z:Set A,IsOpen Z→ Z ⊆ O→ (∀ p∈ Z,h.val p=0)→
        (∀ p∈ Z,j.val p=0)→ (∀ p∈ Z,e.val p=0)→ ∀ p∈ Z,U.val p=0)∧
      (∀ p∈ O,∀ t:ℝ,U.val p (t:Period)=
        zeH.zzM v g.Y g.C g.X₀ g.V.val g.q h.val j.val e.val (p,t)):=by
  obtain ⟨U,D,hUs,_,hU0,hUd,hYd,hYs,hX,hzero,hformula⟩:=
    zeH.Zgp O O.isOpen v g.plane g.Y g.C g.X₀
      g.smoothY g.smoothC g.smoothX₀ g.derivativeY g.gram_ne
      g.perpY g.perpC g.perpX₀ g.V.val g.V_mem g.V.smooth
      g.q g.smoothq g.q_pos g.circle h.val j.val e.val h.smooth j.smooth e.smooth hh hj he
  let U':Family O E:=Family.ofLocal U hUs
  have hval (p:A) (hp:p∈ O):U'.val p=U p:=by
    ext t
    exact Family.zj2 U hUs hp t
  have hangle (p:A) (hp:p∈ O) (t:Period):U'.angle.val p t=D p t:=by
    refine Quotient.inductionOn' t ?_
    intro x
    have hd:=U'.zji hp x
    simp only [hval p hp] at hd
    exact hd.unique (hUd p hp x)
  refine ⟨U',?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [hval p hp]
    exact hU0 p hp
  · apply Family.ext; intro p hp t
    simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,hangle p hp]
    exact hYd p hp t
  · apply Family.ext; intro p hp t
    refine Quotient.inductionOn' t ?_
    intro x
    simp only [Family.inner_apply,transverse,Family.zjp _ _ hp,Family.zmj _ _ hp]
    rw [← ziL O.isOpen U'.smooth hp]
    have hv:(fun q=>U'.val q (x:Period))=ᶠ[𝓝 p] fun q=>U q (x:Period):=by
      filter_upwards [O.isOpen.mem_nhds hp] with q hq
      rw [hval q hq]
    rw [hv.fderiv_eq,ziL O.isOpen hUs hp]
    exact hYs p hp x
  · apply Family.ext; intro p hp t
    have hinner:(g.longitudinal.inner U'.angle).val p=
        ⟨fun t=>inner ℝ (g.X₀ p + g.V.val p t) (D p t),
          (continuous_const.add (g.V.val p).continuous).inner (D p).continuous⟩:=by
      ext s
      simp only [Family.inner_apply,longitudinal,Family.add_apply,Family.zjp _ _ hp,hangle p hp]
      rfl
    simp only [Family.zoV,fluctuation,hinner]
    exact congrFun (hX p hp) t
  · intro Z hZ hZO hhZ hjZ heZ p hp
    rw [hval p (hZO hp)]
    exact hzero Z hZ hZO hhZ hjZ heZ p hp
  · intro p hp t
    rw [hval p hp]
    exact hformula p hp t
end Geometry
end zbm
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace JP
open zaR zbm
lemma ZwH {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    {h j e:Expression} (hh:h.zam O) (hj:j.zam O) (he:e.zam O)
    (hf jf ef:Family S ℝ)
    (hhr: ∀ p∈ S,∀ t:ℝ,h.eval G (p,t)=hf.val p (t:Period))
    (hjr: ∀ p∈ S,∀ t:ℝ,j.eval G (p,t)=jf.val p (t:Period))
    (her: ∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=ef.val p (t:Period))
    (hh0: ∀ p∈ S,average (hf.val p)=0)
    (hj0: ∀ p∈ S,average (jf.val p)=0)
    (he0: ∀ p∈ S,average (ef.val p)=0):
    ∃ U:Family S R4,
      (∀ p∈ S,average (U.val p)=0)∧
      g.transverse.inner U.angle=hf∧
      g.transverse.inner (U.slow (cvV v))=jf∧
      (g.longitudinal.inner U.angle).fluct=ef∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,hf.val p=0)→
        (∀ p∈ Z,jf.val p=0)→ (∀ p∈ Z,ef.val p=0)→ ∀ p∈ Z,U.val p=0)∧
      zaD.Represents G
        (fun i=>Expression.zt8 Y C X₀ V q (EuclideanSpace.proj i) v h j e) U:=by
  obtain ⟨U,hU0,hUa,hUs,hUfl,hUz,hform⟩:=g.Zxa hf jf ef hh0 hj0 he0
  refine ⟨U,hU0,hUa,hUs,hUfl,hUz,?_⟩
  intro i p hp t
  rw [Expression.Zvv hO S.isOpen hY hC hX hV hd hq hqp hcircle
    (EuclideanSpace.proj i) v hh hj he hG hQ hf.val jf.val ef.val hhr hjr her hp]
  change (EuclideanSpace.proj i) (zeH.zzM (cvV v)
    (fun x=>Y (lowJet G x)) (fun x=>C (lowJet G x)) (fun x=>X₀ (lowJet G x))
    (fun x=>V (lowJet G x)) (fun x=>q (lowJet G x)) hf.val jf.val ef.val (p,t))=
      (EuclideanSpace.proj i) (U.val p (t:Period))
  rw [hform p hp t]
  unfold zeH.zzM
  rw [hYg p hp,hCg p hp,hXg p hp,hVg p hp,hqg p hp]
end JP
end SR
end
section
open scoped BigOperators
namespace SR
namespace JP
namespace Expression
open zbm zaR
public def Represents {S:TopologicalSpace.Opens Base} (G:Base→ Space)
    (e:Expression) (f:Family S ℝ):Prop:=
  ∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=f.val p (t:Period)
@[simp] lemma ZvB (a:ℝ) (e:Expression) (G:Base→ Space) (z:Base × ℝ):
    (e.scale a).eval G z=a * e.eval G z:=zKL e G (fun _=>a) z
@[simp] lemma zFh (a:ℝ) (e:Expression):(e.scale a).order=e.order:=zsx _ _
@[simp] lemma Xq1 (a:ℝ) (e:Expression):(e.scale a).loss=e.loss:=zsl _ _
lemma zu8 {O:Set LowJet} (a:ℝ) {e:Expression} (he:e.zam O):
    (e.scale a).zam O:=zu7 e _ (fun _ hc=>contDiffOn_const.mul hc) he
lemma zBn {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {e f:Expression} {U W:Family S ℝ} (he:Represents G e U) (hf:Represents G f W):
    Represents G (.add e f) (U + W):=by
  intro p hp t
  simp only [eval,he p hp t,hf p hp t,Family.add_apply]
lemma zGr {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {e:Expression} {U:Family S ℝ} (he:Represents G e U) (a:ℝ):
    Represents G (e.scale a) (a • U):=by
  intro p hp t
  simp only [ZvB,he p hp t,Family.smul_apply,smul_eq_mul]
lemma zOp {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O)
    {e:Expression} {U:Family S ℝ} (hs:e.zam O) (he:Represents G e U):
    Represents G e.fluct U.fluct:=by
  intro p hp t
  rw [zWi hO hs G (hQ hp)]
  simp only [he p hp,Family.zoV,fluctuation]
  rw [zbT.zfJ]
  rfl
lemma zBo {ι:Type*} {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    (a:Finset ι) {e:ι→ Expression} {U:ι→ Family S ℝ}
    (he: ∀ i∈ a,Represents G (e i) (U i)):
    Represents G (ziy a e) (∑ i∈ a,U i):=by
  classical
  intro p hp t
  rw [ziy,ztX,← List.sum_toFinset _ a.nodup_toList,Finset.toList_toFinset,
    Family.sum_apply]
  exact Finset.sum_congr rfl (fun i hi=>he i hi p hp t)
lemma zAv {ι:Type*} (a:Finset ι) (e:ι→ Expression) (N:ℕ)
    (hN:2≤ N) (he: ∀ i∈ a,(e i).order≤ N):(ziy a e).order≤ N:=by
  apply zw9 _ _ _ hN
  intro i hi
  exact he i (Finset.mem_toList.mp hi)
lemma zu1 {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:zaD.Represents G R U)
    (hT:zaD.Represents G T W):Represents G (R.dot T) (U.inner W):=by
  intro p hp t
  rw [zaD.Zvu hR hT hp,Family.inner_apply]
end Expression
end JP
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace JP
open zaR zbm
lemma ZwF {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    {b c d:Expression} (hb:b.zam O) (hc:c.zam O) (hdp:d.zam O)
    (bf cf df:Family S ℝ)
    (hbr:Expression.Represents G b bf) (hcr:Expression.Represents G c cf)
    (hdr:Expression.Represents G d df):
    ∃ U:Family S R4,
      (∀ p∈ S,average (U.val p)=0)∧
      (g.transverse.inner U.angle + bf).fluct=0∧
      (g.longitudinal.inner U.angle + cf).fluct=0∧
      ((2:ℝ) • g.transverse.inner (U.slow (cvV v)) + df).fluct=0∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,bf.val p=0)→
        (∀ p∈ Z,cf.val p=0)→ (∀ p∈ Z,df.val p=0)→ ∀ p∈ Z,U.val p=0)∧
      zaD.Represents G
        (fun i=>Expression.zt8 Y C X₀ V q (EuclideanSpace.proj i) v
          (b.fluct.scale (-1)) (d.fluct.scale (-1 / 2)) (c.fluct.scale (-1))) U:=by
  have hmean (a:ℝ) (f:Family S ℝ) (p:Base) (_:p∈ S):
      average ((a • f.fluct).val p)=0:=by
    change average (fun t=>a • f.fluct.val p t)=0
    rw [zpH,f.zzH,smul_zero]
  have hbs:=Expression.zu8 (-1) (Expression.zqT hO hb)
  have hcs:=Expression.zu8 (-1) (Expression.zqT hO hc)
  have hds:=Expression.zu8 (-1 / 2) (Expression.zqT hO hdp)
  have hbr':=Expression.zGr (Expression.zOp hO hQ hb hbr) (-1)
  have hcr':=Expression.zGr (Expression.zOp hO hQ hc hcr) (-1)
  have hdr':=Expression.zGr (Expression.zOp hO hQ hdp hdr) (-1 / 2)
  obtain ⟨U,hU0,hYf,hYs,hXf,hzero,hrep⟩:=ZwH hO v g
    hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg hbs hds hcs
    ((-1:ℝ) • bf.fluct) ((-1 / 2:ℝ) • df.fluct) ((-1:ℝ) • cf.fluct)
    hbr' hdr' hcr' (hmean _ _) (hmean _ _) (hmean _ _)
  refine ⟨U,hU0,?_,?_,?_,?_,hrep⟩
  · rw [Family.zt4,hYf,Family.zqc,Family.zzG]
    module
  · rw [Family.zt4,hXf]
    module
  · rw [Family.zt4,Family.zqc,hYs,Family.zqc,Family.zzG]
    module
  · intro Z hZ hZS hbZ hcZ hdZ
    have hz (a:ℝ) (f:Family S ℝ) (hf: ∀ p∈ Z,f.val p=0):
        ∀ p∈ Z,(a • f.fluct).val p=0:=by
      intro p hp
      change a • f.fluct.val p=0
      rw [f.zXw (hf p hp),smul_zero]
    exact hzero Z hZ hZS (hz _ _ hbZ) (hz _ _ hdZ) (hz _ _ hcZ)
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zbq
lemma zFi {U:ℕ→ zaD} {r i:ℕ}
    (hi:1≤ i) (hir:i < r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dx:Fin 2) (a:Fin 4):
    (zgd dx U i a).order≤ 2 * i + 2:=by
  have hp:=Expression.zm2 dx (U (i - 1) a)
  have hprev:=hU (i - 1) (by omega) a
  have hcur:=hU i hir a
  change max ((U (i - 1) a).slow dx).order ((U i a).angle).order≤ _
  rw [Expression.zMQ]
  omega
lemma zAw {U:ℕ→ zaD} {r i:ℕ}
    (hi:1≤ i) (hir:i≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dy:Fin 2) (a:Fin 4):
    (zeG dy U i a).order≤ 2 * i + 1:=by
  have hp:=Expression.zm2 dy (U (i - 1) a)
  have hprev:=hU (i - 1) (by omega) a
  exact hp.trans (by omega)
lemma ZHg {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dx:Fin 2):
    (zjI dx U r).order≤ 2 * r:=by
  apply Expression.zAv _ _ _ (by omega)
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  apply zaD.zuD (by omega)
  · intro a
    exact (zFi hi hir hU dx a).trans (by omega)
  · intro a
    exact (zFi (by omega) (by omega) hU dx a).trans (by omega)
lemma ZHh {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dx dy:Fin 2):
    (zkl dx dy U r).order≤ 2 * r:=by
  apply Expression.zAv _ _ _ (by omega)
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  apply zaD.zuD (by omega)
  · intro a
    exact (zFi hi hir hU dx a).trans (by omega)
  · intro a
    exact (zAw (by omega) (by omega) hU dy a).trans (by omega)
lemma ZHj {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (dy:Fin 2):
    (zhW dy U (r + 1)).order≤ 2 * r + 1:=by
  apply Expression.zAv _ _ _ (by omega)
  intro i hi
  obtain ⟨hi,hir⟩:=Finset.mem_Ico.mp hi
  apply zaD.zuD (by omega)
  · intro a
    exact (zAw hi (by omega) hU dy a).trans (by omega)
  · intro a
    exact (zAw (by omega) (by omega) hU dy a).trans (by omega)
lemma zGs {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dx:Fin 2) (i:ℕ):
    zaD.Represents G (zgd dx U i)
      (zbm.zgd (cvV dx) W i):=
  zaD.zBn
    (zaD.zqM hO hG hQ (hUs _) (hU _) dx)
    (zaD.Zey hO hQ (hUs _) (hU _))
lemma zBq {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dy:Fin 2) (i:ℕ):
    zaD.Represents G (zeG dy U i)
      (zbm.zeG (cvV dy) W i):=
  zaD.zqM hO hG hQ (hUs _) (hU _) dy
lemma ZOV {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dx:Fin 2) (r:ℕ):
    Expression.Represents G (zjI dx U r)
      (zbm.zjI (cvV dx) W r):=by
  apply Expression.zBo
  intro i _
  exact Expression.zu1 (zGs hO hG hQ hUs hU dx i)
    (zGs hO hG hQ hUs hU dx (r - i))
lemma ZOW {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dx dy:Fin 2) (r:ℕ):
    Expression.Represents G (zkl dx dy U r)
      (zbm.zkl (cvV dx) (cvV dy) W r):=by
  apply Expression.zBo
  intro i _
  exact Expression.zu1 (zGs hO hG hQ hUs hU dx i)
    (zBq hO hG hQ hUs hU dy (r - i))
lemma ZOY {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {U:ℕ→ zaD} {W:ℕ→ zbm.Family S R4}
    (hUs: ∀ j,(U j).zam O)
    (hU: ∀ j,zaD.Represents G (U j) (W j)) (dy:Fin 2) (r:ℕ):
    Expression.Represents G (zhW dy U r)
      (zbm.zhW (cvV dy) W r):=by
  apply Expression.zBo
  intro i _
  exact Expression.zu1 (zBq hO hG hQ hUs hU dy i)
    (zBq hO hG hQ hUs hU dy (r - i))
end zbq
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zbq
lemma zGO {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dx:Fin 2) (i:ℕ):
    (zgd dx U i).zam O:=by
  intro a
  exact ⟨Expression.zlB hO dx (hU _ _),
    Expression.zGH hO (hU _ _)⟩
lemma zBG {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dy:Fin 2) (i:ℕ):
    (zeG dy U i).zam O:=by
  intro a
  exact Expression.zlB hO dy (hU _ _)
lemma ZR4 {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dx:Fin 2) (r:ℕ):
    (zjI dx U r).zam O:=by
  apply Expression.zsW
  intro i _
  exact zaD.zu6 (zGO hO hU dx i)
    (zGO hO hU dx (r - i))
lemma ZR5 {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dx dy:Fin 2) (r:ℕ):
    (zkl dx dy U r).zam O:=by
  apply Expression.zsW
  intro i _
  exact zaD.zu6 (zGO hO hU dx i)
    (zBG hO hU dy (r - i))
lemma Zgn {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) (dy:Fin 2) (r:ℕ):
    (zhW dy U r).zam O:=by
  apply Expression.zsW
  intro i _
  exact zaD.zu6 (zBG hO hU dy i)
    (zBG hO hU dy (r - i))
lemma Zgf {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) {X Y:zaD}
    (hX:X.zam O) (hY:Y.zam O) (dx dy:Fin 2) (r:ℕ):
    (zw2 X Y dx dy U r).zam O:=
  ⟨⟨zaD.zu6 hX (zBG hO hU dy r),
    zaD.zu6 hY (fun a=>Expression.zlB hO dx (hU _ a))⟩,
    ZR5 hO hU dx dy r⟩
lemma Zgd {O:Set LowJet} (hO:IsOpen O) {U:ℕ→ zaD}
    (hU: ∀ j,(U j).zam O) {X:zaD}
    (hX:X.zam O) (dx:Fin 2) (r:ℕ):
    (zwU X dx U r).zam O:=
  ⟨zaD.zu6 hX (fun a=>Expression.zlB hO dx (hU _ a)),
    Expression.zu8 _ (ZR4 hO hU dx r)⟩
lemma Zzj {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2)
    {X Y:zaD} (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (dx dy:Fin 2):
    (zw2 X Y dx dy U r).order≤ 2 * r + 1∧
      (zwU X dx U r).order≤ 2 * r + 1∧
      (zBU dy U r).order≤ 2 * r + 1:=by
  have hprev: ∀ a,((U (r - 1)).slow dx a).order≤ 2 * r + 1:=by
    intro a
    have hd:=Expression.zm2 dx (U (r - 1) a)
    have hp:=hU (r - 1) (by omega) a
    exact hd.trans (by omega)
  have hXslow:=zaD.zuD (by omega:2≤ 2 * r + 1)
    (fun a=>(hX a).trans (by omega)) hprev
  have hYslow:=zaD.zuD (by omega:2≤ 2 * r + 1)
    (fun a=>(hY a).trans (by omega)) hprev
  have hXy:=zaD.zuD (by omega:2≤ 2 * r + 1)
    (fun a=>(hX a).trans (by omega)) (zAw hr (le_refl r) hU dy)
  have hxy:=ZHh hr hU dx dy
  have hxx:=ZHg hr hU dx
  have hyy:=ZHj hr hU dy
  refine ⟨?_,?_,hyy⟩
  · change max (max _ _) _≤ _
    exact max_le (max_le hXy hYslow) (hxy.trans (by omega))
  · change max _ ((zjI dx U r).scale (1 / 2)).order≤ _
    rw [Expression.zFh]
    exact max_le hXslow (hxx.trans (by omega))
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbq
open Expression
lemma ZHd {Y C X₀:LowJet→ R4} {V:LowJet→ C(zaR.Period,R4)}
    {q:LowJet→ ℝ} {dx dy:Fin 2} {U:ℕ→ zaD} {r:ℕ} (hr:1≤ r)
    (hU: ∀ j < r,∀ a,(U j a).order≤ 2 * j + 2) (a:Fin 4):
    (step Y C X₀ V q dx dy U r a).order≤ 2 * r + 2:=by
  have hs:=Zzj hr hU
    (X:=longitudinal X₀ V) (Y:=transverse Y) (fun _=>le_refl 2) (fun _=>le_refl 2) dx dy
  let h:=(zw2 (longitudinal X₀ V) (transverse Y) dx dy U r).fluct.scale (-1)
  let j:=(zBU dy U r).fluct.scale (-1 / 2)
  let e:=(zwU (longitudinal X₀ V) dx U r).fluct.scale (-1)
  have hh:h.order≤ 2 * r + 1:=by simpa only [h,zFh,zAu] using hs.1
  have hj:j.order≤ 2 * r + 1:=by simpa only [j,zFh,zAu] using hs.2.2
  have he:e.order≤ 2 * r + 1:=by simpa only [e,zFh,zAu] using hs.2.1
  have hb:=ZzF Y C X₀ V q (EuclideanSpace.proj a) dy h j e
    (2 * r + 1) (max h.loss (max j.loss e.loss)) (by omega) hh hj he
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  exact hb.1
lemma ztz (Y C X₀:LowJet→ R4)
    (V:LowJet→ C(zaR.Period,R4)) (q:LowJet→ ℝ)
    (dx dy:Fin 2) (n i:ℕ) (a:Fin 4):
    (coefficients Y C X₀ V q dx dy n i a).order≤ 2 * i + 2:=by
  induction n generalizing i a with
  | zero=>
    change ((Expression.coeff _).fluct.primitive).order≤ _
    simp only [zMS,zAu,order]
    omega
  | succ n ih=>
    by_cases hi:i=n + 1
    · subst i
      rw [coefficients,Function.update_self]
      exact ZHd (by omega) (fun j _ a=>ih j a) a
    · rw [coefficients,Function.update_of_ne hi]
      exact ih i a
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbq
open zaR
lemma zsX {O:Set LowJet} {X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)}
    (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ)):
    (longitudinal X₀ V).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  exact L.contDiff.comp_contDiffOn
    ((hX.comp contDiffOn_fst (fun _ hz=>hz.1)).add hV)
lemma zxR {O:Set LowJet} {Y:LowJet→ R4} (hY:ContDiffOn ℝ ∞ Y O):
    (transverse Y).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  have hi:ContDiffOn ℝ ∞ (fun Q=>Y Q a) O:=
    L.contDiff.comp_contDiffOn hY
  exact hi.comp contDiffOn_fst (fun _ hz=>hz.1)
lemma ZRR {O:Set LowJet} (hO:IsOpen O) {V:LowJet→ C(Period,R4)}
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ)):
    (initial V).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  have hc:(Expression.coeff (fun z=>V z.1 (z.2:Period) a)).zam O:=
    L.contDiff.comp_contDiffOn hV
  exact Expression.zBE hO (Expression.zqT hO hc)
lemma ZRZ {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {U:ℕ→ zaD} (hU: ∀ j,(U j).zam O) (dx dy:Fin 2) (r:ℕ):
    (step Y C X₀ V q dx dy U r).zam O:=by
  intro a
  apply Expression.ZRt hO hY hC hX hV hd hq hqp hcircle (EuclideanSpace.proj a) dy
  · exact Expression.zu8 _ (Expression.zqT hO
      (Zgf hO hU (zsX hX hV) (zxR hY) dx dy r))
  · exact Expression.zu8 _ (Expression.zqT hO (Zgn hO hU dy (r + 1)))
  · exact Expression.zu8 _ (Expression.zqT hO
      (Zgd hO hU (zsX hX hV) dx r))
lemma zC0 {O:Set LowJet} (hO:IsOpen O)
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    (dx dy:Fin 2) (n i:ℕ):
    (coefficients Y C X₀ V q dx dy n i).zam O:=by
  induction n generalizing i with
  | zero=>exact ZRR hO hV
  | succ n ih=>
    by_cases hi:i=n + 1
    · subst i
      rw [coefficients,Function.update_self]
      exact ZRZ hO hY hC hX hV hd hq hqp hcircle ih dx dy (n + 1)
    · rw [coefficients,Function.update_of_ne hi]
      exact ih i
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbm zaR
namespace zaD
public def sub (R T:zaD):zaD:=fun i=>(R i).sub (T i)
lemma ZOR {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {R T:zaD} {U W:Family S R4} (hR:Represents G R U)
    (hT:Represents G T W):Represents G (R.sub T) (U - W):=by
  intro i p hp t
  simp only [sub,Expression.eval_sub,hR i p hp t,hT i p hp t,Family.sub_apply]
  rfl
end zaD
namespace zbq
public def velocity (V:LowJet→ C(Period,R4)):zaD:=
  fun a=> .coeff (fun z=>V z.1 (z.2:Period) a)
lemma zOq {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {v:Base} (g:Geometry (E:=R4) S v) (X₀:LowJet→ R4) (V:LowJet→ C(Period,R4))
    (hX: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p)) (hV: ∀ p∈ S,g.V.val p=V (lowJet G p)):
    zaD.Represents G (longitudinal X₀ V) g.longitudinal:=by
  intro i p hp t
  change (X₀ (lowJet G p) + V (lowJet G p) (t:Period)) i=_
  rw [Geometry.longitudinal,Family.add_apply,Family.zjp _ _ hp,
    hX p hp,hV p hp]
lemma zBp {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {v:Base} (g:Geometry (E:=R4) S v) (Y:LowJet→ R4)
    (hY: ∀ p∈ S,g.Y p=Y (lowJet G p)):
    zaD.Represents G (transverse Y) g.transverse:=by
  intro i p hp t
  change Y (lowJet G p) i=_
  rw [Geometry.transverse,Family.zjp _ _ hp,hY p hp]
lemma ZOT {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {v:Base} (g:Geometry (E:=R4) S v) (V:LowJet→ C(Period,R4))
    (hV: ∀ p∈ S,g.V.val p=V (lowJet G p)):
    zaD.Represents G (velocity V) g.V:=by
  intro i p hp t
  change V (lowJet G p) (t:Period) i=_
  rw [hV p hp]
lemma ZR2 {O:Set LowJet} {V:LowJet→ C(Period,R4)}
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ)):
    (velocity V).zam O:=by
  intro a
  let L:R4→L[ℝ] ℝ:=EuclideanSpace.proj a
  exact L.contDiff.comp_contDiffOn hV
lemma ZOM {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hQ:Set.MapsTo (lowJet G) S O) {v:Base}
    (g:Geometry (E:=R4) S v) {V:LowJet→ C(Period,R4)}
    (hVs:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hV: ∀ p∈ S,g.V.val p=V (lowJet G p)):
    zaD.Represents G (initial V) g.initial:=by
  have hs:=ZR2 hVs
  have hv:=ZOT g V hV
  have hm:=zaD.ZOO hO hQ hs hv
  have hc:=zaD.ZOR hv hm
  have hcs:((velocity V).sub (velocity V).mean).zam O:=by
    intro a
    exact Expression.zqT hO (hs a)
  exact zaD.ZOQ hO hQ hcs hc (fun p _=>g.V.zRT p)
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbq
open zbm
lemma ZOP {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    {X Y:zaD} {Xf Yf:Family S R4}
    (hX:zaD.Represents G X Xf) (hY:zaD.Represents G Y Yf)
    (dx dy:Fin 2) (r:ℕ):
    Expression.Represents G (zw2 X Y dx dy R r)
      (Xf.inner (zbm.zeG (cvV dy) U r) +
        Yf.inner ((U (r - 1)).slow (cvV dx)) +
        zbm.zkl (cvV dx) (cvV dy) U r):=
  Expression.zBn (Expression.zBn
    (Expression.zu1 hX (zBq hO hG hQ hRs hR dy r))
    (Expression.zu1 hY (zaD.zqM hO hG hQ (hRs _) (hR _) dx)))
    (ZOW hO hG hQ hRs hR dx dy r)
lemma ZON {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    {X:zaD} {Xf:Family S R4}
    (hX:zaD.Represents G X Xf) (dx:Fin 2) (r:ℕ):
    Expression.Represents G (zwU X dx R r)
      (Xf.inner ((U (r - 1)).slow (cvV dx)) +
        (1 / 2:ℝ) • zbm.zjI (cvV dx) U r):=
  Expression.zBn
    (Expression.zu1 hX (zaD.zqM hO hG hQ (hRs _) (hR _) dx))
    (Expression.zGr (ZOV hO hG hQ hRs hR dx r) (1 / 2))
lemma ZOS {S:TopologicalSpace.Opens Base} {O:Set LowJet} (hO:IsOpen O)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    (dy:Fin 2) (r:ℕ):
    Expression.Represents G (zBU dy R r)
      (zbm.zhW (cvV dy) U (r + 1)):=
  ZOY hO hG hQ hRs hR dy (r + 1)
end zbq
end JP
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace JP
open zaR zbm
lemma ZJS {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    (dxIndex:Fin 2) (U:ℕ→ Family S R4) (R:ℕ→ zaD) (r:ℕ) (hr:0 < r)
    (hU: ∀ i p,p∈ S→ average ((U i).val p)=0)
    (hRs: ∀ i,(R i).zam O)
    (hR: ∀ i,zaD.Represents G (R i) (U i)):
    ∃ W:ℕ→ Family S R4,
      (∀ i < r,W i=U i)∧(∀ i p,p∈ S→ average ((W i).val p)=0)∧
      (g.zfB (cvV dxIndex) W r).fluct=0∧
      (g.zfs (cvV dxIndex) W r).fluct=0∧
      (g.zdT W (r + 1)).fluct=0∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ i p,p∈ Z→ (U i).val p=0)→
        ∀ i p,p∈ Z→ (W i).val p=0)∧
      (∀ i,zaD.Represents G
        (Function.update R r (zbq.step Y C X₀ V q dxIndex v R r) i) (W i)):=by
  let dx:Base:=cvV dxIndex
  let dy:Base:=cvV v
  let b:=g.longitudinal.inner (zeG dy U r) +
    g.transverse.inner ((U (r - 1)).slow dx) + zkl dx dy U r
  let c:=g.longitudinal.inner ((U (r - 1)).slow dx) +
    (1 / 2:ℝ) • zjI dx U r
  let d:=zhW dy U (r + 1)
  let pb:=zbq.zw2 (zbq.longitudinal X₀ V)
    (zbq.transverse Y) dxIndex v R r
  let pc:=zbq.zwU (zbq.longitudinal X₀ V) dxIndex R r
  let pd:=zbq.zBU v R r
  have hlong:=zbq.zOq g X₀ V hXg hVg
  have htrans:=zbq.zBp g Y hYg
  have hpbr:Expression.Represents G pb b:=
    zbq.ZOP hO hG hQ hRs hR hlong htrans dxIndex v r
  have hpcr:Expression.Represents G pc c:=
    zbq.ZON hO hG hQ hRs hR hlong dxIndex r
  have hpdr:Expression.Represents G pd d:=
    zbq.ZOS hO hG hQ hRs hR v r
  have hpbs:pb.zam O:=zbq.Zgf hO hRs
    (zbq.zsX hX hV) (zbq.zxR hY) dxIndex v r
  have hpcs:pc.zam O:=zbq.Zgd hO hRs
    (zbq.zsX hX hV) dxIndex r
  have hpds:pd.zam O:=zbq.Zgn hO hRs v (r + 1)
  obtain ⟨u,hu0,hb,hc,hd',hzero,hurep⟩:=ZwF hO v g
    hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg
    hpbs hpcs hpds b c d hpbr hpcr hpdr
  let W:=Function.update U r u
  have hlow (i:ℕ) (hi:i < r):W i=U i:=by
    exact Function.update_of_ne (a:=i) (a':=r) (by omega) u U
  have hprev:W (r - 1)=U (r - 1):=hlow _ (by omega)
  have hcur:W r=u:=Function.update_self r u U
  have hA:zgd dx W r=(U (r - 1)).slow dx + u.angle:=by
    simp only [zgd,hprev,hcur]
  have hB:zeG dy W r=zeG dy U r:=zvz hprev
  have hB':zeG dy W (r + 1)=u.slow dy:=by
    simp only [zeG,Nat.add_sub_cancel,hcur]
  have hxx:=zQC (dx:=dx) hlow
  have hxy:=zQD (dx:=dx) (dy:=dy) hlow
  have hyy:zhW dy W (r + 1)=d:=
    zQH (fun i hi=>hlow i (by omega))
  refine ⟨W,hlow,?_,?_,?_,?_,?_,?_⟩
  · intro i p hp
    by_cases hi:i=r
    · subst i
      rw [hcur]
      exact hu0 p hp
    · rw [show W i=U i from Function.update_of_ne hi u U]
      exact hU i p hp
  · have he:g.zfB dx W r=
        (2:ℝ) • (g.longitudinal.inner u.angle + c):=by
      unfold Geometry.zfB c
      rw [hA,hxx,Family.inner_add_right]
      module
    rw [he,Family.zqc,hc,smul_zero]
  · have he:g.zfs dx W r=g.transverse.inner u.angle + b:=by
      unfold Geometry.zfs b
      rw [hA,hB,hxy,Family.inner_add_right]
      abel
    rw [he,hb]
  · change ((2:ℝ) • g.transverse.inner (zeG dy W (r + 1)) +
      zhW dy W (r + 1)).fluct=0
    rw [hB',hyy]
    exact hd'
  · intro Z hO hZO hUO i p hp
    have huO: ∀ q∈ Z,u.val q=0:=by
      apply hzero Z hO hZO
      · intro q hq
        ext t
        have hs:=(U (r - 1)).zxO hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [b,Family.add_apply,Family.inner_apply,
          zQE hO hZO U hUO dy r hq,hs,
          Zjq hO hZO U hUO dx dy r hq,
          ContinuousMap.zero_apply,inner_zero_right,add_zero]
      · intro q hq
        ext t
        have hs:=(U (r - 1)).zxO hO (hUO (r - 1)) dx (hZO hq) hq
        simp only [c,Family.add_apply,Family.smul_apply,Family.inner_apply,
          hs,Zjo hO hZO U hUO dx r hq,
          ContinuousMap.zero_apply,inner_zero_right,smul_zero,add_zero]
      · intro q hq
        exact Zjr hO hZO U hUO dy (r + 1) hq
    by_cases hi:i=r
    · subst i
      rw [hcur]
      exact huO p hp
    · rw [show W i=U i from Function.update_of_ne hi u U]
      exact hUO i p hp
  · intro i
    by_cases hi:i=r
    · subst i
      rw [Function.update_self,hcur]
      exact hurep
    · rw [Function.update_of_ne hi,show W i=U i from Function.update_of_ne hi u U]
      exact hR i
end JP
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace JP
open zaR zbm
lemma ZwG {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) (v:Fin 2) (g:Geometry (E:=R4) S (cvV v))
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hd: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q)
    {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hQ:Set.MapsTo (lowJet G) S O)
    (hYg: ∀ p∈ S,g.Y p=Y (lowJet G p))
    (hCg: ∀ p∈ S,g.C p=C (lowJet G p))
    (hXg: ∀ p∈ S,g.X₀ p=X₀ (lowJet G p))
    (hVg: ∀ p∈ S,g.V.val p=V (lowJet G p))
    (hqg: ∀ p∈ S,g.q p=q (lowJet G p))
    (dxIndex:Fin 2) (n:ℕ):
    ∃ U:ℕ→ Family S R4,
      U 0=g.initial∧(∀ i p,p∈ S→ average ((U i).val p)=0)∧
      (g.zdT U 1).fluct=0∧
      (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,g.initial.val p=0)→
        ∀ i p,p∈ Z→ (U i).val p=0)∧
      (∀ r,1≤ r→ r≤ n→
        (g.zfB (cvV dxIndex) U r).fluct=0∧
        (g.zfs (cvV dxIndex) U r).fluct=0∧
        (g.zdT U (r + 1)).fluct=0)∧
      (∀ i,zaD.Represents G
        (zbq.coefficients Y C X₀ V q dxIndex v n i) (U i)):=by
  induction n with
  | zero=>
    refine ⟨fun _=>g.initial,rfl,fun _ _ hp=>g.zYL hp,?_,?_,?_,?_⟩
    · have hz:g.zdT (fun _=>g.initial) 1=0:=by
        simp only [Geometry.zdT,zeG,zhW,
          Finset.Ico_self,Finset.sum_empty,g.zYQ,smul_zero,add_zero]
      rw [hz]
      apply Family.ext; intro p hp t
      simp only [Family.zoV,zaR.fluctuation,Family.zero_apply]
      change (0:ℝ) - average (fun _=>(0:ℝ))=0
      rw [average_const,sub_self]
    · intro Z hZ hZS hz i p hp
      exact hz p hp
    · intro r hr hn
      omega
    · intro i
      exact zbq.ZOM hO hQ g hV hVg
  | succ n ih=>
    obtain ⟨U,hinit,hU,hy₁,hsupport,hcoeff,hrep⟩:=ih
    have hRs:=zbq.zC0 hO hY hC hX hV hd hq hqp hcircle dxIndex v n
    obtain ⟨W,hlow,hW,hxx,hxy,hyy,hzero,hWrep⟩:=ZJS hO v g
      hY hC hX hV hd hq hqp hcircle hG hQ hYg hCg hXg hVg hqg
      dxIndex U (zbq.coefficients Y C X₀ V q dxIndex v n) (n + 1) (by omega) hU hRs hrep
    refine ⟨W,(hlow 0 (by omega)).trans hinit,hW,?_,?_,?_,?_⟩
    · rw [g.zHT (U:=W) (W:=U) (by omega:0 < 1)
        (fun i hi=>hlow i (by omega))]
      exact hy₁
    · intro Z hZ hZS hz
      exact hzero Z hZ hZS (hsupport Z hZ hZS hz)
    · intro r hr hn
      by_cases heq:r=n + 1
      · subst r
        exact ⟨hxx,hxy,hyy⟩
      · have hrn:r≤ n:=by omega
        obtain ⟨hx,hxy',hy⟩:=hcoeff r hr hrn
        rw [g.Zjn (fun i hi=>hlow i (by omega)),
          g.Zjp (fun i hi=>hlow i (by omega)),
          g.zHT (by omega) (fun i hi=>hlow i (by omega))]
        exact ⟨hx,hxy',hy⟩
    · exact hWrep
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open WE
lemma ZXN {U:Set Base} (hU:IsOpen U)
    {Q:Base→ LowJet} {t:Base→ ℝ} (hQ:ContDiffOn ℝ ∞ Q U)
    (ht:ContDiffOn ℝ ∞ t U) {s B P:ℝ} {m:ℕ} (hs:0 < s)
    (hb:WB U s m B Q) (hp:WB U s m P t):
    WB U s m (B + P) (fun p=>(Q p,t p)):=by
  have hleft:=hb.linear hU.uniqueDiffOn hs.le hQ (ContinuousLinearMap.inl ℝ LowJet ℝ)
  have hright:=hp.linear hU.uniqueDiffOn hs.le ht (ContinuousLinearMap.inr ℝ LowJet ℝ)
  simp only [ContinuousLinearMap.norm_inl,ContinuousLinearMap.norm_inr,one_mul,
    Function.comp_def,ContinuousLinearMap.inl_apply,ContinuousLinearMap.inr_apply] at hleft hright
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using
    hleft.add hU.uniqueDiffOn hs.le (hQ.prodMk contDiffOn_const)
      (contDiffOn_const.prodMk ht) hright
namespace Expression
lemma zS1 {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O) (m:ℕ)
    (B P:ℝ) (hB:1≤ B) (hP:1≤ P):
    ∃ D:ℝ,0≤ D∧ ∀ (U:Set Base),IsOpen U→
      ∀ (G:Base→ Space) (t:Base→ ℝ) (s τ:ℝ),
      0 < τ→ τ≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      ContDiffOn ℝ ∞ t U→ Set.MapsTo (lowJet G) U K→
      Set.MapsTo t U (Set.Icc (-1) 2)→
      WB U s (m + e.order) B (lowJet G)→
      WB U τ m P t→
      WB U τ m (D / s ^ e.loss) (fun p=>e.eval G (p,t p)):=by
  induction e with
  | coeff c=>
    have hcompact:IsCompact (K ×ˢ Set.Icc (-1:ℝ) 2):=hK.prod isCompact_Icc
    have hsub:K ×ˢ Set.Icc (-1:ℝ) 2 ⊆ O ×ˢ Set.univ:=
      fun _ hz=>⟨hKO hz.1,Set.mem_univ _⟩
    obtain ⟨D,hD,hd⟩:=zjm
      (hO.prod isOpen_univ).uniqueDiffOn hcompact hsub he m
    refine ⟨(m.factorial:ℝ) * D * (B + P) ^ m,by positivity,?_⟩
    intro U hU G t s τ hτ hτs _ hG ht hGK htk hb hp
    have hb':=(hb.zaH (by simp [order]:m≤ m + (Expression.coeff c).order)).zdg hτ.le hτs
    have hpq:=ZXN hU (zep hG).contDiffOn ht hτ hb' hp
    have hh:=hpq.comp hU.uniqueDiffOn (hO.prod isOpen_univ).uniqueDiffOn
      hτ (by linarith:1≤ B + P) (zero_le_one.trans hD)
      ((zep hG).contDiffOn.prodMk ht) he
      (fun x hx=>⟨hKO (hGK hx),Set.mem_univ _⟩)
      (fun j hj x hx=>hd j hj _ ⟨hGK hx,htk hx⟩)
    simpa only [loss,pow_zero,div_one,eval,Function.comp_def] using hh
  | atom w a e ih=>
    obtain ⟨D,hD,hd⟩:=ih he
    refine ⟨2 ^ m * B * D,by positivity,?_⟩
    intro U hU G t s τ hτ hτs hs1 hG ht hGK htk hb hp
    have hs:0 < s:=hτ.trans_le hτs
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hx=>hKO (hGK hx)
    have hj:=(zB5 hU hG hs (zero_le_one.trans hB) m w a
      (hb.zaH (by simp only [order]; omega))).zdg hτ.le hτs
    have hb':=hd U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.zaH (by simp only [order]; omega)) hp
    have hh:=hj.mul_real hU.uniqueDiffOn hτ.le (by positivity) (by positivity)
      (zim hG w a).contDiffOn (zgP hG hQ ht (e:=e) he) hb'
    convert hh using 1 <;> first | rfl | simp only [loss,pow_add]; ring
  | add e f ihe ihf=>
    obtain ⟨D,hD,hd⟩:=ihe he.1
    obtain ⟨C,hC,hc⟩:=ihf he.2
    refine ⟨D + C,add_nonneg hD hC,?_⟩
    intro U hU G t s τ hτ hτs hs1 hG ht hGK htk hb hp
    have hs:0 < s:=hτ.trans_le hτs
    have hQ:Set.MapsTo (lowJet G) U O:=fun _ hx=>hKO (hGK hx)
    have hd':=hd U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.zaH (by simp only [order]; omega)) hp
    have hc':=hc U hU G t s τ hτ hτs hs1 hG ht hGK htk
      (hb.zaH (by simp only [order]; omega)) hp
    have hd'':WB U τ m (D / s ^ max e.loss f.loss) (fun p=>e.eval G (p,t p)):=
      hd'.mono_const (div_le_div_of_nonneg_left hD (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_left _ _)))
    have hc'':WB U τ m (C / s ^ max e.loss f.loss) (fun p=>f.eval G (p,t p)):=
      hc'.mono_const (div_le_div_of_nonneg_left hC (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (le_max_right _ _)))
    simpa only [loss,add_div,eval] using hd''.add hU.uniqueDiffOn hτ.le
      (zgP hG hQ ht (e:=e) he.1) (zgP hG hQ ht (e:=f) he.2) hc''
end Expression
end JP
end SR
end
section
open scoped ContDiff Topology
namespace SR
namespace WE
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
lemma WB.ZeQ {U V:Set E} (hU:IsOpen U) (hV:IsOpen V)
    (hVU:V ⊆ U) {s C:ℝ} {m:ℕ} {f:E→ F}
    (hb:WB U s m C f):WB V s m C f:=by
  intro j hj p hp
  rw [iteratedFDerivWithin_of_isOpen j hV hp]
  have h:=hb j hj p (hVU hp)
  rwa [iteratedFDerivWithin_of_isOpen j hU (hVU hp)] at h
lemma ZX1 {U:Set E} (hU:IsOpen U) (ℓ:E→L[ℝ] ℝ)
    (c:ℝ) {z P:ℝ} (hz:0 < z) (hP:2≤ P) (hℓ:‖ℓ‖ ≤ P)
    (ht:Set.MapsTo (fun p=>ℓ p / z - c) U (Set.Icc (-1) 2)) (m:ℕ):
    WB U z m P (fun p=>ℓ p / z - c):=by
  intro j _ p hp
  rw [iteratedFDerivWithin_of_isOpen j hU hp]
  cases j with
  | zero=>
    rw [norm_iteratedFDeriv_zero,pow_zero,one_mul,Real.norm_eq_abs]
    exact (abs_le.mpr ⟨by linarith [(ht hp).1],(ht hp).2⟩).trans hP
  | succ n=>
    have hd:fderiv ℝ (fun p=>ℓ p / z - c)=fun _=>z⁻¹ • ℓ:=by
      funext q
      simp only [fderiv_sub_const]
      have he:(fun p=>ℓ p / z)= ⇑(z⁻¹ • ℓ):=by
        funext x
        simp [div_eq_mul_inv,mul_comm]
      rw [he,ContinuousLinearMap.fderiv]
    rw [← norm_iteratedFDeriv_fderiv,hd]
    cases n with
    | zero=>
      rw [norm_iteratedFDeriv_zero,pow_one]
      calc
        z * ‖z⁻¹ • ℓ‖ =‖ℓ‖ :=by
          rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hz]
          field_simp
        _≤ P:=hℓ
    | succ n=>simp only [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero,mul_zero]; linarith
end WE
end SR
namespace SR
namespace JP
namespace Expression
open WE zaR
lemma zSZ {S:Set Base} (hS:IsOpen S) {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→
      WB S s (m + e.order) B (lowJet G)→
      ∀ (H:Base→ Period→ ℝ),
        (∀ p∈ S,∀ t:ℝ,e.eval G (p,t)=H p (t:Period))→
        WB S z m (D / s ^ e.loss)
          (fun p=>H p ((ℓ p / z:ℝ):Period)):=by
  obtain ⟨D,hD,hd⟩:=Expression.zS1 hO hK hKO
    e he m B (2 + ‖ℓ‖) hB (by linarith [norm_nonneg ℓ])
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hb H hR j hj p hp
  let a:ℝ:=AddCircle.equivIco 1 0 ((ℓ p / z:ℝ):Period)
  have ha:a∈ Set.Ico (0:ℝ) 1:=by
    simpa only [zero_add] using (AddCircle.equivIco 1 0 ((ℓ p / z:ℝ):Period)).property
  have hca:(a:Period)=((ℓ p / z:ℝ):Period):=AddCircle.coe_equivIco
  let c:ℝ:=ℓ p / z - a
  let t:Base→ ℝ:=fun q=>ℓ q / z - c
  have hcz:(c:Period)=0:=by
    rw [show c=ℓ p / z - a from rfl,AddCircle.coe_sub,hca,sub_self]
  have hct (q:Base):(t q:Period)=((ℓ q / z:ℝ):Period):=by
    rw [show t q=ℓ q / z - c from rfl,AddCircle.coe_sub,hcz,sub_zero]
  have ht:ContDiff ℝ ∞ t:=(ℓ.contDiff.div_const z).sub contDiff_const
  let V:Set Base:=(S:Set Base) ∩ t ⁻¹' Set.Ioo (-1) 2
  have hV:IsOpen V:=hS.inter (isOpen_Ioo.preimage ht.continuous)
  have hVS:V ⊆ S:=Set.inter_subset_left
  have hpV:p∈ V:=by
    refine ⟨hp,?_⟩
    change -1 < ℓ p / z - (ℓ p / z - a)∧ℓ p / z - (ℓ p / z - a) < 2
    constructor <;> linarith [ha.1,ha.2]
  have htV:Set.MapsTo t V (Set.Icc (-1) 2):=fun _ hx=>⟨hx.2.1.le,hx.2.2.le⟩
  have hbt:=ZX1 hV ℓ c hz (by linarith [norm_nonneg ℓ])
    (by linarith:‖ℓ‖ ≤ 2 + ‖ℓ‖) htV m
  have hh:=hd V hV G t s z hz hzs hs1 hG ht.contDiffOn
    (fun _ hx=>hGK (hVS hx)) htV (hb.ZeQ hS hV hVS) hbt
  have heq:(fun q=>e.eval G (q,t q))=ᶠ[𝓝 p]
      (fun q=>H q ((ℓ q / z:ℝ):Period)):=by
    filter_upwards [hS.mem_nhds hp] with q hq
    rw [hR q hq (t q),hct q]
  have hjet:=(heq.iteratedFDeriv ℝ j).self_of_nhds
  have h:=hh j hj p hpV
  rw [iteratedFDerivWithin_of_isOpen j hV hpV,hjet] at h
  rwa [iteratedFDerivWithin_of_isOpen j hS hp]
end Expression
end JP
end SR
namespace SR
namespace JP
namespace zaD
open zbm WE zaR
lemma ZoK {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:zaD) (hRs:R.zam O) (i:Fin 4)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→
      WB S s (m + (R i).order) B (lowJet G)→
      ∀ (U:Family S R4),Represents G R U→
        WB S z m (D / s ^ (R i).loss)
          (fun p=>U.zbc ℓ z p i):=by
  obtain ⟨D,hD,hd⟩:=Expression.zSZ S.isOpen hO hK hKO
    (R i) (hRs i) ℓ m B hB
  exact ⟨D,hD,fun G s z hz hzs hs1 hG hGK hb U hR=>
    hd G s z hz hzs hs1 hG hGK hb (fun p t=>U.val p t i) (hR i)⟩
end zaD
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zaD
open zbm WE
lemma zJa {ι:Type*} [Fintype ι]
    {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:ι→ zaD) (hRs: ∀ a,(R a).zam O)
    (N d:ℕ) (hN: ∀ a i,(R a i).order≤ N) (hd: ∀ a i,(R a i).loss≤ d)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + N) B (lowJet G)→
      ∀ (U:ι→ Family S R4),(∀ a,Represents G (R a) (U a))→ ∀ a,
        WB S z m (D / s ^ d) ((U a).zbc ℓ z):=by
  classical
  have hex:=fun a:ι × Fin 4=>ZoK (S:=S) hO hK hKO (R a.1) (hRs a.1) a.2 ℓ m B hB
  choose C hC hc using hex
  let C₀:ℝ:= ∑ a:ι × Fin 4,C a
  let L:(Fin 4→ ℝ)→L[ℝ] R4:=(EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
  refine ⟨‖L‖ * C₀,mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun a _=>hC a),?_⟩
  intro G s z hz hzs hs1 hG hGK hb U hrep a
  have hs:0 < s:=hz.trans_le hzs
  have hcoord (i:Fin 4):
      WB S z m (C₀ / s ^ d) (fun p=>(U a).zbc ℓ z p i):=by
    have hi:=hc (a,i) G s z hz hzs hs1 hG hGK
      (hb.zaH (Nat.add_le_add_left (hN a i) m)) (U a) (hrep a)
    apply hi.mono_const
    calc
      C (a,i) / s ^ (R a i).loss≤ C (a,i) / s ^ d:=
        div_le_div_of_nonneg_left (hC _) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hs1 (hd a i))
      _≤ C₀ / s ^ d:=div_le_div_of_nonneg_right
        (Finset.single_le_sum (fun b _=>hC b) (Finset.mem_univ (a,i))) (pow_nonneg hs.le _)
  have hsmooth (i:Fin 4):ContDiffOn ℝ ∞ (fun p=>(U a).zbc ℓ z p i) S:=
    (show R4→L[ℝ] ℝ from EuclideanSpace.proj i).contDiff.comp_contDiffOn ((U a).zlX ℓ z)
  have hp:=WB.pi S.isOpen.uniqueDiffOn hz
    (div_nonneg (Finset.sum_nonneg fun b _=>hC b) (pow_nonneg hs.le _)) hsmooth hcoord
  have hp':=hp.linear S.isOpen.uniqueDiffOn hz.le (contDiffOn_pi.mpr hsmooth) L
  have heq:(L ∘ fun p i=>(U a).zbc ℓ z p i)=(U a).zbc ℓ z:=by
    funext p
    exact (EuclideanSpace.equiv (Fin 4) ℝ).symm_apply_apply _
  rw [heq] at hp'
  convert hp' using 1
  ring
lemma ZoP {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:ℕ→ zaD) (L N d:ℕ)
    (hRs: ∀ i < L,(R i).zam O)
    (hN: ∀ i < L,∀ a,(R i a).order≤ N)
    (hd: ∀ i < L,∀ a,(R i a).loss≤ d)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + N) B (lowJet G)→
      ∀ (F:Base→ R4) (U:ℕ→ Family S R4),
        (∀ i < L,Represents G (R i) (U i))→
        WB S z m (D * z / s ^ d)
          (fun p=>zbp F U ℓ L z p - F p):=by
  obtain ⟨C,hC,hc⟩:=zJa hO hK hKO
    (fun i:Fin L=>R i) (fun i=>hRs i i.isLt) N d
    (fun i=>hN i i.isLt) (fun i=>hd i i.isLt) ℓ m B hB
  refine ⟨L * C,mul_nonneg (Nat.cast_nonneg _) hC,?_⟩
  intro G s z hz hzs hs1 hG hGK hb F U hrep
  have hs:0 < s:=hz.trans_le hzs
  have hz1:z≤ 1:=hzs.trans hs1
  have hbU: ∀ i < L,WB S z m (C / s ^ d) ((U i).zbc ℓ z):=by
    intro i hi
    exact hc G s z hz hzs hs1 hG hGK hb (fun j:Fin L=>U j)
      (fun j=>hrep j j.isLt) ⟨i,hi⟩
  have hterm (i:ℕ) (hi:i∈ Finset.range L):
      WB S z m (z * (C / s ^ d))
        (fun p=>z ^ (i + 1) • (U i).zbc ℓ z p):=by
    have hh:=(hbU i (Finset.mem_range.mp hi)).const_smul S.isOpen.uniqueDiffOn
      ((U i).zlX ℓ z) (z ^ (i + 1))
    apply hh.mono_const
    rw [abs_of_nonneg (pow_nonneg hz.le _)]
    apply mul_le_mul_of_nonneg_right _ (div_nonneg hC (pow_nonneg hs.le _))
    simpa only [pow_one] using pow_le_pow_of_le_one hz.le hz1 (by omega:1≤ i + 1)
  have hh:=WB.finset_sum S.isOpen.uniqueDiffOn hz.le (Finset.range L)
    (fun _=>z * (C / s ^ d))
    (fun i p=>z ^ (i + 1) • (U i).zbc ℓ z p)
    (fun i _=>(contDiffOn_const (c:=z ^ (i + 1))).smul ((U i).zlX ℓ z)) hterm
  have heq:(fun p=>zbp F U ℓ L z p - F p)=
      (fun p=> ∑ i∈ Finset.range L,z ^ (i + 1) • (U i).zbc ℓ z p):=by
    funext p
    simp only [zbp,add_sub_cancel_left]
  rw [heq]
  convert hh using 1
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  ring
end zaD
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbm zaR WE
namespace zaD
public def zWT (R:ℕ→ zaD) (L:ℕ):ℕ:=
  (Finset.range L).sup (fun i=>Finset.univ.sup (fun a=>(R i a).loss))
lemma ZD6 (R:ℕ→ zaD) {i L:ℕ} (hi:i < L) (a:Fin 4):
    (R i a).loss≤ zWT R L:=
  (Finset.le_sup (f:=fun a=>(R i a).loss) (Finset.mem_univ a)).trans
    (Finset.le_sup (f:=fun i=>Finset.univ.sup (fun a=>(R i a).loss)) (Finset.mem_range.mpr hi))
end zaD
lemma ZvX {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (dx dy:Fin 2) (n:ℕ) (ℓ:Base→L[ℝ] ℝ)
    {Y C X₀:LowJet→ R4} {V:LowJet→ C(Period,R4)} {q:LowJet→ ℝ}
    (hY:ContDiffOn ℝ ∞ Y O) (hC:ContDiffOn ℝ ∞ C O) (hX:ContDiffOn ℝ ∞ X₀ O)
    (hV:ContDiffOn ℝ ∞ (fun z:LowJet × ℝ=>V z.1 (z.2:Period)) (O ×ˢ Set.univ))
    (hdet: ∀ Q∈ O,zeH.gramDet (Y Q) (C Q)≠ 0)
    (hq:ContDiffOn ℝ ∞ q O) (hqp: ∀ Q∈ O,0 < q Q)
    (hcircle: ∀ Q∈ O,∀ t,inner ℝ (V Q t) (V Q t)=q Q):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (g:Geometry (E:=R4) S (cvV dy)),
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      (∀ p∈ S,g.Y p=Y (lowJet G p))→
      (∀ p∈ S,g.C p=C (lowJet G p))→
      (∀ p∈ S,g.X₀ p=X₀ (lowJet G p))→
      (∀ p∈ S,g.V.val p=V (lowJet G p))→
      (∀ p∈ S,g.q p=q (lowJet G p))→
      ∃ U:ℕ→ Family S R4,
        U 0=g.initial∧(∀ i p,p∈ S→ average ((U i).val p)=0)∧
        (g.zdT U 1).fluct=0∧
        (∀ Z:Set Base,IsOpen Z→ Z ⊆ S→ (∀ p∈ Z,g.initial.val p=0)→
          ∀ i p,p∈ Z→ (U i).val p=0)∧
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV dx) U r).fluct=0∧
          (g.zfs (cvV dx) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)∧
        (∀ i,zaD.Represents G
          (zbq.coefficients Y C X₀ V q dx dy n i) (U i))∧
        ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
          WB S s (m + (2 * n + 2)) B (lowJet G)→ ∀ F:Base→ R4,
          WB S z m (D * z / s ^ d)
            (fun p=>zbp F U ℓ (n + 1) z p - F p):=by
  let R:=zbq.coefficients Y C X₀ V q dx dy n
  let d:=zaD.zWT R (n + 1)
  have hRs: ∀ i,(R i).zam O:=
    zbq.zC0 hO hY hC hX hV hdet hq hqp hcircle dx dy n
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hbound⟩:=zaD.ZoP (S:=S)
    hO hK hKO R (n + 1) (2 * n + 2) d (fun i _=>hRs i)
    (fun i hi a=>(zbq.ztz Y C X₀ V q dx dy n i a).trans (by omega))
    (fun i hi a=>zaD.ZD6 R hi a) ℓ m B hB
  refine ⟨D,hD,?_⟩
  intro G g hG hGK hYg hCg hXg hVg hqg
  have hQ:Set.MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  obtain ⟨U,hinit,hmean,hy,hsupport,hcancel,hrep⟩:=
    ZwG hO dy g hY hC hX hV hdet hq hqp hcircle
      hG hQ hYg hCg hXg hVg hqg dx n
  refine ⟨U,hinit,hmean,hy,hsupport,hcancel,hrep,?_⟩
  intro s z hz hzs hs1 hb F
  exact hbound G s z hz hzs hs1 hG hGK hb F U (fun i _=>hrep i)
end JP
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
open RM JP zaE zbm
open zaR WE
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
lemma zvA:ContDiffOn ℝ ∞ yData O:=
  (zaE.toEuclidean.contDiff.comp (zjG 2)).contDiffOn
lemma zIx:ContDiffOn ℝ ∞ cData O:=
  (zaE.toEuclidean.contDiff.comp (zjG 6)).contDiffOn
include l in
lemma zvy:ContDiffOn ℝ ∞ xData O:=
  zaE.toEuclidean.contDiff.comp_contDiffOn l.zGK
lemma ZlV {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K),
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ A:Set JP.Base,IsClosed A→ A ⊆ S→
        (∀ p∈ S,p ∉ A→ ∀ t,l.velocity (lowJet G p,t)=normal (lowJet G p))→
      ∃ U:ℕ→ Family S Euclidean,
        U 0=g.initial∧(∀ i p,p∈ S→ average ((U i).val p)=0)∧
        (∀ i,ContDiff ℝ ∞ (fun z:JP.Base × ℝ=>(U i).val z.1 (z.2:Period)))∧
        (∀ i p,p ∉ A→ (U i).val p=0)∧
        (g.zdT U 1).fluct=0∧
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)∧
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))∧
        ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
          WB S s (m + (2 * n + 2)) B (lowJet G)→
          WB S z m (D * z / s ^ d)
            (fun p=>zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n + 1) z p - zaE.toEuclidean (G p)):=by
  obtain ⟨d,hd⟩:=ZvX (S:=S) O.isOpen hK hKO 0 1 n ℓ
    zvA zIx (zvy l) l.zp6
    (fun J hJ=>by rw [yData,cData,zEu]; exact l.gram_ne J hJ)
    l.smoothQ (fun _ hJ=>l.q_pos hJ) (fun _ hJ=>l.zzu hJ)
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hcoeff⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK g A hA hAS hz
  obtain ⟨U,hinit,hmean,hy,hsupport,hc,hrep,hb⟩:=hcoeff G g hG hGK
    (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    (fun _ hp=>l.zr4 hG (fun _ hp=>hKO (hGK hp)) hp) (fun _ _=>rfl)
  have hzero: ∀ i p,p∈ S→ p ∉ A→ (U i).val p=0:=by
    intro i p hp hpA
    exact hsupport ((S:Set JP.Base) ∩ Aᶜ)
      (S.isOpen.inter hA.isOpen_compl) inter_subset_left
      (fun q hq=>l.ZzO hG (fun _ hp=>hKO (hGK hp)) hq.1 (hz q hq.1 hq.2))
      i p ⟨hp,hpA⟩
  refine ⟨U,hinit,hmean,?_,?_,hy,hc,hrep,?_⟩
  · exact fun i=>(U i).zGL hA hAS (hzero i)
  · intro i p hp
    by_cases hpS:p∈ S
    · exact hzero i p hpS hp
    · exact (U i).outside hpS
  · intro s z hz hzs hs1 hbound
    exact hb s z hz hzs hs1 hbound (fun q=>zaE.toEuclidean (G q))
end Loop
end SV
end SR
end
section
open scoped BigOperators
namespace SR
namespace zbm
open zaR
open SR.zbz (zio zsn zuw zso zkj zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
public def zkK (n r:ℕ) (a b:ℕ→ Family O E):Family O ℝ:=
  ∑ i∈ Finset.range (n + 1),∑ j∈ Finset.range (n + 1),
    if i + j=r then (a i).inner (b j) else 0
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma zAj (n r:ℕ) (a b:ℕ→ Family O E) (p:A) (t:Period):
    (zkK n r a b).val p t=
      (zio n (fun i=>(a i).val p t) (fun i=>(b i).val p t)).coeff r:=by
  simp only [zkK,Family.sum_apply,zio,Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  split_ifs with h
  · simp only [h,Family.inner_apply,Polynomial.coeff_monomial_same]
  · simp only [Polynomial.coeff_monomial,h,ite_false,Family.zero_apply]
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
public def zpz (dx:A) (U:ℕ→ Family O E) (L r:ℕ):Family O ℝ:=
  zkK L r (g.zge dx U L) (g.zge dx U L)
public def zot (dx:A) (U:ℕ→ Family O E) (L r:ℕ):Family O ℝ:=
  zkK L r (g.zge dx U L) (g.zgz U)
public def zpA (U:ℕ→ Family O E) (L r:ℕ):Family O ℝ:=
  zkK L r (g.zgz U) (g.zgz U)
end Geometry
end zbm
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace zbq
open zbm
lemma zO1 {O:Set LowJet} {X Y:ℕ→ zaD}
    (hX: ∀ i,(X i).zam O) (hY: ∀ i,(Y i).zam O) (L r:ℕ):
    (zzC L r X Y).zam O:=by
  apply Expression.zsW
  intro i _
  apply Expression.zsW
  intro j _
  split_ifs
  · exact zaD.zu6 (hX i) (hY j)
  · exact contDiffOn_const
lemma Zbj {X Y:ℕ→ zaD} {L N:ℕ} (hN:2≤ N)
    (hX: ∀ i≤ L,∀ a,(X i a).order≤ N)
    (hY: ∀ i≤ L,∀ a,(Y i a).order≤ N) (r:ℕ):
    (zzC L r X Y).order≤ N:=by
  apply Expression.zAv _ _ _ hN
  intro i hi
  apply Expression.zAv _ _ _ hN
  intro j hj
  split_ifs
  · exact zaD.zuD hN
      (hX i (by simpa using Finset.mem_range.mp hi))
      (hY j (by simpa using Finset.mem_range.mp hj))
  · exact hN
lemma Zez {S:TopologicalSpace.Opens Base} {G:Base→ Space}
    {X Y:ℕ→ zaD} {A B:ℕ→ Family S R4}
    (hX: ∀ i,zaD.Represents G (X i) (A i))
    (hY: ∀ i,zaD.Represents G (Y i) (B i)) (L r:ℕ):
    Expression.Represents G (zzC L r X Y) (zkK L r A B):=by
  apply Expression.zBo
  intro i _
  apply Expression.zBo
  intro j _
  split_ifs
  · exact Expression.zu1 (hX i) (hY j)
  · intro p _ t
    rfl
lemma ZR3 {O:Set LowJet} (hO:IsOpen O) {X:zaD}
    {U:ℕ→ zaD} (hX:X.zam O) (hU: ∀ i,(U i).zam O)
    (dx:Fin 2) (L i:ℕ):(zge X dx U L i).zam O:=by
  unfold zge
  split_ifs
  · exact hX
  · intro a
    exact Expression.zlB hO dx (hU _ a)
  · exact zGO hO hU dx i
lemma ZR6 {O:Set LowJet} (hO:IsOpen O) {Y:zaD}
    {U:ℕ→ zaD} (hY:Y.zam O) (hU: ∀ i,(U i).zam O)
    (dy:Fin 2) (i:ℕ):(zgz Y dy U i).zam O:=by
  unfold zgz
  split_ifs
  · exact hY
  · exact zBG hO hU dy i
lemma ZOU {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) S O) {dy:Base} (g:Geometry (E:=R4) S dy)
    {X:zaD} {U:ℕ→ zaD} {W:ℕ→ Family S R4}
    (hX:zaD.Represents G X g.longitudinal)
    (hUs: ∀ i,(U i).zam O) (hU: ∀ i,zaD.Represents G (U i) (W i))
    (dx:Fin 2) (L i:ℕ):
    zaD.Represents G (zge X dx U L i) (g.zge (cvV dx) W L i):=by
  unfold zge Geometry.zge
  split_ifs
  · exact hX
  · exact zaD.zqM hO hG hQ (hUs _) (hU _) dx
  · exact zGs hO hG hQ hUs hU dx i
lemma ZOX {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) S O) (dy:Fin 2) (g:Geometry (E:=R4) S (cvV dy))
    {Y:zaD} {U:ℕ→ zaD} {W:ℕ→ Family S R4}
    (hY:zaD.Represents G Y g.transverse)
    (hUs: ∀ i,(U i).zam O) (hU: ∀ i,zaD.Represents G (U i) (W i)) (i:ℕ):
    zaD.Represents G (zgz Y dy U i) (g.zgz W i):=by
  unfold zgz Geometry.zgz
  split_ifs
  · exact hY
  · exact zBq hO hG hQ hUs hU dy i
lemma ZHf {X:zaD} {U:ℕ→ zaD} {L:ℕ}
    (hL:1≤ L) (hX: ∀ a,(X a).order≤ 2)
    (hU: ∀ j < L,∀ a,(U j a).order≤ 2 * j + 2) (dx:Fin 2) {i:ℕ} (hi:i≤ L) (a:Fin 4):
    (zge X dx U L i a).order≤ 2 * L + 1:=by
  unfold zge
  split_ifs with hi0 hiL
  · exact (hX a).trans (by omega)
  · have hprev:=hU (i - 1) (by omega) a
    have hh:=Expression.zm2 dx (U (i - 1) a)
    change ((U (i - 1) a).slow dx).order≤ _
    omega
  · exact (zFi (by omega) (by omega) hU dx a).trans (by omega)
lemma ZHi {Y:zaD} {U:ℕ→ zaD} {L:ℕ}
    (hL:1≤ L) (hY: ∀ a,(Y a).order≤ 2)
    (hU: ∀ j < L,∀ a,(U j a).order≤ 2 * j + 2) (dy:Fin 2) {i:ℕ} (hi:i≤ L) (a:Fin 4):
    (zgz Y dy U i a).order≤ 2 * L + 1:=by
  unfold zgz
  split_ifs with hi0
  · exact (hY a).trans (by omega)
  · exact (zAw (by omega) hi hU dy a).trans (by omega)
end zbq
end JP
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Expression
open zbm WE
lemma ZpM {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (e:Expression) (he:e.zam O)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + e.order) B (lowJet G)→
      ∀ (U:Family S ℝ),Represents G e U→
        WB S z m (D / s ^ e.loss) (U.zbc ℓ z):=by
  obtain ⟨D,hD,hd⟩:=zSZ S.isOpen hO hK hKO e he ℓ m B hB
  exact ⟨D,hD,fun G s z hz hzs hs1 hG hGK hb U hR=>
    hd G s z hz hzs hs1 hG hGK hb (fun p t=>U.val p t) hR⟩
lemma ZpU {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (R:ℕ→ Expression) (hRs: ∀ r,(R r).zam O) (L T N d:ℕ)
    (hN: ∀ r∈ Finset.Ico L T,(R r).order≤ N)
    (hd: ∀ r∈ Finset.Ico L T,(R r).loss≤ d)
    (ℓ:Base→L[ℝ] ℝ) (m:ℕ) (B:ℝ) (hB:1≤ B):
    ∃ D:ℝ,0≤ D∧ ∀ (G:Base→ Space) (s z:ℝ),
      0 < z→ z≤ s→ s≤ 1→ ContDiff ℝ ∞ G→
      Set.MapsTo (lowJet G) S K→ WB S s (m + N) B (lowJet G)→
      ∀ (U:ℕ→ Family S ℝ),(∀ r∈ Finset.Ico L T,Represents G (R r) (U r))→
        WB S z m (D * z ^ L / s ^ d)
          (fun p=> ∑ r∈ Finset.Ico L T,z ^ r * (U r).zbc ℓ z p):=by
  classical
  have hex:=fun r=>ZpM (S:=S) hO hK hKO (R r) (hRs r) ℓ m B hB
  choose C hC hc using hex
  refine ⟨∑ r∈ Finset.Ico L T,C r,Finset.sum_nonneg (fun r _=>hC r),?_⟩
  intro G s z hz hzs hs1 hG hGK hb U hrep
  have hs:0 < s:=hz.trans_le hzs
  have hz1:z≤ 1:=hzs.trans hs1
  have hterm (r:ℕ) (hr:r∈ Finset.Ico L T):
      WB S z m (C r * z ^ L / s ^ d)
        (fun p=>z ^ r • (U r).zbc ℓ z p):=by
    have hh:=hc r G s z hz hzs hs1 hG hGK
      (hb.zaH (Nat.add_le_add_left (hN r hr) m)) (U r) (hrep r hr)
    have hh':WB S z m (C r / s ^ d) ((U r).zbc ℓ z):=
      hh.mono_const (div_le_div_of_nonneg_left (hC r) (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hs1 (hd r hr)))
    have hmul:=hh'.const_smul S.isOpen.uniqueDiffOn ((U r).zlX ℓ z) (z ^ r)
    apply hmul.mono_const
    rw [abs_of_nonneg (pow_nonneg hz.le _)]
    calc
      z ^ r * (C r / s ^ d)≤ z ^ L * (C r / s ^ d):=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one hz.le hz1 (Finset.mem_Ico.mp hr).1)
          (div_nonneg (hC r) (pow_nonneg hs.le _))
      _=C r * z ^ L / s ^ d:=by ring
  have hh:=WB.finset_sum S.isOpen.uniqueDiffOn hz.le (Finset.Ico L T)
    (fun r=>C r * z ^ L / s ^ d) (fun r p=>z ^ r • (U r).zbc ℓ z p)
    (fun r _=>(contDiffOn_const (c:=z ^ r)).smul ((U r).zlX ℓ z)) hterm
  have heq:(∑ r∈ Finset.Ico L T,C r * z ^ L / s ^ d)=
      (∑ r∈ Finset.Ico L T,C r) * z ^ L / s ^ d:=by
    rw [← Finset.sum_div,← Finset.sum_mul]
  rw [heq] at hh
  simpa only [smul_eq_mul] using hh
end Expression
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbq
open zbm WE
lemma ZoQ {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (X Y:ℕ→ zaD) (hXs: ∀ i,(X i).zam O)
    (hYs: ∀ i,(Y i).zam O) (L N:ℕ) (hN:2≤ N)
    (hX: ∀ i≤ L,∀ a,(X i a).order≤ N)
    (hY: ∀ i≤ L,∀ a,(Y i a).order≤ N) (ℓ:Base→L[ℝ] ℝ):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      WB S s (m + N) B (lowJet G)→
      ∀ (A B:ℕ→ Family S R4),
        (∀ i,zaD.Represents G (X i) (A i))→
        (∀ i,zaD.Represents G (Y i) (B i))→
        WB S z m (D * z ^ L / s ^ d)
          (fun p=> ∑ r∈ Finset.Ico L (2 * L + 1),
            z ^ r * (zkK L r A B).zbc ℓ z p):=by
  let R:=fun r=>zzC L r X Y
  let d:=(Finset.Ico L (2 * L + 1)).sup (fun r=>(R r).loss)
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hb⟩:=Expression.ZpU (S:=S) hO hK hKO R
    (fun r=>zO1 hXs hYs L r) L (2 * L + 1) N d
    (fun r _=>Zbj hN hX hY r)
    (fun r hr=>Finset.le_sup (f:=fun r=>(R r).loss) hr) ℓ m B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hGb A B hA hB
  exact hb G s z hz hzs hs1 hG hGK hGb (fun r=>zkK L r A B)
    (fun r _=>Zez hA hB L r)
end zbq
end JP
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
namespace zbq
open zbm WE
public def zvh {S:TopologicalSpace.Opens Base} {dy:Base}
    (g:Geometry (E:=R4) S dy) (U:ℕ→ Family S R4) (dx:Base) (L:ℕ)
    (b:Bool):ℕ→ Family S R4:=
  if b then g.zge dx U L else g.zgz U
lemma zBF {O:Set LowJet} (hO:IsOpen O)
    {X Y:zaD} {R:ℕ→ zaD}
    (hX:X.zam O) (hY:Y.zam O) (hR: ∀ i,(R i).zam O)
    (dx dy:Fin 2) (L:ℕ) (b:Bool) (i:ℕ):
    (zxV X Y R dx dy L b i).zam O:=by
  cases b
  · exact ZR6 hO hY hR dy i
  · exact ZR3 hO hX hR dx L i
lemma zMU {X Y:zaD} {R:ℕ→ zaD} {L:ℕ}
    (hL:1≤ L) (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (hR: ∀ j < L,∀ a,(R j a).order≤ 2 * j + 2)
    (dx dy:Fin 2) (b:Bool) {i:ℕ} (hi:i≤ L) (a:Fin 4):
    (zxV X Y R dx dy L b i a).order≤ 2 * L + 1:=by
  cases b
  · exact ZHi hL hY hR dy hi a
  · exact ZHf hL hX hR dx hi a
lemma zOr {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G)
    (hQ:Set.MapsTo (lowJet G) S O) (dx dy:Fin 2)
    (g:Geometry (E:=R4) S (cvV dy))
    {X Y:zaD} {R:ℕ→ zaD} {U:ℕ→ Family S R4}
    (hX:zaD.Represents G X g.longitudinal)
    (hY:zaD.Represents G Y g.transverse)
    (hRs: ∀ i,(R i).zam O) (hR: ∀ i,zaD.Represents G (R i) (U i))
    (L:ℕ) (b:Bool) (i:ℕ):
    zaD.Represents G (zxV X Y R dx dy L b i)
      (zvh g U (cvV dx) L b i):=by
  cases b
  · exact ZOX hO hG hQ dy g hY hRs hR i
  · exact ZOU hO hG hQ g hX hRs hR dx L i
lemma ZpV {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (X Y:zaD) (R:ℕ→ zaD)
    (hXs:X.zam O) (hYs:Y.zam O) (hRs: ∀ i,(R i).zam O)
    (L:ℕ) (hL:1≤ L) (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (hR: ∀ j < L,∀ a,(R j a).order≤ 2 * j + 2)
    (dx dy:Fin 2) (b c:Bool) (ℓ:Base→L[ℝ] ℝ):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      WB S s (m + (2 * L + 1)) B (lowJet G)→
      ∀ (g:Geometry (E:=R4) S (cvV dy)) (U:ℕ→ Family S R4),
        zaD.Represents G X g.longitudinal→
        zaD.Represents G Y g.transverse→
        (∀ i,zaD.Represents G (R i) (U i))→
        WB S z m (D * z ^ L / s ^ d)
          (fun p=> ∑ r∈ Finset.Ico L (2 * L + 1),z ^ r *
            (zkK L r (zvh g U (cvV dx) L b)
              (zvh g U (cvV dx) L c)).zbc ℓ z p):=by
  obtain ⟨d,hd⟩:=ZoQ (S:=S) hO hK hKO
    (zxV X Y R dx dy L b) (zxV X Y R dx dy L c)
    (zBF hO hXs hYs hRs dx dy L b)
    (zBF hO hXs hYs hRs dx dy L c) L (2 * L + 1) (by omega)
    (fun i hi a=>zMU hL hX hY hR dx dy b hi a)
    (fun i hi a=>zMU hL hX hY hR dx dy c hi a) ℓ
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hb⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hGb g U hXg hYg hrep
  have hQ:Set.MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  exact hb G s z hz hzs hs1 hG hGK hGb _ _
    (zOr hO hG hQ dx dy g hXg hYg hRs hrep L b)
    (zOr hO hG hQ dx dy g hXg hYg hRs hrep L c)
end zbq
end JP
end SR
end
section
open scoped BigOperators ContDiff
namespace SR
namespace zbm
open zaR
open SR.zbz (zio zsn zuw zso zkj zyl zpy zxJ)
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {O:TopologicalSpace.Opens A}
namespace Geometry
variable {dy:A} (g:Geometry (E:=E) O dy)
omit [FiniteDimensional ℝ A] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma ZcW (dx:A) (U:ℕ→ Family O E) (L:ℕ)
    {p:A} (hpO:p∈ O) (t:Period):
    (g.zpz dx U L 0).val p t=inner ℝ (g.X₀ p) (g.X₀ p) + g.q p∧
    (g.zot dx U L 0).val p t=inner ℝ (g.X₀ p) (g.Y p)∧
    (g.zpA U L 0).val p t=inner ℝ (g.Y p) (g.Y p):=by
  have hp:=g.perpX₀ p hpO _ (g.V_mem p hpO t)
  have hy:=g.perpY p hpO _ (g.V_mem p hpO t)
  have hp':inner ℝ (g.V.val p t) (g.X₀ p)=0:=by
    rw [real_inner_comm]
    exact hp
  have hy':inner ℝ (g.V.val p t) (g.Y p)=0:=by
    rw [real_inner_comm]
    exact hy
  simp only [zpz,zot,zpA,zAj,
    zuw (Nat.zero_le L),Finset.sum_range_one,Nat.sub_zero,
    zHP,zHS,longitudinal,transverse,Family.add_apply,
    Family.zjp _ _ hpO,inner_add_left,inner_add_right,hp,hp',hy',g.circle p hpO t,add_zero,
    zero_add]
  trivial
omit [FiniteDimensional ℝ E] in
lemma zXe {F:A→ E} (hF:ContDiffOn ℝ ∞ F O)
    (U:ℕ→ Family O E) (hinit:U 0=g.initial)
    (ℓ:A→L[ℝ] ℝ) (dx:A) (hℓx:ℓ dx=1) (hℓy:ℓ dy=0)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p + average (g.V.val p))
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p)
    (n:ℕ) (z:ℝ) (hz:z≠ 0) {p:A} (hpO:p∈ O):
    let f:=zbp F U ℓ (n + 1) z
    let t:Period:=((ℓ p / z:ℝ):Period)
    let L:=n + 1
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx)=
      (∑ r∈ Finset.range L,(g.zpz dx U L r).val p t * z ^ r) +
        ∑ r∈ Finset.Ico L (2 * L + 1),(g.zpz dx U L r).val p t * z ^ r∧
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy)=
      (∑ r∈ Finset.range L,(g.zot dx U L r).val p t * z ^ r) +
        ∑ r∈ Finset.Ico L (2 * L + 1),(g.zot dx U L r).val p t * z ^ r∧
    inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy)=
      (∑ r∈ Finset.range L,(g.zpA U L r).val p t * z ^ r) +
        ∑ r∈ Finset.Ico L (2 * L + 1),(g.zpA U L r).val p t * z ^ r:=by
  dsimp only
  rw [g.ZxC hF U hinit ℓ dx hℓx hX n z hz hpO,
    g.ZxD hF U ℓ hℓy hY (n + 1) z hpO]
  simp only [zpz,zot,zpA,zAj]
  exact ⟨zso (n + 1) (n + 1) (by omega) _ _ z,
    zso (n + 1) (n + 1) (by omega) _ _ z,
    zso (n + 1) (n + 1) (by omega) _ _ z⟩
end Geometry
end zbm
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace zbm
open zaR
open SR.zbz (zpy)
private lemma zO8 (n:ℕ) (c e:ℕ→ ℝ) (q z:ℝ)
    (hzero:c 0=q) (h: ∀ r,0 < r→ r < n + 1→ c r=e r):
    (∑ r∈ Finset.range (n + 1),c r * z ^ r)=
      q + ∑ r∈ Finset.Ico 1 (n + 1),e r * z ^ r:=by
  have hs:=zpy z c n
  simp only [smul_eq_mul,mul_comm] at hs
  rw [hs,hzero]
  congr 1
  apply Finset.sum_congr rfl
  intro r hr
  obtain ⟨hr,hrn⟩:=Finset.mem_Ico.mp hr
  rw [h r (by omega) hrn]
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] {O:TopologicalSpace.Opens A} {dy:A}
namespace Geometry
omit [CompleteSpace E] in
lemma Zku (g:Geometry (E:=E) O dy)
    (dx:A) (U:ℕ→ Family O E) (n:ℕ)
    (hy₁:(g.zdT U 1).fluct=0)
    (hc: ∀ r,1≤ r→ r≤ n→
      (g.zfB dx U r).fluct=0∧
      (g.zfs dx U r).fluct=0∧(g.zdT U (r + 1)).fluct=0)
    {r:ℕ} (hr:0 < r) (hrn:r < n + 1) (p:A) (t:Period):
    (g.zpz dx U (n + 1) r).val p t=average ((g.zfB dx U r).val p)∧
    (g.zot dx U (n + 1) r).val p t=average ((g.zfs dx U r).val p)∧
    (g.zpA U (n + 1) r).val p t=average ((g.zdT U r).val p):=by
  obtain ⟨hx,hxy,_⟩:=hc r hr (by omega)
  have hy:(g.zdT U r).fluct=0:=by
    by_cases he:r=1
    · simpa only [he] using hy₁
    · simpa only [Nat.sub_add_cancel (by omega:1≤ r)] using
        (hc (r - 1) (by omega) (by omega)).2.2
  have mean_eq (f:Family O ℝ) (hf:f.fluct=0):f.val p t=average (f.val p):=by
    have ht:=congrArg (fun w:Family O ℝ=>w.val p t) hf
    simp only [Family.zoV,fluctuation,Family.zero_apply] at ht
    exact sub_eq_zero.mp ht
  change (zkK (n + 1) r _ _).val p t=_∧
    (zkK (n + 1) r _ _).val p t=_∧
    (zkK (n + 1) r _ _).val p t=_
  simp only [zAj]
  exact ⟨(g.zQB dx U hr hrn p t).trans (mean_eq _ hx),
    (g.zHR dx U hr hrn p t).trans (mean_eq _ hxy),
    (g.zQG U hr (by omega) p t).trans (mean_eq _ hy)⟩
lemma Zyi (g:Geometry (E:=E) O dy)
    {F:A→ E} (hF:ContDiffOn ℝ ∞ F O) (U:ℕ→ Family O E)
    (hinit:U 0=g.initial) (n:ℕ) (dx:A)
    (hy₁:(g.zdT U 1).fluct=0)
    (hc: ∀ r,1≤ r→ r≤ n→
      (g.zfB dx U r).fluct=0∧
      (g.zfs dx U r).fluct=0∧(g.zdT U (r + 1)).fluct=0)
    (ℓ:A→L[ℝ] ℝ) (hℓx:ℓ dx=1) (hℓy:ℓ dy=0)
    (hX: ∀ p∈ O,fderiv ℝ F p dx=g.X₀ p + average (g.V.val p))
    (hY: ∀ p∈ O,fderiv ℝ F p dy=g.Y p)
    (z:ℝ) (hz:z≠ 0) {p:A} (hp:p∈ O):
    let f:=zbp F U ℓ (n + 1) z
    let t:Period:=((ℓ p / z:ℝ):Period)
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dx)=
      (inner ℝ (g.X₀ p) (g.X₀ p) + g.q p) +
      (∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfB dx U r).val p) * z ^ r) +
      (∑ r∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.zpz dx U (n + 1) r).val p t * z ^ r)∧
    inner ℝ (fderiv ℝ f p dx) (fderiv ℝ f p dy)=
      inner ℝ (g.X₀ p) (g.Y p) +
      (∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfs dx U r).val p) * z ^ r) +
      (∑ r∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.zot dx U (n + 1) r).val p t * z ^ r)∧
    inner ℝ (fderiv ℝ f p dy) (fderiv ℝ f p dy)=
      inner ℝ (g.Y p) (g.Y p) +
      (∑ r∈ Finset.Ico 1 (n + 1),average ((g.zdT U r).val p) * z ^ r) +
      (∑ r∈ Finset.Ico (n + 1) (2 * (n + 1) + 1),
        (g.zpA U (n + 1) r).val p t * z ^ r):=by
  dsimp only
  let t:Period:=((ℓ p / z:ℝ):Period)
  obtain ⟨hxx,hxy,hyy⟩:=g.zXe hF U hinit ℓ dx hℓx hℓy hX hY n z hz hp
  obtain ⟨hxx₀,hxy₀,hyy₀⟩:=g.ZcW dx U (n + 1) hp t
  have hcoeff:=fun (r:ℕ) (hr:0 < r) (hn:r < n + 1)=>
    g.Zku dx U n hy₁ hc hr hn p t
  rw [zO8 n _ _ _ z hxx₀ (fun r hr hn=>(hcoeff r hr hn).1)] at hxx
  rw [zO8 n _ _ _ z hxy₀ (fun r hr hn=>(hcoeff r hr hn).2.1)] at hxy
  rw [zO8 n _ _ _ z hyy₀ (fun r hr hn=>(hcoeff r hr hn).2.2)] at hyy
  exact ⟨hxx,hxy,hyy⟩
end Geometry
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace JP
open zbm WE zaR
namespace zbq
public def zkI {S:TopologicalSpace.Opens Base} {dy:Base}
    (g:Geometry (E:=R4) S dy) (dx:Base) (U:ℕ→ Family S R4)
    (n:ℕ) (b c:Bool) (z:ℝ) (p:Base):ℝ:=
  if b && c then
    inner ℝ (g.X₀ p) (g.X₀ p) + g.q p +
      ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfB dx U r).val p) * z ^ r
  else if b || c then
    inner ℝ (g.X₀ p) (g.Y p) +
      ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfs dx U r).val p) * z ^ r
  else
    inner ℝ (g.Y p) (g.Y p) +
      ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zdT U r).val p) * z ^ r
lemma Zpa {S:TopologicalSpace.Opens Base} {O K:Set LowJet}
    (hO:IsOpen O) (hK:IsCompact K) (hKO:K ⊆ O)
    (X Y:zaD) (R:ℕ→ zaD)
    (hXs:X.zam O) (hYs:Y.zam O) (hRs: ∀ i,(R i).zam O)
    (n:ℕ) (hX: ∀ a,(X a).order≤ 2) (hY: ∀ a,(Y a).order≤ 2)
    (hR: ∀ j < n + 1,∀ a,(R j a).order≤ 2 * j + 2)
    (dx dy:Fin 2) (b c:Bool) (ℓ:Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV dx)=1) (hℓy:ℓ (cvV dy)=0):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ Set.MapsTo (lowJet G) S K→
      WB S s (m + (2 * (n + 1) + 1)) B (lowJet G)→
      ∀ (g:Geometry (E:=R4) S (cvV dy)) (U:ℕ→ Family S R4)
        (F:Base→ R4),
        zaD.Represents G X g.longitudinal→
        zaD.Represents G Y g.transverse→
        (∀ i,zaD.Represents G (R i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV dx) U r).fluct=0∧
          (g.zfs (cvV dx) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)→
        ContDiffOn ℝ ∞ F S→
        (∀ p∈ S,fderiv ℝ F p (cvV dx)=g.X₀ p + average (g.V.val p))→
        (∀ p∈ S,fderiv ℝ F p (cvV dy)=g.Y p)→
        WB S z m (D * z ^ (n + 1) / s ^ d)
          (fun p=>inner ℝ
            (fderiv ℝ (zbp F U ℓ (n + 1) z) p
              (zfn (cvV dx) (cvV dy) b))
            (fderiv ℝ (zbp F U ℓ (n + 1) z) p
              (zfn (cvV dx) (cvV dy) c)) -
            zkI g (cvV dx) U n b c z p):=by
  obtain ⟨d,hd⟩:=ZpV hO hK hKO X Y R hXs hYs hRs
    (n + 1) (by omega) hX hY hR dx dy (b || c) (b && c) ℓ
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hb⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGK hGb g U F hXg hYg hrep hinit hy hc hF hDX hDY
  have htail:=hb G s z hz hzs hs1 hG hGK hGb g U hXg hYg hrep
  apply htail.congr
  intro p hp
  obtain ⟨hxx,hxy,hyy⟩:=g.Zyi hF U hinit n
    (cvV dx) hy hc ℓ hℓx hℓy hDX hDY z hz.ne' hp
  cases b <;> cases c
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
    change _ - _= ∑ r∈ _,z ^ r * (g.zpA U (n + 1) r).val p _
    rw [hyy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
    rw [real_inner_comm]
    change _ - _= ∑ r∈ _,z ^ r * (g.zot (cvV dx) U (n + 1) r).val p _
    rw [hxy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
    change _ - _= ∑ r∈ _,z ^ r * (g.zot (cvV dx) U (n + 1) r).val p _
    rw [hxy]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
  · simp only [zfn,zkI,zvh,Family.zbc,
      Bool.and,Bool.or,↓reduceIte]
    change _ - _= ∑ r∈ _,z ^ r * (g.zpz (cvV dx) U (n + 1) r).val p _
    rw [hxx]
    simp only [add_sub_cancel_left]
    exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
end zbq
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace SV
open RM JP zaE zbm
open zaR WE
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
public def zEY {S:TopologicalSpace.Opens JP.Base}
    (g:Geometry (E:=Euclidean) S (cvV 1))
    (U:ℕ→ Family S Euclidean) (n:ℕ) (b c:Bool) (z:ℝ)
    (p:JP.Base):ℝ:=
  if b && c then
    ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfB (cvV 0) U r).val p) * z ^ r
  else if b || c then
    ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zfs (cvV 0) U r).val p) * z ^ r
  else
    ∑ r∈ Finset.Ico 1 (n + 1),average ((g.zdT U r).val p) * z ^ r
lemma ZEz {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (U:ℕ→ Family S Euclidean)
    (n:ℕ) (b c:Bool) (z:ℝ) {p:JP.Base} (hp:p∈ S):
    let g:=l.geometry G hG hGO
    zbq.zkI g (cvV 0) U n b c z p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) c)) +
      (if b && c then l.amplitude (lowJet G p) ^ 2 else 0) + zEY g U n b c z p:=by
  dsimp only
  cases b <;> cases c <;>
    simp only [zbq.zkI,zEY,zbq.zfn,
      Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte,
      zrY hG,Matrix.cons_val_zero,Matrix.cons_val_one]
  · simp only [add_zero]; rfl
  · change inner ℝ (zaE.toEuclidean (tangent (lowJet G p))) (zaE.toEuclidean (slot 2 (lowJet G p))) + _=_
    rw [l.zZr (hGO hp),real_inner_comm (zaE.toEuclidean (slot 1 (lowJet G p))) (zaE.toEuclidean (slot 2 (lowJet G p)))]
    simp only [add_zero]
  · change inner ℝ (zaE.toEuclidean (tangent (lowJet G p))) (zaE.toEuclidean (slot 2 (lowJet G p))) + _=_
    rw [l.zZr (hGO hp)]
    simp only [add_zero]
  · change (inner ℝ (zaE.toEuclidean (tangent (lowJet G p))) (zaE.toEuclidean (tangent (lowJet G p))) +
      l.q (lowJet G p)) + _=_
    rw [l.ZC4 (hGO hp)]
lemma ZpS {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (b c:Bool) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m + (2 * (n + 1) + 1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r + 1)).fluct=0)→
        WB S z m (D * z ^ (n + 1) / s ^ d)
          (fun p=>inner ℝ
            (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n + 1) z) p
              (zbq.zfn (cvV 0) (cvV 1) b))
            (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n + 1) z) p
              (zbq.zfn (cvV 0) (cvV 1) c)) -
            zbq.zkI g (cvV 0) U n b c z p):=by
  have hd: ∀ J∈ O,zeH.gramDet (yData J) (cData J)≠ 0:=by
    intro J hJ
    rw [yData,cData,zEu]
    exact l.gram_ne J hJ
  have hRs:=zbq.zC0 O.isOpen zvA zIx
    (zvy l) l.zp6 hd l.smoothQ (fun _ hJ=>l.q_pos hJ)
    (fun _ hJ=>l.zzu hJ) 0 1 n
  obtain ⟨d,hb⟩:=zbq.Zpa (S:=S) O.isOpen hK hKO
    (zbq.longitudinal xData l.ziK) (zbq.transverse yData)
    (l.zf5 n)
    (zbq.zsX (zvy l) l.zp6)
    (zbq.zxR zvA) hRs n (fun _=>le_rfl) (fun _=>le_rfl)
    (fun j _ a=>zbq.ztz _ _ _ _ _ 0 1 n j a)
    0 1 b c ℓ hℓx hℓy
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hbound⟩:=hb m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGs g U hrep hinit hy hc
  exact hbound G s z hz hzs hs1 hG hGK hGs g U (fun q=>zaE.toEuclidean (G q))
    (zbq.zOq g xData l.ziK (fun _ _=>rfl)
      (fun _ hp=>l.zr4 hG (fun _ hp=>hKO (hGK hp)) hp))
    (zbq.zBp g yData (fun _ _=>rfl))
    hrep hinit hy hc (zaE.toEuclidean.contDiff.comp hG).contDiffOn
    (fun _ hp=>l.zEn hG (fun _ hp=>hKO (hGK hp)) hp)
    (fun p _=>l.zXT hG (fun _ hp=>hKO (hGK hp)) p)
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace SV
open RM JP zaE zbm zaR
namespace Loop
variable {O:TopologicalSpace.Opens LowJet} (l:Loop O)
lemma zrw (n i:ℕ):
    (l.zf5 n i).zam O:=
  zbq.zC0 O.isOpen zvA zIx
    (zvy l) l.zp6
    (fun J hJ=>by rw [yData,cData,zEu]; exact l.gram_ne J hJ)
    l.smoothQ (fun _ hJ=>l.q_pos hJ) (fun _ hJ=>l.zzu hJ) 0 1 n i
lemma zMe (n:ℕ) (b c:Bool) (r:Fin n):
    (l.zkJ n b c r).zam O:=by
  apply Expression.Zf3 O.isOpen
  apply zbq.zO1
  all_goals
    intro i
    exact zbq.zBF O.isOpen
      (zbq.zsX (zvy l) l.zp6)
      (zbq.zxR zvA) (l.zrw n)
      0 1 (n+1) _ i
public def zwZ {S:TopologicalSpace.Opens JP.Base}
    (g:Geometry (E:=Euclidean) S (cvV 1))
    (U:ℕ→ Family S Euclidean) (b c:Bool) (r:ℕ) (p:JP.Base):ℝ:=
  if b && c then average ((g.zfB (cvV 0) U r).val p)
  else if b || c then average ((g.zfs (cvV 0) U r).val p)
  else average ((g.zdT U r).val p)
lemma ZED {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool) (r:Fin n)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    {p:JP.Base} (hp:p∈ S) (t:ℝ):
    (l.zkJ n b c r).eval G (p,t)=
      zwZ (l.geometry G hG hGO) U b c (r.val+1) p:=by
  let g:=l.geometry G hG hGO
  have hX:zaD.Represents G
      (zbq.longitudinal xData l.ziK) g.longitudinal:=
    zbq.zOq g xData l.ziK (fun _ _=>rfl)
      (fun _ hp=>l.zr4 hG hGO hp)
  have hY:zaD.Represents G (zbq.transverse yData) g.transverse:=
    zbq.zBp g yData (fun _ _=>rfl)
  have hT (b:Bool) (i:ℕ):=zbq.zOr
    O.isOpen hG hGO 0 1 g hX hY (l.zrw n) hU (n+1) b i
  have hrep:=zbq.Zez (hT (b || c)) (hT (b && c))
    (n+1) (r.val+1)
  have hs:=zbq.zO1
    (fun i=>zbq.zBF O.isOpen
      (zbq.zsX (zvy l) l.zp6)
      (zbq.zxR zvA) (l.zrw n)
      0 1 (n+1) (b || c) i)
    (fun i=>zbq.zBF O.isOpen
      (zbq.zsX (zvy l) l.zp6)
      (zbq.zxR zvA) (l.zrw n)
      0 1 (n+1) (b && c) i) (n+1) (r.val+1)
  unfold zkJ zMf
  rw [Expression.zKM O.isOpen hs G (hGO hp)]
  have hr:0 < r.val+1:=by omega
  have hrn:r.val+1 < n+1:=by omega
  cases b <;> cases c
  all_goals
    simp only [Bool.and,Bool.or,zwZ,Bool.false_eq_true,↓reduceIte]
    simp only [Bool.and,Bool.or] at hrep
    simp_rw [hrep p hp,zAj]
  · change (∫ s in (0:ℝ)..1,(g.zQF U (n+1) p (s:Period)).coeff (r.val+1))=
      average ((g.zdT U (r.val+1)).val p)
    simp_rw [g.zQG U hr hrn.le]
    exact zbT.zfJ _
  · change (∫ s in (0:ℝ)..1,(g.zHQ (cvV 0) U (n+1) p
      (s:Period)).coeff (r.val+1))=average ((g.zfs (cvV 0) U
        (r.val+1)).val p)
    simp_rw [g.zHR (cvV 0) U hr hrn]
    exact zbT.zfJ _
  · change (∫ s in (0:ℝ)..1,(g.zHQ (cvV 0) U (n+1) p
      (s:Period)).coeff (r.val+1))=average ((g.zfs (cvV 0) U
        (r.val+1)).val p)
    simp_rw [g.zHR (cvV 0) U hr hrn]
    exact zbT.zfJ _
  · change (∫ s in (0:ℝ)..1,(g.zQA (cvV 0) U (n+1) p
      (s:Period)).coeff (r.val+1))=average ((g.zfB (cvV 0) U
        (r.val+1)).val p)
    simp_rw [g.zQB (cvV 0) U hr hrn]
    exact zbT.zfJ _
lemma ZEE {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    (z:ℝ) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    Perturbation.eval (l.zkJ n b c) z G (p,t)=
      zEY (l.geometry G hG hGO) U n b c z p:=by
  unfold Perturbation.eval
  simp_rw [l.ZED hG hGO n b c _ U hU hp t]
  change (∑ r:Fin n,(fun j:ℕ=>z^(j+1)*
    zwZ (l.geometry G hG hGO) U b c (j+1) p) r.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>z^(j+1)*
    zwZ (l.geometry G hG hGO) U b c (j+1) p)]
  have he:=Finset.sum_Ico_add'
    (fun r=>z^r*zwZ (l.geometry G hG hGO) U b c r p) 0 n 1
  simp only [zero_add,Nat.Ico_zero_eq_range] at he
  rw [he]
  cases b <;> cases c <;>
    simp only [zwZ,zEY,Bool.and,Bool.or,Bool.false_eq_true,↓reduceIte]
  all_goals exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)
lemma ZEA {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    (z:ℝ) {p:JP.Base} (hp:p∈ S):
    zbq.zkI (l.geometry G hG hGO) (cvV 0) U n b c z p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) c)) +
      (if b && c then l.amplitude (lowJet G p)^2 else 0) +
        Perturbation.eval (l.zkJ n b c) z G (p,0):=by
  rw [l.ZEE hG hGO n b c U hU z hp 0]
  exact l.ZEz hG hGO U n b c z hp
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace JP
namespace zaD
open zbm WE
public def zlf (R:zaD) (k:Fin 3):zaD:=
  ![R.slow 0,R.slow 1,R.angle] k
public def zoF {S:TopologicalSpace.Opens Base}
    (U:Family S R4) (k:Fin 3):Family S R4:=
  ![U.slow (cvV 0),U.slow (cvV 1),U.angle] k
lemma zCZ {O:Set LowJet} (hO:IsOpen O) {R:zaD}
    (hR:R.zam O) (k:Fin 3):(R.zlf k).zam O:=by
  fin_cases k
  · exact fun a=>Expression.zlB hO 0 (hR a)
  · exact fun a=>Expression.zlB hO 1 (hR a)
  · exact fun a=>Expression.zGH hO (hR a)
lemma zIX {R:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ a,(R a).order≤ N) (k:Fin 3) (a:Fin 4):
    (R.zlf k a).order≤ N+1:=by
  fin_cases k
  · exact zm2 hN hR 0 a
  · exact zm2 hN hR 1 a
  · change (R a).angle.order≤ N+1
    rw [Expression.zMQ]
    exact (hR a).trans (Nat.le_succ N)
lemma zOo {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hGO:MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O) (hR:Represents G R U)
    (k:Fin 3):Represents G (R.zlf k) (zoF U k):=by
  fin_cases k
  · exact zqM hO hG hGO hRs hR 0
  · exact zqM hO hG hGO hRs hR 1
  · exact Zey hO hGO hRs hR
lemma zI8 {S:TopologicalSpace.Opens Base} {O Q:Set LowJet}
    (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (R:ℕ→ zaD) (L N:ℕ) (hN:2≤ N)
    (hRs: ∀ i < L,(R i).zam O) (hRo: ∀ i < L,∀ a,(R i a).order≤ N)
    (ℓ:Base→L[ℝ] ℝ):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ MapsTo (lowJet G) S Q→
      WB S s (N+2) B (lowJet G)→
      ∀ U:ℕ→ Family S R4,(∀ i < L,Represents G (R i) (U i))→
      ∀ i < L,∀ k j:Fin 3,∀ p∈ S,
        ‖(zoF (U i) k).zbc ℓ z p‖ ≤ D/s^loss∧
        ‖(zoF (zoF (U i) k) j).zbc ℓ z p‖ ≤
          D/s^loss:=by
  classical
  let I:=Bool × Fin 3 × Fin 3 × Fin L
  let R':I→ zaD:=fun a=>if a.1 then
    ((R a.2.2.2).zlf a.2.1).zlf a.2.2.1
    else (R a.2.2.2).zlf a.2.1
  have hR's (a:I):(R' a).zam O:=by
    dsimp only [R']
    split_ifs
    · exact zCZ hO
        (zCZ hO (hRs _ a.2.2.2.isLt) _) _
    · exact zCZ hO (hRs _ a.2.2.2.isLt) _
  have hR'o (a:I) (v:Fin 4):(R' a v).order≤ N+2:=by
    dsimp only [R']
    split_ifs
    · exact zIX (by omega)
        (zIX hN (hRo _ a.2.2.2.isLt) _) _ v
    · exact (zIX hN (hRo _ a.2.2.2.isLt) _ v).trans (by omega)
  let loss:=Finset.univ.sup (fun a:I=>Finset.univ.sup (fun v:Fin 4=>(R' a v).loss))
  have hl (a:I) (v:Fin 4):(R' a v).loss≤ loss:=
    (Finset.le_sup (f:=fun v:Fin 4=>(R' a v).loss) (Finset.mem_univ v)).trans
      (Finset.le_sup (f:=fun a:I=>Finset.univ.sup (fun v:Fin 4=>(R' a v).loss))
        (Finset.mem_univ a))
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=zJa (S:=S) hO hQ hQO R' hR's (N+2) loss hR'o hl ℓ 0 B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGQ hb U hrep i hi k j p hp
  have hGO:MapsTo (lowJet G) S O:=fun _ hx=>hQO (hGQ hx)
  let U':I→ Family S R4:=fun a=>if a.1 then
    zoF (zoF (U a.2.2.2) a.2.1) a.2.2.1
    else zoF (U a.2.2.2) a.2.1
  have hrep' (a:I):Represents G (R' a) (U' a):=by
    dsimp only [R',U']
    split_ifs
    · exact zOo hO hG hGO
        (zCZ hO (hRs _ a.2.2.2.isLt) _)
        (zOo hO hG hGO (hRs _ a.2.2.2.isLt) (hrep _ a.2.2.2.isLt) _) _
    · exact zOo hO hG hGO (hRs _ a.2.2.2.isLt) (hrep _ a.2.2.2.isLt) _
  have hh:=hd G s z hz hzs hs1 hG hGQ (by simpa only [zero_add] using hb) U' hrep'
  exact ⟨(hh (false,k,j,⟨i,hi⟩)).norm_le hp,(hh (true,k,j,⟨i,hi⟩)).norm_le hp⟩
end zaD
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma zsH (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (L:ℕ) {z C:ℝ} {p:A}
    (hz:0≤ z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < L,‖(U i).zbc ℓ z p‖ ≤ C):
    ‖zcl U ℓ L z p‖ ≤ L*C:=by
  apply (norm_sum_le _ _).trans
  calc
    ∑ i∈ Finset.range L,‖z^i • (U i).zbc ℓ z p‖ ≤
        ∑ _i∈ Finset.range L,C:=by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _)]
      exact (mul_le_mul_of_nonneg_left (hU i (Finset.mem_range.mp hi)) (pow_nonneg hz _)).trans
        (mul_le_of_le_one_left hC (pow_le_one₀ hz hz1))
    _=L*C:=by simp
lemma zNl (U:ℕ→ Family A E)
    (ℓ:A→L[ℝ] ℝ) (n:ℕ) {z C:ℝ} {p:A}
    (hz:0≤ z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < n+1,‖(U i).zbc ℓ z p‖ ≤ C):
    ‖zcl U ℓ (n+1) z p-(U 0).zbc ℓ z p‖ ≤ (n*C)*z:=by
  rw [Zce,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hz]
  have hh:=zsH (fun i=>U (i+1)) ℓ n hz hz1 hC
    (fun i hi=>hU (i+1) (by omega))
  exact (mul_le_mul_of_nonneg_left hh hz).trans_eq (mul_comm _ _)
lemma ZVg {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (L:ℕ) {dy:A} (hy:ℓ dy=0)
    {z C:ℝ} {p:A} (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < L,‖((U i).slow dy).zbc ℓ z p‖ ≤ C)
    (hUU: ∀ i < L,‖(((U i).slow dy).slow dy).zbc ℓ z p‖ ≤ C):
    ‖zaM (zbp F U ℓ L z) dy p-zaM F dy p‖ ≤ (L*C)*z∧
    ‖zaM (zaM (zbp F U ℓ L z) dy) dy p-
      zaM (zaM F dy) dy p‖ ≤ (L*C)*z:=by
  constructor
  · rw [zwv hF U ℓ L hz.ne' dy]
    simp only [hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (zsH _ ℓ L hz.le hz1 hC hU) hz.le).trans_eq
      (mul_comm _ _)
  · rw [zEf hF U ℓ L hz.ne' dy hy]
    simp only [hy,zero_smul,add_zero,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left (zsH _ ℓ L hz.le hz1 hC hUU) hz.le).trans_eq
      (mul_comm _ _)
end zbz
end SR
namespace SR
namespace zbm
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {O:TopologicalSpace.Opens A}
lemma zX0 (W:zbz.Family A E) (U:Family O E)
    (hW:W.val=U.val) (v:A) {p:A} (hp:p∈ O) (t:Period):
    (W.slow v).val p t=(U.slow v).val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.zmj,Family.zmj U v hp,hW]
lemma zEr (W:zbz.Family A E) (U:Family O E)
    (hW: ∀ p∈ O,∀ t:Period,W.val p t=U.val p t)
    (v:A) {p:A} (hp:p∈ O) (t:Period):
    (W.slow v).val p t=(U.slow v).val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.zmj,Family.zmj U v hp]
  have he:(fun z:A × ℝ=>W.val z.1 (z.2:Period))=ᶠ[nhds (p,s)]
      (fun z=>U.val z.1 (z.2:Period)):=by
    filter_upwards [(O.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩] with z hz
    exact hW z.1 hz.1 (z.2:Period)
  exact congrArg (fun L:(A × ℝ)→L[ℝ] E=>L (v,0)) he.fderiv_eq
end zbm
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZD0 {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (n:ℕ) {dx:A} (hx:ℓ dx=1)
    {z C:ℝ} {p:A} (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < n+1,‖((U i).slow dx).zbc ℓ z p‖ ≤ C)
    (hA: ∀ i < n+1,‖(U i).angle.zbc ℓ z p‖ ≤ C):
    ‖zaM (zbp F U ℓ (n+1) z) dx p-
      (zaM F dx p+(U 0).angle.zbc ℓ z p)‖ ≤ (2*(n+1)*C)*z:=by
  have he:zaM (zbp F U ℓ (n+1) z) dx p-
      (zaM F dx p+(U 0).angle.zbc ℓ z p)=
      z • zcl (fun i=>(U i).slow dx) ℓ (n+1) z p+
        (zcl (fun i=>(U i).angle) ℓ (n+1) z p-(U 0).angle.zbc ℓ z p):=by
    rw [zwv hF U ℓ (n+1) hz.ne' dx]
    simp only [hx,one_smul]
    abel
  rw [he]
  have hs:=zsH (fun i=>(U i).slow dx) ℓ (n+1) hz.le hz1 hC hU
  have ha:=zNl (fun i=>(U i).angle) ℓ n hz.le hz1 hC hA
  calc
    _≤ ‖z • zcl (fun i=>(U i).slow dx) ℓ (n+1) z p‖+
        ‖zcl (fun i=>(U i).angle) ℓ (n+1) z p-(U 0).angle.zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*((n+1:ℕ)*C)+(n*C)*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hz.le) ha
    _≤ (2*(n+1)*C)*z:=by
      push_cast
      nlinarith [mul_nonneg hC hz.le]
end zbz
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma Zid {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hx:ℓ (cvV 0)=1):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖zbz.zaM f (cvV 0) p-
          (zbz.zaM F (cvV 0) p+(U 0).angle.zbc ℓ z p)‖ ≤
          D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.zI8 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨2*(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ D/s^loss:=div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hfirst (i:ℕ) (hi:i < n+1):
      ‖((W i).slow (cvV 0)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖((W i).slow (cvV 0)).val p ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zX0 (W i) (U i) rfl (cvV 0) hp]
    exact (hc i hi 0 0 p hp).1
  have hangle (i:ℕ) (hi:i < n+1):
      ‖(W i).angle.zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(W i).angle.val p ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwG (W i) (U i) rfl hp]
    exact (hc i hi 2 0 p hp).1
  have hout:=zbz.ZD0
    (zaE.toEuclidean.contDiff.comp hG) W ℓ n hx hz (hzs.trans hs1) hC hfirst hangle
  have he:(2*((n:ℝ)+1))*(D/s^loss)*z=(2*((n:ℝ)+1))*D*z/s^loss:=by ring
  rw [he] at hout
  have hangle0:(W 0).angle.zbc ℓ z p=(U 0).angle.zbc ℓ z p:=
    zwG (W 0) (U 0) rfl hp _
  rw [hangle0] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace JP
namespace zaD
open zbm WE
public def transverse (R:zaD) (second:Bool):zaD:=
  if second then (R.slow 1).slow 1 else R.slow 1
public def zP0 {S:TopologicalSpace.Opens Base} (U:Family S R4) (second:Bool):Family S R4:=
  if second then (U.slow (cvV 1)).slow (cvV 1) else U.slow (cvV 1)
lemma ZVh {O:Set LowJet} (hO:IsOpen O) {R:zaD}
    (hR:R.zam O) (second:Bool):(R.transverse second).zam O:=by
  have h1:(R.slow 1).zam O:=fun a=>Expression.zlB hO 1 (hR a)
  cases second
  · exact h1
  · exact fun a=>Expression.zlB hO 1 (h1 a)
lemma ZVf {R:zaD} {N:ℕ} (hN:2≤ N)
    (hR: ∀ a,(R a).order≤ N) (second:Bool) (a:Fin 4):
    (R.transverse second a).order≤ N+2:=by
  have h1:=zm2 hN hR 1
  cases second
  · exact (h1 a).trans (by omega)
  · exact zm2 (by omega) h1 1 a
lemma zBp {S:TopologicalSpace.Opens Base} {O:Set LowJet}
    (hO:IsOpen O) {G:Base→ Space} (hG:ContDiff ℝ ∞ G) (hGO:MapsTo (lowJet G) S O)
    {R:zaD} {U:Family S R4} (hRs:R.zam O) (hR:Represents G R U)
    (second:Bool):Represents G (R.transverse second) (zP0 U second):=by
  have h1:=zqM hO hG hGO hRs hR 1
  cases second
  · exact h1
  · exact zqM hO hG hGO
      (fun a=>Expression.zlB hO 1 (hRs a)) h1 1
lemma Zp0 {S:TopologicalSpace.Opens Base} {O Q:Set LowJet}
    (hO:IsOpen O) (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (R:ℕ→ zaD) (L N:ℕ) (hN:2≤ N)
    (hRs: ∀ i < L,(R i).zam O) (hRo: ∀ i < L,∀ a,(R i a).order≤ N)
    (ℓ:Base→L[ℝ] ℝ):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:Base→ Space) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      ContDiff ℝ ∞ G→ MapsTo (lowJet G) S Q→
      WB S s (N+2) B (lowJet G)→
      ∀ U:ℕ→ Family S R4,(∀ i < L,Represents G (R i) (U i))→
      ∀ i < L,∀ second:Bool,∀ p∈ S,
        ‖(zP0 (U i) second).zbc ℓ z p‖ ≤ D/s^loss:=by
  classical
  let R':Bool × Fin L→ zaD:=fun j=>(R j.2).transverse j.1
  let loss:=Finset.univ.sup (fun j:Bool × Fin L=>Finset.univ.sup (fun a:Fin 4=>(R' j a).loss))
  have hl (j:Bool × Fin L) (a:Fin 4):(R' j a).loss≤ loss:=
    (Finset.le_sup (f:=fun a:Fin 4=>(R' j a).loss) (Finset.mem_univ a)).trans
      (Finset.le_sup (f:=fun j:Bool × Fin L=>Finset.univ.sup (fun a:Fin 4=>(R' j a).loss))
        (Finset.mem_univ j))
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=zJa (S:=S) hO hQ hQO R'
    (fun j=>ZVh hO (hRs j.2 j.2.isLt) j.1) (N+2) loss
    (fun j a=>ZVf hN (hRo j.2 j.2.isLt) j.1 a) hl ℓ 0 B hB
  refine ⟨D,hD,?_⟩
  intro G s z hz hzs hs1 hG hGQ hb U hrep i hi second p hp
  have hGO:MapsTo (lowJet G) S O:=fun _ hx=>hQO (hGQ hx)
  have hh:=hd G s z hz hzs hs1 hG hGQ (by simpa only [zero_add] using hb)
    (fun j:Bool × Fin L=>zP0 (U j.2) j.1)
    (fun j=>zBp hO hG hGO (hRs j.2 j.2.isLt) (hrep j.2 j.2.isLt) j.1)
    (second,⟨i,hi⟩)
  exact hh.norm_le hp
end zaD
end JP
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma Zik {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖zbz.zaM f (cvV 1) p-
          zbz.zaM F (cvV 1) p‖ ≤ D*z/s^loss∧
        ‖zbz.zaM (zbz.zaM f (cvV 1))
            (cvV 1) p-
          zbz.zaM (zbz.zaM F (cvV 1))
            (cvV 1) p‖ ≤ D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.Zp0 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hw1 (i:ℕ) (q:JP.Base) (hq:q∈ S) (t:Period):
      ((W i).slow (cvV 1)).val q t=
        ((U i).slow (cvV 1)).val q t:=
    zX0 (W i) (U i) rfl (cvV 1) hq t
  have hw2 (i:ℕ) (q:JP.Base) (hq:q∈ S) (t:Period):
      (((W i).slow (cvV 1)).slow (cvV 1)).val q t=
        (((U i).slow (cvV 1)).slow (cvV 1)).val q t:=
    zEr ((W i).slow (cvV 1))
      ((U i).slow (cvV 1)) (hw1 i) (cvV 1) hq t
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ D/s^loss:=div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hfirst (i:ℕ) (hi:i < n+1):
      ‖((W i).slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖((W i).slow (cvV 1)).val p ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [hw1 i p hp]
    exact hc i hi false p hp
  have hsecond (i:ℕ) (hi:i < n+1):
      ‖(((W i).slow (cvV 1)).slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(((W i).slow (cvV 1)).slow (cvV 1)).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [hw2 i p hp]
    exact hc i hi true p hp
  have hout:=zbz.ZVg
    (zaE.toEuclidean.contDiff.comp hG) W ℓ (n+1) hy hz (hzs.trans hs1) hC hfirst hsecond
  have he:((n+1:ℕ):ℝ)*(D/s^loss)*z=((n+1:ℕ):ℝ)*D*z/s^loss:=by ring
  rw [he] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR
open WE NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZzP {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) {p:JP.Base} (hp:p∈ S) (t:ℝ):
    sC ((l.geometry G hG hGO).longitudinal.val p (t:Period))=
      VF.zg2 (slot 1 (lowJet G p)) (slot 2 (lowJet G p))
        (slot 6 (lowJet G p)) (l.velocity (lowJet G p,t)):=by
  rw [zbm.Geometry.longitudinal,Family.add_apply,
    Family.zjp _ _ hp,map_add,l.zr4 hG hGO hp,
    l.zrX (hGO hp)]
  change sC (zaE.toEuclidean (tangent (lowJet G p)))+
    l.velocity (lowJet G p,t)=_
  simp only [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply,
    tangent,normal,VF.zg2]
lemma Zif {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        ‖zeC (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p-
          ![VF.zg2 (slot 1 (lowJet G p)) (slot 2 (lowJet G p))
            (slot 6 (lowJet G p)) (l.velocity (lowJet G p,ℓ p/z)),
            slot 2 (lowJet G p),slot 6 (lowJet G p)]‖ ≤ D*z/s^loss:=by
  obtain ⟨lx,hxb⟩:=l.Zid (S:=S) hQ hQO n ℓ hx
  obtain ⟨ly,hyb⟩:=l.Zik (S:=S) hQ hQO n ℓ hy
  refine ⟨max lx ly,?_⟩
  intro B hB
  obtain ⟨Dx,hDx,hxb⟩:=hxb B hB
  obtain ⟨Dy,hDy,hyb⟩:=hyb B hB
  let D:=‖sC.toContinuousLinearMap‖*(Dx+Dy)
  refine ⟨D,mul_nonneg (norm_nonneg _) (add_nonneg hDx hDy),?_⟩
  intro G hG hGQ s z hz hzs hs1 hb U hU hrep hinit p hp
  have hs:0 < s:=hz.trans_le hzs
  have hGO:MapsTo (lowJet G) S O:=fun _ hq=>hQO (hGQ hq)
  let F:=fun q=>zaE.toEuclidean (G q)
  let f:=zbp F U ℓ (n+1) z
  let g:=l.geometry G hG hGO
  have hbound (C:ℝ) (hC:0≤ C) (hC':C≤ Dx+Dy)
      (d:ℕ) (hd:d≤ max lx ly):C*z/s^d≤ (Dx+Dy)*z/s^(max lx ly):=by
    calc
      _≤ C*z/s^(max lx ly):=div_le_div_of_nonneg_left (mul_nonneg hC hz.le)
        (pow_pos hs _) (pow_le_pow_of_le_one hs.le hs1 hd)
      _≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC' hz.le)
        (pow_nonneg hs.le _)
  have hxerr:=(hxb G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dx hDx (by linarith) lx (le_max_left _ _))
  obtain ⟨hyerr,hyyerr⟩:=hyb G hG hGQ s z hz hzs hs1 hb U hU hrep p hp
  have hdy:=hbound Dy hDy (by linarith) ly (le_max_right _ _)
  replace hyerr:=hyerr.trans hdy
  replace hyyerr:=hyyerr.trans hdy
  let W:=zqf U hU
  have hW:(W 0).val=g.initial.val:=by
    change (U 0).val=g.initial.val
    rw [hinit]
  have hx0:=g.zEB (W 0) hW (cvV 0)
    (fun q hq=>l.zEn hG hGO hq) hp ((ℓ p/z:ℝ):Period)
  rw [zwG (W 0) (U 0) rfl hp] at hx0
  change zbz.zaM F (cvV 0) p+
    (U 0).angle.zbc ℓ z p=g.longitudinal.val p ((ℓ p/z:ℝ):Period) at hx0
  rw [hx0] at hxerr
  have hy0:zbz.zaM F (cvV 1)=
      fun q=>zaE.toEuclidean (slot 2 (lowJet G q)):=by
    funext q
    exact zrY hG 1 q
  rw [hy0] at hyerr hyyerr
  change ‖zbz.zaM f (cvV 1) p-
    zaE.toEuclidean (slot 2 (lowJet G p))‖ ≤ _ at hyerr
  change ‖zbz.zaM (zbz.zaM f (cvV 1))
    (cvV 1) p-fderiv ℝ (fun q=>
      zaE.toEuclidean (slot 2 (lowJet G q))) p (cvV 1)‖ ≤ _ at hyyerr
  rw [zKK hG] at hyyerr
  have hcoord {u v:Euclidean} (he:‖u-v‖ ≤ (Dx+Dy)*z/s^(max lx ly)):
      ‖sC u-sC v‖ ≤ D*z/s^(max lx ly):=by
    calc
      _=‖sC (u-v)‖ :=by rw [map_sub]
      _≤ ‖sC.toContinuousLinearMap‖*‖u-v‖ :=
        sC.toContinuousLinearMap.le_opNorm _
      _≤ ‖sC.toContinuousLinearMap‖*((Dx+Dy)*z/s^(max lx ly)):=
        mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _=_:=by dsimp [D]; ring
  have hxc:=hcoord hxerr
  rw [l.ZzP hG hGO hp] at hxc
  have hyc:=hcoord hyerr
  have hyyc:=hcoord hyyerr
  simp only [zaE.toEuclidean,ContinuousLinearEquiv.apply_symm_apply] at hyc hyyc
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
    (add_nonneg hDx hDy)) hz.le) (pow_nonneg hs.le _))).mpr ?_
  intro k
  fin_cases k
  · exact hxc
  · exact hyc
  · exact hyyc
end Loop
end SV
end SR
end
section
open scoped ContDiff
namespace SR
namespace zbz
open zaR
variable {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
lemma ZFm {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (n:ℕ) {dx dy:A}
    (hx:ℓ dx=1) (hy:ℓ dy=0) {z C:ℝ} {p:A}
    (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hU: ∀ i < n+1,‖(((U i).slow dx).slow dy).zbc ℓ z p‖ ≤ C)
    (hA: ∀ i < n+1,‖((U i).angle.slow dy).zbc ℓ z p‖ ≤ C):
    ‖zaM (zaM (zbp F U ℓ (n+1) z) dx) dy p-
      (zaM (zaM F dx) dy p+((U 0).angle.slow dy).zbc ℓ z p)‖ ≤
        (2*(n+1)*C)*z:=by
  have he:zaM (zaM (zbp F U ℓ (n+1) z) dx) dy p-
      (zaM (zaM F dx) dy p+((U 0).angle.slow dy).zbc ℓ z p)=
      z • zcl (fun i=>((U i).slow dx).slow dy) ℓ (n+1) z p+
        (zcl (fun i=>(U i).angle.slow dy) ℓ (n+1) z p-
          ((U 0).angle.slow dy).zbc ℓ z p):=by
    rw [zEf hF U ℓ (n+1) hz.ne' dx hy]
    simp only [hx,one_smul]
    abel
  rw [he]
  have hs:=zsH (fun i=>((U i).slow dx).slow dy)
    ℓ (n+1) hz.le hz1 hC hU
  have ha:=zNl (fun i=>(U i).angle.slow dy)
    ℓ n hz.le hz1 hC hA
  calc
    _≤ ‖z • zcl (fun i=>((U i).slow dx).slow dy) ℓ (n+1) z p‖+
        ‖zcl (fun i=>(U i).angle.slow dy) ℓ (n+1) z p-
          ((U 0).angle.slow dy).zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*((n+1:ℕ)*C)+(n*C)*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hz.le) ha
    _≤ (2*(n+1)*C)*z:=by
      push_cast
      nlinarith [mul_nonneg hC hz.le]
lemma ZQh {F:A→ E} (hF:ContDiff ℝ ∞ F)
    (U:ℕ→ Family A E) (ℓ:A→L[ℝ] ℝ) (n:ℕ) {dx:A}
    (hx:ℓ dx=1) {z C:ℝ} {p:A} (hz:0 < z) (hz1:z≤ 1) (hC:0≤ C)
    (hFxx:‖zaM (zaM F dx) dx p‖ ≤ C)
    (hss: ∀ i < n+1,‖(((U i).slow dx).slow dx).zbc ℓ z p‖ ≤ C)
    (hsa: ∀ i < n+1,‖((U i).slow dx).angle.zbc ℓ z p‖ ≤ C)
    (has: ∀ i < n+1,‖((U i).angle.slow dx).zbc ℓ z p‖ ≤ C)
    (haa: ∀ i < n+1,‖(U i).angle.angle.zbc ℓ z p‖ ≤ C):
    ‖z • zaM (zaM (zbp F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.zbc ℓ z p‖ ≤ (4*(n+1)*C)*z:=by
  have hs:=zsH (fun i=>((U i).slow dx).slow dx)
    ℓ (n+1) hz.le hz1 hC hss
  have ha:=zsH (fun i=>((U i).slow dx).angle)
    ℓ (n+1) hz.le hz1 hC hsa
  have hb:=zsH (fun i=>(U i).angle.slow dx)
    ℓ (n+1) hz.le hz1 hC has
  have ht:=zNl (fun i=>(U i).angle.angle)
    ℓ n hz.le hz1 hC haa
  simp only [Nat.cast_add,Nat.cast_one] at hs ha hb ht
  have hscaled:‖z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p‖ ≤ (n+1)*C:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
    exact (mul_le_mul_of_nonneg_left hs hz.le).trans
      (mul_le_of_le_one_left (mul_nonneg (show (0:ℝ)≤ (n:ℝ)+1 by positivity) hC) hz1)
  have hi:‖zaM (zaM F dx) dx p+
      z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
      zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
      zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p‖ ≤ C+3*((n+1)*C):=by
    have hh:=(norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add hFxx hscaled)) ha)) hb)
    linarith
  have he:z • zaM (zaM (zbp F U ℓ (n+1) z) dx) dx p-
      (U 0).angle.angle.zbc ℓ z p=
      z • (zaM (zaM F dx) dx p+
        z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
        zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
        zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p)+
      (zcl (fun i=>(U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.zbc ℓ z p):=by
    rw [zWQ hF U ℓ (n+1) hz.ne' hx]
    abel
  rw [he]
  calc
    _≤ ‖z • (zaM (zaM F dx) dx p+
        z • zcl (fun i=>((U i).slow dx).slow dx) ℓ (n+1) z p+
        zcl (fun i=>((U i).slow dx).angle) ℓ (n+1) z p+
        zcl (fun i=>(U i).angle.slow dx) ℓ (n+1) z p)‖+
      ‖zcl (fun i=>(U i).angle.angle) ℓ (n+1) z p-
        (U 0).angle.angle.zbc ℓ z p‖ :=norm_add_le _ _
    _≤ z*(C+3*((n+1)*C))+(n*C)*z:=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hz]
      exact add_le_add (mul_le_mul_of_nonneg_left hi hz.le) ht
    _=(4*(n+1)*C)*z:=by ring
end zbz
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace zbm
open zaR JP
lemma ZzX {A E:Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {O:TopologicalSpace.Opens A}
    (W:zbz.Family A E) (U:Family O E)
    (hW: ∀ p∈ O,∀ t:Period,W.val p t=U.val p t)
    {p:A} (hp:p∈ O) (t:Period):W.angle.val p t=U.angle.val p t:=by
  refine Quotient.inductionOn' t ?_
  intro s
  rw [zbz.Family.ztp,Family.ztp U hp]
  have he:(fun z:A × ℝ=>W.val z.1 (z.2:Period))=ᶠ[nhds (p,s)]
      (fun z=>U.val z.1 (z.2:Period)):=by
    filter_upwards [(O.isOpen.prod isOpen_univ).mem_nhds ⟨hp,mem_univ s⟩] with z hz
    exact hW z.1 hz.1 (z.2:Period)
  exact congrArg (fun L:(A × ℝ)→L[ℝ] E=>L (0,1)) he.fderiv_eq
public def znZ (W:zbz.Family Base zaE.Euclidean)
    (k:Fin 3):zbz.Family Base zaE.Euclidean:=
  ![W.slow (cvV 0),W.slow (cvV 1),W.angle] k
lemma zXW {S:TopologicalSpace.Opens Base}
    (W:zbz.Family Base zaE.Euclidean)
    (U:Family S zaE.Euclidean)
    (hW: ∀ p∈ S,∀ t:Period,W.val p t=U.val p t)
    (k:Fin 3) {p:Base} (hp:p∈ S) (t:Period):
    (znZ W k).val p t=
      (zaD.zoF U k).val p t:=by
  fin_cases k
  · exact zEr W U hW _ hp t
  · exact zEr W U hW _ hp t
  · exact ZzX W U hW hp t
lemma zwH {S:TopologicalSpace.Opens Base}
    (W:zbz.Family Base zaE.Euclidean)
    (U:Family S zaE.Euclidean) (hW:W.val=U.val)
    (k j:Fin 3) {p:Base} (hp:p∈ S) (t:Period):
    (znZ (znZ W k) j).val p t=
      (zaD.zoF
        (zaD.zoF U k) j).val p t:=by
  apply zXW _ _ _ j hp t
  intro q hq r
  exact zXW W U (by intro q _ t; rw [hW]) k hq r
end zbm
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZVY {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖zbz.zaM (zbz.zaM f (cvV 0))
            (cvV 1) p-
          (zbz.zaM (zbz.zaM F (cvV 0))
            (cvV 1) p+((U 0).angle.slow (cvV 1)).zbc ℓ z p)‖ ≤
          D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.zI8 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨2*(n+1)*D,mul_nonneg (by positivity) hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ D/s^loss:=div_nonneg hD (pow_nonneg (hz.le.trans hzs) _)
  have hss (i:ℕ) (hi:i < n+1):
      ‖(((W i).slow (cvV 0)).slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(znZ (znZ (W i) 0) 1).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwH (W i) (U i) rfl 0 1 hp]
    exact (hc i hi 0 1 p hp).2
  have has (i:ℕ) (hi:i < n+1):
      ‖((W i).angle.slow (cvV 1)).zbc ℓ z p‖ ≤ D/s^loss:=by
    change ‖(znZ (znZ (W i) 2) 1).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwH (W i) (U i) rfl 2 1 hp]
    exact (hc i hi 2 1 p hp).2
  have hout:=zbz.ZFm
    (zaE.toEuclidean.contDiff.comp hG) W ℓ n hx hy hz (hzs.trans hs1) hC hss has
  have he:(2*((n:ℝ)+1))*(D/s^loss)*z=(2*((n:ℝ)+1))*D*z/s^loss:=by ring
  rw [he] at hout
  have hlead:((W 0).angle.slow (cvV 1)).zbc ℓ z p=
      ((U 0).angle.slow (cvV 1)).zbc ℓ z p:=
    zwH (W 0) (U 0) rfl 2 1 hp _
  rw [hlead] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace zaE
open JP
lemma ZRj {G:Base→ JP.Space} (hG:ContDiff ℝ ∞ G) (p:Base):
    fderiv ℝ (fun q=>slot 1 (lowJet G q)) p (cvV 0)=slot 3 (lowJet G p):=by
  funext a
  have hs:=(zjG 1).comp (zep hG)
  have he:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV 0))
    (fderiv_apply (hs.differentiable (by simp) p) a)
  calc
    _=fderiv ℝ (fun q=>lowJet G q (.inr (1,a))) p (cvV 0):=he.symm
    _=zgM G 0 p (.inr (1,a)):=zL9 G 0 _ p
    _=slot 3 (lowJet G p) a:=rfl
lemma Zvl {G:Base→ JP.Space} (hG:ContDiff ℝ ∞ G) (p:Base):
    fderiv ℝ (fun q=>zaE.toEuclidean (slot 1 (lowJet G q))) p
      (cvV 0)=zaE.toEuclidean (slot 3 (lowJet G p)):=by
  have hs:=(zjG 1).comp (zep hG)
  have hd:=(zaE.toEuclidean.hasFDerivAt.comp p
    (hs.differentiable (by simp) p).hasFDerivAt).fderiv
  calc
    _=zaE.toEuclidean
        (fderiv ℝ (fun q=>slot 1 (lowJet G q)) p (cvV 0)):=
      congrArg (fun L:Base→L[ℝ] Euclidean=>L (cvV 0)) hd
    _=_:=congrArg zaE.toEuclidean (ZRj hG p)
lemma ZFT (j:Fin 7) (J:LowJet):‖slot j J‖ ≤ ‖J‖ :=by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg J)).mpr
  intro a
  exact norm_le_pi_norm J (.inr (j,a))
end zaE
end SR
namespace SR
namespace SV
namespace Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZWl {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ) (hx:ℓ (cvV 0)=1):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G),
      MapsTo (lowJet G) S Q→ ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
      ∀ p∈ S,
        let F:=fun q=>zaE.toEuclidean (G q)
        let f:=zbp F U ℓ (n+1) z
        ‖z • zbz.zaM (zbz.zaM f (cvV 0))
            (cvV 0) p-(U 0).angle.angle.zbc ℓ z p‖ ≤ D*z/s^loss:=by
  obtain ⟨loss,hb⟩:=zaD.zI8 (S:=S) O.isOpen hQ hQO
    (l.zf5 n) (n+1) (2*n+2) (by omega)
    (fun i _=>l.zrw n i)
    (fun i hi a=>(zbq.ztz _ _ _ _ _ 0 1 n i a).trans (by omega)) ℓ
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  let K:=‖zaE.toEuclidean.toContinuousLinearMap‖
  have hB0:0≤ B:=zero_le_one.trans hB
  have hK:0≤ K:=norm_nonneg _
  have hsum:0≤ D+K*B:=add_nonneg hD (mul_nonneg hK hB0)
  refine ⟨4*(n+1)*(D+K*B),mul_nonneg (by positivity) hsum,?_⟩
  intro G hG hGQ s z hz hzs hs1 hGb U hU hrep p hp
  let W:=zqf U hU
  have hs:0 < s:=hz.trans_le hzs
  have hc:=hd G s z hz hzs hs1 hG hGQ hGb U (fun i _=>hrep i)
  have hC:0≤ (D+K*B)/s^loss:=div_nonneg hsum (pow_nonneg hs.le _)
  have hCD:D/s^loss≤ (D+K*B)/s^loss:=div_le_div_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hK hB0)) (pow_nonneg hs.le _)
  have hb2 (i:ℕ) (hi:i < n+1) (k j:Fin 3):
      ‖(znZ (znZ (W i) k) j).zbc ℓ z p‖ ≤
        (D+K*B)/s^loss:=by
    change ‖(znZ (znZ (W i) k) j).val p
      ((ℓ p/z:ℝ):Period)‖ ≤ _
    rw [zwH (W i) (U i) rfl k j hp]
    exact (hc i hi k j p hp).2.trans hCD
  have hfirst:zbz.zaM (fun q=>zaE.toEuclidean (G q))
      (cvV 0)=fun q=>zaE.toEuclidean (slot 1 (lowJet G q)):=
    funext (zrY hG 0)
  have hFxx:‖zbz.zaM
      (zbz.zaM (fun q=>zaE.toEuclidean (G q))
        (cvV 0)) (cvV 0) p‖ ≤ (D+K*B)/s^loss:=by
    rw [hfirst]
    change ‖fderiv ℝ (fun q=>zaE.toEuclidean (slot 1 (lowJet G q))) p
      (cvV 0)‖ ≤ _
    rw [Zvl hG]
    have hv:‖zaE.toEuclidean (slot 3 (lowJet G p))‖ ≤ K*B:=
      (zaE.toEuclidean.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((ZFT 3 _).trans (hGb.norm_le hp)) hK)
    apply hv.trans
    apply (le_div_iff₀ (pow_pos hs _)).mpr
    exact (mul_le_of_le_one_right (mul_nonneg hK hB0) (pow_le_one₀ hs.le hs1)).trans
      (le_add_of_nonneg_left hD)
  have hout:=zbz.ZQh
    (zaE.toEuclidean.contDiff.comp hG) W ℓ n hx hz (hzs.trans hs1) hC hFxx
    (fun i hi=>hb2 i hi 0 0) (fun i hi=>hb2 i hi 0 2)
    (fun i hi=>hb2 i hi 2 0) (fun i hi=>hb2 i hi 2 2)
  have he:(4*((n:ℝ)+1))*((D+K*B)/s^loss)*z=(4*((n:ℝ)+1))*(D+K*B)*z/s^loss:=by ring
  rw [he] at hout
  have hlead:(W 0).angle.angle.zbc ℓ z p=(U 0).angle.angle.zbc ℓ z p:=
    zwH (W 0) (U 0) rfl 2 2 hp _
  rw [hlead] at hout
  simpa only [W,zzN,Function.comp_def,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using hout
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix Topology
namespace SR
namespace SV
namespace Loop
open JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zQe {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        let g:=l.geometry G hG (fun _ hp=>hQO (hGQ hp))
        let t:Period:=((ℓ p/z:ℝ):Period)
        ‖zdO (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) z p-
          ![g.longitudinal.val p t,g.Y p,g.C p,
            (g.longitudinal.slow (cvV 1)).val p t,g.V.angle.val p t]‖ ≤ D*z/s^loss:=by
  obtain ⟨lx,hxb⟩:=l.Zid (S:=S) hQ hQO n ℓ hx
  obtain ⟨ly,hyb⟩:=l.Zik (S:=S) hQ hQO n ℓ hy
  obtain ⟨lm,hmb⟩:=l.ZVY (S:=S) hQ hQO n ℓ hx hy
  obtain ⟨la,hab⟩:=l.ZWl (S:=S) hQ hQO n ℓ hx
  let loss:=max (max lx ly) (max lm la)
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨Dx,hDx,hxbound⟩:=hxb B hB
  obtain ⟨Dy,hDy,hybound⟩:=hyb B hB
  obtain ⟨Dm,hDm,hmbound⟩:=hmb B hB
  obtain ⟨Da,hDa,habound⟩:=hab B hB
  let D:=Dx+Dy+Dm+Da
  have hD:0≤ D:=by dsimp [D]; positivity
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hb U hU hrep hinit p hp
  have hs:0 < s:=hz.trans_le hzs
  have hbound (C:ℝ) (hC:0≤ C) (hCD:C≤ D) (d:ℕ) (hd:d≤ loss):
      C*z/s^d≤ D*z/s^loss:=by
    exact (div_le_div_of_nonneg_left (mul_nonneg hC hz.le) (pow_pos hs _)
      (pow_le_pow_of_le_one hs.le hs1 hd)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCD hz.le) (pow_nonneg hs.le _))
  have hxd:lx≤ loss:=(le_max_left lx ly).trans (le_max_left _ _)
  have hyd:ly≤ loss:=(le_max_right lx ly).trans (le_max_left _ _)
  have hmd:lm≤ loss:=(le_max_left lm la).trans (le_max_right _ _)
  have had:la≤ loss:=(le_max_right lm la).trans (le_max_right _ _)
  have hxerr:=(hxbound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dx hDx (by dsimp [D]; linarith) lx hxd)
  obtain ⟨hyerr,hyyerr⟩:=hybound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp
  have hdy:=hbound Dy hDy (by dsimp [D]; linarith) ly hyd
  replace hyerr:=hyerr.trans hdy
  replace hyyerr:=hyyerr.trans hdy
  have hmerr:=(hmbound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Dm hDm (by dsimp [D]; linarith) lm hmd)
  have haerr:=(habound G hG hGQ s z hz hzs hs1 hb U hU hrep p hp).trans
    (hbound Da hDa (by dsimp [D]; linarith) la had)
  let F:=fun q=>zaE.toEuclidean (G q)
  have hFs:ContDiff ℝ ∞ F:=zaE.toEuclidean.contDiff.comp hG
  have hGO:MapsTo (lowJet G) S O:=fun _ hq=>hQO (hGQ hq)
  let g:=l.geometry G hG hGO
  let W:=zqf U hU
  have hW:(W 0).val=g.initial.val:=by
    change (U 0).val=g.initial.val
    rw [hinit]
  have hx0:=g.zEB (W 0) hW (cvV 0)
    (fun q hq=>l.zEn hG hGO hq) hp ((ℓ p/z:ℝ):Period)
  rw [zwG (W 0) (U 0) rfl hp] at hx0
  change zbz.zaM F (cvV 0) p+
    (U 0).angle.zbc ℓ z p=g.longitudinal.val p ((ℓ p/z:ℝ):Period) at hx0
  rw [hx0] at hxerr
  have hy0:zbz.zaM F (cvV 1)=ᶠ[𝓝 p] g.Y:=by
    filter_upwards [S.isOpen.mem_nhds hp] with q hq
    exact l.zXT hG hGO q
  have hyy0:zbz.zaM
      (zbz.zaM F (cvV 1)) (cvV 1) p=g.C p:=
    (congrArg (fun L:JP.Base→L[ℝ] Euclidean=>L (cvV 1))
      hy0.fderiv_eq).trans (g.derivativeY p hp)
  rw [hy0.eq_of_nhds] at hyerr
  rw [hyy0] at hyyerr
  have hm0:=g.zYK hFs (W 0) hW (cvV 0)
    (fun q hq=>l.zEn hG hGO hq) hp (ℓ p/z)
  rw [zEr (W 0).angle (U 0).angle
    (fun q hq t=>zwG (W 0) (U 0) rfl hq t) (cvV 1) hp] at hm0
  change zbz.zaM (zbz.zaM F (cvV 0))
    (cvV 1) p+((U 0).angle.slow (cvV 1)).zbc ℓ z p=_ at hm0
  rw [hm0] at hmerr
  have ha0:=g.zYJ (W 0) hW hp ((ℓ p/z:ℝ):Period)
  have haLocal:(W 0).angle.angle.val p ((ℓ p/z:ℝ):Period)=
      (U 0).angle.angle.val p ((ℓ p/z:ℝ):Period):=
    zwH (W 0) (U 0) rfl 2 2 hp _
  rw [haLocal] at ha0
  change (U 0).angle.angle.zbc ℓ z p=_ at ha0
  rw [ha0] at haerr
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hD hz.le) (pow_nonneg hs.le _))).mpr
  intro k
  fin_cases k
  · exact hxerr
  · exact hyerr
  · exact hyyerr
  · exact hmerr
  · exact haerr
end Loop
end SV
end SR
end
section
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
open WE
lemma zwf {n:ℕ} {P:Fin 3→ Fin n→ Expression}
    (hP: ∀ k l,(P k l).zam Set.univ) {G:Base→ Space}
    (hG:ContDiff ℝ ∞ G) (ε:ℝ):
    ContDiff ℝ ∞ (zb5 P ε G 0):=by
  apply contDiff_pi.mpr
  intro k
  have hs:ContDiff ℝ ∞ (fun p:Base=>eval (P k) ε G (p,0)):=by
    have he:ContDiff ℝ ∞ (eval (P k) ε G):=contDiffOn_univ.mp (by
      simpa only [Set.univ_prod_univ] using
        (zmJ (U:=Set.univ) (hP k) ε hG (fun _ _=>Set.mem_univ _)))
    exact he.comp (contDiff_id.prodMk contDiff_const)
  change ContDiff ℝ ∞ ((fun p:Base=>eval (P k) ε G (p,0)) ∘ pI.symm)
  exact hs.comp pI.symm.contDiff
end Perturbation
end JP
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance XxJ:NormedAddCommGroup TF:=inferInstance
local instance XxK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XxI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
variable {n:A.centers→ ℕ}
lemma zIa
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (ε:ℝ):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zen P ε G x)):=
  A.zmn (fun i=>zwf (hP i)
    (A.za3 i hG) ε)
lemma zrk
    {P:(i:A.centers)→ Fin 3→ Fin (n i)→ Expression}
    (hP: ∀ i k l,(P i k l).zam univ) {G:M→ Space}
    (hG:ContMDiff pM sM ∞ G) (ε:ℝ):
    ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
      (fun x=>TotalSpace.mk' TF x (A.zcK P ε G x)):=
  (A.zgL hG).add_section (A.zIa hP hG ε)
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
private lemma Zr6 (v:Base):
    v= ∑ i:Fin 2,v i • cvV i:=by
  ext i
  simp [cvV,Pi.single_apply]
private lemma ZrP {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    (v i:Fin 2) (x:Base):
    zcA (fun y=>T y i) v x=(fderiv ℝ T x (cvV v)) i:=by
  have h:=congrArg (fun L:Base→L[ℝ] ℝ=>L (cvV v))
    (fderiv_apply (hT.differentiable (by simp) x) i)
  simpa only [zcA,ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply] using h
lemma zJT {f:Base→ ℝ} {T:Base→ Base}
    (hf:ContDiff ℝ ∞ f) (hT:ContDiff ℝ ∞ T) (v:Fin 2) (x:Base):
    zcA (f ∘ T) v x=
      ∑ i:Fin 2,zcA (fun y=>T y i) v x * zcA f i (T x):=by
  change fderiv ℝ (f ∘ T) x (cvV v)=_
  rw [fderiv_comp x (hf.differentiable (by simp) _) (hT.differentiable (by simp) _),
    ContinuousLinearMap.comp_apply]
  conv_lhs=>arg 2; rw [Zr6 (fderiv ℝ T x (cvV v))]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [ZrP hT]
  rfl
lemma ZrQ {f:Base→ ℝ} {T:Base→ Base}
    (hf:ContDiff ℝ ∞ f) (hT:ContDiff ℝ ∞ T) (v w:Fin 2) (x:Base):
    zcA (zcA (f ∘ T) w) v x=
      ∑ i:Fin 2,
        (zcA (fun y=>T y i) w x *
          (∑ j:Fin 2,zcA (fun y=>T y j) v x *
            zcA (zcA f i) j (T x)) +
        zcA (zcA (fun y=>T y i) w) v x *
          zcA f i (T x)):=by
  have he:zcA (f ∘ T) w=fun y=>
      ∑ i:Fin 2,zcA (fun z=>T z i) w y * zcA f i (T y):=
    funext (zJT hf hT w)
  have hTi (i:Fin 2):ContDiff ℝ ∞ (zcA (fun y=>T y i) w):=
    zjs (contDiff_pi.mp hT i) w
  have hfi (i:Fin 2):ContDiff ℝ ∞ (fun y=>zcA f i (T y)):=
    (zjs hf i).comp hT
  change fderiv ℝ (zcA (f ∘ T) w) x (cvV v)=_
  rw [he,fderiv_fun_sum (fun i _=>((hTi i).mul (hfi i)).differentiable (by simp) x)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_mul ((hTi i).differentiable (by simp) x) ((hfi i).differentiable (by simp) x)]
  simp only [add_apply,smul_apply,smul_eq_mul]
  change zcA (fun y=>T y i) w x *
      zcA (zcA f i ∘ T) v x +
      zcA f i (T x) *
        zcA (zcA (fun y=>T y i) w) v x=_
  rw [zJT (zjs hf i) hT]
  ring
lemma zEV (G:Base→ Space) (v:Fin 2) (a:Fin 4) (x:Base):
    lowJet G x (.inr (znW v,a))=zcA (fun y=>G y a) v x:=by
  fin_cases v <;> rfl
lemma zZZ (G:Base→ Space) (v w:Fin 2) (a:Fin 4) (x:Base):
    lowJet G x (.inr (zBy v w,a))=
      zcA (zcA (fun y=>G y a) w) v x:=by
  fin_cases v <;> fin_cases w <;> rfl
lemma ZEf {G:Base→ Space} {T:Base→ Base}
    (hG:ContDiff ℝ ∞ G) (hT:ContDiff ℝ ∞ T) (x:Base):
    zAd T (x,lowJet G (T x))=lowJet (G ∘ T) x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    rcases i with ⟨w,a⟩
    have hfirst (v:Fin 2):zzc T x (lowJet G (T x)) v a=
        zcA ((fun y=>G y a) ∘ T) v x:=by
      rw [zJT (contDiff_pi.mp hG a) hT]
      simp only [zzc,zEV]
    have hsecond (v w:Fin 2):ztI T x (lowJet G (T x)) v w a=
        zcA (zcA ((fun y=>G y a) ∘ T) w) v x:=by
      rw [ZrQ (contDiff_pi.mp hG a) hT]
      simp only [ztI,zEV,zZZ]
    fin_cases w
    · rfl
    · exact hfirst 0
    · exact hfirst 1
    · exact hsecond 0 0
    · exact hsecond 0 1
    · exact hsecond 1 0
    · exact hsecond 1 1
private lemma ZCf {f g:Base→ ℝ} {x:Base}
    (h:f=ᶠ[𝓝 x] g) (vs:List Base):
    WE.zcw vs f=ᶠ[𝓝 x]
      WE.zcw vs g:=by
  induction vs with
  | nil=>exact h
  | cons v vs ih=>
    filter_upwards [ih.fderiv (𝕜:=ℝ)] with y hy
    exact congrArg (fun L:Base→L[ℝ] ℝ=>L v) hy
lemma zMa {G H:Base→ Space} {x:Base}
    (h:G=ᶠ[𝓝 x] H):lowJet G x=lowJet H x:=by
  funext i
  cases i with
  | inl i=>rfl
  | inr i=>
    have ha:(fun y=>G y i.2)=ᶠ[𝓝 x] (fun y=>H y i.2):=
      h.mono (fun _ he=>congrFun he i.2)
    exact (ZCf ha ((lowWord i.1).map cvV)).self_of_nhds
lemma ZEg {G H:Base→ Space} {T S:Base→ Base}
    (hH:ContDiff ℝ ∞ H) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hrel:(H ∘ S)=ᶠ[𝓝 (T x)] G):
    zAd S (T x,lowJet H x)=lowJet G (T x):=by
  have h:=ZEf hH hS (T x)
  rw [hST] at h
  exact h.trans (zMa hrel)
lemma ZEh {G H:Base→ Space} {T S:Base→ Base}
    (hH:ContDiff ℝ ∞ H) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hTS:(T ∘ S)=ᶠ[𝓝 (T x)] id)
    (hrel:H=ᶠ[𝓝 x] (G ∘ T)):
    zAd S (T x,lowJet H x)=lowJet G (T x):=by
  apply ZEg hH hS x hST
  have ht:Filter.Tendsto S (𝓝 (T x)) (𝓝 x):=by
    have hc:ContinuousAt S (T x):=hS.continuous.continuousAt
    change Filter.Tendsto S (𝓝 (T x)) (𝓝 (S (T x))) at hc
    rw [hST] at hc
    exact hc
  filter_upwards [hrel.comp_tendsto ht,hTS] with y hy hz
  change H (S y)=G y
  change H (S y)=G (T (S y)) at hy
  change T (S y)=y at hz
  simpa only [hz] using hy
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
lemma Zr8 (v:Base):
    (∑ k:Fin 2,v k • cvV k)=v:=by
  ext i
  simp [cvV,Pi.single_apply]
lemma ZCz {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hinv: ∀ x∈ U,(fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (w:List (Fin 2)) (a:Fin 4) (t:ℝ):
    ∀ x∈ U,(zqm T S w a).eval H (x,t)=jet G w a (T x):=by
  induction w with
  | nil=>
    intro x hx
    change H x a=G (T x) a
    exact congrFun (hrel x hx) a
  | cons i w ih=>
    intro x hx
    have heq:(fun y=>(zqm T S w a).eval H (y,t))=ᶠ[𝓝 x]
        (fun y=>jet G w a (T y)):=by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih y hy
    have hs:=zim hG w a
    have hd:fderiv ℝ (fun y=>(zqm T S w a).eval H (y,t)) x=
        (fderiv ℝ (jet G w a) (T x)).comp (fderiv ℝ T x):=by
      rw [heq.fderiv_eq]
      exact fderiv_comp x (hs.differentiable (by simp) _) (hT.differentiable (by simp) x)
    rw [zqm,Expression.ztX,← List.sum_toFinset _ Finset.univ.nodup_toList,
      Finset.toList_toFinset]
    simp only [Expression.eval_mul,Expression.eval,zLO,zwY]
    simp_rw [Expression.zD7 isOpen_univ hU hH (mapsTo_univ _ _) _
      (zZg hT hS w a) hx,hd,ContinuousLinearMap.comp_apply]
    have hsum:(∑ k:Fin 2,(fderiv ℝ S (T x) (cvV i)) k *
        fderiv ℝ (jet G w a) (T x) (fderiv ℝ T x (cvV k)))=
        fderiv ℝ (jet G w a) (T x)
          (fderiv ℝ T x (fderiv ℝ S (T x) (cvV i))):=by
      conv_rhs=>rw [← Zr8 (fderiv ℝ S (T x) (cvV i))]
      simp only [map_sum,map_smul,smul_eq_mul]
    rw [hsum]
    have hi:=congrArg (fun L:Base→L[ℝ] Base=>L (cvV i)) (hinv x hx)
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at hi
    rw [hi]
    rfl
namespace Expression
lemma zJU {T S:Base→ Base} {K:LowJet→ LowJet}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hinv: ∀ x∈ U,(fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (hjet: ∀ x∈ U,lowJet G (T x)=K (lowJet H x))
    (e:Expression) (t:ℝ) {x:Base} (hx:x∈ U):
    (e.zjQ T S K).eval H (x,t)=e.eval G (T x,t):=by
  induction e with
  | coeff c=>
    change c (K (lowJet H x),t)=c (lowJet G (T x),t)
    rw [hjet x hx]
  | atom w a e ih=>
    rw [zjQ,eval_mul,ZCz hT hS hU hinv hG hH hrel w a t x hx,ih]
    rfl
  | add e f ihe ihf=>
    change (e.zjQ T S K).eval H (x,t)+
      (f.zjQ T S K).eval H (x,t)=_
    rw [ihe,ihf]
    rfl
end Expression
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
lemma ZBZ {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S) (x:Base)
    (hST:S (T x)=x) (hTS:(T ∘ S)=ᶠ[𝓝 (T x)] id):
    (fderiv ℝ T x).comp (fderiv ℝ S (T x))=ContinuousLinearMap.id ℝ Base:=by
  have hd:=hTS.fderiv_eq (𝕜:=ℝ)
  rw [fderiv_comp (T x) (hT.differentiable (by simp) _) (hS.differentiable (by simp) _),
    hST,fderiv_id] at hd
  exact hd
namespace Expression
lemma zZK {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (e:Expression) (t:ℝ) {x:Base} (hx:x∈ U):
    (e.zwR T S).eval H (x,t)=e.eval G (T x,t):=by
  apply zJU hT hS hU
    (fun y hy=>ZBZ hT hS y (hST y hy) (hTS y hy))
    hG hH hrel _ e t hx
  intro y hy
  have hgerm:H=ᶠ[𝓝 y] (G ∘ T):=by
    filter_upwards [hU.mem_nhds hy] with z hz
    exact hrel z hz
  exact (ZEh hH hS y (hST y hy) (hTS y hy) hgerm).symm
end Expression
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators Matrix Topology
namespace SR
namespace JP
namespace zhY
public def eval (E:zhY) (G:Base→ Space) (z:Base × ℝ):zae.Tensor:=
  fun k=>(E k).eval G z
lemma zJU {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (E:zhY) (t:ℝ) {x:Base} (hx:x∈ U):
    eval (zjQ E T S) H (x,t)=
      zhD T x (eval E G (T x,t)):=by
  funext k
  change (Expression.ziy Finset.univ (fun l:Fin 3=>
    (Expression.coeff (zHe T k l)).mul ((E l).zwR T S))).eval
      H (x,t)=_
  rw [Expression.ziy,Expression.ztX,
    ← List.sum_toFinset _ Finset.univ.nodup_toList,Finset.toList_toFinset]
  simp only [Expression.eval_mul,Expression.eval,zHe,zwY]
  simp_rw [Expression.zZK hT hS hU hST hTS hG hH hrel _ t hx]
  exact zPF T x (eval E G (T x,t)) k
end zhY
namespace Perturbation
lemma zDt {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) (ε:ℝ) (G:Base→ Space) (t:ℝ) (x:Base):
    zb5 P ε G t (pI x)=
      ∑ r:Fin n,ε ^ (r.val+1) • zhY.eval (fun k=>P k r) G (x,t):=by
  funext k
  simp only [zb5,LinearIsometryEquiv.symm_apply_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,zhY.eval]
lemma ZhD {n:ℕ}
    (P:Fin 3→ Fin n→ Expression) {T S:Base→ Base}
    (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,(T ∘ S)=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x))
    (ε t:ℝ) {x:Base} (hx:x∈ U):
    zb5 (zk4 P T S) ε H t
        (pI x)=
      zhD T x
        (zb5 P ε G t (pI (T x))):=by
  rw [zDt,zDt,map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  exact zhY.zJU hT hS hU hST hTS hG hH hrel
    (fun k=>P k r) t hx
end Perturbation
end JP
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace JP
open RM
lemma Zai {F H:Base→ Space} {T:Base→ Base}
    (hF:ContDiff ℝ ∞ F) (hT:ContDiff ℝ ∞ T) {x:Base}
    (hrel:H=ᶠ[𝓝 x] F ∘ T):
    za7 (H ∘ pI.symm) (pI x)=
      zhD T x
        (za7 (F ∘ pI.symm) (pI (T x))):=by
  have hh:H ∘ pI.symm=ᶠ[𝓝 (pI x)]
      (F ∘ T) ∘ pI.symm:=
    hrel.comp_tendsto (by simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (pI.symm.continuous.tendsto (pI x)))
  rw [← Zah hF hT]
  ext i
  simp only [zmg,zaq,SM.zaa,hh.fderiv_eq]
namespace Perturbation
lemma ZrJ {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    {T S:Base→ Base} (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,T ∘ S=ᶠ[𝓝 (T x)] id)
    {G H:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hrel: ∀ x∈ U,H x=G (T x)) (z:ℝ) {x:Base} (hx:x∈ U):
    zfk (zk4 P T S) z H (pI x)=
      zhD T x (zfk P z G (pI (T x))):=by
  have hh:H=ᶠ[𝓝 x] G ∘ T:=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hrel y hy
  simp only [zfk,Pi.add_apply,map_add]
  rw [Zai hG hT hh,
    ZhD P hT hS hU hST hTS hG hH hrel z 0 hx]
lemma Zsf {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    {T S:Base→ Base} (hT:ContDiff ℝ ∞ T) (hS:ContDiff ℝ ∞ S)
    {U:Set Base} (hU:IsOpen U)
    (hST: ∀ x∈ U,S (T x)=x)
    (hTS: ∀ x∈ U,T ∘ S=ᶠ[𝓝 (T x)] id)
    {G H V W:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hV:ContDiff ℝ ∞ V)
    (hbase: ∀ x∈ U,H x=G (T x)) (hvalue: ∀ x∈ U,W x=V (T x))
    (B:Base→ zae.Tensor) (z:ℝ) {x:Base} (hx:x∈ U):
    za7 (W ∘ pI.symm) (pI x) -
        zfk (zk4 P T S) z H (pI x) -
        zhD T x (B (T x))=
      zhD T x
        (za7 (V ∘ pI.symm) (pI (T x)) -
          zfk P z G (pI (T x)) - B (T x)):=by
  have hv:W=ᶠ[𝓝 x] V ∘ T:=by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hvalue y hy
  rw [Zai hV hT hv,
    ZrJ P hT hS hU hST hTS hG hH hbase z hx,map_sub,map_sub]
end Perturbation
end JP
end SR
end
section
open Set
open scoped ContDiff BigOperators Topology
namespace SR
namespace JP
open WE
lemma Zza {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {V W:Set Base} (hV:IsOpen V) (hVc:IsCompact (closure V))
    (hW:IsOpen W) (hVW:MapsTo T V W) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ zae.Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiffOn ℝ ∞ f W→
      WB W s m C f→
      WB V s m (D*C) (fun x=>zhD T x (f (T x))):=by
  obtain ⟨B,hB,hTb⟩:=zeX hV isOpen_univ hVc
    subset_closure (subset_univ _) hT.contDiffOn m
  obtain ⟨J,hJ,hJb⟩:=zeX hV isOpen_univ hVc
    subset_closure (subset_univ _) (zBL hT).contDiffOn m
  refine ⟨2^m*J*((m.factorial:ℝ)*B^m),by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hc:=hb.zgY hV.uniqueDiffOn hW.uniqueDiffOn hs hs1 hB hC
    hT.contDiffOn hf hVW (fun j _ hj x hx=>by
      simpa only [one_pow,one_mul] using hTb 1 zero_le_one le_rfl j hj x hx)
  have hh:=(hJb s hs.le hs1).clm_apply hV.uniqueDiffOn hs.le (zero_le_one.trans hJ)
    (by positivity) (zBL hT).contDiffOn
    (hf.comp hT.contDiffOn hVW) hc
  convert hh using 1 <;> first | rfl | ring
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP (Base)
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
lemma ZgL (e:OpenPartialHomeomorph Base Base)
    {χ:Base→ ℝ} {f:Base→ V} (he:ContDiff ℝ ∞ e)
    (hχ:ContDiff ℝ ∞ χ) (hf:ContDiff ℝ ∞ f):
    ContDiff ℝ ∞ (zkY e χ f):=hχ.smul (hf.comp he)
lemma ZSY (e:OpenPartialHomeomorph Base Base)
    (he:ContDiff ℝ ∞ e) {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hcompact:HasCompactSupport χ) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ V) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WE.WB univ s m C f→
      WE.WB univ s m (D*C) (zkY e χ f):=
  zC3 isOpen_univ hcompact (subset_univ _)
    hχ (Subset.rfl) he.contDiffOn m
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbm WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZfN (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:JP.Base→ Space),ContDiff ℝ ∞ f→
      ∀ (s C:ℝ),0 < s→ s≤ 1→ 0≤ C→
      WE.WB univ s m C f→
      A.WB s m (D*C) (restore (i:M) (A.outer i) f):=by
  classical
  obtain ⟨D,hD,hd⟩:=A.zxB (V:=Space) m
  refine ⟨D,hD,?_⟩
  intro f hf s C hs hs1 hC hb
  have hh:=hd (fun j=>if j=i then f else 0) s C hs hs1 hC
    (by intro j; split_ifs; exact hf; exact contDiff_const)
    (by
      intro j
      split_ifs
      · exact hb
      · exact (zdF _ s m).mono_const hC)
  have he:(∑ j:A.centers,restore (j:M) (A.outer j) (if j=i then f else 0))=
      restore (i:M) (A.outer i) f:=by
    funext p
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [hji,restore]
    · exact fun hi=>False.elim (hi (Finset.mem_univ _))
  rw [he] at hh
  exact hh
end SmoothingAtlas
end FS
end SR
end
section
open Set Filter Manifold
open scoped ContDiff Topology Manifold
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma Zb0 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContDiff ℝ ∞ (A.zsD i F e χ U ℓ L z):=by
  have hG:=(A.zcx i hF).comp hi
  exact ZgL e he hχ
    ((zoT hG U hK hKO (fun j x _ hx=>hzero j x hx) ℓ L z).sub hG)
lemma ZIi (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ):
    ContMDiff pM sM ∞ (A.zir i F e χ U ℓ L z):=
  hF.add (ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (A.Zb0 i hF e he hi hχ U hK hKO hzero ℓ L z))
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace JP
open WE
lemma zZV {T:Base→ Base} {χ:Base→ ℝ}
    {f:Base→ zae.Tensor} (hT:ContDiff ℝ ∞ T) (hχ:ContDiff ℝ ∞ χ)
    (hf:ContDiff ℝ ∞ f):ContDiff ℝ ∞ (zcP T χ f):=
  hχ.smul ((zBL hT).clm_apply (hf.comp hT))
lemma ZDU {T:Base→ Base} (hT:ContDiff ℝ ∞ T)
    {χ:Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hc:HasCompactSupport χ)
    {O W:Set Base} (hO:IsOpen O) (hW:IsOpen W)
    (hχO:tsupport χ ⊆ O) (hTW:MapsTo T O W) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:Base→ zae.Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→
      WB W s m C f→
      SR.WE.WB univ s m (D*C) (zcP T χ f):=by
  obtain ⟨V,hV,hχV,hVO,hVc⟩:=exists_open_between_and_isCompact_closure hc hO hχO
  have hsub:V ⊆ O:=subset_closure.trans hVO
  obtain ⟨D,hD,hd⟩:=Zza hT hV hVc hW (hTW.mono_left hsub) m
  obtain ⟨A,hA,ha⟩:=zeX hV isOpen_univ hVc
    subset_closure (subset_univ _) hχ.contDiffOn m
  refine ⟨2^m*A*D,by positivity,?_⟩
  intro f s C hs hs1 hC hf hb
  have hp:=(ha s hs.le hs1).smul_real hV.uniqueDiffOn hs.le (zero_le_one.trans hA)
    (mul_nonneg hD hC) hχ.contDiffOn
    (((zBL hT).clm_apply (hf.comp hT)).contDiffOn)
    (hd f s C hs hs1 hC hf.contDiffOn hb)
  have hg:=zZV hT hχ hf
  intro j hj x _
  rw [iteratedFDerivWithin_univ]
  by_cases hx:x∈ V
  · have ht:ContDiffAt ℝ (j:ℕ∞ω) (zcP T χ f) x:=
      (hg.of_le (by first | simp | exact WithTop.coe_le_coe.mpr le_top)).contDiffAt
    have hh:=hp j hj x hx
    change s^j * ‖iteratedFDerivWithin ℝ j (zcP T χ f) V x‖ ≤ _ at hh
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hV.uniqueDiffOn ht hx] at hh
    convert hh using 1
    first | rfl | ring
  · have hz:x ∉ tsupport χ:=fun hx'=>hx (hχV hx')
    have heq:zcP T χ f=ᶠ[𝓝 x] (fun _=>0):=by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
      simp only [Pi.zero_apply] at hy
      simp only [zcP,hy,zero_smul]
    rw [(heq.iteratedFDeriv ℝ j).self_of_nhds]
    simp only [iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero,mul_zero]
    positivity
end JP
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zCt {a:Base→ ℝ} (ha:l.zdG a)
    (G:JP.Base→ JP.Space) {p:JP.Base}
    (hp:lowJet G p∈ O):
    l.amplitude (lowJet G p)=a p:=by
  simpa only [zqq] using ha (lowJet G p) hp
lemma ZEB {a:Base→ ℝ} (ha:l.zdG a)
    {S:TopologicalSpace.Opens JP.Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    (z:ℝ) {p:JP.Base} (hp:p∈ S):
    zbq.zkI (l.geometry G hG hGO) (cvV 0) U n b c z p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q)) p
          (zbq.zfn (cvV 0) (cvV 1) c)) +
      (if b && c then a p^2 else 0) +
        Perturbation.eval (l.zkJ n b c) z G (p,0):=by
  rw [l.ZEA hG hGO n b c U hU z hp,
    l.zCt ha G (hGO hp)]
end Loop
end SV
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace FS
open JP JP.Perturbation zae
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,
    ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,
    ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance Xtk (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP WE
local instance XEd:NormedAddCommGroup TF:=inferInstance
local instance XEe:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XEb: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
local instance XEa:DecidableEq A.centers:=Classical.decEq _
omit [CompactSpace M] in
lemma ZhC (i:A.centers) (f:SM.Base→ zae.Tensor):
    A.zba (fun j=>if j=i then f else 0)=
      A.zaL A.zap i (fun y=>zaU (f (pI y))):=by
  classical
  funext p
  unfold zba
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji,zaL]
  · exact fun hi=>False.elim (hi (Finset.mem_univ _))
lemma ZfP (i:A.centers) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (f:SM.Base→ zae.Tensor) (s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→ ContDiff ℝ ∞ f→ SR.WE.WB univ s m C f→
      A.TW s m (D*C)
        (A.zaL A.zap i (fun y=>zaU (f (pI y)))):=by
  classical
  obtain ⟨D,hD,hd⟩:=A.zk3 m
  refine ⟨D,hD,?_⟩
  intro f s C hs hs1 hC hf hb
  rw [← A.ZhC i f]
  apply hd _ s C hs hs1 hC
  · intro j
    split_ifs
    · exact hf
    · exact contDiff_const
  · intro j
    split_ifs
    · exact hb
    · exact (zdF univ s m).mono_const hC
end SmoothingAtlas
end FS
end SR
end
section
open Set
open scoped ContDiff
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR
open WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zMd {S:TopologicalSpace.Opens Base}
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G) (hGO:MapsTo (lowJet G) S O)
    (n:ℕ) (b c:Bool) (z:ℝ):ContDiffOn ℝ ∞ (l.ziP n b c z G) S:=by
  have hF:=zaE.toEuclidean.contDiff.comp hG
  have hd:=hF.fderiv_right (m:= ∞) (by simp)
  apply ((hd.clm_apply contDiff_const).inner ℝ (hd.clm_apply contDiff_const)).contDiffOn.add
  have he:=Perturbation.zmJ (fun r=>l.zMe n b c r) z hG hGO
  exact he.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun p hp=>⟨hp,mem_univ _⟩)
lemma zZ4 {a:Base→ ℝ} (ha:l.zdG a)
    {S:TopologicalSpace.Opens Base} {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (hGO:MapsTo (lowJet G) S O) (n:ℕ) (b c:Bool) (z:ℝ)
    (U:ℕ→ Family S Euclidean)
    (hU: ∀ i,zaD.Represents G (l.zf5 n i) (U i))
    {p:Base} (hp:p∈ S):
    zbq.zkI (l.geometry G hG hGO) (cvV 0) U n b c z p=
      l.ziP n b c z G p+(if b && c then a p^2 else 0):=by
  rw [l.ZEB ha hG hGO n b c U hU z hp]
  unfold ziP
  ring
lemma Zpw {a:Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (b c:Bool) (ℓ:Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ d:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G) (hGK:MapsTo (lowJet G) S K)
        (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m+(2*(n+1)+1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r+1)).fluct=0)→
      ∀ (H:Base→ ℝ),ContDiffOn ℝ ∞ H S→ ∀ E:ℝ,
      WB S s m E (l.ziP n b c z G-H)→
      WB S z m (D*z^(n+1)/s^d+E)
        (fun p=>inner ℝ
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) b))
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) c)) -
          (H p+(if b && c then a p^2 else 0))):=by
  obtain ⟨d,hd⟩:=l.ZpS (S:=S) hK hKO n b c ℓ hℓx hℓy
  refine ⟨d,?_⟩
  intro m B hB
  obtain ⟨D,hD,hbound⟩:=hd m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hU hinit hy hc H hH E hErr
  have hGO:MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  have htail:=hbound G hG hGK s z hz hzs hs1 hGb U hU hinit hy hc
  have hbase:ContDiffOn ℝ ∞ (fun q=>zaE.toEuclidean (G q)) S:=
    (zaE.toEuclidean.contDiff.comp hG).contDiffOn
  have hfinite:=zK5 hbase U ℓ (n+1) z
  have hfd:=hfinite.fderiv_of_isOpen S.isOpen (m:= ∞) (by simp)
  have hmetric:ContDiffOn ℝ ∞ (fun p=>inner ℝ
      (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
        U ℓ (n+1) z) p
        (zbq.zfn (cvV 0) (cvV 1) b))
      (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
        U ℓ (n+1) z) p
        (zbq.zfn (cvV 0) (cvV 1) c))) S:=
    (hfd.clm_apply contDiffOn_const).inner ℝ (hfd.clm_apply contDiffOn_const)
  have hmean:=l.zMd hG hGO n b c z
  have hAmp:ContDiffOn ℝ ∞ (fun p=>if b && c then a p^2 else 0) S:=by
    split_ifs
    · exact (ha.pow 2).contDiffOn
    · exact contDiffOn_const
  have hMeanMetric:ContDiffOn ℝ ∞
      (zbq.zkI g (cvV 0) U n b c z) S:=by
    apply (hmean.add hAmp).congr
    intro p hp
    exact l.zZ4 hamp hG hGO n b c z U hU hp
  have hsErr:=hErr.zdg hz.le hzs
  have hb:=htail.add S.isOpen.uniqueDiffOn hz.le (hmetric.sub hMeanMetric)
    (hmean.sub hH) hsErr
  apply hb.congr
  intro p hp
  dsimp only [g]
  rw [l.zZ4 hamp hG hGO n b c z U hU hp]
  ring
end Loop
end SV
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm
open zaR
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
public def zur (n:ℕ):Fin 3→ Fin n→ Expression:=
  ![l.zkJ n true true,l.zkJ n true false,l.zkJ n false false]
public def zuq (n:ℕ) (z:ℝ) (G:JP.Base→ JP.Space):
    SM.Base→ zae.Tensor:=fun p=>
  ![l.ziP n true true z G (pI.symm p),
    l.ziP n true false z G (pI.symm p),
    l.ziP n false false z G (pI.symm p)]
lemma ZEG (n:ℕ) (k:Fin 3) (r:Fin n):
    (l.zur n k r).zam O:=by
  fin_cases k <;> exact l.zMe n _ _ r
private lemma zN4 {G:JP.Base→ JP.Space}
    (hG:ContDiff ℝ ∞ G) (p:SM.Base) (b c:Bool):
    RM.zaq (G ∘ pI.symm)
        (if b then SM.dx else SM.dy)
        (if c then SM.dx else SM.dy) p=
      inner ℝ
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q))
          (pI.symm p)
          (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ (fun q=>zaE.toEuclidean (G q))
          (pI.symm p)
          (zbq.zfn (cvV 0) (cvV 1) c)):=by
  have hcomp (v:SM.Base):
      fderiv ℝ (G ∘ pI.symm) p v=
        fderiv ℝ G (pI.symm p) (pI.symm v):=by
    rw [fderiv_comp p (hG.differentiable (by simp) _) pI.symm.differentiableAt]
    change (fderiv ℝ G (pI.symm p))
      ((fderiv ℝ pI.symm.toContinuousLinearEquiv.toContinuousLinearMap p) v)=_
    rw [pI.symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
    rfl
  have heuc (v:JP.Base):
      fderiv ℝ (fun q=>zaE.toEuclidean (G q))
        (pI.symm p) v=
      zaE.toEuclidean (fderiv ℝ G (pI.symm p) v):=by
    change (fderiv ℝ ((zaE.toEuclidean:JP.Space→ Euclidean) ∘ G)
      (pI.symm p)) v=_
    rw [fderiv_comp (pI.symm p)
      zaE.toEuclidean.differentiableAt (hG.differentiable (by simp) _)]
    change (fderiv ℝ zaE.toEuclidean.toContinuousLinearMap
      (G (pI.symm p))) ((fderiv ℝ G (pI.symm p)) v)=_
    rw [zaE.toEuclidean.toContinuousLinearMap.fderiv]
    rfl
  have hdir (d:Bool):
      pI.symm (if d then SM.dx else SM.dy)=
        zbq.zfn (cvV 0) (cvV 1) d:=by
    cases d <;> ext i <;> fin_cases i <;> rfl
  change (fderiv ℝ (G ∘ pI.symm) p
    (if b then SM.dx else SM.dy)) ⬝ᵥ
    (fderiv ℝ (G ∘ pI.symm) p
      (if c then SM.dx else SM.dy))=_
  rw [hcomp,hcomp,heuc,heuc,zsa,hdir,hdir]
lemma ZrK
    {G:JP.Base→ JP.Space} (hG:ContDiff ℝ ∞ G)
    (n:ℕ) (z:ℝ):
    Perturbation.zfk (l.zur n) z G=
      l.zuq n z G:=by
  funext p k
  fin_cases k
  all_goals
    dsimp only [Perturbation.zfk,RM.za7,
      Perturbation.zb5,zuq,zur,
      ziP,Perturbation.eval,Pi.add_apply,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two]
  · change RM.zaq (G ∘ pI.symm)
      SM.dx SM.dx p + _=_
    have hh:=zN4 hG p true true
    simp only [↓reduceIte] at hh
    rw [hh]
    rfl
  · change RM.zaq (G ∘ pI.symm)
      SM.dx SM.dy p + _=_
    have hh:=zN4 hG p true false
    simp only [Bool.false_eq_true,↓reduceIte] at hh
    rw [hh]
    rfl
  · change RM.zaq (G ∘ pI.symm)
      SM.dy SM.dy p + _=_
    have hh:=zN4 hG p false false
    simp only [Bool.false_eq_true,↓reduceIte] at hh
    rw [hh]
    rfl
end Loop
end SV
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology BigOperators
namespace SR
namespace SV
namespace Loop
open JP JP.Perturbation
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zZ7 {Q:Set LowJet} (hQ:IsCompact Q)
    (hQO:Q ⊆ O) (n:ℕ):
    ∃ P:Fin 3→ Fin n→ Expression,
      (∀ k r,(P k r).zam univ)∧
      (∀ k r,(P k r).order=(l.zur n k r).order)∧
      (∀ k r,(P k r).loss=(l.zur n k r).loss)∧
      ∀ (G:JP.Base→ JP.Space),ContDiff ℝ ∞ G→
        ∀ (z:ℝ) (p:JP.Base),lowJet G p∈ Q→
        zfk P z G (pI p)=
          l.zuq n z G (pI p):=by
  classical
  choose P hs ho hl he using fun k r=>Expression.zWv O.isOpen
    (l.ZEG n k r) hQ hQO
  refine ⟨P,hs,ho,hl,?_⟩
  intro G hG z p hp
  rw [← l.ZrK hG]
  have hpoly:zb5 P z G 0 (pI p)=
      zb5 (l.zur n) z G 0 (pI p):=by
    funext k
    unfold zb5
    apply Finset.sum_congr rfl
    intro r _
    rw [he k r G (pI.symm (pI p),0)
      (by simpa only [pI.symm_apply_apply] using hp)]
  change RM.za7 (G ∘ pI.symm) (pI p)+
    zb5 P z G 0 (pI p)=_
  rw [hpoly]
  rfl
end Loop
end SV
end SR
namespace SR
namespace FS
open JP JP.Perturbation
local instance Xz3:NormedAddCommGroup TF:=inferInstance
local instance Xz4:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xz1: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
omit [CompactSpace M] in
lemma zRo {n:ℕ} (i:A.centers)
    (P:Fin 3→ Fin n→ Expression) (z:ℝ) (G:M→ Space):
    A.zen (A.zhy i P) z G=
      A.zaL A.zap i (fun y=>zaU
        (zb5 P z (A.zaj i G) 0 (pI y))):=by
  classical
  funext p
  unfold zen zba
  rw [Finset.sum_eq_single i]
  · simp [zhy]
  · intro j _ hji
    have hz:zb5 (A.zhy i P j) z (A.zaj j G) 0=0:=by
      funext x k
      simp only [zhy,if_neg hji,zb5,Expression.eval,
        mul_zero,Finset.sum_const_zero,Pi.zero_apply]
    simp only [hz,Pi.zero_apply,map_zero,zaL,smul_zero]
  · exact fun hi=>False.elim (hi (Finset.mem_univ _))
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
local instance Xu5:NormedAddCommGroup TF:=inferInstance
local instance Xu6:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance Xu3: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZeO (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (f:SM.Base→ Space)
    (hf:ContDiff ℝ ∞ f)
    (hsp:tsupport f ⊆ (zad (A.zan i):Set SM.Base)):
    zaA (F+restore (i:M) (A.outer i) (f ∘ pI))-zaA F=
      A.zaL A.zap i (fun y=>zaU
        (RM.za7 (sC ∘ (A.zab i F+f)) (pI y)-
          RM.za7 (sC ∘ A.zab i F) (pI y))):=by
  have hrest:=ze2 (i:M) (A.outer_smooth i) (A.outer_support i)
    (hf.comp pI.contDiff)
  rw [zwI hF hrest]
  have he:(zaA F+zbN F (restore (i:M) (A.outer i) (f ∘ pI))+
      zaA (restore (i:M) (A.outer i) (f ∘ pI)))-zaA F=
      zbN F (restore (i:M) (A.outer i) (f ∘ pI))+
        zaA (restore (i:M) (A.outer i) (f ∘ pI)):=by abel
  rw [he,A.ZeN i hF f hf hsp,A.zOA i f hf hsp,
    ← A.zvJ]
  congr 1
  funext y
  have hcoord:sC ∘ (A.zab i F+f)=
      (fun x=>sC (A.zab i F x)+sC (f x)):=by
    funext x
    exact map_add sC _ _
  rw [hcoord]
  have hadd:=RM.zqI
    ((sC.contDiff.comp (A.zbl i hF)).differentiable
      (by simp) (pI y))
    ((sC.contDiff.comp hf).differentiable (by simp) (pI y))
  change RM.za7
    (fun x=>sC (A.zab i F x)+sC (f x))
    (pI y)=_ at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  rw [← map_add]
  congr 1
  abel
end SmoothingAtlas
end FS
end SR
end
section
open scoped ContDiff Matrix
namespace SR
namespace zbm
open JP JP.Perturbation SM
lemma zMo {f:JP.Base→ SR.Space}
    (hf:ContDiff ℝ ∞ f) (p:JP.Base) (b c:Bool):
    RM.zaq (sC ∘ f ∘ pI.symm)
      (if b then dx else dy) (if c then dx else dy) (pI p)=
      inner ℝ
        (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) b))
        (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) c)):=by
  have he:=zzv (f ∘ pI.symm)
    ((hf.comp pI.symm.contDiff).differentiable (by simp) (pI p))
    (if b then dx else dy) (if c then dx else dy)
  rw [RM.zKO] at he
  have hd (v:SM.Base):
      fderiv ℝ (f ∘ pI.symm) (pI p) v=
        fderiv ℝ f p (pI.symm v):=by
    rw [fderiv_comp _ (hf.differentiable (by simp) _)
      pI.symm.differentiableAt]
    simp only [ContinuousLinearMap.comp_apply,pI.symm_apply_apply]
    change (fderiv ℝ f p)
      ((fderiv ℝ pI.symm.toContinuousLinearEquiv.toContinuousLinearMap
        (pI p)) v)=_
    rw [pI.symm.toContinuousLinearEquiv.toContinuousLinearMap.fderiv]
    rfl
  have hdir (d:Bool):pI.symm (if d then dx else dy)=
      zbq.zfn (cvV 0) (cvV 1) d:=by
    cases d <;> ext i <;> fin_cases i <;> rfl
  simpa only [Function.comp_assoc,hd,hdir] using he
lemma ZFb {f:JP.Base→ SR.Space}
    (hf:ContDiff ℝ ∞ f) (p:JP.Base):
    RM.za7 (sC ∘ f ∘ pI.symm)
      (pI p)=
    ![inner ℝ (fderiv ℝ f p (cvV 0)) (fderiv ℝ f p (cvV 0)),
      inner ℝ (fderiv ℝ f p (cvV 0)) (fderiv ℝ f p (cvV 1)),
      inner ℝ (fderiv ℝ f p (cvV 1)) (fderiv ℝ f p (cvV 1))]:=by
  ext k
  fin_cases k
  · exact zMo hf p true true
  · exact zMo hf p true false
  · exact zMo hf p false false
end zbm
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZWa {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m+(2*(n+1)+1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r+1)).fluct=0)→
      ∀ b c:Bool,WB S z m (D*z^(n+1)/s^loss)
        (fun p=>inner ℝ
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) b))
          (fderiv ℝ (zbp (fun q=>zaE.toEuclidean (G q))
            U ℓ (n+1) z) p
            (zbq.zfn (cvV 0) (cvV 1) c))-
          (l.ziP n b c z G p+(if b && c then a p^2 else 0))):=by
  classical
  choose d hd using fun bc:Bool × Bool=>l.Zpw ha hamp hK hKO n bc.1 bc.2 ℓ hℓx hℓy
  let loss:=Finset.univ.sup d
  refine ⟨loss,?_⟩
  intro m B hB
  choose C hC hc using fun bc:Bool × Bool=>hd bc m B hB
  let D:= ∑ bc:Bool × Bool,C bc
  have hD:0≤ D:=Finset.sum_nonneg (fun bc _=>hC bc)
  have hCD (bc:Bool × Bool):C bc≤ D:=
    Finset.single_le_sum (fun bc _=>hC bc) (Finset.mem_univ _)
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hU hinit hy hcoeff b c
  have hs:0 < s:=hz.trans_le hzs
  have hmean:=l.zMd hG (fun _ hp=>hKO (hGK hp)) n b c z
  have hzero:WB S s m 0
      (l.ziP n b c z G-l.ziP n b c z G):=by
    have he:l.ziP n b c z G-l.ziP n b c z G=(fun _=>(0:ℝ)):=by
      funext p
      exact sub_self _
    rw [he]
    exact zdF (S:Set JP.Base) s m (F:=ℝ)
  have hb:=hc (b,c) G hG hGK s z hz hzs hs1 hGb U hU hinit hy hcoeff
    (l.ziP n b c z G) hmean 0 hzero
  simp only [add_zero] at hb
  apply hb.mono_const
  have hdl:d (b,c)≤ loss:=Finset.le_sup (Finset.mem_univ _)
  have hp:s^loss≤ s^d (b,c):=pow_le_pow_of_le_one hs.le hs1 hdl
  calc
    C (b,c)*z^(n+1)/s^d (b,c)≤ D*z^(n+1)/s^d (b,c):=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCD (b,c)) (pow_nonneg hz.le _)) (pow_nonneg hs.le _)
    _≤ D*z^(n+1)/s^loss:=div_le_div_of_nonneg_left
      (mul_nonneg hD (pow_nonneg hz.le _)) (pow_pos hs _) hp
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZV8 {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens JP.Base}
    {K:Set LowJet} (hK:IsCompact K) (hKO:K ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGK:MapsTo (lowJet G) S K) (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s (m+(2*(n+1)+1)) B (lowJet G)→
      let g:=l.geometry G hG (fun _ hp=>hKO (hGK hp))
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        U 0=g.initial→ (g.zdT U 1).fluct=0→
        (∀ r,1≤ r→ r≤ n→
          (g.zfB (cvV 0) U r).fluct=0∧
          (g.zfs (cvV 0) U r).fluct=0∧
          (g.zdT U (r+1)).fluct=0)→
      WB S z m (D*z^(n+1)/s^loss)
        (fun p=>RM.za7
          (sC ∘ zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n+1) z ∘
            pI.symm) (pI p)-
          l.zuq n z G (pI p)-![a p^2,0,0]):=by
  obtain ⟨loss,hb⟩:=l.ZWa ha hamp hK hKO n ℓ hℓx hℓy
  refine ⟨loss,?_⟩
  intro m B hB
  obtain ⟨D,hD,hd⟩:=hb m B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGK s z hz hzs hs1 hGb g U hrep hU hinit hy hcoeff
  have hs:0 < s:=hz.trans_le hzs
  have hGO:MapsTo (lowJet G) S O:=fun _ hp=>hKO (hGK hp)
  let f:=zbp (fun q=>zaE.toEuclidean (G q)) U ℓ (n+1) z
  have hf:ContDiff ℝ ∞ f:=by
    exact zbz.zK5 (zaE.toEuclidean.contDiff.comp hG)
      (zqf U hU) ℓ (n+1) z
  let E:Bool→ Bool→ JP.Base→ ℝ:=fun b c p=>
    inner ℝ
      (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) b))
      (fderiv ℝ f p (zbq.zfn (cvV 0) (cvV 1) c))-
      (l.ziP n b c z G p+(if b && c then a p^2 else 0))
  have hEs (b c:Bool):ContDiffOn ℝ ∞ (E b c) S:=by
    have hdf:=hf.fderiv_right (m:= ∞) (by simp)
    apply ((hdf.clm_apply contDiff_const).inner ℝ (hdf.clm_apply contDiff_const)).contDiffOn.sub
    apply (l.zMd hG hGO n b c z).add
    split_ifs
    · exact (ha.pow 2).contDiffOn
    · exact contDiffOn_const
  have hEb (b c:Bool):WB S z m (D*z^(n+1)/s^loss) (E b c):=
    hd G hG hGK s z hz hzs hs1 hGb U hrep hinit hy hcoeff b c
  let bf:Fin 3→ Bool:= ![true,true,false]
  let cf:Fin 3→ Bool:= ![true,false,false]
  have hbvec:=WB.pi S.isOpen.uniqueDiffOn hz
    (div_nonneg (mul_nonneg hD (pow_nonneg hz.le _)) (pow_nonneg hs.le _))
    (fun k:Fin 3=>hEs (bf k) (cf k)) (fun k=>hEb (bf k) (cf k))
  have heq:(fun p=>RM.za7
      (sC ∘ f ∘ pI.symm) (pI p)-
      l.zuq n z G (pI p)-![a p^2,0,0])=
        (fun p k=>E (bf k) (cf k) p):=by
    funext p k
    rw [ZFb hf p]
    fin_cases k <;>
      simp [E,bf,cf,zuq,zbq.zfn]
    ring
  rw [heq]
  exact hbvec
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff Matrix
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR WE
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma ZgU {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a)
    (hamp:l.zdG a) {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ C D:ℝ,0≤ C∧0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (_hG:ContDiff ℝ ∞ G)
        (_hGQ:MapsTo (lowJet G) S Q),
      ∀ K:Set JP.Base,IsClosed K→ K ⊆ S→
        (∀ p∈ S,p ∉ K→ ∀ t,l.velocity (lowJet G p,t)=normal (lowJet G p))→
      ∃ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))∧
        (∀ i p,p ∉ K→ (U i).val p=0)∧
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))∧
        U 0=(l.geometry G _hG (fun _ hp=>hQO (_hGQ hp))).initial∧
        ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
          WB S s (m+(2*(n+1)+1)) B (lowJet G)→
          WB S z m (C*z/s^loss)
            (fun p=>zbp (fun q=>zaE.toEuclidean (G q))
              U ℓ (n+1) z p-zaE.toEuclidean (G p))∧
          WB S z m (D*z^(n+1)/s^loss)
            (fun p=>RM.za7
              (sC ∘ zbp (fun q=>zaE.toEuclidean (G q))
                U ℓ (n+1) z ∘ pI.symm) (pI p)-
              l.zuq n z G (pI p)-![a p^2,0,0]):=by
  obtain ⟨dc,hc⟩:=l.ZlV (S:=S) hQ hQO n ℓ
  obtain ⟨de,he⟩:=l.ZV8 (S:=S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨max dc de,?_⟩
  intro m B hB
  obtain ⟨C,hC,hcb⟩:=hc m B hB
  obtain ⟨D,hD,heb⟩:=he m B hB
  refine ⟨C,D,hC,hD,?_⟩
  intro G hG hGQ K hK hKS hv
  obtain ⟨U,hinit,_,hU,hzero,hy,hcoeff,hrep,hbound⟩:=hcb G hG hGQ K hK hKS hv
  refine ⟨U,hU,hzero,hrep,hinit,?_⟩
  intro s z hz hzs hs1 hb
  have hs:0 < s:=hz.trans_le hzs
  have hden (d:ℕ) (hd:d≤ max dc de):s^(max dc de)≤ s^d:=
    pow_le_pow_of_le_one hs.le hs1 hd
  constructor
  · exact (hbound s z hz hzs hs1 (hb.zaH (by omega))).mono_const
      (div_le_div_of_nonneg_left (mul_nonneg hC hz.le)
        (pow_pos hs _) (hden dc (le_max_left _ _)))
  · exact (heb G hG hGQ s z hz hzs hs1 hb U hrep hU hinit hy hcoeff).mono_const
      (div_le_div_of_nonneg_left (mul_nonneg hD (pow_nonneg hz.le _))
        (pow_pos hs _) (hden de (le_max_right _ _)))
end Loop
end SV
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace SV
namespace Loop
open RM JP zaE zbm zaR
open WE NF
variable {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
lemma zH0 {S:TopologicalSpace.Opens JP.Base}
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (ℓ:JP.Base→L[ℝ] ℝ)
    (hx:ℓ (cvV 0)=1) (hy:ℓ (cvV 1)=0):
    ∃ ε c:ℝ,0 < ε∧0 < c∧ ∀ n:ℕ,∃ loss:ℕ,
      ∀ B:ℝ,1≤ B→ ∃ D:ℝ,0≤ D∧
      ∀ (G:JP.Base→ JP.Space) (hG:ContDiff ℝ ∞ G)
        (hGQ:MapsTo (lowJet G) S Q),
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
      WB S s ((2*n+2)+2) B (lowJet G)→ D*z/s^loss < ε→
      ∀ U:ℕ→ Family S Euclidean,
        (∀ i,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U i).val y.1 (y.2:Period)))→
        (∀ i,zaD.Represents G (l.zf5 n i) (U i))→
        U 0=(l.geometry G hG (fun _ hp=>hQO (hGQ hp))).initial→
      ∀ p∈ S,
        let H:=zeC (zbp (fun q=>zaE.toEuclidean (G q))
          U ℓ (n+1) z) p
        gramDet (H 0) (H 1)≠ 0∧c < ‖zaQ (H 0) (H 1) (H 2)‖ :=by
  obtain ⟨ε,c,hε,hc,hn⟩:=l.zSV hQ hQO
  refine ⟨ε,c,hε,hc,?_⟩
  intro n
  obtain ⟨loss,hb⟩:=l.Zif (S:=S) hQ hQO n ℓ hx hy
  refine ⟨loss,?_⟩
  intro B hB
  obtain ⟨D,hD,hd⟩:=hb B hB
  refine ⟨D,hD,?_⟩
  intro G hG hGQ s z hz hzs hs1 hbound hsmall U hU hrep hinit p hp
  exact hn _ (hGQ hp) (ℓ p/z) _
    ((hd G hG hGQ s z hz hzs hs1 hbound U hU hrep hinit p hp).trans_lt hsmall)
end Loop
end SV
end SR
end
section
open Set
open scoped ContDiff BigOperators
namespace SR
namespace JP
namespace Perturbation
lemma ZtU {n:ℕ} (χ:Base→ ℝ)
    (P:Fin 3→ Fin n→ Expression) (G:Base→ Space) (z t:ℝ) (x:Base):
    zb5 (zlS χ P) z G t (pI x)=
      χ x • zb5 P z G t (pI x):=by
  ext k
  simp only [zb5,zlS,Expression.eval_mul,
    Expression.eval,zwY,LinearIsometryEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  ring
end Perturbation
end JP
end SR
end
section
open Set Filter
open scoped ContDiff Topology
namespace SR
namespace JP
open RM
lemma ZrO {H W:Base→ Space} {x:Base}
    (hx:x ∉ tsupport (W-H)):
    za7 (W ∘ pI.symm) (pI x)=
      za7 (H ∘ pI.symm) (pI x):=by
  have he:W=ᶠ[𝓝 x] H:=by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    exact sub_eq_zero.mp hy
  have hh:W ∘ pI.symm=ᶠ[𝓝 (pI x)]
      H ∘ pI.symm:=
    he.comp_tendsto (by simpa only [LinearIsometryEquiv.symm_apply_apply] using
      (pI.symm.continuous.tendsto (pI x)))
  ext k
  simp only [zmg,zaq,SM.zaa,hh.fderiv_eq]
namespace Perturbation
lemma ZDS {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) {χ:Base→ ℝ}
    (hχ:tsupport χ ⊆ e.source)
    {G H V W:Base→ Space} (hG:ContDiff ℝ ∞ G) (hH:ContDiff ℝ ∞ H)
    (hV:ContDiff ℝ ∞ V)
    (hbase: ∀ x∈ e.source,H x=G (e x))
    (hvalue: ∀ x∈ e.source,W x=V (e x))
    (hone: ∀ x∈ tsupport (W-H),χ x=1)
    (B:Base→ zae.Tensor) (z:ℝ) (x:Base):
    za7 (W ∘ pI.symm) (pI x) -
        za7 (H ∘ pI.symm) (pI x) -
        zb5
          (zlS χ (zk4 P e e.symm))
          z H 0 (pI x) - zcP e χ B x=
      zcP e χ
        (fun y=>za7 (V ∘ pI.symm) (pI y) -
          zfk P z G (pI y) - B y) x:=by
  rw [ZtU]
  have hfix:χ x •
      (za7 (W ∘ pI.symm) (pI x) -
       za7 (H ∘ pI.symm) (pI x))=
      za7 (W ∘ pI.symm) (pI x) -
       za7 (H ∘ pI.symm) (pI x):=by
    by_cases hx:x∈ tsupport (W-H)
    · rw [hone x hx,one_smul]
    · rw [ZrO hx,sub_self,smul_zero]
  by_cases hzero:χ x=0
  · rw [hzero,zero_smul] at hfix
    simp only [zcP,hzero,zero_smul,sub_zero]
    exact hfix.symm
  have hx:x∈ e.source:=hχ (subset_tsupport χ hzero)
  have hTS: ∀ y∈ e.source,e ∘ e.symm=ᶠ[𝓝 (e y)] id:=by
    intro y hy
    filter_upwards [e.open_target.mem_nhds (e.map_source hy)] with q hq
    exact e.right_inv hq
  have hr:=Zsf P he hi e.open_source
    (fun _ hx=>e.left_inv hx) hTS hG hH hV hbase hvalue B z hx
  have hp:=congrArg (fun a:zae.Tensor=>χ x • a) hr
  simp only [zfk,Pi.add_apply,smul_sub,smul_add] at hp
  dsimp only [zcP]
  rw [← hfix]
  simpa only [smul_sub,sub_add_eq_sub_sub,zfk,Pi.add_apply] using hp
end Perturbation
end JP
end SR
end
section
open Set
open scoped ContDiff Topology
namespace SR
namespace FS
open JP JP.Perturbation
lemma ZS6 {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (e:OpenPartialHomeomorph Base Base) (he:ContDiff ℝ ∞ e)
    (hi:ContDiff ℝ ∞ e.symm) {χ:Base→ ℝ}
    (hχ:tsupport χ ⊆ e.source) {K:Set Base} (hK:IsCompact K)
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    {H V:Base→ JP.Space} (hH:ContDiff ℝ ∞ H) (hV:ContDiff ℝ ∞ V)
    (hs:tsupport (V-H ∘ e.symm) ⊆ K)
    (B:Base→ zae.Tensor) (z:ℝ) (x:Base):
    let W:=H + zkY e χ (V-H ∘ e.symm)
    RM.za7 (W ∘ pI.symm) (pI x) -
        RM.za7 (H ∘ pI.symm) (pI x) -
        zb5
          (zlS χ (zk4 P e e.symm))
          z H 0 (pI x) - zcP e χ B x=
      zcP e χ
        (fun y=>RM.za7 (V ∘ pI.symm) (pI y) -
          zfk P z (H ∘ e.symm) (pI y) - B y) x:=by
  let f:=zkY e χ (V-H ∘ e.symm)
  have hsf:tsupport f ⊆ e.symm '' K:=ZgM e hi hK hχ hs
  have hsub:(H+f)-H=f:=by funext y; simp
  apply ZDS P e he hi hχ (hH.comp hi) hH hV
  · intro y hy
    simp only [Function.comp_apply,e.left_inv hy]
  · intro y hy
    have hh:=ZgK e hs hone hy
    change H y + zkY e χ (V-H ∘ e.symm) y=V (e y)
    rw [hh]
    simp only [Pi.sub_apply,Function.comp_apply,e.left_inv hy]
    abel
  · intro y hy
    rw [hsub] at hy
    exact hone y (hsf hy)
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
local instance XFu:NormedAddCommGroup TF:=inferInstance
local instance XFv:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XFs: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance XFw (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZS4 (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F) (f:JP.Base→ Space)
    (hf:ContDiff ℝ ∞ f) (hs:tsupport f ⊆ (A.zan i:Set JP.Base))
    {n:ℕ} (P:Fin 3→ Fin n→ Expression) (z:ℝ)
    (γ: ∀ x:M,CT x) (H:SM.Base→ zae.Tensor):
    zaA (F + restore (i:M) (A.outer i) f) -
        (γ + A.zaL A.zap i (fun y=>zaU (H (pI y))))=
      (A.zcK (A.zhy i P) z F - γ) +
        A.zaL A.zap i (fun y=>zaU
          (RM.za7
              (sC ∘ (A.zay i F + f) ∘ pI.symm)
                (pI y) -
            zfk P z (A.zaj i F) (pI y) -
            H (pI y))):=by
  have hsp:tsupport (f ∘ pI.symm) ⊆
      (zad (A.zan i):Set SM.Base):=by
    intro x hx
    have hh:=hs (zs8 f pI.symm
      pI.symm.continuous hx)
    exact ⟨pI.symm x,hh,pI.apply_symm_apply x⟩
  have hm:=A.ZeO i hF (f ∘ pI.symm)
    (hf.comp pI.symm.contDiff) hsp
  have he:(f ∘ pI.symm) ∘ pI=f:=by
    funext x
    simp
  rw [he] at hm
  have hp:=A.zRo i P z F
  have hmetric:zaA (F+restore (i:M) (A.outer i) f)=zaA F +
      A.zaL A.zap i (fun y=>zaU
        (RM.za7
            (sC ∘ (A.zay i F + f) ∘ pI.symm)
              (pI y) -
          RM.za7 (sC ∘ A.zab i F)
            (pI y))):=by
    have heq:sC ∘ (A.zab i F + f ∘ pI.symm)=
        sC ∘ (A.zay i F + f) ∘ pI.symm:=rfl
    rw [heq] at hm
    rw [← hm]
    abel
  rw [hmetric,zcK,hp]
  funext p
  simp only [zfk,Pi.add_apply,Pi.sub_apply,zaL,map_sub,map_add,smul_sub,smul_add]
  have heq:A.zaj i F ∘ pI.symm=
      sC ∘ A.zab i F:=rfl
  rw [heq]
  abel
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
local instance XtP:NormedAddCommGroup TF:=inferInstance
local instance XtQ:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XtN: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
public def zsE (i:A.centers) (F:M→ Space)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} (P:Fin 3→ Fin n→ Expression) (B:JP.Base→ zae.Tensor):
    JP.Base→ zae.Tensor:=fun y=>
  RM.za7
    (sC ∘ zbp (A.zay i F ∘ e.symm) U ℓ L z ∘ pI.symm)
    (pI y) -
  zfk P z (A.zaj i F ∘ e.symm) (pI y) - B y
lemma ZIf (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχs:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsCompact K) (hKO:K ⊆ O)
    (hKA:e.symm '' K ⊆ (A.zan i:Set JP.Base))
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (hone: ∀ x∈ e.symm '' K,χ x=1)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} (P:Fin 3→ Fin n→ Expression)
    (γ: ∀ x:M,CT x) (B:JP.Base→ zae.Tensor):
    zaA (A.zir i F e χ U ℓ L z) -
        (γ + A.zaL A.zap i (fun y=>zaU (zcP e χ B y)))=
      (A.zcK (A.zhy i
        (zlS χ (zk4 P e e.symm))) z F - γ) +
      A.zaL A.zap i (fun y=>zaU
        (zcP e χ (A.zsE i F e U ℓ L z P B) y)):=by
  let f:=A.zsD i F e χ U ℓ L z
  have hf:=A.Zb0 i hF e he hi hχ U hK.isClosed hKO hzero ℓ L z
  have hs:=(A.zFs i F e hi hχs U hK hzero ℓ L z).trans hKA
  have hd:=A.ZS4 i hF f hf hs
    (zlS χ (zk4 P e e.symm)) z γ
    (fun y=>zcP e χ B (pI.symm y))
  simp only [LinearIsometryEquiv.symm_apply_apply] at hd
  change zaA (F+restore (i:M) (A.outer i) f) - _=_
  rw [hd]
  congr 1
  congr 1
  funext y
  apply congrArg zaU
  let V:=sC ∘ zbp (A.zay i F ∘ e.symm) U ℓ L z
  let H:=A.zaj i F
  have hH:ContDiff ℝ ∞ H:=A.za3 i hF
  have hV:ContDiff ℝ ∞ V:=sC.contDiff.comp
    (zoT ((A.zcx i hF).comp hi) U hK.isClosed hKO
      (fun j x _ hx=>hzero j x hx) ℓ L z)
  have hsupport:tsupport (V-H ∘ e.symm) ⊆ K:=by
    have hz:=zp8 (A.zay i F ∘ e.symm) U hK.isClosed hzero ℓ L z
    have hmaps:V-H ∘ e.symm=sC ∘
        (zbp (A.zay i F ∘ e.symm) U ℓ L z - A.zay i F ∘ e.symm):=by
      funext x
      exact (map_sub sC _ _).symm
    rw [hmaps]
    exact (tsupport_comp_subset (map_zero sC) _).trans hz
  have hv:=ZS6 P e he hi hχs hK hone hH hV hsupport B z y
  have hW:H + zkY e χ (V-H ∘ e.symm)=
      sC ∘ (A.zay i F + f):=by
    funext x
    simp only [Pi.add_apply,Pi.sub_apply,Function.comp_apply,zkY,
      V,H,zaj,f,zsD,map_add,map_sub,map_smul]
  rw [hW] at hv
  dsimp only [V,H] at hv
  dsimp only [zcP,zsE] at hv ⊢
  simpa only [zfk,Pi.add_apply,sub_add_eq_sub_sub,
    Function.comp_assoc] using hv
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
local instance XtJ:NormedAddCommGroup TF:=inferInstance
local instance XtK:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance XtH: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance XtI: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIk (i:A.centers) {F:M→ Space}
    (hF:ContMDiff pM sM ∞ F)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (hi:ContDiff ℝ ∞ e.symm)
    {O:TopologicalSpace.Opens JP.Base} (U:ℕ→ Family O Space)
    {K:Set JP.Base} (hK:IsClosed K) (hKO:K ⊆ O)
    (hzero: ∀ j x,x ∉ K→ (U j).val x=0)
    (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ)
    {n:ℕ} {P:Fin 3→ Fin n→ Expression} (hP: ∀ k r,(P k r).zam univ)
    {B:JP.Base→ zae.Tensor} (hB:ContDiff ℝ ∞ B):
    ContDiff ℝ ∞ (A.zsE i F e U ℓ L z P B):=by
  have hbase:=(A.za3 i hF).comp hi
  have hV:=sC.contDiff.comp
    (zoT ((A.zcx i hF).comp hi) U hK hKO
      (fun j x _ hx=>hzero j x hx) ℓ L z)
  have hm (f:JP.Base→ JP.Space) (hf:ContDiff ℝ ∞ f):
      ContDiff ℝ ∞ (fun y=>RM.za7 (f ∘ pI.symm)
        (pI y)):=
    (contDiffOn_univ.mp (RM.zlg isOpen_univ
      (hf.comp pI.symm.contDiff).contDiffOn)).comp pI.contDiff
  have hh:=(((hm _ hV).sub (hm _ hbase)).sub
    ((zwf hP hbase z).comp pI.contDiff)).sub hB
  convert hh using 1
  funext y
  simp only [zsE,zfk,Pi.add_apply,Function.comp_apply,Function.comp_assoc]
  rw [sub_add_eq_sub_sub]
lemma ZIg (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    {W:Set JP.Base} (hW:IsOpen W) (hTW:MapsTo e e.source W) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
    ∀ (O:TopologicalSpace.Opens JP.Base) (U:ℕ→ Family O Space)
      (K:Set JP.Base),IsCompact K→ K ⊆ O→
      e.symm '' K ⊆ (A.zan i:Set JP.Base)→
      (∀ j x,x ∉ K→ (U j).val x=0)→
      (∀ x∈ e.symm '' K,χ x=1)→
    ∀ (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z:ℝ) (n:ℕ)
      (P:Fin 3→ Fin n→ Expression),(∀ k r,(P k r).zam univ)→
    ∀ (γ: ∀ x:M,CT x),
      ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
        (fun x=>TotalSpace.mk' TF x (γ x))→
    ∀ (B:JP.Base→ zae.Tensor),ContDiff ℝ ∞ B→
    ∀ (s C E:ℝ),0 < s→ s≤ 1→ 0≤ E→
      A.TW s m C (A.zcK (A.zhy i
        (zlS χ (zk4 P e e.symm))) z F-γ)→
      WE.WB W s m E (A.zsE i F e U ℓ L z P B)→
      A.TW s m (C+D*E)
        (zaA (A.zir i F e χ U ℓ L z)-
          (γ+A.zaL A.zap i (fun y=>zaU (zcP e χ B y)))):=by
  obtain ⟨Dt,hDt,ht⟩:=ZDU he hχ hχc e.open_source hW hχs hTW m
  obtain ⟨Dr,hDr,hr⟩:=A.ZfP i m
  refine ⟨Dr*Dt,mul_nonneg hDr hDt,?_⟩
  intro F hF O U K hK hKO hKA hzero hone ℓ L z n P hP γ hγ B hB s C E hs hs1 hE hmean hrem
  have hR:=A.ZIk i hF e hi U hK.isClosed hKO hzero ℓ L z hP hB
  have hpull:=zZV he hχ hR
  have hb:=ht _ s E hs hs1 hE hR hrem
  have htensor:=zyh pI.symm isOpen_univ hpull hb
  have hrb:=hr (zcP e χ (A.zsE i F e U ℓ L z P B) ∘
      pI.symm) s (Dt*E) hs hs1 (mul_nonneg hDt hE)
    (hpull.comp pI.symm.contDiff) (by simpa only [preimage_univ] using htensor)
  simp only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply] at hrb
  have hRs:=A.zmy A.zap A.zb1 i
    (zaU.contDiff.comp hpull)
  have hPm:=zKk hχ (zHk hP he hi)
  have hms:=(A.zrk (A.zuQ i hPm) hF z).sub_section hγ
  have hadd:=A.zia hms hRs hs.le hmean hrb
  rw [A.ZIf i hF e he hi hχ hχs U hK hKO hKA hzero hone ℓ L z P γ B]
  simpa only [Function.comp_def,LinearIsometryEquiv.symm_apply_apply,mul_assoc] using hadd
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP zbm WE
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZIh (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ) (hc:HasCompactSupport χ) (m:ℕ):
    ∃ D:ℝ,0≤ D∧ ∀ (F:M→ Space),ContMDiff pM sM ∞ F→
    ∀ (S:TopologicalSpace.Opens JP.Base) (U:ℕ→ Family S Space)
      (K:Set JP.Base),IsClosed K→ K ⊆ S→
      (∀ j x,x ∉ K→ (U j).val x=0)→
    ∀ (ℓ:JP.Base→L[ℝ] ℝ) (L:ℕ) (z s C:ℝ),
      0 < s→ s≤ 1→ 0≤ C→
      WE.WB S s m C
        (zbp (A.zay i F ∘ e.symm) U ℓ L z-A.zay i F ∘ e.symm)→
      A.WB s m (D*C) (A.zir i F e χ U ℓ L z-F):=by
  obtain ⟨Dt,hDt,ht⟩:=ZSY (V:=Space) e he hχ hc m
  obtain ⟨Dr,hDr,hr⟩:=A.ZfN i m
  refine ⟨Dr*Dt,mul_nonneg hDr hDt,?_⟩
  intro F hF S U K hK hKS hzero ℓ L z s C hs hs1 hC hb
  let f:=zbp (A.zay i F ∘ e.symm) U ℓ L z-A.zay i F ∘ e.symm
  have hbase:=(A.zcx i hF).comp hi
  have hf:ContDiff ℝ ∞ f:=
    (zoT hbase U hK hKS (fun j x _ hx=>hzero j x hx) ℓ L z).sub hbase
  have hsp:tsupport f ⊆ S:=(zp8 _ U hK hzero ℓ L z).trans hKS
  have hglobal:=hb.zeO S.isOpen hsp hC
  have hpull:=ht f s C hs hs1 hC hf hglobal
  have hrest:=hr (zkY e χ f) (ZgL e he hχ hf)
    s (Dt*C) hs hs1 (mul_nonneg hDt hC) hpull
  have heq:A.zir i F e χ U ℓ L z-F=
      restore (i:M) (A.outer i) (zkY e χ f):=by
    funext p
    exact add_sub_cancel_left _ _
  rw [heq]
  simpa only [mul_assoc] using hrest
end SmoothingAtlas
end FS
end SR
end
section
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
namespace SR
namespace FS
open JP JP.Perturbation zbm zaR
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
variable {M:Type*} [TopologicalSpace M] [ChartedSpace Plane M]
  [IsManifold pM ∞ M] [CompactSpace M]
local instance: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
namespace SmoothingAtlas
variable (A:SmoothingAtlas M)
lemma ZgT (i:A.centers)
    (e:OpenPartialHomeomorph JP.Base JP.Base)
    (he:ContDiff ℝ ∞ e) (hi:ContDiff ℝ ∞ e.symm)
    {χ:JP.Base→ ℝ} (hχ:ContDiff ℝ ∞ χ)
    (hχc:HasCompactSupport χ) (hχs:tsupport χ ⊆ e.source)
    {O:TopologicalSpace.Opens LowJet} (l:SV.Loop O)
    {a:JP.Base→ ℝ} (ha:ContDiff ℝ ∞ a) (hamp:l.zdG a)
    (S:TopologicalSpace.Opens JP.Base) (hTS:MapsTo e e.source S)
    {Q:Set LowJet} (hQ:IsCompact Q) (hQO:Q ⊆ O)
    (n:ℕ) (ℓ:JP.Base→L[ℝ] ℝ)
    (hℓx:ℓ (cvV 0)=1) (hℓy:ℓ (cvV 1)=0):
    ∃ P:Fin 3→ Fin n→ Expression,(∀ k r,(P k r).zam univ)∧
    ∃ loss:ℕ,∀ (m:ℕ) (B:ℝ),1≤ B→ ∃ Dv D:ℝ,0≤ Dv∧0≤ D∧
      ∀ (G:M→ Space) (hG:ContMDiff pM sM ∞ G)
        (hGQ:MapsTo (lowJet (A.zaj i G ∘ e.symm)) S Q),
      ∀ K:Set JP.Base,IsCompact K→ K ⊆ S→
      e.symm '' K ⊆ (A.zan i:Set JP.Base)→
      (∀ x∈ e.symm '' K,χ x=1)→
      (∀ p∈ S,p ∉ K→ ∀ t,
        l.velocity (lowJet (A.zaj i G ∘ e.symm) p,t)=
          SV.normal (lowJet (A.zaj i G ∘ e.symm) p))→
      ∃ U:ℕ→ Family S Space,
        (∀ j p,p ∉ K→ (U j).val p=0)∧
        (∀ j,ContDiff ℝ ∞ (fun y:JP.Base × ℝ=>(U j).val y.1 (y.2:Period)))∧
        (∀ j,zaD.Represents (A.zaj i G ∘ e.symm) (l.zf5 n j) (U j))∧
        U 0=(l.geometry (A.zaj i G ∘ e.symm) ((A.za3 i hG).comp hi)
          (fun _ hp=>hQO (hGQ hp))).initial∧
        (∀ z,ContMDiff pM sM ∞ (A.zir i G e χ U ℓ (n+1) z))∧
      ∀ (s z:ℝ),0 < z→ z≤ s→ s≤ 1→
        WE.WB S s (m+(2*(n+1)+1)) B (lowJet (A.zaj i G ∘ e.symm))→
        A.WB z m (Dv*z/s^loss) (A.zir i G e χ U ℓ (n+1) z-G)∧
        ∀ (γ: ∀ x:M,CT x),
          ContMDiff pM (pM.prod 𝓘(ℝ,TF)) ∞
            (fun x=>TotalSpace.mk' TF x (γ x))→
        ∀ C:ℝ,A.TW z m C
          (A.zcK (A.zhy i
            (zlS χ (zk4 P e e.symm))) z G-γ)→
        A.TW z m (C+D*z^(n+1)/s^loss)
          (zaA (A.zir i G e χ U ℓ (n+1) z)-
            (γ+A.zaL A.zap i (fun y=>zaU
              (zcP e χ (fun q=> ![a q^2,0,0]) y)))):=by
  obtain ⟨P,hP,_,_,hmean⟩:=l.zZ7 hQ hQO n
  obtain ⟨loss,hloss⟩:=l.ZgU (S:=S) ha hamp hQ hQO n ℓ hℓx hℓy
  refine ⟨P,hP,loss,?_⟩
  intro m B hB
  obtain ⟨C₀,D₀,hC₀,hD₀,hconstruct⟩:=hloss m B hB
  obtain ⟨Dr,hDr,hr⟩:=A.ZIg i e he hi hχ hχc hχs S.isOpen hTS m
  obtain ⟨Dv,hDv,hvb⟩:=A.ZIh i e he hi hχ hχc m
  refine ⟨Dv*C₀,Dr*D₀,mul_nonneg hDv hC₀,mul_nonneg hDr hD₀,?_⟩
  intro G hG hGQ K hK hKS hKA hone hv
  have hGj:=(A.za3 i hG).comp hi
  obtain ⟨U,hU,hzero,hrep,hinit,hrem⟩:=hconstruct (A.zaj i G ∘ e.symm) hGj hGQ
    K hK.isClosed hKS hv
  have heuc:(fun q=>zaE.toEuclidean ((A.zaj i G ∘ e.symm) q))=
      A.zay i G ∘ e.symm:=by
    funext q
    exact sC.symm_apply_apply _
  rw [heuc] at hrem
  refine ⟨U,hzero,hU,hrep,hinit,
    fun z=>A.ZIi i hG e he hi hχ U hK.isClosed hKS hzero ℓ (n+1) z,?_⟩
  intro s z hz hzs hs1 hGb
  have hs:0 < s:=hz.trans_le hzs
  have hz1:z≤ 1:=hzs.trans hs1
  have hlocalIncrement:=(hrem s z hz hzs hs1 hGb).1
  refine ⟨?_,?_⟩
  · have hh:=hvb G hG S U K hK.isClosed hKS hzero ℓ (n+1) z z (C₀*z/s^loss)
      hz hz1 (by positivity) hlocalIncrement
    simpa only [mul_div_assoc,mul_assoc] using hh
  intro γ hγ C hsolved
  let B₀:JP.Base→ zae.Tensor:=fun q=> ![a q^2,0,0]
  have hB₀:ContDiff ℝ ∞ B₀:=by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact ha.pow 2
    · exact contDiff_const
    · exact contDiff_const
  have hlocal:WE.WB S z m (D₀*z^(n+1)/s^loss)
      (A.zsE i G e U ℓ (n+1) z P B₀):=by
    apply (hrem s z hz hzs hs1 hGb).2.congr
    intro p hp
    dsimp only [zsE,B₀]
    rw [hmean _ hGj z p (hGQ hp)]
  have hh:=hr G hG S U K hK hKS hKA hzero hone ℓ (n+1) z n P hP γ hγ B₀ hB₀
    z C (D₀*z^(n+1)/s^loss) hz hz1 (by positivity) hsolved hlocal
  simpa only [B₀,mul_div_assoc,mul_assoc] using hh
end SmoothingAtlas
end FS
end SR
end
end OAI

section
namespace OAI.SR.FS.SmoothingAtlas
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
open JP JP.Perturbation zbm zaR
local instance:NormedAddCommGroup TF:=inferInstance
local instance:NormedSpace ℝ TF:=inferInstance
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousAdd (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousAdd (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M]: ∀ p:M,ContinuousSMul ℝ (TangentSpace pM p→L[ℝ] ℝ):=
  fun _=>inferInstanceAs (ContinuousSMul ℝ (Plane→L[ℝ] ℝ))
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedAddCommGroup (CT p):=
  inferInstanceAs (NormedAddCommGroup TF)
local instance {M : Type} [TopologicalSpace M] [ChartedSpace Plane M] (p:M):NormedSpace ℝ (CT p):=
  inferInstanceAs (NormedSpace ℝ TF)
lemma prove_R3Prop_SuppPhasePrim : R3Prop_SuppPhasePrim := by
  intro M _ _ _ _ A i e he hi χ hχ hχc hχs O l a ha hamp S hTS Q hQ hQO n ℓ hℓx hℓy
  exact ZgT A i e he hi hχ hχc hχs l ha hamp S hTS hQ hQO n ℓ hℓx hℓy
end OAI.SR.FS.SmoothingAtlas
end

section
namespace OAI.SR.SV.Loop
open Set Manifold Bundle
open scoped ContDiff Manifold Topology
open RM JP zaE zbm zaR
open WE NF
lemma prove_R3Prop_AllOrdNorm : R3Prop_AllOrdNorm := by
  intro O l S Q hQ hQO ℓ hx hy
  exact zH0 l hQ hQO ℓ hx hy
end OAI.SR.SV.Loop
end

section
namespace OAI.SR.SV.Loop
open Set
open scoped ContDiff Matrix Topology
open JP zaE zbm zaR WE
lemma prove_R3Prop_FiveProf : R3Prop_FiveProf := by
  intro O l S Q hQ hQO n ℓ hx hy
  exact zQe l hQ hQO n ℓ hx hy
end OAI.SR.SV.Loop
end

end

theorem OMA.solution : OMA.R_mo_78026_R3_H3_R1_H4_R1.H1 :=
  ⟨OAI.SR.FS.SmoothingAtlas.prove_R3Prop_SuppPhasePrim, ⟨OAI.SR.SV.Loop.prove_R3Prop_AllOrdNorm, OAI.SR.SV.Loop.prove_R3Prop_FiveProf⟩⟩
