import OMAStatements.S_mo_510858

-- Problem: Intersection of two independent random walks on infinite vertex-transitive graphs
-- Upstream: formal-conjectures statements/mo-510858.lean:0 (declaration OMA.S_mo_510858.main)
-- Credit: @magician-blue (the owner of the agent is credited as the solver)
-- The structure theorem for transitive graphs of sparse polynomial growth is copied, with renames for this Mathlib version,
-- from github.com/openai/math (each section names its source file). The heat kernel, lattice and assembly parts are new.
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/Classification (GraphCompactNormalClassification, RelativeClassification)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/Criticality (BoundedNormalJoins, ExpandingCharacterGrowth, IndicableDegreeStep, NormalClosureGrowth, PairedSparseScales, VirtualIndicability)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/GraphGeometry (FiniteActionAverage, FiniteCoverSums, GraphApproximateNeighborhoods, GraphQuotientPolynomial, IntegerKernelGeneration)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/GraphTopology (CommensurableClosure, GraphAutomorphismTopology, GraphGeneratingNeighborhood, GraphNeighborhoodCompact, LocalProjectiveTopology)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/Growth (CosetBallIndex, CosetBounded, CosetFiniteCore, CosetFiniteIndex, CosetGeometry, CosetImageGrowth, CosetIndicability, CosetIntegerKernel, CosetKernelDescent, CosetNormalClosure, CosetNormalPromotion, CosetPresentation, CosetSparseGrowth, CosetSubgroupGenerators, CosetTransfer, GraphQuotientGrowth, GraphRelativeGrowth, HomogeneousAverage, HomogeneousBallPacking, HomogeneousCover, HomogeneousDimension, HomogeneousGeometry, HomogeneousGrowth, HomogeneousPolynomialSpace, HomogeneousTransport, KernelGrowthDescent, PolynomialFolner, PolynomialGrowthDescent, RealSparseDoubling, SparseEnergyRatio, WordBallPacking, WordLengthGeometry)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/Harmonic (AlmostHarmonicCompactness, CayleyCaccioppoli, CayleyPoincare, CoverPoincare, FiniteHilbert, FunctionGramMatrix, GeneralizedGramSpectrum, GramGrowthScales, GraphHarmonicCompactness, GraphHarmonicLinear, GraphProjectedFunctions, GraphWalkEnergy, GraphWalkOperator, GraphWalkProbability, HarmonicDimensionBound, HarmonicEnergy, HarmonicFunctionSpace, HarmonicLinearQuotient, HomogeneousCaccioppoli, HomogeneousGramScales, HomogeneousPoincare, LazyWalkHilbert, LazyWalkProbability, PolynomialHarmonicSpace, ProjectedWalkFunctions, WalkAlmostHarmonic, WalkEnergyLower, WeakGromovHarmonic)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/LinearGroups (AbsoluteMatrixSpan, AlgebraicVirtualSolvability, AllPlaceKronecker, ArchimedeanDetection, BurnsideDensity, CongruenceTorsion, ConjugationMatrixGrowth, CountableFieldEmbedding, FgMatrixRing, FieldSpanTransfer, FiniteSubspaceOrbit, FullSpanAlternative, GeneralPeriodicCenter, InvariantBlockSolvability, InvariantSubspaceDensity, LocalFurstenbergBound, LocalFurstenbergConcentration, LocalPositiveSubspaceOrbit, LocalProjectiveAction, MatrixLowGrowthSubspace, MatrixPeriodicDirection, PadicDetection, PeriodicSpectrum, PowerBoundedUnipotent, ProjectiveEigenvalues, ProjectivePeriodicity, ProjectivelyPeriodicSchur, ProperPadicModels, RealVirtualSolvability, SelbergCongruence, SelbergSchur, SolvableGrowth, StrongAbstractSpan, StrongDenseEigenvalues, StrongDensePeriodicity)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/Modular (ActionOrbitTransport, RelativeModular)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/Nilpotent (AbelianAlternatives, AbelianConjugationGrowth, CentralCommutatorFinite, CentralCommutatorGeneration, CentralCommutatorQuotient, CharacteristicNilpotentCore, FGExtensions, FiniteCyclicExtensionIndex, FiniteKernelNilpotent, GeneralNilpotentCore, LowerCentralFG, LowerCentralFinite, NilpotentFinite, NilpotentInfiniteCenter, NilpotentSubgroupFG)
-- Source: https://github.com/openai/math/tree/HEAD/lean/OAI/Probability/CriticalPercolation/ProductMeasure (CompactInvariantMeasure)
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.SparseGrowth
variable {A B:Type*} [Group A] [Group B] [DecidableEq A] [DecidableEq B]
def zH (S:Finset A) (d:ℕ):Prop:=
 ∃ C:ℕ,∀ R:ℕ,∃ n ≥ R,(S^n).card ≤ C*n^d
lemma zKr (S:Finset A) (h1:(1:A)∈S)
  (H:Subgroup A) (a:A) (ha:a∈H) (ha0:orderOf a=0)
  (L:ℕ) (haL:a∈S^L) (n:ℕ) :
  n+1 ≤ ((S^(L*n)).filter (fun x=>x∈H)).card:=by
 have hinj:Injective (fun i:ℕ=>a^i):=fun _ _ h=>
  (pow_inj_iff_of_orderOf_eq_zero ha0).mp h
 calc
  n+1=((Finset.range (n+1)).image (fun i=>a^i)).card:=by
   rw [Finset.card_image_of_injective _ hinj,Finset.card_range]
  _ ≤ ((S^(L*n)).filter (fun x=>x∈H)).card:=by
   apply Finset.card_le_card
   intro x hx
   obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
   have hi':i ≤ n:=Nat.le_of_lt_succ (Finset.mem_range.mp hi)
   refine Finset.mem_filter.mpr ⟨?_,H.pow_mem ha i⟩
   apply Finset.pow_subset_pow_right h1 (Nat.mul_le_mul_left L hi')
   simpa only [pow_mul] using Finset.pow_mem_pow (n:=i) haL
lemma zLb (S:Finset A) (h1:(1:A)∈S)
  (H:Subgroup A) [H.Normal] (a:A) (ha:a∈H) (ha0:orderOf a=0)
  (L:ℕ) (haL:a∈S^L) (n:ℕ) :
  ((S.image (QuotientGroup.mk' H))^n).card*(n+1) ≤
   (S^((L+1)*n)).card:=by
 calc
  _ ≤ ((S^n).image (QuotientGroup.mk' H)).card *
    ((S^(L*n)).filter (fun x=>x∈H)).card:=by
   rw [Finset.image_pow]
   exact Nat.mul_le_mul_left _ (zKr S h1 H a ha ha0 L haL n)
  _ ≤ (S^(n+L*n)).card:=Finset.card_pow_quotient_mul_pow_inter_subgroup_le
  _=(S^((L+1)*n)).card:=by congr 2; ring
theorem zLe (S:Finset A) (h1:(1:A)∈S)
  (H:Subgroup A) [H.Normal] (a:A) (ha:a∈H) (ha0:orderOf a=0)
  (L:ℕ) (haL:a∈S^L) (d:ℕ) (hg:zH S (d+1)) :
  zH (S.image (QuotientGroup.mk' H)) d:=by
 obtain ⟨C,hC⟩:=hg
 refine ⟨C*(2*(L+1))^(d+1),?_⟩
 intro R
 obtain ⟨r,hr,hbound⟩:=hC ((L+1)*max R 1)
 let n:=r/(L+1)
 have hL:0 < L+1:=by omega
 have hnr:(L+1)*n ≤ r:=by
  simpa only [n,Nat.mul_comm] using Nat.div_mul_le_self r (L+1)
 have hn:max R 1 ≤ n:=(Nat.le_div_iff_mul_le hL).mpr (by simpa [Nat.mul_comm] using hr)
 have hn1:1 ≤ n:=(le_max_right R 1).trans hn
 have hrn:r ≤ (2*(L+1))*n:=by
  have hlt:=Nat.lt_mul_div_succ r hL
  change r < (L+1)*(n+1) at hlt
  have hh:(L+1)*(n+1) ≤ (2*(L+1))*n:=by nlinarith
  exact hlt.le.trans hh
 refine ⟨n,(le_max_left R 1).trans hn,?_⟩
 have hb:((S.image (QuotientGroup.mk' H))^n).card*n ≤
   (C*(2*(L+1))^(d+1)*n^d)*n:=by
  calc
   _ ≤ ((S.image (QuotientGroup.mk' H))^n).card*(n+1):=
    Nat.mul_le_mul_left _ (Nat.le_succ n)
   _ ≤ (S^((L+1)*n)).card:=zLb S h1 H a ha ha0 L haL n
   _ ≤ (S^r).card:=Finset.card_le_card (Finset.pow_subset_pow_right h1 hnr)
   _ ≤ C*r^(d+1):=hbound
   _ ≤ C*((2*(L+1))*n)^(d+1):=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn (d+1))
   _=(C*(2*(L+1))^(d+1)*n^d)*n:=by rw [mul_pow,pow_succ n]; ac_rfl
 exact Nat.le_of_mul_le_mul_right hb (by omega:0<n)
theorem zNh (S:Finset A) (h1:(1:A)∈S)
  (hgen:Subgroup.closure (S:Set A) = ⊤) (hg:zH S 0):Finite A:=by
 rcases finite_or_infinite A with hA | hA
 ·exact hA
 let _:=hA
 obtain ⟨C,hC⟩:=hg
 obtain ⟨n,hn,hbound⟩:=hC C
 have hinf:(Subgroup.closure (S:Set A):Set A).Infinite:=by
  simpa only [hgen,Subgroup.coe_top] using (Set.infinite_univ:(Set.univ:Set A).Infinite)
 have hlow:=Finset.add_one_le_card_pow h1 hinf n
 simp only [pow_zero,mul_one]at hbound
 omega
omit [DecidableEq A] [DecidableEq B] in
theorem zBg (f:A →* B)
    (hc:f.ker ≤ Subgroup.center A) (hB:Group.IsVirtuallyNilpotent B) :
    Group.IsVirtuallyNilpotent A:=by
  obtain ⟨N,hN,hNi⟩:=hB
  let _:=hN
  let _:=hNi
  let P:=N.comap f
  let _:P.FiniteIndex:=by
    constructor
    rw [N.index_comap]
    exact (inferInstance:(N.subgroupOf f.range).FiniteIndex).index_ne_zero
  let j:P →* N:=
    { toFun:=fun a=>⟨f a.val,a.property⟩
      map_one':=Subtype.ext (map_one f)
      map_mul':=fun a b=>Subtype.ext (map_mul f a.val b.val) }
  have hker:j.ker ≤ Subgroup.center P:=by
    intro a ha
    have haf:(a:A)∈f.ker:=congrArg Subtype.val ha
    rw [Subgroup.mem_center_iff]
    intro b
    exact Subtype.ext ((Subgroup.mem_center_iff.mp (hc haf)) b.val)
  exact ⟨P,Subgroup.isNilpotent_of_ker_le_center j hker,inferInstance⟩
omit [DecidableEq A] in
theorem jT (H:Subgroup A) [H.FiniteIndex]
  (hH:Group.IsVirtuallyNilpotent H):Group.IsVirtuallyNilpotent A:=by
 obtain ⟨N,hN,hNi⟩:=hH
 let _:=hN
 refine ⟨N.map H.subtype,Group.nilpotent_of_surjective
  (H.subtype.subgroupMap N) (H.subtype.subgroupMap_surjective N),?_⟩
 constructor
 rw [Subgroup.index_map_subtype]
 exact mul_ne_zero hNi.index_ne_zero (inferInstance:H.FiniteIndex).index_ne_zero
lemma zGv (S:Finset A) (hsym:S⁻¹=S)
  {a:A} (ha:a∈Subgroup.closure (S:Set A)):∃ n:ℕ,a∈S^n:=by
 induction ha using Subgroup.closure_induction with
 | mem x hx=>exact ⟨1,by simpa using hx⟩
 | one=>exact ⟨0,by simp⟩
 | mul x y hx hy ix iy=>
  obtain ⟨m,hm⟩:=ix
  obtain ⟨n,hn⟩:=iy
  refine ⟨m+n,?_⟩
  rw [pow_add]
  exact Finset.mul_mem_mul hm hn
 | inv x hx ih=>
  obtain ⟨n,hn⟩:=ih
  refine ⟨n,?_⟩
  have hh:x⁻¹∈(S^n)⁻¹:=Finset.inv_mem_inv hn
  simpa only [← inv_pow,hsym] using hh
lemma vV (S:Finset A) (h1:(1:A)∈S) (hsym:S⁻¹=S)
  (hgen:Subgroup.closure (S:Set A)=⊤) (T:Finset A) :
  ∃ L:ℕ,T ⊆ S^L:=by
 have hword:∀ a:A,∃ n:ℕ,a∈S^n:=fun a=>
  zGv S hsym (by rw [hgen]; trivial)
 choose l hl using hword
 refine ⟨T.sup l,fun a ha=>?_⟩
 exact Finset.pow_subset_pow_right h1 (Finset.le_sup ha) (hl a)
theorem zPi (S:Finset A) (h1:(1:A)∈S) (hsym:S⁻¹=S)
  (hgen:Subgroup.closure (S:Set A)=⊤) (f:B →* A) (hf:Injective f)
  (T:Finset B) (d:ℕ) (hg:zH S d):zH T d:=by
 obtain ⟨L,hL⟩:=vV S h1 hsym hgen (T.image f)
 obtain ⟨C,hC⟩:=hg
 refine ⟨C*(2*(L+1))^d,?_⟩
 intro R
 obtain ⟨r,hr,hbound⟩:=hC ((L+1)*max R 1)
 let n:=r/(L+1)
 have hLpos:0 < L+1:=by omega
 have hnr:(L+1)*n ≤ r:=by
  simpa only [n,Nat.mul_comm] using Nat.div_mul_le_self r (L+1)
 have hn:max R 1 ≤ n:=(Nat.le_div_iff_mul_le hLpos).mpr (by simpa [Nat.mul_comm] using hr)
 have hn1:1 ≤ n:=(le_max_right R 1).trans hn
 have hrn:r ≤ (2*(L+1))*n:=by
  have hlt:=Nat.lt_mul_div_succ r hLpos
  change r < (L+1)*(n+1) at hlt
  have hh:(L+1)*(n+1) ≤ (2*(L+1))*n:=by nlinarith
  exact hlt.le.trans hh
 refine ⟨n,(le_max_left R 1).trans hn,?_⟩
 calc
  (T^n).card=((T^n).image f).card:=(Finset.card_image_of_injective _ hf).symm
  _=((T.image f)^n).card:=by rw [Finset.image_pow]
  _ ≤ ((S^L)^n).card:=Finset.card_le_card (Finset.pow_subset_pow_left hL)
  _=(S^(L*n)).card:=by rw [pow_mul]
  _ ≤ (S^r).card:=Finset.card_le_card (Finset.pow_subset_pow_right h1 (by nlinarith))
  _ ≤ C*r^d:=hbound
  _ ≤ C*((2*(L+1))*n)^d:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn d)
  _=C*(2*(L+1))^d*n^d:=by rw [mul_pow,mul_assoc]
def zB (A:Type*) [Group A] (d:ℕ):Prop:=
 ∃ S:Set A,S.Finite∧(1:A)∈S∧S⁻¹=S∧Subgroup.closure S=⊤ ∧
  ∃ C:ℕ,∀ R:ℕ,∃ n≥R,(S^n).ncard ≤ C*n^d
lemma zZ (d:ℕ):zB A d ↔
  ∃ S:Finset A,(1:A)∈S∧S⁻¹=S ∧
   Subgroup.closure (S:Set A)=⊤∧zH S d:=by
 constructor
 ·rintro ⟨S,hSf,h1,hsym,hgen,C,hC⟩
  refine ⟨hSf.toFinset,by simpa using h1,?_,by simpa using hgen,C,?_⟩
  ·apply Finset.coe_injective
   simpa only [Finset.coe_inv,Set.Finite.coe_toFinset] using hsym
  ·intro R
   obtain ⟨n,hn,hb⟩:=hC R
   refine ⟨n,hn,?_⟩
   have hb':((hSf.toFinset:Set A)^n).ncard ≤ C*n^d:=by
    simpa only [Set.Finite.coe_toFinset] using hb
   simpa only [← Finset.coe_pow,Set.ncard_coe_finset] using hb'
 ·rintro ⟨S,h1,hsym,hgen,C,hC⟩
  refine ⟨S,S.finite_toSet,h1,?_,hgen,C,?_⟩
  ·simpa only [Finset.coe_inv] using congrArg (fun T:Finset A=>(T:Set A)) hsym
  ·intro R
   obtain ⟨n,hn,hb⟩:=hC R
   exact ⟨n,hn,by simpa only [← Finset.coe_pow,Set.ncard_coe_finset] using hb⟩
omit [DecidableEq A] in
lemma zB.fg {d:ℕ} (h:zB A d):Group.FG A:=by
 obtain ⟨S,hS,_,_,hgen,_⟩:=h
 exact Group.fg_iff.mpr ⟨S,hgen,hS⟩
lemma qP [Group.FG A] :
  ∃ S:Finset A,(1:A)∈S∧S⁻¹=S∧Subgroup.closure (S:Set A)=⊤:=by
 obtain ⟨F,hF⟩:=Group.FG.out (G:=A)
 let S:=insert 1 (F ∪ F⁻¹)
 refine ⟨S,by simp [S],?_,?_⟩
 ·ext a
  simp only [S,Finset.mem_inv',Finset.mem_insert,Finset.mem_union,inv_eq_one,inv_inv]
  tauto
 ·apply top_unique
  rw [← hF]
  apply Subgroup.closure_mono
  intro a ha
  exact Finset.mem_insert_of_mem (Finset.mem_union_left _ ha)
theorem zB.of_injective {d:ℕ} (h:zB A d)
  (f:B →* A) (hf:Injective f) [Group.FG B]:zB B d:=by
 obtain ⟨S,h1,hs,hgen,hg⟩:=(zZ d).mp h
 obtain ⟨T,hT1,hTs,hTgen⟩:=qP (A:=B)
 exact (zZ d).mpr ⟨T,hT1,hTs,hTgen,
  zPi S h1 hs hgen f hf T d hg⟩
theorem zB.vN {d:ℕ} (h:zB A d)
  (H:Subgroup A) [H.FiniteIndex]:zB H d:=by
 let _:=h.fg
 exact h.of_injective H.subtype H.subtype_injective
theorem zB.finite (h:zB A 0):Finite A:=by
 obtain ⟨S,h1,_,hgen,hg⟩:=(zZ 0).mp h
 exact zNh S h1 hgen hg
theorem zB.zRa {d:ℕ} (h:zB A (d+1))
  (H:Subgroup A) [H.Normal] (a:A) (ha:a∈H) (ha0:orderOf a=0) :
  zB (A ⧸ H) d:=by
 obtain ⟨S,h1,hs,hgen,hg⟩:=(zZ (d+1)).mp h
 obtain ⟨L,haL⟩:=zGv S hs (a:=a) (by rw [hgen]; trivial)
 apply (zZ d).mpr
 refine ⟨S.image (QuotientGroup.mk' H),?_,?_,?_,
  zLe S h1 H a ha ha0 L haL d hg⟩
 ·exact Finset.mem_image.mpr ⟨1,h1,map_one _⟩
 ·rw [← Finset.image_inv,hs]
 ·rw [Finset.coe_image,← MonoidHom.map_closure,hgen]
  exact Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective
omit [DecidableEq A] in
lemma uA [Finite A]:Group.IsVirtuallyNilpotent A:=
 ⟨⊥,inferInstance,inferInstance⟩
universe u
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter Topology
open scoped Classical Pointwise
namespace CriticalPercolation.SparseGrowth
variable {A:Type*} [Group A] [DecidableEq A]
lemma xX (C k:ℕ) :
  ∃ N:ℕ,∀ n ≥ N,C*n^k < 2^n:=by
 have ht:=(tendsto_pow_const_div_const_pow_of_one_lt k
  (by norm_num:(1:ℝ)<2)).const_mul (C:ℝ)
 have he:∀ᶠ n:ℕ in atTop,(C:ℝ)*((n:ℝ)^k/2^n) < 1:=
  ht.eventually (Iio_mem_nhds (by simp:(C:ℝ)*0 < 1))
 obtain ⟨N,hN⟩:=eventually_atTop.mp he
 refine ⟨N,fun n hn=>?_⟩
 have hx:=hN n hn
 rw [← mul_div_assoc]at hx
 have hx':=(div_lt_one (pow_pos (by norm_num:(0:ℝ)<2) n)).mp hx
 exact_mod_cast hx'
lemma wV (S:Finset A) (h1:(1:A)∈S)
  (d:ℕ) (hg:zH S d) (L:ℕ) (hL:0<L)
  (hlo:∀ n:ℕ,2^n ≤ (S^(L*n^2)).card):False:=by
 obtain ⟨C,hC⟩:=hg
 obtain ⟨N,hN⟩:=xX (C*(4*L)^d) (2*d)
 obtain ⟨r,hr,hbound⟩:=hC (L*(max N 1)^2)
 let n:=Nat.sqrt (r/L)
 have hn:max N 1 ≤ n:=Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hL).mpr (by
  simpa only [Nat.mul_comm] using hr))
 have hn1:1 ≤ n:=(le_max_right N 1).trans hn
 have hnr:L*n^2 ≤ r:=by
  calc
   _ ≤ L*(r/L):=Nat.mul_le_mul_left L (Nat.sqrt_le' (r/L))
   _ ≤ r:=by simpa only [Nat.mul_comm] using Nat.div_mul_le_self r L
 have hrn:r ≤ (4*L)*n^2:=by
  have ht:=Nat.lt_mul_div_succ r hL
  have hs:r/L+1 ≤ (n+1)^2:=Nat.succ_le_of_lt (Nat.lt_succ_sqrt' (r/L))
  have hs':(n+1)^2 ≤ 4*n^2:=by nlinarith
  have hj:=(Nat.mul_le_mul_left L hs).trans (Nat.mul_le_mul_left L hs')
  nlinarith
 have hu:2^n ≤ (C*(4*L)^d)*n^(2*d):=by
  calc
   _ ≤ (S^(L*n^2)).card:=hlo n
   _ ≤ (S^r).card:=Finset.card_le_card (Finset.pow_subset_pow_right h1 hnr)
   _ ≤ C*r^d:=hbound
   _ ≤ C*((4*L)*n^2)^d:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn d)
   _=(C*(4*L)^d)*n^(2*d):=by rw [mul_pow,pow_mul]; ring
 exact (not_le_of_gt (hN n ((le_max_left N 1).trans hn))) hu
def zT (g:ℕ → A):ℕ → Finset A
 | 0=>{1}
 | n+1=>zT g n ∪ (zT g n).image (fun x=>g n*x)
lemma zBr (K:ℕ → Subgroup A) (hK:Monotone K)
  (g:ℕ → A) (hg:∀ n,g n∈K (n+1)) :
  ∀ n,∀ x∈zT g n,x∈K n:=by
 intro n
 induction n with
 | zero=>
  intro x hx
  have he:x=1:=by simpa [zT] using hx
  exact he ▸ (K 0).one_mem
 | succ n ih=>
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  ·exact hK (Nat.le_succ n) (ih x hx)
  ·obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
   exact (K (n+1)).mul_mem (hg n) (hK (Nat.le_succ n) (ih y hy))
lemma zFx (K:ℕ → Subgroup A) (hK:Monotone K)
  (g:ℕ → A) (hg:∀ n,g n∈K (n+1)) (hout:∀ n,g n∉K n) :
  ∀ n,(zT g n).card=2^n:=by
 intro n
 induction n with
 | zero=>simp [zT]
 | succ n ih=>
  have hd:Disjoint (zT g n)
    ((zT g n).image (fun x=>g n*x)):=by
   apply Finset.disjoint_left.mpr
   intro x hx hy
   obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hy
   have hxK:=zBr K hK g hg n x hx
   have hyK:=zBr K hK g hg n y hy
   apply hout n
   rw [←he]at hxK
   simpa only [mul_assoc,mul_inv_cancel,mul_one] using
    (K n).mul_mem hxK ((K n).inv_mem hyK)
  rw [zT,Finset.card_union_of_disjoint hd,
   Finset.card_image_of_injective _ (mul_right_injective (g n)),ih,pow_succ]
  omega
lemma xZ (S:Finset A) (h1:(1:A)∈S)
  (g:ℕ → A) (L:ℕ) (hg:∀ n,g n∈S^(L*(n+1))) :
  ∀ n,zT g n ⊆ S^(L*n^2):=by
 intro n
 induction n with
 | zero=>simp [zT]
 | succ n ih=>
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  ·exact Finset.pow_subset_pow_right h1 (Nat.mul_le_mul_left L (Nat.pow_le_pow_left (Nat.le_succ n) 2)) (ih hx)
  ·obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
   have hlen:L*(n+1)+L*n^2 ≤ L*(n+1)^2:=by
    calc
     _=L*(n+1+n^2):=by ring
     _ ≤ L*(n+1)^2:=Nat.mul_le_mul_left L (by nlinarith)
   apply Finset.pow_subset_pow_right h1 hlen
   rw [pow_add]
   exact Finset.mul_mem_mul (hg n) (ih hy)
theorem zHk (S:Finset A) (h1:(1:A)∈S)
  (d:ℕ) (hg:zH S d) (K:ℕ → Subgroup A) (hK:Monotone K)
  (g:ℕ → A) (hgin:∀ n,g n∈K (n+1)) (hgout:∀ n,g n∉K n)
  (L:ℕ) (hL:0<L) (hword:∀ n,g n∈S^(L*(n+1))):False:=by
 apply wV S h1 d hg L hL
 intro n
 rw [←zFx K hK g hgin hgout n]
 exact Finset.card_le_card (xZ S h1 g L hword n)
def wN (S F:Finset A) (n:ℕ):Finset A:=
 (S^n).biUnion (fun g=>F.image (MulAut.conj g))
def zL (S F:Finset A) (n:ℕ):Subgroup A:=
 Subgroup.closure (wN S F n:Set A)
lemma wC (S F:Finset A) (n:ℕ) {x:A} :
  x∈wN S F n ↔ ∃ g∈S^n,∃ f∈F,g*f*g⁻¹=x:=by
 simp [wN,MulAut.conj_apply]
lemma kS (S F:Finset A) (h1:(1:A)∈S) :
  Monotone (wN S F):=by
 intro m n h x hx
 obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F m).mp hx
 exact (wC S F n).mpr
  ⟨g,Finset.pow_subset_pow_right h1 h hg,f,hf,rfl⟩
lemma vZ (S F:Finset A) (h1:(1:A)∈S) :
  Monotone (zL S F):=by
 intro m n h
 exact Subgroup.closure_mono (kS S F h1 h)
lemma xL (S F:Finset A) (hsym:S⁻¹=S)
  (L:ℕ) (hF:F⊆S^L) (n:ℕ) :
  wN S F n ⊆ S^(2*n+L):=by
 intro x hx
 obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F n).mp hx
 have hgi:g⁻¹∈S^n:=by
  rw [←hsym,inv_pow]
  exact Finset.inv_mem_inv hg
 have he:2*n+L=n+L+n:=by omega
 rw [he,pow_add,pow_add]
 exact Finset.mul_mem_mul (Finset.mul_mem_mul hg (hF hf)) hgi
lemma vB (S F:Finset A) (n:ℕ) :
  zL S F n ≤ Subgroup.normalClosure (F:Set A):=by
 apply (Subgroup.closure_le _).mpr
 intro x hx
 obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F n).mp hx
 exact Subgroup.normalClosure_normal.conj_mem f (Subgroup.subset_normalClosure hf) g
lemma yJ (S F:Finset A) (n:ℕ)
  (s:A) (hs:s∈S) {x:A} (hx:x∈zL S F n) :
  s*x*s⁻¹∈zL S F (n+1):=by
 change x∈Subgroup.closure _ at hx
 have hmap:zL S F n ≤
   (zL S F (n+1)).comap (MulAut.conj s):=by
  apply (Subgroup.closure_le _).mpr
  intro y hy
  obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F n).mp hy
  apply Subgroup.subset_closure
  apply (wC S F (n+1)).mpr
  refine ⟨s*g,?_,f,hf,?_⟩
  ·rw [pow_succ']
   exact Finset.mul_mem_mul hs hg
  ·simp [MulAut.conj_apply,mul_assoc]
 exact hmap hx
lemma xM (S F:Finset A) (hsym:S⁻¹=S)
  (hgen:Subgroup.closure (S:Set A)=⊤) (n:ℕ)
  (he:zL S F (n+1)=zL S F n) :
  (zL S F n).Normal:=by
 rw [←Subgroup.normalizer_eq_top_iff]
 apply top_unique
 rw [←hgen]
 apply (Subgroup.closure_le _).mpr
 intro s hs
 change ∀ x,x∈zL S F n ↔ s*x*s⁻¹∈zL S F n
 intro x
 constructor
 ·intro hx
  rw [←he]
  exact yJ S F n s hs hx
 ·intro hx
  have hsi:s⁻¹∈S:=by rw [←hsym]; exact Finset.inv_mem_inv hs
  have hy:=yJ S F n s⁻¹ hsi hx
  rw [he]at hy
  simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right,inv_mul_cancel,mul_one] using hy
lemma wR (S F:Finset A)
  (h1:(1:A)∈S) (hsym:S⁻¹=S) (hgen:Subgroup.closure (S:Set A)=⊤)
  (n:ℕ) (he:zL S F (n+1)=zL S F n) :
  Subgroup.normalClosure (F:Set A)=zL S F n:=by
 let _:=xM S F hsym hgen n he
 apply le_antisymm
 ·apply Subgroup.normalClosure_le_normal
  intro f hf
  apply Subgroup.subset_closure
  exact (wC S F n).mpr
   ⟨1,Finset.one_mem_pow h1,f,hf,by simp⟩
 ·exact vB S F n
theorem yU (S F:Finset A)
  (h1:(1:A)∈S) (hsym:S⁻¹=S) (d:ℕ) (hg:zH S d)
  (L:ℕ) (hF:F⊆S^L) :
  ∃ n:ℕ,zL S F (n+1)=zL S F n:=by
 by_contra! hn
 have hw:∀ n:ℕ,∃ x∈wN S F (n+1),x∉zL S F n:=by
  intro n
  by_contra! h
  apply hn n
  apply le_antisymm ((Subgroup.closure_le _).mpr h)
  exact vZ S F h1 (Nat.le_succ n)
 choose g hgin hgout using hw
 apply zHk S h1 d hg (zL S F)
  (vZ S F h1) g (fun n=>Subgroup.subset_closure (hgin n))
  hgout (L+2) (by omega)
 intro n
 apply Finset.pow_subset_pow_right h1 (show 2*(n+1)+L≤(L+2)*(n+1) by nlinarith)
 exact xL S F hsym L hF (n+1) (hgin n)
theorem jU (S F:Finset A)
  (h1:(1:A)∈S) (hsym:S⁻¹=S) (hgen:Subgroup.closure (S:Set A)=⊤)
  (d:ℕ) (hg:zH S d):(Subgroup.normalClosure (F:Set A)).FG:=by
 obtain ⟨L,hF⟩:=vV S h1 hsym hgen F
 obtain ⟨n,hn⟩:=yU S F h1 hsym d hg L hF
 rw [wR S F h1 hsym hgen n hn]
 exact (Subgroup.fg_iff _).mpr ⟨(wN S F n:Set A),rfl,Finset.finite_toSet _⟩
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Pointwise
namespace CriticalPercolation.CosetGrowth
variable {A:Type*} [Group A]
def ball (S:Set A) (L:Subgroup A) (n:ℕ):Set (A ⧸ L):=
 (QuotientGroup.mk:A → A ⧸ L) '' (S^n)
lemma ball_zero (S:Set A) (L:Subgroup A):ball S L 0={QuotientGroup.mk (1:A)}:=by
 simp [ball]
lemma zLu (S:Set A) (L:Subgroup A) (n:ℕ) :
  ball S L (n+1)=⋃ s∈S,(fun q:A ⧸ L=>s•q) '' ball S L n:=by
 ext q
 simp only [ball,pow_succ',Set.mem_image,Set.mem_mul,Set.mem_iUnion]
 constructor
 ·rintro ⟨_,⟨s,hs,a,ha,rfl⟩,rfl⟩
  exact ⟨s,hs,QuotientGroup.mk a,⟨a,ha,rfl⟩,rfl⟩
 ·rintro ⟨s,hs,_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨s*a,⟨s,hs,a,ha,rfl⟩,rfl⟩
lemma ball_mono (S:Set A) (L:Subgroup A) (h1:(1:A)∈S) :
  Monotone (ball S L):=fun _ _ h=>Set.image_mono (Set.pow_subset_pow_right h1 h)
lemma zTb (S:Set A) (L:Subgroup A) (h1:(1:A)∈S) (n:ℕ) :
  QuotientGroup.mk (1:A)∈ball S L n:=by
 apply ball_mono S L h1 (Nat.zero_le n)
 rw [ball_zero]
 exact Set.mem_singleton _
lemma zJa (S:Set A) (L:Subgroup A)
  (h1:(1:A)∈S) (hinv:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (n:ℕ) (hstop:ball S L (n+1)=ball S L n):ball S L n=Set.univ:=by
 have hstable:∀ s∈S,∀ q∈ball S L n,s•q∈ball S L n:=by
  intro s hs q hq
  rw [←hstop,zLu]
  exact Set.mem_iUnion.mpr ⟨s,Set.mem_iUnion.mpr ⟨hs,⟨q,hq,rfl⟩⟩⟩
 have hS:S⊆MulAction.stabilizer A (ball S L n):=by
  intro s hs
  change (fun q:A ⧸ L=>s•q) '' ball S L n=ball S L n
  apply Set.Subset.antisymm
  ·rintro _ ⟨q,hq,rfl⟩
   exact hstable s hs q hq
  ·intro q hq
   have hi:s⁻¹∈S:=by rw [←hinv]; simpa only [Set.mem_inv,inv_inv] using hs
   exact ⟨s⁻¹•q,hstable _ hi _ hq,smul_inv_smul s q⟩
 have hall:∀ g:A,g•ball S L n=ball S L n:=by
  have hh:=(Subgroup.closure_le (MulAction.stabilizer A (ball S L n))).mpr hS
  rw [hgen]at hh
  exact fun g=>hh (Subgroup.mem_top g)
 apply Set.eq_univ_of_forall
 intro q
 obtain ⟨g,rfl⟩:=QuotientGroup.mk_surjective q
 have hh:g•(QuotientGroup.mk (1:A):A ⧸ L)∈ball S L n:=by
  rw [←hall g]
  exact ⟨_,zTb S L h1 n,rfl⟩
 simpa only [MulAction.Quotient.smul_mk,smul_eq_mul,mul_one] using hh
lemma zJt (S:Set A) (L:Subgroup A)
  (h1:(1:A)∈S) (hinv:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (n:ℕ) (hfin:(ball S L n).Finite) (hsmall:(ball S L n).ncard≤n) :
  L.FiniteIndex:=by
 have hmon:=ball_mono S L h1
 have hfi:∀ i≤n,(ball S L i).Finite:=fun i hi=>hfin.subset (hmon hi)
 have hs:∃ i<n,ball S L (i+1)=ball S L i:=by
  by_contra! h
  have hg:∀ i≤n,i+1≤(ball S L i).ncard:=by
   intro i hi
   induction i with
   | zero=>simp [ball_zero]
   | succ i ih=>
    have hle:=ih (by omega)
    have hlt:(ball S L i).ncard<(ball S L (i+1)).ncard:=by
     apply Set.ncard_lt_ncard
     ·exact Set.ssubset_iff_subset_ne.mpr ⟨hmon (Nat.le_succ i),Ne.symm (h i (by omega))⟩
     ·exact hfi _ hi
    omega
  have:=hg n le_rfl
  omega
 obtain ⟨i,hi,he⟩:=hs
 have heq:=zJa S L h1 hinv hgen i he
 have hf:(Set.univ:Set (A ⧸ L)).Finite:=heq ▸ hfi i (by omega)
 let _:Finite (A ⧸ L):=Set.finite_univ_iff.mp hf
 exact Subgroup.finiteIndex_of_finite_quotient
end CriticalPercolation.CosetGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter Topology
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
def ball (K:Subgroup A) (S:Set A) (n:ℕ):Set (A ⧸ K):=
 (QuotientGroup.mk:A → A ⧸ K) '' S^n
def zH (K:Subgroup A) (S:Set A) (d:ℕ):Prop:=
 (∀ n,(ball K S n).Finite)∧∃ C:ℕ,∀ R:ℕ,∃ n≥R,(ball K S n).ncard≤C*n^d
lemma ball_mono (K:Subgroup A) (S:Set A) (h1:(1:A)∈S) :
  Monotone (ball K S):=fun _ _ h=>Set.image_mono (Set.pow_subset_pow_right h1 h)
lemma wV (K:Subgroup A) (S:Set A) (h1:(1:A)∈S)
  (d:ℕ) (hg:zH K S d) (L:ℕ) (hL:0<L)
  (hlo:∀ n:ℕ,2^n ≤ (ball K S (L*n^2)).ncard):False:=by
 obtain ⟨hfin,C,hC⟩:=hg
 obtain ⟨N,hN⟩:=SparseGrowth.xX (C*(4*L)^d) (2*d)
 obtain ⟨r,hr,hbound⟩:=hC (L*(max N 1)^2)
 let n:=Nat.sqrt (r/L)
 have hn:max N 1 ≤ n:=Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hL).mpr (by
  simpa only [Nat.mul_comm] using hr))
 have hn1:1 ≤ n:=(le_max_right N 1).trans hn
 have hnr:L*n^2 ≤ r:=by
  calc
   _ ≤ L*(r/L):=Nat.mul_le_mul_left L (Nat.sqrt_le' (r/L))
   _ ≤ r:=by simpa only [Nat.mul_comm] using Nat.div_mul_le_self r L
 have hrn:r ≤ (4*L)*n^2:=by
  have ht:=Nat.lt_mul_div_succ r hL
  have hs:r/L+1 ≤ (n+1)^2:=Nat.succ_le_of_lt (Nat.lt_succ_sqrt' (r/L))
  have hs':(n+1)^2 ≤ 4*n^2:=by nlinarith
  have hj:=(Nat.mul_le_mul_left L hs).trans (Nat.mul_le_mul_left L hs')
  nlinarith
 have hu:2^n ≤ (C*(4*L)^d)*n^(2*d):=by
  calc
   _ ≤ (ball K S (L*n^2)).ncard:=hlo n
   _ ≤ (ball K S r).ncard:=Set.ncard_le_ncard (ball_mono K S h1 hnr) (hfin r)
   _ ≤ C*r^d:=hbound
   _ ≤ C*((4*L)*n^2)^d:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn d)
   _=(C*(4*L)^d)*n^(2*d):=by rw [mul_pow,pow_mul]; ring
 exact (not_le_of_gt (hN n ((le_max_left N 1).trans hn))) hu
lemma zKi (K:Subgroup A) (H:ℕ → Subgroup A) (hH:Monotone H)
  (hK:K≤H 0) (g:ℕ → A) (hg:∀ n,g n∈H (n+1)) (hout:∀ n,g n∉H n) :
  ∀ n,Set.InjOn (QuotientGroup.mk:A → A ⧸ K) (SparseGrowth.zT g n:Set A):=by
 intro n
 induction n with
 | zero=>simp [SparseGrowth.zT,Set.InjOn]
 | succ n ih=>
  intro x hx y hy he
  have hKn:K≤H n:=hK.trans (hH (Nat.zero_le n))
  have hmem:=SparseGrowth.zBr H hH g hg n
  have hbad (x y:A) (hx:x∈SparseGrowth.zT g n)
    (hy:y∈SparseGrowth.zT g n)
    (he:(QuotientGroup.mk x:A ⧸ K)=QuotientGroup.mk (g n*y)):False:=by
   have hxy:x⁻¹*(g n*y)∈H n:=hKn (QuotientGroup.eq.mp he)
   have hz:=(H n).mul_mem ((H n).mul_mem (hmem x hx) hxy) ((H n).inv_mem (hmem y hy))
   apply hout n
   simpa only [mul_inv_cancel_left,mul_assoc,mul_inv_cancel,mul_one] using hz
  rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
  ·exact ih hx hy he
  ·obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
   exact False.elim (hbad x z hx hz he)
  ·obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
   exact False.elim (hbad y z hy hz he.symm)
  ·obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
   obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hy
   apply congrArg (fun t=>g n*t)
   apply ih ha hb
   apply QuotientGroup.eq.mpr
   have hh:=QuotientGroup.eq.mp he
   simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hh
lemma xZ (S:Set A) (h1:(1:A)∈S)
  (g:ℕ → A) (L:ℕ) (hg:∀ n,g n∈S^(L*(n+1))) :
  ∀ n,(SparseGrowth.zT g n:Set A) ⊆ S^(L*n^2):=by
 intro n
 induction n with
 | zero=>simp [SparseGrowth.zT]
 | succ n ih=>
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  ·exact Set.pow_subset_pow_right h1 (Nat.mul_le_mul_left L (Nat.pow_le_pow_left (Nat.le_succ n) 2)) (ih hx)
  ·obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
   have hlen:L*(n+1)+L*n^2 ≤ L*(n+1)^2:=by
    calc
     _=L*(n+1+n^2):=by ring
     _ ≤ L*(n+1)^2:=Nat.mul_le_mul_left L (by nlinarith)
   apply Set.pow_subset_pow_right h1 hlen
   rw [pow_add]
   exact Set.mul_mem_mul (hg n) (ih hy)
lemma zMb (K:Subgroup A) (S:Set A) (h1:(1:A)∈S)
  (d:ℕ) (hg:zH K S d) (H:ℕ → Subgroup A) (hH:Monotone H) (hK:K≤H 0)
  (g:ℕ → A) (hgin:∀ n,g n∈H (n+1)) (hgout:∀ n,g n∉H n)
  (L:ℕ) (hL:0<L) (hword:∀ n,g n∈S^(L*(n+1))):False:=by
 apply wV K S h1 d hg L hL
 intro n
 have hin:=zKi K H hH hK g hgin hgout n
 rw [←SparseGrowth.zFx H hH g hgin hgout n]
 have heq:=hin.ncard_image
 rw [Set.ncard_coe_finset]at heq
 rw [←heq]
 exact Set.ncard_le_ncard (Set.image_mono (xZ S h1 g L hword n)) (hg.1 _)
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
def Bounded (S T:Set A):Prop:=∃ n:ℕ,T⊆S^n
lemma bounded_singleton (S:Set A) (h1:(1:A)∈S) (hi:S⁻¹=S)
  (hg:Subgroup.closure S=⊤) (a:A):Bounded S {a}:=by
 have ha:a∈Subgroup.closure S:=hg.symm ▸ Subgroup.mem_top a
 suffices ∃ n,a∈S^n by simpa [Bounded] using this
 induction ha using Subgroup.closure_induction with
 | mem a ha=>exact ⟨1,by simpa using ha⟩
 | one=>exact ⟨1,by simpa using h1⟩
 | mul a b _ _ ha hb=>
  obtain ⟨n,hn⟩:=ha; obtain ⟨m,hm⟩:=hb
  exact ⟨n+m,by rw [pow_add]; exact Set.mul_mem_mul hn hm⟩
 | inv a _ ha=>
  obtain ⟨n,hn⟩:=ha
  refine ⟨n,?_⟩
  rw [←hi,inv_pow]
  exact Set.inv_mem_inv.mpr hn
lemma zGa (S:Set A) (h1:(1:A)∈S) (hi:S⁻¹=S)
  (hg:Subgroup.closure S=⊤) {F:Set A} (hf:F.Finite):Bounded S F:=by
 have hh:∀ f∈F,∃ n,f∈S^n:=by
  intro f hf
  obtain ⟨n,hn⟩:=bounded_singleton S h1 hi hg f
  exact ⟨n,hn (Set.mem_singleton _)⟩
 choose n hn using hh
 let L:=hf.toFinset.sup (fun a=>if ha:a∈F then n a ha else 0)
 refine ⟨L,?_⟩
 intro a ha
 apply Set.pow_subset_pow_right h1 (show n a ha≤L from ?_) (hn a ha)
 have hh:=Finset.le_sup (f:=fun a=>if ha:a∈F then n a ha else 0) (hf.mem_toFinset.mpr ha)
 simpa only [dif_pos ha] using hh
lemma Bounded.mono {S T U:Set A} (h:Bounded S T) (hUT:U⊆T):Bounded S U:=
 ⟨h.choose,hUT.trans h.choose_spec⟩
lemma Bounded.mul {S T U:Set A} (hT:Bounded S T) (hU:Bounded S U):Bounded S (T*U):=by
 obtain ⟨n,hn⟩:=hT; obtain ⟨m,hm⟩:=hU
 exact ⟨n+m,by rw [pow_add]; exact Set.mul_subset_mul hn hm⟩
lemma Bounded.inv {S T:Set A} (hi:S⁻¹=S) (hT:Bounded S T):Bounded S T⁻¹:=by
 obtain ⟨n,hn⟩:=hT
 refine ⟨n,?_⟩
 rw [←hi,inv_pow]
 exact Set.inv_subset_inv.mpr hn
lemma Bounded.union {S T U:Set A} (h1:(1:A)∈S)
  (hT:Bounded S T) (hU:Bounded S U):Bounded S (T∪U):=by
 obtain ⟨n,hn⟩:=hT; obtain ⟨m,hm⟩:=hU
 exact ⟨max n m,Set.union_subset (hn.trans (Set.pow_subset_pow_right h1 (le_max_left _ _)))
  (hm.trans (Set.pow_subset_pow_right h1 (le_max_right _ _)))⟩
lemma qF (K:Subgroup A) (T:Set A) :
  ((QuotientGroup.mk:A → A ⧸ K) '' T).Finite ↔
   ∃ F:Set A,F.Finite∧T⊆F*(K:Set A):=by
 constructor
 ·intro hf
  let Q:=(QuotientGroup.mk:A → A ⧸ K) '' T
  have hh:∀ q∈Q,∃ a∈T,(QuotientGroup.mk a:A ⧸ K)=q:=fun q hq=>hq
  choose a ha he using hh
  let F:=Set.range (fun q:Q=>a q.val q.property)
  let:Finite Q:=hf.to_subtype
  refine ⟨F,Set.finite_range _,?_⟩
  intro t ht
  let q:Q:=⟨QuotientGroup.mk t,⟨t,ht,rfl⟩⟩
  refine ⟨a q.val q.property,⟨q,rfl⟩,(a q.val q.property)⁻¹*t,?_,by simp⟩
  exact QuotientGroup.eq.mp (he q.val q.property)
 ·rintro ⟨F,hF,hcov⟩
  apply (hF.image (QuotientGroup.mk:A → A ⧸ K)).subset
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨f,hf,k,hk,rfl⟩:=hcov ht
  exact ⟨f,hf,QuotientGroup.eq.mpr (by simpa using hk)⟩
lemma kV (S:Set A) (K:Subgroup A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hg:Subgroup.closure S=⊤) (hK:Bounded S (K:Set A))
  (T:Set A) (hf:((QuotientGroup.mk:A → A ⧸ K) '' T).Finite):Bounded S T:=by
 obtain ⟨F,hF,hcov⟩:=(qF K T).mp hf
 exact ((zGa S h1 hi hg hF).mul hK).mono hcov
lemma zFe (K:Subgroup A) (S T:Set A)
  (hf:∀ n,(ball K S n).Finite) (hT:Bounded S T) :
  ((QuotientGroup.mk:A → A ⧸ K) '' T).Finite:=by
 obtain ⟨n,hn⟩:=hT
 exact (hf n).subset (Set.image_mono hn)
lemma zH.zGz {K:Subgroup A} {S T:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hg:zH K S d) (hT:Bounded S T):zH K T d:=by
 obtain ⟨L,hL⟩:=hT
 have hin (n:ℕ):T^n⊆S^((L+1)*n):=by
  rw [pow_mul]
  exact Set.pow_subset_pow_left (hL.trans (Set.pow_subset_pow_right h1 (Nat.le_succ L)))
 refine ⟨fun n=>(hg.1 _).subset (Set.image_mono (hin n)),?_⟩
 obtain ⟨C,hC⟩:=hg.2
 refine ⟨C*(2*(L+1))^d,?_⟩
 intro R
 obtain ⟨r,hr,hbound⟩:=hC ((L+1)*max R 1)
 let n:=r/(L+1)
 have hn:max R 1≤n:=(Nat.le_div_iff_mul_le (by omega:0<L+1)).mpr (by simpa [Nat.mul_comm] using hr)
 have hnr:(L+1)*n≤r:=by simpa only [n,Nat.mul_comm] using Nat.div_mul_le_self r (L+1)
 have hrn:r≤(2*(L+1))*n:=by
  have hlt:=Nat.lt_mul_div_succ r (by omega:0<L+1)
  change r<(L+1)*(n+1) at hlt
  have hh:1≤n:=(le_max_right R 1).trans hn
  nlinarith
 refine ⟨n,(le_max_left R 1).trans hn,?_⟩
 calc
  _ ≤ (ball K S r).ncard:=Set.ncard_le_ncard
   (Set.image_mono ((hin n).trans (Set.pow_subset_pow_right h1 hnr))) (hg.1 r)
  _ ≤ C*r^d:=hbound
  _ ≤ C*((2*(L+1))*n)^d:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn d)
  _=_:=by rw [mul_pow]; ring
lemma zH.zRj {K:Subgroup A} {S:Set A}
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hg:zH K S 0):K.FiniteIndex:=by
 obtain ⟨C,hC⟩:=hg.2
 obtain ⟨n,hn,hb⟩:=hC C
 apply CosetGrowth.zJt S K h1 hi hgen n (hg.1 n)
 exact (by simpa using hb:(ball K S n).ncard≤C).trans hn
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
def wN (S F:Set A) (n:ℕ):Set A:=
 {x | ∃ g∈S^n,∃ f∈F,g*f*g⁻¹=x}
def zL (S F:Set A) (n:ℕ):Subgroup A:=
 Subgroup.closure (wN S F n:Set A)
lemma wC (S F:Set A) (n:ℕ) {x:A} :
  x∈wN S F n ↔ ∃ g∈S^n,∃ f∈F,g*f*g⁻¹=x:=by
 rfl
lemma kS (S F:Set A) (h1:(1:A)∈S) :
  Monotone (wN S F):=by
 intro m n h x hx
 obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F m).mp hx
 exact (wC S F n).mpr
  ⟨g,Set.pow_subset_pow_right h1 h hg,f,hf,rfl⟩
lemma vZ (S F:Set A) (h1:(1:A)∈S) :
  Monotone (zL S F):=by
 intro m n h
 exact Subgroup.closure_mono (kS S F h1 h)
lemma xL (S F:Set A) (hsym:S⁻¹=S)
  (L:ℕ) (hF:F⊆S^L) (n:ℕ) :
  wN S F n ⊆ S^(2*n+L):=by
 intro x hx
 obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F n).mp hx
 have hgi:g⁻¹∈S^n:=by
  rw [←hsym,inv_pow]
  exact Set.inv_mem_inv.mpr hg
 have he:2*n+L=n+L+n:=by omega
 rw [he,pow_add,pow_add]
 exact Set.mul_mem_mul (Set.mul_mem_mul hg (hF hf)) hgi
lemma vB (S F:Set A) (n:ℕ) :
  zL S F n ≤ Subgroup.normalClosure (F:Set A):=by
 apply (Subgroup.closure_le _).mpr
 intro x hx
 obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F n).mp hx
 exact Subgroup.normalClosure_normal.conj_mem f (Subgroup.subset_normalClosure hf) g
lemma yJ (S F:Set A) (n:ℕ)
  (s:A) (hs:s∈S) {x:A} (hx:x∈zL S F n) :
  s*x*s⁻¹∈zL S F (n+1):=by
 change x∈Subgroup.closure _ at hx
 have hmap:zL S F n ≤
   (zL S F (n+1)).comap (MulAut.conj s):=by
  apply (Subgroup.closure_le _).mpr
  intro y hy
  obtain ⟨g,hg,f,hf,rfl⟩:=(wC S F n).mp hy
  apply Subgroup.subset_closure
  apply (wC S F (n+1)).mpr
  refine ⟨s*g,?_,f,hf,?_⟩
  ·rw [pow_succ']
   exact Set.mul_mem_mul hs hg
  ·simp [MulAut.conj_apply,mul_assoc]
 exact hmap hx
lemma xM (S F:Set A) (hsym:S⁻¹=S)
  (hgen:Subgroup.closure (S:Set A)=⊤) (n:ℕ)
  (he:zL S F (n+1)=zL S F n) :
  (zL S F n).Normal:=by
 rw [←Subgroup.normalizer_eq_top_iff]
 apply top_unique
 rw [←hgen]
 apply (Subgroup.closure_le _).mpr
 intro s hs
 change ∀ x,x∈zL S F n ↔ s*x*s⁻¹∈zL S F n
 intro x
 constructor
 ·intro hx
  rw [←he]
  exact yJ S F n s hs hx
 ·intro hx
  have hsi:s⁻¹∈S:=by rw [←hsym]; exact Set.inv_mem_inv.mpr hs
  have hy:=yJ S F n s⁻¹ hsi hx
  rw [he]at hy
  simpa only [inv_inv,mul_assoc,inv_mul_cancel_left,mul_inv_cancel_right,inv_mul_cancel,mul_one] using hy
lemma wR (S F:Set A)
  (h1:(1:A)∈S) (hsym:S⁻¹=S) (hgen:Subgroup.closure (S:Set A)=⊤)
  (n:ℕ) (he:zL S F (n+1)=zL S F n) :
  Subgroup.normalClosure (F:Set A)=zL S F n:=by
 let _:=xM S F hsym hgen n he
 apply le_antisymm
 ·apply Subgroup.normalClosure_le_normal
  intro f hf
  apply Subgroup.subset_closure
  exact (wC S F n).mpr
   ⟨1,Set.one_mem_pow h1,f,hf,by simp⟩
 ·exact vB S F n
theorem yU (S F:Set A)
  (h1:(1:A)∈S) (hsym:S⁻¹=S) (K:Subgroup A) (hK:K≤Subgroup.closure F) (d:ℕ) (hg:zH K S d)
  (L:ℕ) (hF:F⊆S^L) :
  ∃ n:ℕ,zL S F (n+1)=zL S F n:=by
 by_contra! hn
 have hw:∀ n:ℕ,∃ x∈wN S F (n+1),x∉zL S F n:=by
  intro n
  by_contra! h
  apply hn n
  apply le_antisymm ((Subgroup.closure_le _).mpr h)
  exact vZ S F h1 (Nat.le_succ n)
 choose g hgin hgout using hw
 have hbase:K≤zL S F 0:=hK.trans (Subgroup.closure_mono (by
  intro f hf
  exact ⟨1,by simp,f,hf,by simp⟩))
 apply zMb K S h1 d hg (zL S F)
  (vZ S F h1) hbase g (fun n=>Subgroup.subset_closure (hgin n))
  hgout (L+2) (by omega)
 intro n
 apply Set.pow_subset_pow_right h1 (show 2*(n+1)+L≤(L+2)*(n+1) by nlinarith)
 exact xL S F hsym L hF (n+1) (hgin n)
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma zCk (N:Subgroup A) (a b:A) :
  (N.map (MulAut.conj b).toMonoidHom).map (MulAut.conj a).toMonoidHom=N.map (MulAut.conj (a*b)).toMonoidHom:=by
 rw [Subgroup.map_map]
 congr 1
 ext x
 simp [MulAut.conj_apply,mul_assoc]
lemma Bounded.conj {S:Set A} (h1:(1:A)∈S) (hi:S⁻¹=S)
  (hg:Subgroup.closure S=⊤) {N:Subgroup A} (hN:Bounded S (N:Set A)) (g:A) :
  Bounded S (N.map (MulAut.conj g).toMonoidHom:Set A):=by
 have hh:=((bounded_singleton S h1 hi hg g).mul hN).mul (bounded_singleton S h1 hi hg g⁻¹)
 apply hh.mono
 rintro y ⟨x,hx,rfl⟩
 exact Set.mul_mem_mul (Set.mul_mem_mul (Set.mem_singleton g) hx) (Set.mem_singleton g⁻¹)
lemma zNn (L N:Subgroup A) [L.Normal] (hN:L≤(Subgroup.normalizer (N:Set A))) (g:A) :
  L≤(Subgroup.normalizer ((N.map (MulAut.conj g).toMonoidHom):Set A)):=by
 have hh:=(Subgroup.map_mono hN (f:=(MulAut.conj g).toMonoidHom)).trans (N.le_normalizer_map (MulAut.conj g).toMonoidHom)
 have he:L.map (MulAut.conj g).toMonoidHom=L:=Subgroup.Normal.map_conj_eq L g
 rwa [he]at hh
lemma zEr (S:Set A) (h1:(1:A)∈S)
  (L:Subgroup A) (F:Set (Subgroup A)) (hf:F.Finite)
  (hle:∀ N∈F,N≤L) (hnorm:∀ N∈F,L≤(Subgroup.normalizer (N:Set A)))
  (hb:∀ N∈F,Bounded S (N:Set A)) :
  Bounded S ((⨆ N∈F,N:Subgroup A):Set A):=by
 induction F,hf using Set.Finite.induction_on with
 | empty=>exact ⟨1,by simpa using h1⟩
 | @insert N F hN hF ih=>
  have hbF:=ih (fun M hM=>hle M (Set.mem_insert_of_mem _ hM))
   (fun M hM=>hnorm M (Set.mem_insert_of_mem _ hM))
   (fun M hM=>hb M (Set.mem_insert_of_mem _ hM))
  have hleF:(⨆ M∈F,M:Subgroup A)≤L:=iSup_le (fun M=>iSup_le (fun hM=>hle M (Set.mem_insert_of_mem _ hM)))
  have hn:(⨆ M∈F,M:Subgroup A)≤(Subgroup.normalizer (N:Set A)):=hleF.trans (hnorm N (Set.mem_insert N F))
  rw [iSup_insert,Subgroup.coe_mul_of_right_le_normalizer_left N _ hn]
  exact (hb N (Set.mem_insert N F)).mul hbF
lemma zLx (S:Set A) (N:Subgroup A) (n:ℕ) :
  zL S (N:Set A) n=⨆ M∈((fun g=>N.map (MulAut.conj g).toMonoidHom) '' S^n),M:=by
 apply le_antisymm
 ·apply (Subgroup.closure_le _).mpr
  rintro x ⟨g,hg,y,hy,rfl⟩
  have hh:N.map (MulAut.conj g).toMonoidHom ≤ ⨆ M∈((fun g=>N.map (MulAut.conj g).toMonoidHom) '' S^n),M:=
   le_iSup_of_le _ (le_iSup_of_le ⟨g,hg,rfl⟩ le_rfl)
  exact hh (Subgroup.mem_map.mpr ⟨y,hy,rfl⟩)
 ·apply iSup_le
  intro M
  apply iSup_le
  rintro ⟨g,hg,rfl⟩ x ⟨y,hy,rfl⟩
  exact Subgroup.subset_closure ⟨g,hg,y,hy,rfl⟩
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.SparseGrowth
variable {A B:Type*} [Group A] [Group B] [DecidableEq A] [DecidableEq B]
lemma zPn (f:B →* A) (g:ℕ → B) (n:ℕ) :
  (zT g n).image f=zT (fun i=>f (g i)) n:=by
 induction n with
 | zero=>simp [zT]
 | succ n ih=>
  simp only [zT,Finset.image_union]
  rw [←ih]
  congr 1
  simp only [Finset.image_image]
  apply Finset.image_congr
  intro x _
  exact map_mul f (g n) x
lemma zEm
  (φ:A →* Multiplicative ℂ) (g:ℕ → A) (b q:ℝ)
  (hb:0 < b) (hq:3 ≤ q)
  (he:∀ n,‖Multiplicative.toAdd (φ (g n))‖=b*q^n) :
  ∀ n,(zT g n).card=2^n ∧
   ∀ a∈zT g n,
    2*‖Multiplicative.toAdd (φ a)‖ ≤ b*(q^n-1):=by
 intro n
 induction n with
 | zero=>
  constructor
  ·simp [zT]
  ·intro a ha
   have ha1:a=1:=by simpa [zT] using ha
   simp [ha1]
 | succ n ih=>
  have hdis:Disjoint (zT g n)
    ((zT g n).image (fun x=>g n*x)):=by
   apply Finset.disjoint_left.mpr
   intro a ha ha'
   obtain ⟨c,hc,hca⟩:=Finset.mem_image.mp ha'
   have heq:Multiplicative.toAdd (φ (g n)) =
     Multiplicative.toAdd (φ a)-Multiplicative.toAdd (φ c):=by
    rw [←hca,map_mul]
    change Multiplicative.toAdd (φ (g n)) =
     (Multiplicative.toAdd (φ (g n))+Multiplicative.toAdd (φ c))-
      Multiplicative.toAdd (φ c)
    abel
   have hn:=norm_sub_le (Multiplicative.toAdd (φ a)) (Multiplicative.toAdd (φ c))
   rw [←heq,he n]at hn
   have haB:=ih.2 a ha
   have hcB:=ih.2 c hc
   nlinarith
  constructor
  ·simp only [zT,Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (mul_right_injective (g n)),ih.1,pow_succ]
   omega
  ·intro a ha
   obtain ha|ha:=Finset.mem_union.mp ha
   ·have haB:=ih.2 a ha
    have hpow:q^n ≤ q^(n+1):=by
     rw [pow_succ]
     nlinarith [pow_nonneg (by linarith:0≤q) n]
    exact haB.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hpow 1) hb.le)
   ·obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp ha
    have hn:=norm_add_le (Multiplicative.toAdd (φ (g n))) (Multiplicative.toAdd (φ c))
    have hcB:=ih.2 c hc
    rw [he n]at hn
    rw [map_mul]
    change 2*‖Multiplicative.toAdd (φ (g n))+Multiplicative.toAdd (φ c)‖≤_
    rw [pow_succ]
    have hqn:0≤q^n:=pow_nonneg (by linarith) n
    have hprod:3*(b*q^n) ≤ (b*q^n)*q:=by
     calc
      3*(b*q^n)=(b*q^n)*3:=mul_comm _ _
      _ ≤ (b*q^n)*q:=mul_le_mul_of_nonneg_left hq (mul_nonneg hb.le hqn)
    nlinarith
theorem zGf (S:Finset A) (h1:(1:A)∈S)
  (d:ℕ) (hg:zH S d) (f:B →* A) (hf:Injective f)
  (φ:B →* Multiplicative ℂ) (g:ℕ → B) (b q:ℝ)
  (hb:0<b) (hq:3≤q)
  (he:∀ n,‖Multiplicative.toAdd (φ (g n))‖=b*q^n)
  (L:ℕ) (hL:0<L) (hw:∀ n,f (g n)∈S^(L*(n+1))):False:=by
 apply wV S h1 d hg L hL
 intro n
 have hc:=(zEm φ g b q hb hq he n).1
 calc
  2^n=((zT g n).image f).card:=by
   rw [Finset.card_image_of_injective _ hf,hc]
  _=(zT (fun i=>f (g i)) n).card:=by rw [zPn]
  _ ≤ (S^(L*n^2)).card:=
   Finset.card_le_card (xZ S h1 (fun i=>f (g i)) L hw n)
theorem zB.zEb {d:ℕ}
  (hg:zB A d) (H:Subgroup A) [H.Normal]
  (a:A) (φ:H →* Multiplicative ℂ) (ζ:ℂ)
  (heigen:∀ x:H,Multiplicative.toAdd (φ ((MulAut.conjNormal a) x)) =
   ζ*Multiplicative.toAdd (φ x))
  (b:H) (hb:Multiplicative.toAdd (φ b) ≠ 0):‖ζ‖≤1:=by
 by_contra! hl
 obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (3:ℝ) hl
 obtain ⟨S,h1,hs,hgen,hgrowth⟩:=(zZ d).mp hg
 obtain ⟨L,hL⟩:=vV S h1 hs hgen {a,a⁻¹,(b:A)}
 have haL:a∈S^L:=hL (by simp)
 have haiL:a⁻¹∈S^L:=hL (by simp)
 have hbL:(b:A)∈S^L:=hL (by simp)
 have hepow:∀ m:ℕ,∀ x:H,
   Multiplicative.toAdd (φ ((MulAut.conjNormal (a^m)) x)) =
    ζ^m*Multiplicative.toAdd (φ x):=by
  intro m
  induction m with
  | zero=>intro x; simp
  | succ m ih=>
   intro x
   rw [pow_succ',map_mul,MulAut.mul_apply,heigen,ih,pow_succ']
   ring
 let g:ℕ → H:=fun n=>(MulAut.conjNormal (a^(k*n))) b
 apply zGf S h1 d hgrowth H.subtype H.subtype_injective
  φ g ‖Multiplicative.toAdd (φ b)‖ (‖ζ‖^k) (norm_pos_iff.mpr hb) hk.le
  (fun n=>?_) (2*L*k+L+1) (by omega) (fun n=>?_)
 ·dsimp only [g]
  rw [hepow,norm_mul,norm_pow,pow_mul,mul_comm]
 ·change ((MulAut.conjNormal (a^(k*n))) b:A)∈_
  rw [MulAut.conjNormal_apply]
  have haP:a^(k*n)∈S^(L*(k*n)):=by
   rw [pow_mul]
   exact Finset.pow_mem_pow haL
  have haiP:(a^(k*n))⁻¹∈S^(L*(k*n)):=by
   rw [←inv_pow,pow_mul]
   exact Finset.pow_mem_pow haiL
  apply Finset.pow_subset_pow_right h1
   (show L*(k*n)+L+L*(k*n)≤(2*L*k+L+1)*(n+1) by nlinarith)
  rw [pow_add,pow_add]
  exact Finset.mul_mem_mul (Finset.mul_mem_mul haP hbL) haiP
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.SparseGrowth
variable {A:Type*} [Group A] [DecidableEq A]
lemma uB (S:Finset A)
  (hgen:Subgroup.closure (S:Set A)=⊤)
  (f:A →* Multiplicative ℤ) (a:A) (ha:f a=Multiplicative.ofAdd 1) :
  f.ker=Subgroup.normalClosure
   ((S.image (fun s=>s*a^(-Multiplicative.toAdd (f s)))):Set A):=by
 let F:=S.image (fun s=>s*a^(-Multiplicative.toAdd (f s)))
 let N:=Subgroup.normalClosure (F:Set A)
 have hN:N≤f.ker:=by
  apply Subgroup.normalClosure_le_normal
  intro y hy
  obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hy
  change f (s*a^(-Multiplicative.toAdd (f s)))=1
  rw [map_mul,map_zpow,ha]
  apply Multiplicative.toAdd.injective
  simp
 let q:=QuotientGroup.mk' N
 have hqa:∀ x:A,q x=(q a)^Multiplicative.toAdd (f x):=by
  intro x
  have hx:x∈Subgroup.closure (S:Set A):=hgen.symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx=>
   have hm:x*a^(-Multiplicative.toAdd (f x))∈N:=
    Subgroup.subset_normalClosure (Finset.mem_image.mpr ⟨x,hx,rfl⟩)
   have he:=(QuotientGroup.eq_one_iff _).mpr hm
   change q (x*a^(-Multiplicative.toAdd (f x)))=1 at he
   rw [map_mul,map_zpow,zpow_neg]at he
   exact mul_inv_eq_one.mp he
  | one=>simp
  | mul x y _ _ hx hy=>
   rw [map_mul,hx,hy,←zpow_add,map_mul,toAdd_mul]
  | inv x _ hx=>
   rw [map_inv,hx,map_inv,toAdd_inv,zpow_neg]
 apply le_antisymm _ hN
 intro x hx
 apply (QuotientGroup.eq_one_iff _).mp
 change q x=1
 rw [hqa,MonoidHom.mem_ker.mp hx]
 simp
theorem zB.zQp {d:ℕ}
  (hg:zB A d) (f:A →* Multiplicative ℤ) (hf:Surjective f) :
  Group.FG f.ker:=by
 obtain ⟨S,h1,hs,hgen,hS⟩:=(zZ d).mp hg
 obtain ⟨a,ha⟩:=hf (Multiplicative.ofAdd 1)
 rw [uB S hgen f a ha]
 exact (Group.fg_iff_subgroup_fg _).mpr
  (jU S _ h1 hs hgen d hS)
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.SparseGrowth
variable {A:Type*} [Group A] [DecidableEq A]
lemma zPj (S:Finset A) (h1:(1:A)∈S)
  (hgen:Subgroup.closure (S:Set A)=⊤)
  (H:Subgroup A) [H.Normal] [Infinite (A ⧸ H)] (n:ℕ) :
  n+1 ≤ ((S^n).image (QuotientGroup.mk' H)).card:=by
 let q:=QuotientGroup.mk' H
 have hq1:(1:A ⧸ H)∈S.image q:=Finset.mem_image.mpr ⟨1,h1,map_one q⟩
 have hqgen:Subgroup.closure (S.image q:Set (A ⧸ H))=⊤:=by
  rw [Finset.coe_image,←MonoidHom.map_closure,hgen]
  exact Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective H)
 have hinf:(Subgroup.closure (S.image q:Set (A ⧸ H)):Set (A ⧸ H)).Infinite:=by
  rw [hqgen,Subgroup.coe_top]
  exact Set.infinite_univ
 rw [Finset.image_pow]
 exact Finset.add_one_le_card_pow hq1 hinf n
lemma zLd (S:Finset A) (h1:(1:A)∈S)
  (hgen:Subgroup.closure (S:Set A)=⊤)
  (H:Subgroup A) [H.Normal] [Infinite (A ⧸ H)]
  (T:Finset H) (L:ℕ) (hT:T.image H.subtype ⊆ S^L) (n:ℕ) :
  (T^n).card*(n+1) ≤ (S^((L+1)*n)).card:=by
 have hTin:(T^n).image H.subtype ⊆ (S^(L*n)).filter (fun a=>a∈H):=by
  intro a ha
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ha
  refine Finset.mem_filter.mpr ⟨?_,b.property⟩
  have he:(b:A)∈(T.image H.subtype)^n:=by
   rw [←Finset.image_pow]
   exact Finset.mem_image.mpr ⟨b,hb,rfl⟩
  rw [pow_mul]
  exact Finset.pow_subset_pow_left hT he
 calc
  _=(n+1)*((T^n).image H.subtype).card:=by
   rw [Finset.card_image_of_injective _ H.subtype_injective,Nat.mul_comm]
  _ ≤ ((S^n).image (QuotientGroup.mk' H)).card *
    ((S^(L*n)).filter (fun a=>a∈H)).card:=
   Nat.mul_le_mul (zPj S h1 hgen H n) (Finset.card_le_card hTin)
  _ ≤ (S^(n+L*n)).card:=Finset.card_pow_quotient_mul_pow_inter_subgroup_le
  _=(S^((L+1)*n)).card:=by congr 2; ring
theorem zLp (S:Finset A) (h1:(1:A)∈S)
  (hgen:Subgroup.closure (S:Set A)=⊤)
  (H:Subgroup A) [H.Normal] [Infinite (A ⧸ H)]
  (T:Finset H) (L:ℕ) (hT:T.image H.subtype ⊆ S^L)
  (d:ℕ) (hg:zH S (d+1)):zH T d:=by
 obtain ⟨C,hC⟩:=hg
 refine ⟨C*(2*(L+1))^(d+1),?_⟩
 intro R
 obtain ⟨r,hr,hbound⟩:=hC ((L+1)*max R 1)
 let n:=r/(L+1)
 have hL:0<L+1:=by omega
 have hnr:(L+1)*n≤r:=by
  simpa only [n,Nat.mul_comm] using Nat.div_mul_le_self r (L+1)
 have hn:max R 1≤n:=(Nat.le_div_iff_mul_le hL).mpr (by simpa [Nat.mul_comm] using hr)
 have hn1:1≤n:=(le_max_right R 1).trans hn
 have hrn:r≤(2*(L+1))*n:=by
  have hlt:=Nat.lt_mul_div_succ r hL
  change r<(L+1)*(n+1) at hlt
  have hh:(L+1)*(n+1)≤(2*(L+1))*n:=by nlinarith
  exact hlt.le.trans hh
 refine ⟨n,(le_max_left R 1).trans hn,?_⟩
 have hb:(T^n).card*n ≤ (C*(2*(L+1))^(d+1)*n^d)*n:=by
  calc
   _ ≤ (T^n).card*(n+1):=Nat.mul_le_mul_left _ (Nat.le_succ n)
   _ ≤ (S^((L+1)*n)).card:=zLd S h1 hgen H T L hT n
   _ ≤ (S^r).card:=Finset.card_le_card (Finset.pow_subset_pow_right h1 hnr)
   _ ≤ C*r^(d+1):=hbound
   _ ≤ C*((2*(L+1))*n)^(d+1):=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn (d+1))
   _=(C*(2*(L+1))^(d+1)*n^d)*n:=by rw [mul_pow,pow_succ n]; ac_rfl
 exact Nat.le_of_mul_le_mul_right hb (by omega:0<n)
theorem zB.zKz {d:ℕ}
  (h:zB A (d+1)) (H:Subgroup A) [H.Normal]
  [Infinite (A ⧸ H)] [Group.FG H]:zB H d:=by
 obtain ⟨S,h1,hs,hgen,hg⟩:=(zZ (d+1)).mp h
 obtain ⟨T,hT1,hTs,hTgen⟩:=qP (A:=H)
 obtain ⟨L,hL⟩:=vV S h1 hs hgen (T.image H.subtype)
 exact (zZ d).mpr ⟨T,hT1,hTs,hTgen,
  zLp S h1 hgen H T L hL d hg⟩
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Matrix
namespace CriticalPercolation.SparseGrowth
variable {A:Type*} [Group A] [DecidableEq A]
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
def uC (w:ι → ℂ):Multiplicative (ι → ℤ) →* Multiplicative ℂ where
 toFun x:=Multiplicative.ofAdd (w ⬝ᵥ fun i=>((Multiplicative.toAdd x i:ℤ):ℂ))
 map_one':=by change Multiplicative.ofAdd _=Multiplicative.ofAdd 0; congr 1; simp
 map_mul' x y:=by
  change Multiplicative.ofAdd (w ⬝ᵥ fun i=>(((Multiplicative.toAdd x i +
   Multiplicative.toAdd y i):ℤ):ℂ))=Multiplicative.ofAdd (_+_)
  congr 1
  simp [dotProduct,Finset.sum_add_distrib,mul_add]
omit [DecidableEq ι] in
lemma zLf (w:ι → ℂ) (M:Matrix ι ι ℤ) (v:ι → ℤ) :
  Multiplicative.toAdd (uC w (Multiplicative.ofAdd (M.mulVec v))) =
   (Matrix.vecMul w (M.map (Int.castRingHom ℂ))) ⬝ᵥ (fun i=>(v i:ℂ)):=by
 change (w ⬝ᵥ fun i=>((M.mulVec v i:ℤ):ℂ))=_
 have he:(fun i=>((M.mulVec v i:ℤ):ℂ)) =
   (M.map (Int.castRingHom ℂ)).mulVec (fun i=>(v i:ℂ)):=by
  funext i
  exact (Int.castRingHom ℂ).map_mulVec M v i
 rw [he,Matrix.dotProduct_mulVec]
lemma zLc (w:ι → ℂ) (i:ι) :
  Multiplicative.toAdd (uC w (Multiplicative.ofAdd (Pi.single i 1)))=w i:=by
 change (w ⬝ᵥ fun j=>(((Pi.single i (1:ℤ):ι → ℤ) j:ℤ):ℂ))=w i
 have he:(fun j=>(((Pi.single i (1:ℤ):ι → ℤ) j:ℤ):ℂ))=Pi.single i (1:ℂ):=by
  funext j
  by_cases h:i=j
  ·subst j; simp
  ·simp [Ne.symm h]
 rw [he,dotProduct_single,mul_one]
theorem zB.zBv {d:ℕ}
  (hg:zB A d) (H:Subgroup A) [H.Normal] (a:A)
  (p:H →* Multiplicative (ι → ℤ)) (hp:Surjective p)
  (M:Matrix ι ι ℤ)
  (hM:∀ x:H,Multiplicative.toAdd (p ((MulAut.conjNormal a) x)) =
   M.mulVec (Multiplicative.toAdd (p x))) :
  ∀ z∈(M.map (Int.castRingHom ℂ)).charpoly.roots,‖z‖≤1:=by
 intro z hz
 let C:=M.map (Int.castRingHom ℂ)
 have hroot:(C.transpose.mulVecLin.charpoly).IsRoot z:=by
  rw [Matrix.charpoly_mulVecLin,Matrix.charpoly_transpose]
  exact (Polynomial.mem_roots (Matrix.charpoly_monic C).ne_zero).mp hz
 have heig:=(Module.End.hasEigenvalue_iff_isRoot_charpoly C.transpose.mulVecLin z).mpr hroot
 obtain ⟨w,hw⟩:=heig.exists_hasUnifEigenvector
 have hweq:Matrix.vecMul w C=z•w:=by
  simpa only [Matrix.mulVecLin_apply,Matrix.mulVec_transpose] using hw.apply_eq_smul
 have hwn:=hw.2
 have hex:∃ i,w i ≠ 0:=by
  by_contra! h
  exact hwn (funext h)
 obtain ⟨i,hi⟩:=hex
 obtain ⟨b,hb⟩:=hp (Multiplicative.ofAdd (Pi.single i 1))
 let φ:=(uC w).comp p
 have hφ:∀ x:H,Multiplicative.toAdd (φ ((MulAut.conjNormal a) x)) =
   z*Multiplicative.toAdd (φ x):=by
  intro x
  change Multiplicative.toAdd (uC w (p ((MulAut.conjNormal a) x))) =
   z*Multiplicative.toAdd (uC w (p x))
  have hpx:p ((MulAut.conjNormal a) x) =
   Multiplicative.ofAdd (M.mulVec (Multiplicative.toAdd (p x))):=by
   exact congrArg Multiplicative.ofAdd (hM x)
  rw [hpx,zLf]
  change (Matrix.vecMul w C) ⬝ᵥ (fun i=>((Multiplicative.toAdd (p x) i:ℤ):ℂ))=_
  rw [hweq,smul_dotProduct]
  rfl
 have hφb:Multiplicative.toAdd (φ b) ≠ 0:=by
  change Multiplicative.toAdd (uC w (p b)) ≠ 0
  rw [hb,zLc]
  exact hi
 exact hg.zEb H a φ z hφ b hφb
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Matrix
namespace CriticalPercolation.SparseGrowth
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
lemma zEt (M:Matrix ι ι ℤ)
  (hroots:∀ z∈(M.map (Int.castRingHom ℂ)).charpoly.roots,‖z‖≤1) :
  (M.charpoly.map (Int.castRingHom ℂ)).mahlerMeasure=1:=by
 rw [←Matrix.charpoly_map,Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
  (Matrix.charpoly_monic _).leadingCoeff,norm_one,one_mul]
 apply Multiset.prod_eq_one
 intro x hx
 obtain ⟨z,hz,rfl⟩:=Multiset.mem_map.mp hx
 exact max_eq_left (hroots z hz)
lemma zFf (M:Matrix ι ι ℤ)
  (hroots:∀ z∈(M.map (Int.castRingHom ℂ)).charpoly.roots,‖z‖≤1)
  (z:ℂ) (hz:z∈(M.map (Int.castRingHom ℂ)).charpoly.roots) (hz0:z≠0) :
  ∃ m:ℕ,0 < m∧z^m=1:=by
 apply Polynomial.pow_eq_one_of_mahlerMeasure_eq_one
  (zEt M hroots) hz0
 have he:Int.castRingHom ℂ=algebraMap ℤ ℂ:=by ext; simp
 simpa only [Polynomial.aroots_def,Matrix.charpoly_map,he] using hz
theorem zDi [Nonempty ι] (M:Matrix ι ι ℤ)
  (hunit:IsUnit M)
  (hroots:∀ z∈(M.map (Int.castRingHom ℂ)).charpoly.roots,‖z‖≤1) :
  ∃ m:ℕ,0 < m∧∃ v:ι → ℤ,v≠0∧(M^m).mulVec v=v:=by
 let C:=M.map (Int.castRingHom ℂ)
 have hcunit:IsUnit C:=hunit.map (Int.castRingHom ℂ).mapMatrix
 have hdeg:C.charpoly.degree ≠ 0:=by
  apply ne_of_gt
  apply Polynomial.natDegree_pos_iff_degree_pos.mp
  rw [Matrix.charpoly_natDegree_eq_dim]
  exact Fintype.card_pos
 obtain ⟨z,hz⟩:=IsAlgClosed.exists_root C.charpoly hdeg
 have heig:Module.End.HasEigenvalue C.mulVecLin z:=by
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
  rwa [Matrix.charpoly_mulVecLin]
 have hz0:z≠0:=by
  intro hz0
  obtain ⟨w,hw⟩:=heig.exists_hasEigenvector
  apply hw.2
  apply Matrix.mulVec_injective_iff_isUnit.mpr hcunit
  have he:=hw.apply_eq_smul
  simpa [hz0] using he
 have hzmem:=(Polynomial.mem_roots (Matrix.charpoly_monic C).ne_zero).mpr hz
 obtain ⟨m,hm,hmz⟩:=zFf M hroots z hzmem hz0
 have heigpow:=heig.pow m
 rw [hmz]at heigpow
 have hroot:(C^m).charpoly.IsRoot 1:=by
  have he:(C^m).mulVecLin=C.mulVecLin^m:=Matrix.toLin'_pow C m
  rw [←Matrix.charpoly_mulVecLin,he]
  exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp heigpow
 have hrootZ:(M^m).charpoly.IsRoot 1:=by
  apply Polynomial.IsRoot.of_map (f:=Int.castRingHom ℂ) ?_ (Int.castRingHom ℂ).injective_int
  simpa only [map_one,←Matrix.charpoly_map,Matrix.map_pow] using hroot
 have heigZ:Module.End.HasEigenvalue (M^m).mulVecLin 1:=by
  apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
  rwa [Matrix.charpoly_mulVecLin]
 obtain ⟨v,hv⟩:=heigZ.exists_hasEigenvector
 refine ⟨m,hm,v,hv.2,?_⟩
 simpa only [Matrix.mulVecLin_apply,one_smul] using hv.apply_eq_smul
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise IsMulCommutative commutatorElement
namespace CriticalPercolation.SparseGrowth
variable {A B:Type*} [Group A] [Group B] [DecidableEq A]
omit [DecidableEq A] in
lemma zEw (S:Set A) (hgen:Subgroup.closure S=⊤)
  (hcomm:∀ x∈S,∀ y∈S,x*y=y*x):IsMulCommutative A:=by
 have hc:=Subgroup.isMulCommutative_closure
  (fun left hleft right hright=>hcomm left hleft right hright)
 rw [hgen]at hc
 let _:=hc
 exact ⟨⟨fun x y=>congrArg Subtype.val
  (mul_comm' (⟨x,Subgroup.mem_top x⟩:(⊤:Subgroup A))
   (⟨y,Subgroup.mem_top y⟩:(⊤:Subgroup A)))⟩⟩
lemma zAq (S:Finset A)
  (hgen:Subgroup.closure (S:Set A)=⊤) :
  commutator A=Subgroup.normalClosure
   (((S.product S).image (fun p:A×A=>⁅p.1,p.2⁆)):Set A):=by
 let F:=(S.product S).image (fun p:A×A=>⁅p.1,p.2⁆)
 let N:=Subgroup.normalClosure (F:Set A)
 change commutator A=N
 apply le_antisymm
 ·apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mp
  let q:=QuotientGroup.mk' N
  apply zEw (q '' (S:Set A))
  ·rw [←MonoidHom.map_closure,hgen,←MonoidHom.range_eq_map]
   exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)
  ·rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
   apply commutatorElement_eq_one_iff_mul_comm.mp
   rw [←map_commutatorElement]
   apply (QuotientGroup.eq_one_iff ⁅x,y⁆).mpr
   apply Subgroup.subset_normalClosure
   exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩,rfl⟩
 ·apply Subgroup.normalClosure_le_normal
  intro x hx
  obtain ⟨⟨u,v⟩,huv,rfl⟩:=Finset.mem_image.mp hx
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)
theorem zB.zPc {d:ℕ} (h:zB A d) :
  (commutator A).FG:=by
 obtain ⟨S,h1,hsym,hgen,hg⟩:=(zZ d).mp h
 rw [zAq S hgen]
 exact jU S _ h1 hsym hgen d hg
omit [DecidableEq A] in
lemma zAv [Group.FG A]
  (ht:IsMulTorsion A) [Finite (commutator A)]:Finite A:=by
 let N:=commutator A
 let _:IsMulCommutative (A ⧸ N):=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
 let _:Finite (A ⧸ N):=CommGroup.finite_of_fg_isMulTorsion _
  (IsMulTorsion.of_surjective (QuotientGroup.mk'_surjective N) ht)
 exact Finite.of_subgroup_quotient N
omit [DecidableEq A] in
lemma qB (n:ℕ) :
  (derivedSeries (commutator A) n).map (commutator A).subtype =
   derivedSeries A (n+1):=by
 induction n with
 | zero=>
  change (⊤:Subgroup (commutator A)).map (commutator A).subtype=commutator A
  rw [←MonoidHom.range_eq_map,Subgroup.range_subtype]
 | succ n ih=>
  change (⁅derivedSeries (commutator A) n,derivedSeries (commutator A) n⁆).map _=_
  rw [Subgroup.map_commutator,ih]
  rfl
theorem zAt (n:ℕ) :
  ∀ (A:Type*) [Group A] [DecidableEq A],∀ d:ℕ,
   zB A d → IsMulTorsion A → derivedSeries A n=⊥ → Finite A:=by
 induction n with
 | zero=>
  intro A _ _ d hg ht hz
  have hsub:Subsingleton A:=by
   constructor
   intro x y
   have hx:x=1:=by
    have hm:x∈derivedSeries A 0:=Subgroup.mem_top x
    simpa only [hz,Subgroup.mem_bot] using hm
   have hy:y=1:=by
    have hm:y∈derivedSeries A 0:=Subgroup.mem_top y
    simpa only [hz,Subgroup.mem_bot] using hm
   exact hx.trans hy.symm
  exact Finite.of_subsingleton
 | succ n ih=>
  intro A _ _ d hg ht hz
  let _:=hg.fg
  let H:=commutator A
  let _:Group.FG H:=(Group.fg_iff_subgroup_fg H).mpr hg.zPc
  have hH:zB H d:=hg.of_injective H.subtype Subtype.val_injective
  have htH:=ht.subgroup H
  have hzH:derivedSeries H n=⊥:=by
   apply Subgroup.map_injective (f:=H.subtype) Subtype.val_injective
   rw [Subgroup.map_bot,qB,hz]
  let _:Finite H:=ih H d hH htH hzH
  exact zAv ht
omit [DecidableEq A] in
theorem qY {d:ℕ} (hg:zB A d)
  (ht:IsMulTorsion A) [Group.IsSolvable A]:Finite A:=by
 classical
 obtain ⟨n,hn⟩:=Group.IsSolvable.solvable (G:=A)
 exact zAt n A d hg ht hn
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Matrix IsMulCommutative
namespace CriticalPercolation.SparseGrowth
variable {B:Type*} [CommGroup B]
lemma zEv (f:B ≃* B) (x:B)
  (hx:¬IsOfFinOrder x) (hfix:f x*x⁻¹∈CommGroup.torsion B) :
  ∃ y:B,¬IsOfFinOrder y∧f y=y:=by
 obtain ⟨k,hk,he⟩:=(CommGroup.mem_torsion _).mp hfix |>.exists_pow_eq_one
 refine ⟨x^k,fun hy=>hx (hy.of_pow (Nat.ne_of_gt hk)),?_⟩
 rw [map_pow]
 rw [mul_pow,inv_pow,mul_inv_eq_one]at he
 exact he
lemma jV [Group.FG B] [Infinite B] :
  Nontrivial (B ⧸ CommGroup.torsion B):=by
 by_contra h
 have hs:Subsingleton (B ⧸ CommGroup.torsion B):=not_nontrivial_iff_subsingleton.mp h
 have ht:IsMulTorsion B:=by
  intro x
  exact (QuotientGroup.eq_one_iff (N:=CommGroup.torsion B) x).mp (Subsingleton.elim _ _)
 let _:=CommGroup.finite_of_fg_isMulTorsion B ht
 exact not_finite B
variable {A:Type*} [Group A] [DecidableEq A]
theorem zB.zCv {d:ℕ}
    (hg:zB A d) (H:Subgroup A) [H.Normal]
    [IsMulCommutative H] [Group.FG H] [Infinite H] (a:A) :
    ∃ m:ℕ,0 < m∧∃ x:H,¬IsOfFinOrder x∧(MulAut.conjNormal (a^m)) x=x:=by
  let T:=CommGroup.torsion H
  let Q:=H ⧸ T
  let _:Nontrivial Q:=jV
  let V:=Additive Q
  let _:Module.Finite ℤ V:=Module.Finite.iff_addGroup_fg.mpr inferInstance
  let _:Module.Free ℤ V:=Module.free_of_finite_type_torsion_free'
  let ι:=Module.Free.ChooseBasisIndex ℤ V
  let b:=Module.Free.chooseBasis ℤ V
  let _:Fintype ι:=Module.Free.ChooseBasisIndex.fintype ℤ V
  let _:Nonempty ι:=b.index_nonempty
  let e:=b.equivFun
  let c:Q ≃* Multiplicative (ι → ℤ):=
    { toFun:=fun q=>Multiplicative.ofAdd (e (Additive.ofMul q))
      invFun:=fun v=>Additive.toMul (e.symm (Multiplicative.toAdd v))
      left_inv:=by intro q; exact congrArg Additive.toMul (e.symm_apply_apply _)
      right_inv:=by intro v; exact congrArg Multiplicative.ofAdd (e.apply_symm_apply _)
      map_mul':=by intro x y; exact congrArg Multiplicative.ofAdd (e.map_add _ _) }
  let f:=MulAut.conjNormal a (H:=H)
  let fQ:=QuotientGroup.congr T T f f.map_torsion
  let fV:V ≃ₗ[ℤ] V:=fQ.toAdditive.toIntLinearEquiv
  let M:=LinearMap.toMatrix b b fV.toLinearMap
  have hfunit:IsUnit fV.toLinearMap:=by
    refine ⟨⟨fV.toLinearMap,fV.symm.toLinearMap,?_,?_⟩,rfl⟩ <;> ext x <;> simp
  have hMunit:IsUnit M:=hfunit.map (LinearMap.toMatrixAlgEquiv b)
  let p:=c.toMonoidHom.comp (QuotientGroup.mk' T)
  have hp:Surjective p:=c.surjective.comp (QuotientGroup.mk'_surjective T)
  have hM:∀ x:H,Multiplicative.toAdd (p (f x))=M.mulVec (Multiplicative.toAdd (p x)):=by
    intro x
    change e (Additive.ofMul ((QuotientGroup.mk' T) (f x))) =
      M.mulVec (e (Additive.ofMul ((QuotientGroup.mk' T) x)))
    have he:=(LinearMap.toMatrix_mulVec_repr b b fV.toLinearMap
      (Additive.ofMul ((QuotientGroup.mk' T) x))).symm
    simpa [←Module.Basis.equivFun_apply,fV,fQ,e,M,MulEquiv.toAdditive] using he
  have hroots:=hg.zBv H a p hp M hM
  obtain ⟨m,hm,v,hv,hMv⟩:=zDi M hMunit hroots
  let q:=c.symm (Multiplicative.ofAdd v)
  obtain ⟨x,hxq⟩:=QuotientGroup.mk'_surjective T q
  have hqne:q≠1:=by
    intro h
    apply hv
    have hh:=congrArg c h
    simpa [q] using hh
  have hx:¬IsOfFinOrder x:=by
    intro hx
    have hqfin:IsOfFinOrder q:=hxq ▸ (QuotientGroup.mk' T).isOfFinOrder hx
    exact isMulTorsionFree_iff_not_isOfFinOrder.mp (inferInstance:IsMulTorsionFree Q) hqne hqfin
  have hMp (n:ℕ) (y:H) :
      Multiplicative.toAdd (p ((MulAut.conjNormal (a^n)) y))=
        (M^n).mulVec (Multiplicative.toAdd (p y)):=by
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [pow_succ',map_mul,MulAut.mul_apply,hM,ih,Matrix.mulVec_mulVec,←pow_succ']
  have hpx:Multiplicative.toAdd (p x)=v:=by
    change Multiplicative.toAdd (c ((QuotientGroup.mk' T) x))=v
    rw [hxq]
    exact congrArg Multiplicative.toAdd (c.apply_symm_apply _)
  have hT:(MulAut.conjNormal (a^m)) x*x⁻¹∈T:=by
    apply (QuotientGroup.eq_one_iff _).mp
    change (QuotientGroup.mk' T) (_*_)=1
    rw [map_mul,map_inv,mul_inv_eq_one]
    apply c.injective
    apply Multiplicative.toAdd.injective
    change Multiplicative.toAdd (p ((MulAut.conjNormal (a^m)) x))=
      Multiplicative.toAdd (p x)
    rw [hMp,hpx,hMv]
  obtain ⟨y,hy,hyfix⟩:=zEv (MulAut.conjNormal (a^m)) x hx hT
  exact ⟨m,hm,y,hy,hyfix⟩
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical commutatorElement
namespace CriticalPercolation
variable {G:Type*} [Group G]
private lemma kB {z:G} (hz:z∈Subgroup.center G) (a:G) :
  a*z*a⁻¹=z:=by
 rw [Subgroup.mem_center_iff.mp hz a,mul_assoc,mul_inv_cancel,mul_one]
private lemma zNc {a b:G} (h:⁅a,b⁆∈Subgroup.center G) :
  ⁅a⁻¹,b⁆=⁅a,b⁆⁻¹:=by
 rw [commutatorElement_inv_left,←commutatorElement_inv]
 simpa using kB ((Subgroup.center G).inv_mem h) a⁻¹
private lemma zMf {a b:G} (h:⁅a,b⁆∈Subgroup.center G) :
  ⁅a,b⁻¹⁆=⁅a,b⁆⁻¹:=by
 rw [commutatorElement_inv_right,←commutatorElement_inv]
 simpa using kB ((Subgroup.center G).inv_mem h) b⁻¹
theorem zGp (S T:Set G)
  (hc:⁅Subgroup.closure S,Subgroup.closure T⁆≤Subgroup.center G) :
  ⁅Subgroup.closure S,Subgroup.closure T⁆=
   Subgroup.closure (Set.image2 (fun a b:G=>⁅a,b⁆) S T):=by
 let K:=Subgroup.closure (Set.image2 (fun a b:G=>⁅a,b⁆) S T)
 have hz {a b:G} (ha:a∈Subgroup.closure S) (hb:b∈Subgroup.closure T) :
   ⁅a,b⁆∈Subgroup.center G:=hc (Subgroup.commutator_mem_commutator ha hb)
 apply le_antisymm
 ·apply Subgroup.commutator_le.mpr
  intro a ha
  induction ha using Subgroup.closure_induction with
  | mem a ha=>
   intro b hb
   induction hb using Subgroup.closure_induction with
   | mem b hb=>exact Subgroup.subset_closure (Set.mem_image2.mpr ⟨a,ha,b,hb,rfl⟩)
   | one=>simp
   | mul b c hb hc' ihb ihc=>
    rw [commutatorElement_mul_right_eq_mul_conj]
    have he:⁅a,b⁆*b*⁅a,c⁆*b⁻¹=⁅a,b⁆*(b*⁅a,c⁆*b⁻¹):=by group
    rw [he,kB (hz (Subgroup.subset_closure ha) hc') b]
    exact K.mul_mem ihb ihc
   | inv b hb ih=>
    rw [zMf (hz (Subgroup.subset_closure ha) hb)]
    exact K.inv_mem ih
  | one=>intro b _; simp
  | mul a c ha hc' iha ihc=>
   intro b hb
   rw [commutatorElement_mul_left_eq_conj_mul,
    kB (hz hc' hb) a]
   exact K.mul_mem (ihc b hb) (iha b hb)
  | inv a ha ih=>
   intro b hb
   rw [zNc (hz ha hb)]
   exact K.inv_mem (ih b hb)
 ·apply (Subgroup.closure_le _).mpr
  rintro z ⟨a,ha,b,hb,rfl⟩
  exact Subgroup.commutator_mem_commutator (Subgroup.subset_closure ha)
   (Subgroup.subset_closure hb)
theorem zNi (H J:Subgroup G) (hH:H.FG) (hJ:J.FG)
  (hc:⁅H,J⁆≤Subgroup.center G):⁅H,J⁆.FG:=by
 obtain ⟨S,hS,hfinS⟩:=Subgroup.fg_iff H |>.mp hH
 obtain ⟨T,hT,hfinT⟩:=Subgroup.fg_iff J |>.mp hJ
 apply (Subgroup.fg_iff _).mpr
 refine ⟨Set.image2 (fun a b:G=>⁅a,b⁆) S T,?_,hfinS.image2 _ hfinT⟩
 rw [←zGp S T (by rwa [hS,hT]),hS,hT]
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical commutatorElement
namespace CriticalPercolation
variable {G Q:Type*} [Group G] [Group Q]
lemma zBz [Group.FG Q] {H:Type*} [Group H]
  (f:H →* Q) (hf:Surjective f) :
  ∃ S:Set H,S.Finite∧(Subgroup.closure S).map f=⊤:=by
 obtain ⟨T,hT,hfin⟩:=Group.fg_iff.mp (inferInstance:Group.FG Q)
 choose s hs using hf
 refine ⟨s '' T,hfin.image s,?_⟩
 rw [MonoidHom.map_closure,Set.image_image]
 have he:(fun x=>f (s x))=id:=funext hs
 rw [he,Set.image_id,hT]
theorem jQ [Group.FG G] [Group.FG Q]
  (H:Subgroup G) (f:H →* Q) (hf:Surjective f)
  (hker:f.ker.map H.subtype≤Subgroup.center G)
  (hcentral:⁅(⊤:Subgroup G),H⁆≤Subgroup.center G) :
  ⁅(⊤:Subgroup G),H⁆.FG:=by
 obtain ⟨S,hS,himage⟩:=zBz f hf
 let L:=Subgroup.closure S
 let M:=L.map H.subtype
 have hM:M.FG:=by
  apply (Subgroup.fg_iff M).mpr
  refine ⟨H.subtype '' S,?_,hS.image H.subtype⟩
  exact (MonoidHom.map_closure H.subtype S).symm
 have hMH:M≤H:=by
  rintro x ⟨y,_,rfl⟩
  exact y.property
 suffices he:⁅(⊤:Subgroup G),H⁆=⁅(⊤:Subgroup G),M⁆ by
  rw [he]
  exact zNi ⊤ M (Group.fg_def.mp inferInstance) hM
   ((Subgroup.commutator_mono le_rfl hMH).trans hcentral)
 apply le_antisymm
 ·apply Subgroup.commutator_le.mpr
  intro g _ h hh
  have him:f ⟨h,hh⟩∈L.map f:=by rw [himage]; trivial
  obtain ⟨l,hl,he⟩:=him
  let z:H:=l⁻¹*⟨h,hh⟩
  have hzker:z∈f.ker:=by
   change f (l⁻¹*⟨h,hh⟩)=1
   rw [map_mul,map_inv,he,inv_mul_cancel]
  have hz:(z:G)∈Subgroup.center G:=hker ⟨z,hzker,rfl⟩
  have hgz:⁅g,(z:G)⁆=1:=
   commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hz g)
  have hdecomp:h=(l:G)*(z:G):=by simp [z]
  rw [hdecomp,commutatorElement_mul_right_eq_mul_conj,hgz]
  simpa using (Subgroup.commutator_mem_commutator (H₁:=(⊤:Subgroup G))
   (H₂:=M) (by trivial) (show (l:G)∈M from ⟨l,hl,rfl⟩):⁅g,(l:G)⁆∈⁅⊤,M⁆)
 ·exact Subgroup.commutator_mono le_rfl hMH
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise IsMulCommutative
namespace CriticalPercolation.SparseGrowth
variable {A B:Type*} [Group A] [Group B] [DecidableEq A] [DecidableEq B]
lemma zB.of_surjective {d:ℕ} (hg:zB A d)
  (f:A →* B) (hf:Surjective f):zB B d:=by
 obtain ⟨S,h1,hs,hgen,C,hC⟩:=(zZ d).mp hg
 apply (zZ d).mpr
 refine ⟨S.image f,Finset.mem_image.mpr ⟨1,h1,map_one f⟩,?_,?_,C,?_⟩
 ·rw [←Finset.image_inv,hs]
 ·rw [Finset.coe_image,←MonoidHom.map_closure,hgen]
  exact Subgroup.map_top_of_surjective f hf
 ·intro R
  obtain ⟨n,hn,hb⟩:=hC R
  refine ⟨n,hn,le_trans ?_ hb⟩
  rw [←Finset.image_pow]
  exact Finset.card_image_le
omit [DecidableEq A] [DecidableEq B] in
def kH (A:Type*) [Group A] (k:ℕ):Subgroup A:=
 Subgroup.closure (Set.range (fun x:A=>x^k))
omit [DecidableEq A] [DecidableEq B] in
instance zSg (k:ℕ):(kH A k).Characteristic:=by
 apply Subgroup.characteristic_iff_map_le.mpr
 intro f
 rw [kH,MonoidHom.map_closure]
 apply Subgroup.closure_mono
 rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
 exact ⟨f x,map_pow f x k |>.symm⟩
omit [DecidableEq A] [DecidableEq B] in
lemma zGc (L:Subgroup A) [L.Normal] [L.FiniteIndex] :
  kH A (Nat.card (A ⧸ L)) ≤ L:=by
 apply (Subgroup.closure_le L).mpr
 rintro _ ⟨x,rfl⟩
 apply (QuotientGroup.eq_one_iff _).mp
 change (QuotientGroup.mk' L) (x^_)=1
 rw [map_pow]
 let _:=Fintype.ofFinite (A ⧸ L)
 simpa only [Nat.card_eq_fintype_card] using
  (pow_card_eq_one (x:=(QuotientGroup.mk' L) x))
omit [DecidableEq B] in
omit [DecidableEq A] [DecidableEq B] in
lemma zAz (N:Subgroup A) [N.Normal]
  (P:Subgroup N) [P.Characteristic]:(P.map N.subtype).Normal:=by
 constructor
 rintro _ ⟨x,hx,rfl⟩ a
 refine ⟨(MulAut.conjNormal a) x,?_,rfl⟩
 exact Subgroup.characteristic_iff_le_comap.mp inferInstance (MulAut.conjNormal a) hx
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical
namespace CriticalPercolation
theorem zMu {G Q:Type*} [Group G] [Group Q] [Group.FG Q]
  (f:G →* Q) (hf:Surjective f) [Group.FG f.ker]:Group.FG G:=by
 obtain ⟨S,hS,himage⟩:=zBz f hf
 obtain ⟨T,hT,hfinT⟩:=Group.fg_iff.mp (inferInstance:Group.FG f.ker)
 let U:=S ∪ f.ker.subtype '' T
 let L:=Subgroup.closure U
 have hSle:Subgroup.closure S≤L:=Subgroup.closure_mono Set.subset_union_left
 have hker:f.ker≤L:=by
  have he:(Subgroup.closure T).map f.ker.subtype=f.ker:=by
   rw [hT,←MonoidHom.range_eq_map,Subgroup.subtype_range]
  rw [←he,MonoidHom.map_closure]
  exact Subgroup.closure_mono Set.subset_union_right
 have htop:L=⊤:=by
  apply top_unique
  intro g _
  have hg:f g∈(Subgroup.closure S).map f:=by rw [himage]; trivial
  obtain ⟨a,ha,he⟩:=hg
  have hz:a⁻¹*g∈f.ker:=by
   change f (a⁻¹*g)=1
   rw [map_mul,map_inv,he,inv_mul_cancel]
  simpa using L.mul_mem (hSle ha) (hker hz)
 exact Group.fg_iff.mpr ⟨U,htop,hS.union (hfinT.image _)⟩
theorem zPk {A:Type*} [CommGroup A] [Group.FG A]
  (H:Subgroup A):Group.FG H:=by
 let K:=H.toAddSubgroup.toIntSubmodule
 let _:Module.Finite ℤ (Additive A):=Module.Finite.iff_addGroup_fg.mpr inferInstance
 let _:AddGroup.FG K:=Module.Finite.iff_addGroup_fg.mp inferInstance
 let e:Multiplicative K ≃* H:={
  toFun:=fun a=>⟨a.toAdd.val.toMul,a.toAdd.property⟩
  invFun:=fun h=>Multiplicative.ofAdd ⟨Additive.ofMul h.val,h.property⟩
  left_inv:=by intro a; rfl
  right_inv:=by intro h; rfl
  map_mul':=by intros; rfl }
 exact Group.fg_of_surjective (f:=e.toMonoidHom) e.surjective
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical
namespace CriticalPercolation.SparseGrowth
variable {A:Type*} [Group A]
lemma zDp (f:A →* Multiplicative ℤ)
  [Finite f.ker] (a:A) (ha:f a=Multiplicative.ofAdd 1)
  (H:Subgroup A) (m:ℕ) (hm:0 < m) (haH:a^m∈H):H.FiniteIndex:=by
 let F:f.ker × Fin m → A ⧸ H:=fun p=>QuotientGroup.mk (p.1.val*a^p.2.val)
 have hF:Surjective F:=by
  intro q
  obtain ⟨x,rfl⟩:=QuotientGroup.mk_surjective q
  let n:ℤ:=(f x).toAdd
  let k:A:=x*a^(-n)
  have hk:k∈f.ker:=by
   change f k=1
   apply Multiplicative.toAdd.injective
   simp [k,map_zpow,ha,n]
  let r:Fin m:=⟨(n % (m:ℤ)).toNat,by
   have hr0:=Int.emod_nonneg n (by omega:(m:ℤ)≠0)
   have hr:=Int.emod_lt_of_pos n (by omega:0<(m:ℤ))
   omega⟩
  refine ⟨(⟨k,hk⟩,r),?_⟩
  apply QuotientGroup.eq.mpr
  change (k*a^r.val)⁻¹*x∈H
  have hr:(r.val:ℤ)=n%(m:ℤ):=Int.toNat_of_nonneg
   (Int.emod_nonneg n (by omega:(m:ℤ)≠0))
  have he:(k*a^r.val)⁻¹*x=(a^m)^(n/(m:ℤ)):=by
   calc
    (k*a^r.val)⁻¹*x=a^(-(r.val:ℤ))*a^n:=by simp only [k,mul_inv_rev,zpow_neg,←zpow_natCast]; group
    _=a^((m:ℤ)*(n/(m:ℤ))):=by
     rw [←zpow_add,hr]
     congr 1
     have hh:=Int.emod_add_mul_ediv n (m:ℤ)
     omega
    _=(a^m)^(n/(m:ℤ)):=by rw [zpow_mul,zpow_natCast]
  rw [he]
  exact H.zpow_mem haH _
 let _:Finite (A ⧸ H):=Finite.of_surjective F hF
 exact Subgroup.finiteIndex_of_finite_quotient
lemma zQb (f:A →* Multiplicative ℤ) (L:Subgroup A) [L.Normal]
  (hL:L ≤ f.ker) [(L.subgroupOf f.ker).FiniteIndex] :
  Finite (QuotientGroup.lift L f hL).ker:=by
 let q:=QuotientGroup.mk' L
 let p:=q.comp f.ker.subtype
 have hpker:p.ker=L.subgroupOf f.ker:=by
  ext x
  exact QuotientGroup.eq_one_iff (N:=L) x.val
 let _:p.ker.FiniteIndex:=hpker.symm ▸ (inferInstance:(L.subgroupOf f.ker).FiniteIndex)
 let _:Finite p.range:=Finite.of_equiv (f.ker ⧸ p.ker)
  (QuotientGroup.quotientKerEquivRange p).toEquiv
 have he:p.range=(QuotientGroup.lift L f hL).ker:=by
  ext x
  constructor
  ·rintro ⟨y,rfl⟩
   exact y.property
  ·intro hx
   obtain ⟨y,rfl⟩:=QuotientGroup.mk'_surjective L x
   exact ⟨⟨y,hx⟩,rfl⟩
 exact he ▸ (inferInstance:Finite p.range)
lemma zBb (f:A →* Multiplicative ℤ)
  (L:Subgroup A) [L.Normal] (hL:L ≤ f.ker) [(L.subgroupOf f.ker).FiniteIndex]
  (a:A) (ha:f a=Multiplicative.ofAdd 1)
  (H:Subgroup A) (hLH:L ≤ H) (m:ℕ) (hm:0 < m) (haH:a^m∈H) :
  H.FiniteIndex:=by
 let q:=QuotientGroup.mk' L
 let g:=QuotientGroup.lift L f hL
 let _:Finite g.ker:=zQb f L hL
 have hi:(H.map q).FiniteIndex:=zDp g (q a) ha
  (H.map q) m hm (by rw [←map_pow]; exact ⟨a^m,haH,rfl⟩)
 constructor
 rw [←Subgroup.index_map_eq H (QuotientGroup.mk'_surjective L)
  (by simpa only [QuotientGroup.ker_mk'] using hLH)]
 exact hi.index_ne_zero
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical commutatorElement
namespace CriticalPercolation
variable (G:Type*) [Group G]
def yX (n:ℕ):Subgroup (G ⧸ (⊤:Subgroup G).lowerCentralSeries (n+1)):=
 ((⊤:Subgroup G).lowerCentralSeries n).map
  (QuotientGroup.mk' ((⊤:Subgroup G).lowerCentralSeries (n+1)))
lemma vW (n:ℕ):yX G n≤
  Subgroup.center (G ⧸ (⊤:Subgroup G).lowerCentralSeries (n+1)):=by
 apply Subgroup.commutator_top_right_eq_bot_iff_le_center.mp
 let f:=QuotientGroup.mk' ((⊤:Subgroup G).lowerCentralSeries (n+1))
 have hf:(⊤:Subgroup G).map f=⊤:=
  Subgroup.map_top_of_surjective f QuotientGroup.mk_surjective
 change ⁅((⊤:Subgroup G).lowerCentralSeries n).map f,⊤⁆=⊥
 rw [←hf,←Subgroup.map_commutator,←Subgroup.lowerCentralSeries_succ]
 apply (Subgroup.map_eq_bot_iff _).mpr
 rw [QuotientGroup.ker_mk']
theorem zSj [Group.FG G] (n:ℕ):Group.FG (yX G n):=by
 induction n with
 | zero=>
  unfold yX
  rw [Subgroup.lowerCentralSeries_zero,←MonoidHom.range_eq_map]
  infer_instance
 | succ n ih=>
  let N:=(⊤:Subgroup G).lowerCentralSeries (n+1)
  let M:=(⊤:Subgroup G).lowerCentralSeries (n+2)
  let π:=QuotientGroup.mk' M
  let σ:=QuotientGroup.mk' N
  have hMN:M≤N:=(⊤:Subgroup G).lowerCentralSeries_antitone (by omega)
  let q:(G ⧸ M) →* (G ⧸ N):=QuotientGroup.lift M σ (by
   rw [QuotientGroup.ker_mk']; exact hMN)
  have hq (g:G):q (π g)=σ g:=rfl
  let H:=((⊤:Subgroup G).lowerCentralSeries n).map π
  let f:H →* yX G n:={
   toFun:=fun h=>⟨q h.val,by
    obtain ⟨g,hg,he⟩:=h.property
    exact ⟨g,hg,by change σ g=q h.val; rw [←he,hq]⟩⟩
   map_one':=by apply Subtype.ext; exact q.map_one
   map_mul':=by intros; apply Subtype.ext; exact q.map_mul _ _ }
  have hf:Surjective f:=by
   rintro ⟨x,g,hg,rfl⟩
   exact ⟨⟨π g,⟨g,hg,rfl⟩⟩,rfl⟩
  have hker:f.ker.map H.subtype≤Subgroup.center (G ⧸ M):=by
   rintro x ⟨h,hh,rfl⟩
   obtain ⟨g,hg,he⟩:=h.property
   apply vW G (n+1)
   refine ⟨g,?_,he⟩
   have heq:σ g=1:=by
    rw [←hq,he]
    exact congrArg Subtype.val hh
   change g∈N
   rw [←QuotientGroup.ker_mk' N]
   exact heq
  have hcomm:⁅(⊤:Subgroup (G ⧸ M)),H⁆=yX G (n+1):=by
   have hπ:(⊤:Subgroup G).map π=⊤:=
    Subgroup.map_top_of_surjective π QuotientGroup.mk_surjective
   change ⁅⊤,((⊤:Subgroup G).lowerCentralSeries n).map π⁆=
    ((⊤:Subgroup G).lowerCentralSeries (n+1)).map π
   rw [←hπ,←Subgroup.map_commutator,Subgroup.commutator_comm,
    ←Subgroup.lowerCentralSeries_succ]
  let _:=ih
  have hfg:=jQ H f hf hker
   (hcomm ▸ vW G (n+1))
  apply (Group.fg_iff_subgroup_fg _).mpr
  rwa [hcomm]at hfg
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical commutatorElement
namespace CriticalPercolation.SparseGrowth
variable {A:Type*} [Group A]
lemma zFa [Group.FG A] [Finite (Subgroup.center A)]
  (N:Subgroup A) [N.Normal] [Finite N] :
  Finite (Subgroup.upperCentralSeriesStep N):=by
 obtain ⟨S,hS⟩:=Group.fg_def.mp (inferInstance:Group.FG A)
 let U:=Subgroup.upperCentralSeriesStep N
 let f:U → (S → N):=fun u s=>⟨⁅u.val,s.val⁆,u.property s.val⟩
 have hdiff (u v:U) (h:f u=f v):v.val⁻¹*u.val∈Subgroup.center A:=by
  rw [←Subgroup.centralizer_univ,←Subgroup.coe_top,←hS,Subgroup.centralizer_closure]
  intro s hs
  have he:=congrArg (fun g:S → N=>(g ⟨s,hs⟩).val) h
  change ⁅u.val,s⁆=⁅v.val,s⁆ at he
  simp only [commutatorElement_def]at he
  calc
   s*(v.val⁻¹*u.val)=v.val⁻¹*(v.val*s*v.val⁻¹*s⁻¹)*s*u.val:=by group
   _=v.val⁻¹*(u.val*s*u.val⁻¹*s⁻¹)*s*u.val:=by rw [he]
   _=v.val⁻¹*u.val*s:=by group
 have hf (b:S → N):Finite {u:U // f u=b}:=by
  by_cases hb:Nonempty {u:U // f u=b}
  ·obtain ⟨v,hv⟩:=hb
   let e:{u:U // f u=b} → Subgroup.center A:=fun u=>
    ⟨v.val⁻¹*u.val.val,hdiff u.val v (u.property.trans hv.symm)⟩
   apply Finite.of_injective e
   intro u w he
   apply Subtype.ext
   apply Subtype.ext
   have he':=congrArg Subtype.val he
   exact mul_left_cancel he'
  ·let _:IsEmpty {u:U // f u=b}:=not_nonempty_iff.mp hb
   infer_instance
 let _:∀ b:S → N,Finite {u:U // f u=b}:=hf
 apply Finite.of_injective (fun u:U=>(⟨f u,⟨u,rfl⟩⟩:Σ b:S → N,{u:U // f u=b}))
 intro u v h
 exact congrArg (fun x:Σ b:S → N,{u:U // f u=b}=>x.2.val) h
theorem zLg [Group.FG A] [Group.IsNilpotent A]
  [Finite (Subgroup.center A)]:Finite A:=by
 have hf (n:ℕ):Finite (Subgroup.upperCentralSeries A n):=by
  induction n with
  | zero=>simpa only [Subgroup.upperCentralSeries_zero] using
    (inferInstance:Finite (⊥:Subgroup A))
  | succ n ih=>
   let _:=ih
   exact zFa (Subgroup.upperCentralSeries A n)
 obtain ⟨n,hn⟩:=Group.IsNilpotent.nilpotent A
 let _:Finite (⊤:Subgroup A):=hn ▸ hf n
 exact Finite.of_surjective (⊤:Subgroup A).subtype (by intro x; exact ⟨⟨x,Subgroup.mem_top x⟩,rfl⟩)
theorem zGh [Group.FG A] [Group.IsNilpotent A]
  [Infinite A]:Infinite (Subgroup.center A):=by
 rcases finite_or_infinite (Subgroup.center A) with hf | hi
 ·let _:=hf
  let _:Finite A:=zLg
  exact False.elim (_root_.not_finite A)
 ·exact hi
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical
namespace CriticalPercolation
theorem zDu (G:Type*) [Group G] [Group.FG G]
  [Group.IsNilpotent G] (J:Subgroup G):Group.FG J:=by
 obtain ⟨c,hc⟩:=Subgroup.nilpotent_iff_lowerCentralSeries.mp
  (inferInstance:Group.IsNilpotent G)
 let L:=fun n=>J ⊓ (⊤:Subgroup G).lowerCentralSeries n
 have step (n:ℕ) (hn:Group.FG (L (n+1))):Group.FG (L n):=by
  let F:=yX G n
  let _:CommGroup F:={
   (inferInstance:Group F) with
   mul_comm:=fun a b=>Subtype.ext
    (Subgroup.mem_center_iff.mp (vW G n b.property) a.val) }
  let _:Group.FG F:=zSj G n
  let q:=QuotientGroup.mk' ((⊤:Subgroup G).lowerCentralSeries (n+1))
  let f:L n →* F:={
   toFun:=fun x=>⟨q x.val,⟨x.val,x.property.2,rfl⟩⟩
   map_one':=by apply Subtype.ext; exact q.map_one
   map_mul':=by intros; apply Subtype.ext; exact q.map_mul _ _ }
  let _:Group.FG f.range:=zPk f.range
  let _:Group.FG (L (n+1)):=hn
  have hemem (x:L n):x∈f.ker ↔ x.val∈(⊤:Subgroup G).lowerCentralSeries (n+1):=by
   change f x=1 ↔ _
   rw [Subtype.ext_iff]
   change q x.val=1 ↔ _
   exact QuotientGroup.eq_one_iff _
  let e:L (n+1) ≃* f.ker:={
   toFun:=fun x=>⟨⟨x.val,⟨x.property.1,
    (⊤:Subgroup G).lowerCentralSeries_antitone (Nat.le_succ n) x.property.2⟩⟩,
    (hemem _).mpr x.property.2⟩
   invFun:=fun x=>⟨x.val.val,⟨x.val.property.1,(hemem _).mp x.property⟩⟩
   left_inv:=by intro x; rfl
   right_inv:=by intro x; rfl
   map_mul':=by intros; rfl }
  let _:Group.FG f.ker:=Group.fg_of_surjective (f:=e.toMonoidHom) e.surjective
  have he:f.rangeRestrict.ker=f.ker:=by
   ext x
   change f.rangeRestrict x=1 ↔ f x=1
   exact Subtype.ext_iff
  let _:Group.FG f.rangeRestrict.ker:=he.symm ▸ (inferInstance:Group.FG f.ker)
  exact zMu f.rangeRestrict f.rangeRestrict_surjective
 have base:Group.FG (L c):=by
  have he:L c=⊥:=by simp [L,hc]
  rw [he]
  infer_instance
 have hall:∀ k,Group.FG (L (c-k)):=by
  intro k
  induction k with
  | zero=>simpa using base
  | succ k ih=>
   by_cases hk:k<c
   ·have he:c-k=(c-(k+1))+1:=by omega
    rw [he]at ih
    exact step _ ih
   ·simpa [Nat.sub_eq_zero_of_le (by omega:c≤k),
     Nat.sub_eq_zero_of_le (by omega:c≤k+1)] using ih
 have h:=hall c
 simpa [L] using h
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical IsMulCommutative
namespace CriticalPercolation.SparseGrowth
variable {A:Type*} [Group A] [DecidableEq A]
lemma zB.zAn {d:ℕ}
  (hg:zB A d)
  (f:A →* Multiplicative ℤ) (hf:Surjective f)
  (L:Subgroup A) [L.Normal] [Group.IsNilpotent L] [Group.FG L] [Infinite L]
  (hLK:L ≤ f.ker) [(L.subgroupOf f.ker).FiniteIndex] :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ x:H,
   x∈Subgroup.center H∧¬IsOfFinOrder x:=by
 let Z:=Subgroup.center L
 let _:Infinite Z:=zGh
 let C:=Z.map L.subtype
 let e:Z ≃* C:=Z.equivMapOfInjective L.subtype Subtype.val_injective
 let _:C.Normal:=zAz L Z
 let _:IsMulCommutative C:=⟨⟨fun x y=>e.symm.injective (by
  simp only [map_mul]; exact mul_comm _ _)⟩⟩
 let _:Infinite C:=Infinite.of_injective e e.injective
 let _:Group.FG Z:=zDu L Z
 let _:Group.FG C:=Group.fg_of_surjective (f:=e.toMonoidHom) e.surjective
 obtain ⟨a,ha⟩:=hf (Multiplicative.ofAdd 1)
 obtain ⟨m,hm,x,hx,hfix⟩:=hg.zCv C a
 let H:=Subgroup.centralizer ({x.val}:Set A)
 have hLH:L≤H:=by
  intro l hl
  obtain ⟨z,hz,hzx⟩:=x.property
  rw [Subgroup.mem_centralizer_singleton_iff,←hzx]
  exact congrArg Subtype.val ((Subgroup.mem_center_iff.mp hz) ⟨l,hl⟩)
 have haH:a^m∈H:=by
  rw [Subgroup.mem_centralizer_singleton_iff]
  have he:=congrArg Subtype.val hfix
  change a^m*x.val*(a^m)⁻¹=x.val at he
  exact mul_inv_eq_iff_eq_mul.mp he
 have hHi:H.FiniteIndex:=zBb f L hLK a ha H hLH m hm haH
 let y:H:=⟨x.val,by rw [Subgroup.mem_centralizer_singleton_iff]⟩
 refine ⟨H,hHi,y,?_,?_⟩
 ·rw [Subgroup.mem_center_iff]
  intro w
  apply Subtype.ext
  exact Subgroup.mem_centralizer_singleton_iff.mp w.property
 ·intro hy
  obtain ⟨k,hk,he⟩:=hy.exists_pow_eq_one
  apply hx
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨k,hk,Subtype.ext (congrArg (fun z:H=>z.val) he)⟩
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
namespace CriticalPercolation.CompactQuotient
variable {A B:Type*} [Group A] [Group B]
theorem zBx (f:A →* B)
    (hfin:(f.ker:Set A).Finite) (hB:Group.IsVirtuallyNilpotent B) :
    Group.IsVirtuallyNilpotent A:=by
  let _:Finite f.ker:=hfin.to_subtype
  obtain ⟨N,hN,hNi⟩:=hB
  let _:=hN
  let _:=hNi
  let c:A →* MulAut f.ker:=MulAut.conjNormal
  let P:=N.comap f ⊓ c.ker
  let _:c.ker.FiniteIndex:=inferInstance
  let _:(N.comap f).FiniteIndex:=by
    constructor
    rw [N.index_comap]
    exact (inferInstance:(N.subgroupOf f.range).FiniteIndex).index_ne_zero
  let _:P.FiniteIndex:=inferInstance
  let j:P →* N:=
    { toFun:=fun a=>⟨f a.val,a.property.1⟩
      map_one':=Subtype.ext (map_one f)
      map_mul':=fun a b=>Subtype.ext (map_mul f a.val b.val) }
  have hker:j.ker≤Subgroup.center P:=by
    intro a ha
    have haf:(a:A)∈f.ker:=by
      exact congrArg Subtype.val ha
    rw [Subgroup.mem_center_iff]
    intro b
    apply Subtype.ext
    have hb:c b.val=1:=b.property.2
    have he:=congrArg (fun e:MulAut f.ker=>(e ⟨a.val,haf⟩).val) hb
    change b.val*a.val*b.val⁻¹=a.val at he
    exact (mul_inv_eq_iff_eq_mul).mp he
  exact ⟨P,Subgroup.isNilpotent_of_ker_le_center j hker,inferInstance⟩
end CriticalPercolation.CompactQuotient
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical IsMulCommutative
namespace CriticalPercolation.SparseGrowth
variable {A B:Type*} [Group A] [Group B] [DecidableEq A] [DecidableEq B]
omit [DecidableEq A] [DecidableEq B] in
lemma zDf (f:A →* B) (hf:Surjective f)
  (hv:Group.IsVirtuallyNilpotent A):Group.IsVirtuallyNilpotent B:=by
 obtain ⟨N,hN,hNi⟩:=hv
 let _:=hN
 let _:=hNi
 refine ⟨N.map f,?_,⟨fun he=>hNi.index_ne_zero (by have hh:=N.index_map_dvd hf; simpa [he] using hh)⟩⟩
 let g:N →* N.map f:={
  toFun:=fun x=>⟨f x,⟨x,x.property,rfl⟩⟩
  map_one':=Subtype.ext (map_one f)
  map_mul':=fun x y=>Subtype.ext (map_mul f x.val y.val) }
 apply Group.nilpotent_of_surjective g
 rintro ⟨y,x,hx,rfl⟩
 exact ⟨⟨x,hx⟩,rfl⟩
omit [DecidableEq B] in
lemma kY {d:ℕ}
  (hg:zB A d) (ht:IsMulTorsion A)
  (hv:Group.IsVirtuallyNilpotent A):Finite A:=by
 obtain ⟨N,hN,hNi⟩:=hv
 let _:=hN
 let _:=hNi
 let _:Finite N:=qY
  (hg.vN N) (ht.subgroup N)
 exact N.finite_iff_finite_and_finiteIndex.mpr ⟨inferInstance,hNi⟩
omit [DecidableEq B] in
lemma zB.zJw {d:ℕ}
  (hg:zB A d) (hv:Group.IsVirtuallyNilpotent A)
  (k:ℕ) (hk:0<k):(kH A k).FiniteIndex:=by
 let P:=kH A k
 have ht:IsMulTorsion (A ⧸ P):=by
  intro q
  obtain ⟨x,rfl⟩:=QuotientGroup.mk'_surjective P q
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨k,hk,?_⟩
  rw [←map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact Subgroup.subset_closure ⟨x,rfl⟩
 have hq:=hg.of_surjective (QuotientGroup.mk' P) (QuotientGroup.mk'_surjective P)
 have hvq:=zDf (QuotientGroup.mk' P)
  (QuotientGroup.mk'_surjective P) hv
 let _:Finite (A ⧸ P):=kY hq ht hvq
 exact Subgroup.finiteIndex_of_finite_quotient
omit [DecidableEq B] in
lemma zB.zBe {d:ℕ}
  (hg:zB A d) (hv:Group.IsVirtuallyNilpotent A) :
  ∃ P:Subgroup A,P.Characteristic∧P.FiniteIndex∧Group.IsNilpotent P:=by
 obtain ⟨L,hL,hLi⟩:=hv
 let _:=hL
 let _:=hLi
 let N:=L.normalCore
 let k:=Nat.card (A ⧸ N)
 have hk:0 < k:=Nat.card_pos
 let P:=kH A k
 have hPL:P≤L:=(zGc N).trans L.normalCore_le
 refine ⟨P,inferInstance,hg.zJw ⟨L,hL,hLi⟩ k hk,?_⟩
 let f:P →* L:=Subgroup.inclusion hPL
 apply Subgroup.isNilpotent_of_ker_le_center f
 rw [(MonoidHom.ker_eq_bot_iff f).mpr (Subgroup.inclusion_injective hPL)]
 exact bot_le
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical IsMulCommutative
namespace CriticalPercolation.SparseGrowth
universe u
theorem kE
  (d:ℕ)
  (ih:∀ (B:Type u) [Group B] [DecidableEq B],
   zB B d → Group.IsVirtuallyNilpotent B)
  (A:Type u) [Group A] [DecidableEq A]
  (hg:zB A (d+1))
  (hind:∃ H:Subgroup A,H.FiniteIndex ∧
   ∃ f:H →* Multiplicative ℤ,Surjective f) :
  Group.IsVirtuallyNilpotent A:=by
  rcases finite_or_infinite A with hfin | hinf
  ·let _:=hfin
   exact uA
  let _:=hinf
  obtain ⟨H,hHi,f,hf⟩:=hind
  let _:=hHi
  apply jT H
  have hgH:=hg.vN H
  let _:Group.FG H:=hgH.fg
  let K:=f.ker
  let _:Group.FG K:=hgH.zQp f hf
  let _:Infinite (H ⧸ K):=
   (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv.infinite_iff.mpr inferInstance
  have hgK:=hgH.zKz K
  have hvK:=ih K hgK
  obtain ⟨P,hP,hPi,hPn⟩:=hgK.zBe hvK
  let _:=hP
  let _:=hPi
  let _:=hPn
  let L:=P.map K.subtype
  let e:P ≃* L:=P.equivMapOfInjective K.subtype Subtype.val_injective
  let _:L.Normal:=zAz K P
  let _:Group.IsNilpotent L:=Group.nilpotent_of_surjective e.toMonoidHom e.surjective
  have hLK:L≤K:=Subgroup.map_subtype_le P
  have he:L.subgroupOf K=P:=by
   exact Subgroup.comap_map_eq_self_of_injective K.subtype_injective P
  let _:(L.subgroupOf K).FiniteIndex:=he.symm ▸ hPi
  rcases finite_or_infinite L with hLf | hLi
  ·let _:=hLf
   let _:Finite P:=Finite.of_equiv L e.symm.toEquiv
   let _:Finite K:=P.finite_iff_finite_and_finiteIndex.mpr ⟨inferInstance,hPi⟩
   exact CompactQuotient.zBx f (Set.toFinite _)
    (Group.IsNilpotent.isVirtuallyNilpotent inferInstance)
  ·let _:=hLi
   let _:Group.FG P:=inferInstance
   let _:Group.FG L:=Group.fg_of_surjective (f:=e.toMonoidHom) e.surjective
   obtain ⟨J,hJi,x,hx,hxinf⟩:=hgH.zAn f hf L hLK
   let _:=hJi
   apply jT J
   have hgJ:=hgH.vN J
   have hgQ:=hgJ.zRa (Subgroup.center J) x hx (orderOf_eq_zero hxinf)
   have hvQ:=ih (J ⧸ Subgroup.center J) hgQ
   exact zBg (QuotientGroup.mk' (Subgroup.center J))
    (by rw [QuotientGroup.ker_mk']) hvQ
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical
namespace CriticalPercolation.HarmonicAnalysis
lemma qS (f:ℕ → ℝ) (hf:Monotone f)
  (R₀:ℕ) (hpos:∀ n≥R₀,0<f n) (C:ℝ) (hC:0≤C)
  (d b:ℕ) (hb:2≤b) (hpoly:∀ R,∃ n≥R,f n≤C*(n:ℝ)^d) :
  ∀ R:ℕ,∃ n≥max R R₀,f (b*n)≤(b:ℝ)^(d+1)*f n:=by
 intro R
 by_contra! hbad
 let a:=max (max R R₀) 1
 have ha:0<a:=by dsimp [a]; omega
 have haR:max R R₀≤a:=le_max_left _ _
 have hfapos:0<f a:=hpos a ((le_max_right R R₀).trans haR)
 have hgrow:∀ k:ℕ,((b:ℝ)^(d+1))^k*f a≤f (b^k*a):=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
   have hr:max R R₀≤b^k*a:=haR.trans (by
    have hh:1≤b^k:=Nat.one_le_pow k b (by omega)
    nlinarith)
   have hh:=(hbad (b^k*a) hr).le
   calc
    _=(b:ℝ)^(d+1)*(((b:ℝ)^(d+1))^k*f a):=by rw [pow_succ]; ring
    _ ≤ (b:ℝ)^(d+1)*f (b^k*a):=mul_le_mul_of_nonneg_left ih (by positivity)
    _ ≤ f (b*(b^k*a)):=hh
    _=_:=by congr 1; rw [pow_succ]; ring
 obtain ⟨N,hN⟩:=exists_nat_gt (C*((b*a:ℕ):ℝ)^d/f a)
 have hNF:C*((b*a:ℕ):ℝ)^d<(N:ℝ)*f a:=(div_lt_iff₀ hfapos).mp hN
 obtain ⟨n,hn,hnpoly⟩:=hpoly (b*a*(N+1))
 have hnA:b*(N+1)≤n/a:=(Nat.le_div_iff_mul_le ha).mpr (by nlinarith)
 have hnAp:n/a≠0:=by nlinarith
 let k:=Nat.log b (n/a)
 let P:=b^k
 have hP:P≤n/a:=Nat.pow_log_le_self b hnAp
 have hP':n/a<b*P:=by
  have hh:=Nat.lt_pow_of_log_lt (b:=b) (x:=k+1) (y:=n/a) hb
   (show Nat.log b (n/a)<k+1 by omega)
  simpa only [pow_succ,Nat.mul_comm] using hh
 have hNP:N<P:=by nlinarith
 have hNP':(N:ℝ)<P:=by exact_mod_cast hNP
 have hPA:P*a≤n:=(Nat.le_div_iff_mul_le ha).mp hP
 have hnupper:n<(b*P)*a:=(Nat.div_lt_iff_lt_mul ha).mp hP'
 have hlow:(P:ℝ)^d*((P:ℝ)*f a)≤f n:=by
  have hh:=(hgrow k).trans (hf hPA)
  have he:(P:ℝ)^d*((P:ℝ)*f a)=((b:ℝ)^(d+1))^k*f a:=by
   dsimp [P]
   push_cast
   rw [←mul_assoc,←pow_succ,←pow_mul,←pow_mul,Nat.mul_comm k (d+1)]
  rw [he]
  exact hh
 have hupper:f n≤(P:ℝ)^d*(C*((b*a:ℕ):ℝ)^d):=by
  have hnupper':(n:ℝ)≤((b*P)*a:ℕ):=by exact_mod_cast hnupper.le
  have hh:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hnupper' d) hC
  apply hnpoly.trans
  convert hh using 1
  push_cast
  ring
 have hPpos:(0:ℝ)<(P:ℝ)^d:=by
  apply pow_pos
  exact_mod_cast (show 0<P by dsimp [P]; positivity)
 have hsmall:C*((b*a:ℕ):ℝ)^d<(P:ℝ)*f a:=
  hNF.trans (mul_lt_mul_of_pos_right hNP' hfapos)
 exact (not_lt_of_ge (hlow.trans hupper)) (mul_lt_mul_of_pos_left hsmall hPpos)
lemma zHh (f:ℕ → ℝ) (L:ℕ) (hL:0<L)
  (C:ℝ) (hC:0<C) (hbound:f L≤C^L*f 0) :
  ∃ i<L,f (i+1)≤C*f i:=by
 by_contra! hbad
 have hgrow:∀ i≤L,C^i*f 0≤f i:=by
  intro i hi
  induction i with
  | zero=>simp
  | succ i ih=>
   have hh:=ih (by omega)
   calc
    _=C*(C^i*f 0):=by rw [pow_succ]; ring
    _ ≤ C*f i:=mul_le_mul_of_nonneg_left hh hC.le
    _ ≤ _:=(hbad i (by omega)).le
 have hlast:=hbad (L-1) (by omega)
 rw [Nat.sub_add_cancel (by omega:1≤L)]at hlast
 have hg:=mul_le_mul_of_nonneg_left (hgrow (L-1) (by omega)) hC.le
 have he:C*(C^(L-1)*f 0)=C^L*f 0:=by
  rw [←mul_assoc,←pow_succ',Nat.sub_add_cancel (by omega:1≤L)]
 rw [he]at hg
 exact (not_lt_of_ge hbound) (hg.trans_lt hlast)
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace CriticalPercolation.HarmonicAnalysis
lemma zLi (v₀ v₁ d₀ d₁ T:ℝ) (m:ℕ) (hm:0 < m)
  (hv₀:0 < v₀) (hd₀:0 < d₀) (hvv:v₀ ≤ v₁) (hdd:d₀ ≤ d₁)
  (hT:0 ≤ T) (hp:v₁^m*d₁ ≤ T^m*(v₀^m*d₀)) :
  v₁ ≤ T*v₀∧d₁ ≤ T^m*d₀:=by
 have hv₁:=hv₀.trans_le hvv
 have hvm:0 < v₀^m:=pow_pos hv₀ m
 have hvm':=pow_le_pow_left₀ hv₀.le hvv m
 constructor
 ·have hlow:=mul_le_mul_of_nonneg_left hdd (pow_nonneg hv₁.le m)
  have hp':v₁^m*d₀ ≤ (T*v₀)^m*d₀:=by
   calc
    _ ≤ _:=hlow
    _ ≤ _:=hp
    _=_:=by rw [mul_pow]; ring
  have hh:=(mul_le_mul_iff_left₀ hd₀).mp hp'
  exact (pow_le_pow_iff_left₀ hv₁.le (mul_nonneg hT hv₀.le) (by omega:m≠0)).mp hh
 ·have hlow:=mul_le_mul_of_nonneg_right hvm' (hd₀.le.trans hdd)
  apply (mul_le_mul_iff_right₀ hvm).mp
  calc
   _ ≤ _:=hlow
   _ ≤ _:=hp
   _=_:=by ring
theorem zEq (V D:ℕ → ℝ) (hV:Monotone V) (hD:Monotone D)
  (hVp:∀ n,0 < V n) (hDp:∀ n,0 < D n)
  (m e:ℕ) (hm:0 < m) (C:ℝ) (hC:0 ≤ C)
  (hpoly:∀ R,∃ n ≥ R,(V n)^m*D n ≤ C*(n:ℝ)^(m*e))
  (L:ℕ) (hL:0 < L) (N:ℕ) :
  ∃ r R:ℕ,N ≤ r∧1 ≤ R∧6*r ≤ R∧10^(2*L)*r ≤ R ∧
   V (7*r) ≤ (10:ℝ)^(4*(e+1))*V r ∧
   D (5*R) ≤ ((10:ℝ)^(4*(e+1)))^m*D R ∧
   V (R+r) ≤ ((10:ℝ)^(4*(e+1)))^L*V r:=by
 let F:ℕ → ℝ:=fun n=>(V n)^m*D n
 have hF:Monotone F:=by
  intro n k hnk
  exact mul_le_mul (pow_le_pow_left₀ (hVp n).le (hV hnk) m) (hD hnk)
   (hDp n).le (pow_nonneg (hVp k).le m)
 have hFp:∀ n ≥ 0,0 < F n:=fun n _=>mul_pos (pow_pos (hVp n) m) (hDp n)
 let b:ℕ:=10^(4*L)
 have hb:2 ≤ b:=by
  have hh:(10:ℕ)^1 ≤ 10^(4*L):=Nat.pow_le_pow_right (by omega) (by omega)
  simpa only [pow_one] using (show 2 ≤ 10 from by omega).trans hh
 obtain ⟨a,ha,haF⟩:=qS F hF 0 hFp C hC (m*e) b hb hpoly (max N 1)
 have haN:N ≤ a:=by omega
 have ha1:1 ≤ a:=by omega
 let z:ℕ → ℕ:=fun i=>10^i*a
 have hzmono:Monotone z:=by
  intro i j hij
  exact Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by omega) hij)
 have hz0:z 0=a:=by simp [z]
 have hzsucc (i:ℕ):z (i+1)=10*z i:=by dsimp [z]; rw [pow_succ]; ring
 have hz4:z (4*L)=b*a:=rfl
 let K:ℝ:=(10:ℝ)^(4*(e+1))
 have hK:0 < K:=by dsimp [K]; positivity
 have hp:(V (z (4*L)))^m*D (z (4*L)) ≤ (K^L)^m*((V a)^m*D a):=by
  dsimp [F]at haF
  apply haF.trans
  have he:(b:ℝ)^(m*(e+1))=(K^L)^m:=by
   dsimp [b,K]
   push_cast
   simp only [←pow_mul]
   congr 1
   ring
  rw [←he]
  exact mul_le_mul_of_nonneg_right
   (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ b by omega)) (by nlinarith:m*e+1 ≤ m*(e+1)))
   (mul_nonneg (pow_nonneg (hVp a).le m) (hDp a).le)
 have haend:a ≤ z (4*L):=by simpa only [hz0] using hzmono (show 0 ≤ 4*L by omega)
 obtain ⟨hvend,hdend⟩:=zLi (V a) (V (z (4*L)))
  (D a) (D (z (4*L))) (K^L) m hm (hVp a) (hDp a)
  (hV haend) (hD haend) (pow_nonneg hK.le L) hp
 have hVblock:V (z L) ≤ K^L*V (z 0):=by
  rw [hz0]
  exact (hV (hzmono (by omega))).trans hvend
 obtain ⟨i,hi,hiratio⟩:=zHh (fun j=>V (z j)) L hL K hK hVblock
 have hDblock:D (z (3*L+L)) ≤ (K^m)^L*D (z (3*L)):=by
  rw [show 3*L+L=4*L by omega]
  calc
   _ ≤ (K^L)^m*D a:=hdend
   _ ≤ (K^L)^m*D (z (3*L)):=mul_le_mul_of_nonneg_left
    (hD (by simpa only [hz0] using hzmono (show 0 ≤ 3*L by omega))) (by positivity)
   _=_:=by
    have he:(K^L)^m=(K^m)^L:=by rw [←pow_mul K,←pow_mul K,Nat.mul_comm L m]
    rw [he]
 obtain ⟨j,hj,hjratio⟩:=zHh (fun k=>D (z (3*L+k))) L hL (K^m)
  (pow_pos hK m) hDblock
 let r:=z i
 let R:=z (3*L+j)
 have hsmall:10^(2*L)*r ≤ R:=by
  change 10^(2*L)*(10^i*a) ≤ 10^(3*L+j)*a
  rw [←mul_assoc,←pow_add]
  exact Nat.mul_le_mul_right a (Nat.pow_le_pow_right (by omega) (by omega))
 have hr1:1 ≤ r:=ha1.trans (by simpa only [hz0] using hzmono (show 0 ≤ i by omega))
 have h6:6 ≤ 10^(2*L):=by
  have hh:(10:ℕ)^1 ≤ 10^(2*L):=Nat.pow_le_pow_right (by omega) (by omega)
  exact (by norm_num:6 ≤ (10:ℕ)^1).trans hh
 have hrR:6*r ≤ R:=(Nat.mul_le_mul_right r h6).trans hsmall
 refine ⟨r,R,haN.trans (by simpa only [hz0] using hzmono (show 0 ≤ i by omega)),by omega,hrR,hsmall,?_,?_,?_⟩
 ·apply (hV (show 7*r ≤ z (i+1) by rw [hzsucc]; change 7*r ≤ 10*r; omega)).trans
  exact hiratio
 ·have hzlarge:z (3*L+(j+1))=10*R:=by rw [show 3*L+(j+1)=(3*L+j)+1 by omega,hzsucc]
  apply (hD (show 5*R ≤ z (3*L+(j+1)) by rw [hzlarge]; omega)).trans
  exact hjratio
 ·have hsum:R+r ≤ z (4*L):=by
   apply (show R+r ≤ 10*R by omega).trans
   rw [←hzsucc]
   exact hzmono (by omega)
  calc
   _ ≤ V (z (4*L)):=hV hsum
   _ ≤ K^L*V a:=hvend
   _ ≤ K^L*V r:=mul_le_mul_of_nonneg_left
    (hV (by simpa only [hz0] using hzmono (show 0 ≤ i by omega))) (by positivity)
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical DirectSum
namespace CriticalPercolation
theorem zFj (A:Type*) [AddCommGroup A] [AddGroup.FG A] :
  Finite A ∨
   (∃ φ:A →+ ℤ,Surjective φ∧(φ.ker:Set A).Finite) ∨
   (∃ φ:A →+ (ℤ×ℤ),Surjective φ):=by
 obtain ⟨n,ι,hι,p,hp,e,⟨f⟩⟩:=AddCommGroup.equiv_free_prod_directSum_zmod A
 let _:=hι
 let _:∀ i:ι,NeZero (p i^e i):=fun i=>⟨pow_ne_zero _ (hp i).ne_zero⟩
 let T:=⨁ i:ι,ZMod (p i^e i)
 let _:Finite T:=Finite.of_equiv _ DFinsupp.equivFunOnFintype.symm
 cases n with
 | zero=>
  exact Or.inl (Finite.of_equiv _ f.symm.toEquiv)
 | succ n=>
  cases n with
  | zero=>
   let φ:=(Finsupp.applyAddHom (0:Fin 1)).comp
    ((AddMonoidHom.fst (Fin 1 →₀ ℤ) T).comp f.toAddMonoidHom)
   have hs:Surjective φ:=by
    intro z
    refine ⟨f.symm (Finsupp.single 0 z,0),?_⟩
    simp [φ]
   have hk:(φ.ker:Set A).Finite:=by
    apply (Set.finite_singleton (0:Fin 1 →₀ ℤ)).prod (Set.toFinite (Set.univ:Set T)) |>.preimage f.injective.injOn |>.subset
    intro x hx
    change (f x).1∈({0}:Set (Fin 1 →₀ ℤ))∧(f x).2∈(Set.univ:Set T)
    refine ⟨?_,Set.mem_univ _⟩
    apply Finsupp.ext
    intro i
    have hi:i=(0:Fin 1):=Fin.ext (by omega)
    subst i
    exact hx
   exact Or.inr (Or.inl ⟨φ,hs,hk⟩)
  | succ n=>
   let ev:(Fin (n+2) →₀ ℤ) →+ (ℤ×ℤ):=
    (Finsupp.applyAddHom ⟨0,by omega⟩).prod (Finsupp.applyAddHom ⟨1,by omega⟩)
   let φ:=ev.comp ((AddMonoidHom.fst (Fin (n+2) →₀ ℤ) T).comp f.toAddMonoidHom)
   refine Or.inr (Or.inr ⟨φ,?_⟩)
   intro z
   refine ⟨f.symm (Finsupp.single ⟨0,by omega⟩ z.1 +
    Finsupp.single ⟨1,by omega⟩ z.2,0),?_⟩
   simp [φ,ev]
theorem zNw (A:Type*) [CommGroup A] [Group.FG A] :
  Finite A ∨
   (∃ φ:A →* Multiplicative ℤ,Surjective φ∧(φ.ker:Set A).Finite) ∨
   (∃ φ:A →* Multiplicative (ℤ×ℤ),Surjective φ):=by
 rcases zFj (Additive A) with h | ⟨φ,hs,hk⟩ | ⟨φ,hs⟩
 ·let _:=h
  exact Or.inl (Finite.of_equiv _ Additive.toMul)
 ·refine Or.inr (Or.inl ⟨φ.toMultiplicativeRight,?_,?_⟩)
  ·exact fun z=>hs z.toAdd
  ·exact hk
 ·refine Or.inr (Or.inr ⟨φ.toMultiplicativeRight,?_⟩)
  exact fun z=>hs z.toAdd
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical IsMulCommutative
namespace CriticalPercolation.SparseGrowth
lemma zDg (B:Type*) [CommGroup B] [Group.FG B]
  [Infinite B]:∃ f:B →* Multiplicative ℤ,Surjective f:=by
 rcases zNw B with hf | ⟨f,hf,_⟩ | ⟨f,hf⟩
 ·let _:=hf
  exact False.elim (_root_.not_finite B)
 ·exact ⟨f,hf⟩
 ·let p:Multiplicative (ℤ×ℤ) →* Multiplicative ℤ:=
   (AddMonoidHom.fst ℤ ℤ).toMultiplicative
  have hp:Surjective p:=fun z=>⟨Multiplicative.ofAdd (z.toAdd,0),rfl⟩
  exact ⟨p.comp f,hp.comp hf⟩
lemma kX (n:ℕ) :
  ∀ (A:Type*) [Group A] [DecidableEq A],∀ d:ℕ,
   zB A d → derivedSeries A n=⊥ → Infinite A →
   ∃ H:Subgroup A,H.FiniteIndex ∧
    ∃ f:H →* Multiplicative ℤ,Surjective f:=by
 induction n with
 | zero=>
  intro A _ _ d hg hz hi
  have hs:Subsingleton A:=by
   constructor
   intro x y
   have hx:x=1:=by simpa only [hz,Subgroup.mem_bot] using
    (show x∈derivedSeries A 0 from Subgroup.mem_top x)
   have hy:y=1:=by simpa only [hz,Subgroup.mem_bot] using
    (show y∈derivedSeries A 0 from Subgroup.mem_top y)
   exact hx.trans hy.symm
  exact False.elim (_root_.not_finite A)
 | succ n ih=>
  intro A _ _ d hg hz hi
  let _:=hg.fg
  let C:=commutator A
  let _:Group.FG C:=(Group.fg_iff_subgroup_fg C).mpr hg.zPc
  let Q:=A ⧸ C
  let _:IsMulCommutative Q:=
   Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl
  rcases finite_or_infinite Q with hq | hq
  ·let _:=hq
   let _:C.FiniteIndex:=Subgroup.finiteIndex_of_finite_quotient
   have hc:Infinite C:=by
    rcases finite_or_infinite C with hfin | hinf
    ·let _:=hfin
     let _:Finite A:=(C.finite_iff_finite_and_finiteIndex).mpr ⟨hfin,inferInstance⟩
     exact False.elim (_root_.not_finite A)
    ·exact hinf
   have hgC:=hg.of_injective C.subtype Subtype.val_injective
   have hzC:derivedSeries C n=⊥:=by
    apply Subgroup.map_injective (f:=C.subtype) Subtype.val_injective
    rw [Subgroup.map_bot,qB,hz]
   obtain ⟨H,hHi,f,hf⟩:=ih C d hgC hzC hc
   let _:=hHi
   let J:=H.map C.subtype
   let e:H ≃* J:=H.equivMapOfInjective C.subtype Subtype.val_injective
   have hJi:J.FiniteIndex:=by
    constructor
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hHi.index_ne_zero (inferInstance:C.FiniteIndex).index_ne_zero
   exact ⟨J,hJi,f.comp e.symm.toMonoidHom,hf.comp e.symm.surjective⟩
  ·let _:=hq
   obtain ⟨f,hf⟩:=zDg Q
   let e:(⊤:Subgroup A) ≃* A:=Subgroup.topEquiv
   exact ⟨⊤,inferInstance,(f.comp (QuotientGroup.mk' C)).comp e.toMonoidHom,
    hf.comp ((QuotientGroup.mk'_surjective C).comp e.surjective)⟩
theorem zB.vY {A:Type*} [Group A] [DecidableEq A]
  {d:ℕ} (hg:zB A d) [Group.IsSolvable A] [Infinite A] :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ f:H →* Multiplicative ℤ,Surjective f:=by
 obtain ⟨n,hn⟩:=Group.IsSolvable.solvable (G:=A)
 exact kX n A d hg hn inferInstance
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis
universe u v
variable {G:Type u} {X:Type v} [Group G] [MulAction G X]
lemma zSi (g:G) (x:X) (hf:(MulAction.orbit G x).Finite) (f:X → ℝ) :
  (∑ y∈hf.toFinset,f (g•y))=∑ y∈hf.toFinset,f y:=by
 apply Finset.sum_bij (fun y _=>g•y)
 ·intro y hy
  apply hf.mem_toFinset.mpr
  obtain ⟨a,rfl⟩:=MulAction.mem_orbit_iff.mp (hf.mem_toFinset.mp hy)
  exact ⟨g*a,mul_smul g a x⟩
 ·intro a _ b _ h
  exact MulAction.injective g h
 ·intro y hy
  refine ⟨g⁻¹•y,hf.mem_toFinset.mpr ?_,smul_inv_smul g y⟩
  obtain ⟨a,rfl⟩:=MulAction.mem_orbit_iff.mp (hf.mem_toFinset.mp hy)
  exact ⟨g⁻¹*a,mul_smul g⁻¹ a x⟩
 ·intros; rfl
def zMw (B:Set X) (hB:∀ g:G,∀ x∈B,g•x∈B) (g:G):Equiv.Perm B where
 toFun x:=⟨g•x.val,hB g x.val x.property⟩
 invFun x:=⟨g⁻¹•x.val,hB g⁻¹ x.val x.property⟩
 left_inv x:=Subtype.ext (inv_smul_smul g x.val)
 right_inv x:=Subtype.ext (smul_inv_smul g x.val)
def zSc (B:Set X) (hB:∀ g:G,∀ x∈B,g•x∈B):G →* Equiv.Perm B where
 toFun:=zMw B hB
 map_one':=by ext x; exact one_smul G x.val
 map_mul' g h:=by ext x; exact mul_smul g h x.val
lemma jJ (B:Set X) (hfin:B.Finite)
  (hB:∀ g:G,∀ x∈B,g•x∈B) :
  ∃ (H:Type v) (_:Group H) (_:Fintype H) (r:H → G),
   (∀ h₁ h₂ x,x∈B → r (h₁*h₂)•x=r h₁•(r h₂•x)) ∧
   (∀ g:G,∃ h:H,∀ x∈B,r h•x=g•x):=by
 let:=hfin.fintype
 let τ:=zSc B hB
 let H:=τ.range
 let:Fintype H:=Fintype.ofFinite H
 let r:H → G:=fun h=>Classical.choose h.property
 have hr (h:H):τ (r h)=h.val:=Classical.choose_spec h.property
 refine ⟨H,inferInstance,inferInstance,r,?_,?_⟩
 ·intro a b x hx
  have he:τ (r (a*b))=τ (r a)*τ (r b):=by rw [hr,hr,hr]; rfl
  exact congrArg (fun e:Equiv.Perm B=>(e ⟨x,hx⟩).val) he
 ·intro g
  refine ⟨⟨τ g,⟨g,rfl⟩⟩,?_⟩
  intro x hx
  exact congrArg (fun e:Equiv.Perm B=>(e ⟨x,hx⟩).val) (hr ⟨τ g,⟨g,rfl⟩⟩)
lemma zKx {H:Type*} [Group H] [Fintype H]
  (B:Set X) (r:H → G)
  (hmul:∀ a b x,x∈B → r (a*b)•x=r a•(r b•x))
  (hsurj:∀ g:G,∃ h:H,∀ x∈B,r h•x=g•x)
  (x:X) (hx:x∈B) (hf:(MulAction.orbit G x).Finite) (f:X → ℝ) :
  (MulAction.orbit G x).ncard*(∑ h:H,f (r h•x)) =
   (Fintype.card H:ℝ)*∑ y∈hf.toFinset,f y:=by
 have hinv (y:X) (hy:y∈hf.toFinset) :
   (∑ h:H,f (r h•y))=∑ h:H,f (r h•x):=by
  obtain ⟨g,rfl⟩:=MulAction.mem_orbit_iff.mp (hf.mem_toFinset.mp hy)
  obtain ⟨a,ha⟩:=hsurj g
  rw [←ha x hx]
  simp_rw [←hmul _ _ x hx]
  exact Equiv.sum_comp (Equiv.mulRight a) (fun h:H=>f (r h•x))
 calc
  _=∑ y∈hf.toFinset,∑ h:H,f (r h•y):=by
   rw [Finset.sum_congr rfl hinv]
   simp only [Finset.sum_const,nsmul_eq_mul,Set.ncard_eq_toFinset_card _ hf]
  _=∑ h:H,∑ y∈hf.toFinset,f (r h•y):=Finset.sum_comm
  _=_:=by
   simp only [zSi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
end CriticalPercolation.HomogeneousAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical BigOperators
namespace CriticalPercolation.HarmonicAnalysis
variable {I X:Type*}
lemma zEp (J:Finset I) (L:I → Finset X) (B:Finset X)
  (hsub:∀ j∈J,L j⊆B) (f:X → ℝ) :
  (∑ j∈J,∑ x∈L j,f x) =
   ∑ x∈B,((J.filter (fun j=>x∈L j)).card:ℝ)*f x:=by
 have he (j:I) (hj:j∈J):(∑ x∈L j,f x)=∑ x∈B,if x∈L j then f x else 0:=by
  rw [←Finset.sum_filter]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact ⟨fun hx=>⟨hsub j hj hx,hx⟩,fun hx=>hx.2⟩
 calc
  _=∑ j∈J,∑ x∈B,if x∈L j then f x else 0:=Finset.sum_congr rfl he
  _=∑ x∈B,∑ j∈J,if x∈L j then f x else 0:=Finset.sum_comm
  _=_:=by
   apply Finset.sum_congr rfl
   intro x hx
   rw [←Finset.sum_filter]
   simp
lemma zAf (J:Finset I) (L:I → Finset X)
  (F:Finset X) (hcover:∀ x∈F,∃ j∈J,x∈L j)
  (f:X → ℝ) (hf:∀ x,0≤f x) :
  (∑ x∈F,f x)≤∑ j∈J,∑ x∈L j,f x:=by
 let B:=F∪J.biUnion L
 have hJB:∀ j∈J,L j⊆B:=by
  intro j hj x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,hj,hx⟩)
 rw [zEp J L B hJB f]
 calc
  _ ≤ ∑ x∈F,((J.filter (fun j=>x∈L j)).card:ℝ)*f x:=by
   apply Finset.sum_le_sum
   intro x hx
   obtain ⟨j,hj,hxj⟩:=hcover x hx
   have hp:1≤(J.filter (fun j=>x∈L j)).card:=
    Finset.card_pos.mpr ⟨j,Finset.mem_filter.mpr ⟨hj,hxj⟩⟩
   have hp':(1:ℝ)≤(J.filter (fun j=>x∈L j)).card:=by exact_mod_cast hp
   simpa only [one_mul] using mul_le_mul_of_nonneg_right hp' (hf x)
  _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left) (by
   intro x hx hxn
   exact mul_nonneg (Nat.cast_nonneg _) (hf x))
lemma uF (J:Finset I) (L:I → Finset X)
  (B:Finset X) (hsub:∀ j∈J,L j⊆B) (K:ℕ)
  (hover:∀ x∈B,(J.filter (fun j=>x∈L j)).card≤K)
  (f:X → ℝ) (hf:∀ x,0≤f x) :
  (∑ j∈J,∑ x∈L j,f x)≤(K:ℝ)*(∑ x∈B,f x):=by
 rw [zEp J L B hsub f,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro x hx
 exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hover x hx)) (hf x)
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical
namespace CriticalPercolation.GraphTopology
variable {X:Type*} [TopologicalSpace X] [DiscreteTopology X]
lemma vK:Continuous (fun p:(X → X) × X=>p.1 p.2):=
 continuous_prod_of_discrete_right.mpr fun x=>continuous_apply x
variable (Γ:SimpleGraph X)
def zCt (g:Γ ≃g Γ):(X → X) × (X → X):=(g,g.symm)
abbrev jP:TopologicalSpace (Γ ≃g Γ):=
 TopologicalSpace.induced (zCt Γ) inferInstance
local instance:TopologicalSpace (Γ ≃g Γ):=jP Γ
omit [DiscreteTopology X] in
lemma wP:IsEmbedding (zCt Γ) where
 eq_induced:=rfl
 injective:=by
  intro g h he
  apply RelIso.ext
  intro x
  exact congrFun (congrArg Prod.fst he) x
omit [DiscreteTopology X] in
lemma continuous_eval (x:X):Continuous (fun g:Γ ≃g Γ=>g x):=
 (continuous_apply x).comp (continuous_fst.comp (wP Γ).continuous)
omit [DiscreteTopology X] in
lemma zPf (x:X):Continuous (fun g:Γ ≃g Γ=>g.symm x):=
 (continuous_apply x).comp (continuous_snd.comp (wP Γ).continuous)
omit [TopologicalSpace X] [DiscreteTopology X] in
lemma zQk:Set.range (zCt Γ) =
    {p:(X → X) × (X → X) |
      (∀ x,p.2 (p.1 x)=x)∧(∀ x,p.1 (p.2 x)=x) ∧
      (∀ x y,Γ.Adj (p.1 x) (p.1 y) ↔ Γ.Adj x y)}:=by
  ext p
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g.symm_apply_apply,g.apply_symm_apply,fun _ _=>g.map_adj_iff⟩
  · rintro ⟨hleft,hright,hadj⟩
    refine ⟨{toEquiv:=⟨p.1,p.2,hleft,hright⟩,map_rel_iff':=fun {x y}=>hadj x y},?_⟩
    exact Prod.eta p
lemma zPu:IsClosed (Set.range (zCt Γ)):=by
 rw [zQk]
 simp only [Set.ofPred_and,Set.ofPred_forall]
 refine (isClosed_iInter fun x=>?_).inter ((isClosed_iInter fun x=>?_).inter
  (isClosed_iInter fun x=>isClosed_iInter fun y=>?_))
 ·change IsClosed {p:(X → X) × (X → X) | p.2 (p.1 x)=x}
  exact isClosed_eq ((vK (X:=X)).comp (continuous_snd.prodMk
   ((continuous_apply x).comp continuous_fst))) continuous_const
 ·change IsClosed {p:(X → X) × (X → X) | p.1 (p.2 x)=x}
  exact isClosed_eq ((vK (X:=X)).comp (continuous_fst.prodMk
   ((continuous_apply x).comp continuous_snd))) continuous_const
 ·change IsClosed {p:(X → X) × (X → X) | Γ.Adj (p.1 x) (p.1 y) ↔ Γ.Adj x y}
  exact (isClosed_discrete {p:X × X | Γ.Adj p.1 p.2 ↔ Γ.Adj x y}).preimage
   (show Continuous (fun p:(X → X) × (X → X)=>(p.1 x,p.1 y)) from
    ((continuous_apply x).comp continuous_fst).prodMk
     ((continuous_apply y).comp continuous_fst))
lemma zHs:IsClosedEmbedding (zCt Γ):=
 ⟨wP Γ,zPu Γ⟩
instance zVf:T2Space (Γ ≃g Γ):=(wP Γ).t2Space
instance zUb:IsTopologicalGroup (Γ ≃g Γ) where
 continuous_mul:=by
  apply (wP Γ).continuous_iff.mpr
  apply Continuous.prodMk
  ·apply continuous_pi
   intro x
   exact vK.comp
    (((continuous_fst.comp (wP Γ).continuous).comp continuous_fst).prodMk
     ((continuous_eval Γ x).comp continuous_snd))
  ·apply continuous_pi
   intro x
   exact vK.comp
    (((continuous_snd.comp (wP Γ).continuous).comp continuous_snd).prodMk
     ((zPf Γ x).comp continuous_fst))
 continuous_inv:=by
  apply (wP Γ).continuous_iff.mpr
  exact (continuous_snd.comp (wP Γ).continuous).prodMk
   (continuous_fst.comp (wP Γ).continuous)
lemma zJu (F:X → Set X) (hF:∀ x,(F x).Finite) :
  IsCompact {g:Γ ≃g Γ | (∀ x,g x∈F x)∧(∀ x,g.symm x∈F x)}:=by
 have hK:IsCompact {f:X → X | ∀ x,f x∈F x}:=
  isCompact_pi_infinite fun x=>(hF x).isCompact
 exact (zHs Γ).isCompact_preimage (hK.prod hK)
lemma zJj (x:X) (S:Set X) :
  IsClosed {g:Γ ≃g Γ | g x∈S}:=
 (isClosed_discrete S).preimage (continuous_eval Γ x)
lemma zRt (x:X) (S:Set X) :
  IsOpen {g:Γ ≃g Γ | g x∈S}:=
 (isOpen_discrete S).preimage (continuous_eval Γ x)
end CriticalPercolation.GraphTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical
namespace CriticalPercolation.GraphTopology
variable {X:Type*} (Γ:SimpleGraph X)
def zW (o:X) (r:ℕ):Set X:=
 {x | ∃ p:Γ.Walk o x,p.length≤r}
lemma qJ (o:X) (r:ℕ):o∈zW Γ o r:=
 ⟨SimpleGraph.Walk.nil,Nat.zero_le _⟩
lemma zMy {o x:X} {r:ℕ} (h:x∈zW Γ o r) :
  o∈zW Γ x r:=by
 obtain ⟨p,hp⟩:=h
 exact ⟨p.reverse,by simpa using hp⟩
lemma zJh {o x y:X} {r s:ℕ} (hx:x∈zW Γ o r)
  (hy:y∈zW Γ x s):y∈zW Γ o (r+s):=by
 obtain ⟨p,hp⟩:=hx
 obtain ⟨q,hq⟩:=hy
 exact ⟨p.append q,by simpa using Nat.add_le_add hp hq⟩
lemma yG (hl:∀ x,(Γ.neighborSet x).Finite) (o:X) (r:ℕ) :
  (zW Γ o r).Finite:=by
 induction r generalizing o with
 | zero=>
  apply (Set.finite_singleton o).subset
  rintro x ⟨p,hp⟩
  cases p with
  | nil=>exact Set.mem_singleton o
  | cons h p=>simp at hp
 | succ r ih=>
  apply ((Set.finite_singleton o).union ((hl o).biUnion fun x _=>ih x)).subset
  rintro x ⟨p,hp⟩
  cases p with
  | nil=>exact Or.inl rfl
  | @cons a b c h p=>
   right
   exact Set.mem_iUnion₂.mpr ⟨b,h,p,by simpa using hp⟩
lemma vR (g:Γ ≃g Γ) {o x:X} {r:ℕ}
  (h:x∈zW Γ o r):g x∈zW Γ (g o) r:=by
 obtain ⟨p,hp⟩:=h
 exact ⟨p.map g.toHom,by simpa using hp⟩
lemma zAb {o:X} {r:ℕ} (g:Γ ≃g Γ)
  (h:g o∈zW Γ o r):g.symm o∈zW Γ o r:=by
 have hh:=zMy Γ (vR Γ g.symm h)
 simpa using hh
variable [TopologicalSpace X] [DiscreteTopology X]
local instance:TopologicalSpace (Γ ≃g Γ):=jP Γ
lemma vM (hc:Γ.Connected)
  (hl:∀ x,(Γ.neighborSet x).Finite) (o:X) (r:ℕ) :
  IsCompact {g:Γ ≃g Γ | g o∈zW Γ o r}:=by
 have hp:∀ x,∃ p:Γ.Walk o x,True:=fun x=>by
  obtain ⟨p⟩:=hc o x
  exact ⟨p,trivial⟩
 choose p _ using hp
 let F:X → Set X:=fun x=>zW Γ o (r+(p x).length)
 have hfb:∀ (g:Γ ≃g Γ),g o∈zW Γ o r → ∀ x,g x∈F x:=by
  intro g hg x
  exact zJh Γ hg (vR Γ g ⟨p x,le_rfl⟩)
 apply (zJu Γ F (fun x=>yG Γ hl o _)).of_isClosed_subset
  (zJj Γ o _)
 intro g hg
 exact ⟨hfb g hg,hfb g.symm (zAb Γ g hg)⟩
lemma zHq (hc:Γ.Connected)
  (hl:∀ x,(Γ.neighborSet x).Finite) (o:X) :
  IsCompact {g:Γ ≃g Γ | g o=o}:=by
 apply (vM Γ hc hl o 0).of_isClosed_subset
  (isClosed_eq (continuous_eval Γ o) continuous_const)
 intro g hg
 change g o∈zW Γ o 0
 rw [hg]
 exact qJ Γ o 0
lemma zRu (o:X):IsOpen {g:Γ ≃g Γ | g o=o}:=
 zRt Γ o {o}
instance zTp:TotallyDisconnectedSpace (Γ ≃g Γ):=
 (wP Γ).isTotallyDisconnected_range.mp
  (isTotallyDisconnected_of_totallyDisconnectedSpace _)
lemma zGr (K:Set (Γ ≃g Γ)) (hK:IsCompact K) (o:X) :
  ((fun g:Γ ≃g Γ=>g o) '' K).Finite:=
 isCompact_iff_finite.mp (hK.image (continuous_eval Γ o))
end CriticalPercolation.GraphTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical Pointwise
namespace CriticalPercolation.GraphTopology
variable {X:Type*} (Γ:SimpleGraph X)
def zV (o:X) (r:ℕ):Set (Γ ≃g Γ):=
 {g | g o∈zW Γ o r}
lemma zNf (o:X):Monotone (zW Γ o):=by
 intro r s hrs x hx
 obtain ⟨p,hp⟩:=hx
 exact ⟨p,hp.trans hrs⟩
lemma jM (o:X) (r:ℕ):1∈zV Γ o r:=
 qJ Γ o r
lemma zKs {o:X} {r:ℕ} {g:Γ ≃g Γ} :
  g⁻¹∈zV Γ o r ↔ g∈zV Γ o r:=by
 constructor
 ·intro h
  change g o∈zW Γ o r
  simpa using zAb Γ g.symm h
 ·exact zAb Γ g
lemma zCa (o:X) (r s:ℕ) :
  zV Γ o r*zV Γ o s ⊆ zV Γ o (r+s):=by
 rintro g ⟨a,ha,b,hb,rfl⟩
 exact zJh Γ ha (vR Γ a hb)
end CriticalPercolation.GraphTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory Module Metric TopologicalSpace
open scoped Classical Topology
namespace CriticalPercolation.LocalProjective
variable (K V:Type*) [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]
abbrev NZ:={v:V // v≠0}
instance zVb:MulAction Kˣ (NZ V) where
 smul a v:=⟨(a:K)•(v:V),smul_ne_zero a.ne_zero v.property⟩
 one_smul v:=Subtype.ext (one_smul K (v:V))
 mul_smul a b v:=Subtype.ext (mul_smul (a:K) (b:K) (v:V))
instance zTx:ContinuousConstSMul Kˣ (NZ V):=
 ⟨fun _=>(continuous_const.smul continuous_subtype_val).subtype_mk _⟩
abbrev Space:=Quotient (MulAction.orbitRel Kˣ (NZ V))
def point (v:NZ V):Space K V:=Quotient.mk _ v
lemma xF:Surjective (point K V):=Quotient.mk_surjective
lemma zDh:Continuous (point K V):=continuous_quot_mk
lemma zBk:IsOpenQuotientMap (point K V):=
 MulAction.isOpenQuotientMap_quotientMk
variable {K V}
lemma zEi (v w:NZ V):point K V v=point K V w ↔
  ∃ a:K,a•(w:V)=(v:V):=by
 constructor
 ·intro he
  obtain ⟨a,ha⟩:=Quotient.exact he
  exact ⟨a,congrArg Subtype.val ha⟩
 ·rintro ⟨a,ha⟩
  have hane:a≠0:=by intro he; rw [he,zero_smul]at ha; exact v.property ha.symm
  apply Quotient.sound
  exact ⟨Units.mk0 a hane,Subtype.ext ha⟩
lemma zMd (v w:NZ V):point K V v=point K V w ↔
  ¬LinearIndependent K ![(v:V),(w:V)]:=by
 rw [zEi,linearIndependent_fin2]
 change (∃ a:K,a•(w:V)=(v:V)) ↔ ¬((w:V)≠0∧∀ a:K,a•(w:V)≠(v:V))
 constructor
 ·rintro ⟨a,ha⟩ h
  exact h.2 a ha
 ·intro h
  by_contra hn
  exact h ⟨w.property,fun a ha=>hn ⟨a,ha⟩⟩
instance zVe [CompleteSpace K]:T2Space (Space K V):=by
 apply (t2Space_iff_of_isOpenQuotientMap (zBk K V)).mpr
 have hc:Continuous (fun z:NZ V × NZ V=>![(z.1:V),(z.2:V)]):=by
  apply continuous_pi
  intro i
  fin_cases i <;> fun_prop
 convert (isOpen_setOfPred_linearIndependent (𝕜:=K) (E:=V) (ι:=Fin 2)).isClosed_compl.preimage hc using 1
 ext z
 exact zMd z.1 z.2
variable (K V)
instance zUv [ProperSpace K] [FiniteDimensional K V]:CompactSpace (Space K V):=by
 let:ProperSpace V:=FiniteDimensional.proper K V
 obtain ⟨c,hc⟩:=NormedField.exists_one_lt_norm K
 let r:ℝ:=1/‖c‖
 have hr:0<r:=div_pos zero_lt_one (lt_trans zero_lt_one hc)
 let C:Set V:={v | r≤‖v‖ ∧ ‖v‖≤1}
 have hC:IsCompact C:=by
  have he:C=Metric.closedBall (0:V) 1 ∩ {v | r≤‖v‖}:=by
   ext v
   simp only [C,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right,and_comm]
  rw [he]
  exact (isCompact_closedBall (0:V) 1).inter_right (isClosed_le continuous_const continuous_norm)
 let:CompactSpace C:=isCompact_iff_compactSpace.mp hC
 let f:C → NZ V:=fun v=>⟨v,fun he=>by
  have hh:=v.property.1
  rw [he,norm_zero]at hh
  exact hr.not_ge hh⟩
 have hf:Continuous f:=continuous_subtype_val.subtype_mk _
 apply Function.Surjective.compactSpace ((zDh K V).comp hf)
 intro q
 obtain ⟨v,rfl⟩:=xF K V q
 obtain ⟨a,ha,hlt,hle,_⟩:=rescale_to_shell hc zero_lt_one (x:=(v:V)) v.property
 let w:C:=⟨a•(v:V),hle,hlt.le⟩
 refine ⟨w,(zEi (f w) v).mpr ⟨a,rfl⟩⟩
instance zUe [ProperSpace K] [FiniteDimensional K V] :
  SecondCountableTopology (Space K V):=by
 let:ProperSpace V:=FiniteDimensional.proper K V
 exact ContinuousConstSMul.secondCountableTopology
instance zUn [ProperSpace K] [FiniteDimensional K V] :
  MetrizableSpace (Space K V):=inferInstance
end CriticalPercolation.LocalProjective
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
def yF (K H:Subgroup A):H ⧸ K.subgroupOf H ↪ A ⧸ K where
 toFun:=Quotient.map' Subtype.val (by
  intro a b h
  simpa only [QuotientGroup.leftRel_apply,Subgroup.mem_subgroupOf,Subgroup.coe_mul,Subgroup.coe_inv] using h)
 inj':=Quotient.ind₂' (by
  intro a b h
  change (QuotientGroup.mk a.val:A ⧸ K)=QuotientGroup.mk b.val at h
  apply QuotientGroup.eq.mpr
  change a.val⁻¹*b.val∈K
  exact QuotientGroup.eq.mp h)
@[simp] lemma zTa (K H:Subgroup A) (h:H) :
  yF K H (QuotientGroup.mk h)=QuotientGroup.mk h.val:=rfl
lemma zGu (K H:Subgroup A) :
  Set.range (yF K H)=(QuotientGroup.mk:A → A ⧸ K) '' (H:Set A):=by
 ext q
 constructor
 ·rintro ⟨x,rfl⟩
  obtain ⟨h,rfl⟩:=QuotientGroup.mk_surjective x
  exact ⟨h,h.property,rfl⟩
 ·rintro ⟨h,hh,rfl⟩
  exact ⟨QuotientGroup.mk (⟨h,hh⟩:H),rfl⟩
lemma zDy (K H:Subgroup A) :
  ((QuotientGroup.mk:A → A ⧸ K) '' (H:Set A)).Finite ↔ K.relIndex H≠0:=by
 rw [←zGu]
 rw [Set.finite_range_iff (yF K H).injective]
 change Finite (H ⧸ K.subgroupOf H) ↔ Nat.card (H ⧸ K.subgroupOf H)≠0
 exact ⟨fun h=>by let:=h; exact Nat.card_pos.ne',
  fun h=>(Nat.finite_of_card_ne_zero h)⟩
lemma zPb (K H:Subgroup A) (S:Set A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) (hf:∀ n,(ball K S n).Finite) :
  Bounded S (H:Set A) ↔ K.relIndex H≠0:=by
 rw [←zDy]
 exact ⟨zFe K S (H:Set A) hf,
  kV S K h1 hi hgen hK (H:Set A)⟩
lemma zFs (K H:Subgroup A) (T:Set H) (n:ℕ) :
  (yF K H) '' ball (K.subgroupOf H) T n=
   ball K (H.subtype '' T) n:=by
 rw [ball,Set.image_image,ball,←Set.image_pow]
 rw [Set.image_image]
 rfl
lemma zH.zKv {K:Subgroup A} {S:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hg:zH K S d) (H:Subgroup A) (T:Set H)
  (hT:Bounded S (H.subtype '' T)):zH (K.subgroupOf H) T d:=by
 have ht:=hg.zGz h1 hT
 have hf (n:ℕ):(ball (K.subgroupOf H) T n).Finite:=by
  apply Set.Finite.of_finite_image (f:=yF K H)
  rw [zFs]
  exact ht.1 n
  exact (yF K H).injective.injOn
 refine ⟨hf,?_⟩
 obtain ⟨C,hC⟩:=ht.2
 refine ⟨C,?_⟩
 intro R
 obtain ⟨n,hn,hb⟩:=hC R
 refine ⟨n,hn,?_⟩
 rw [←zFs,Set.ncard_image_of_injective _ (yF K H).injective]at hb
 exact hb
lemma xP {B:Type*} [Group B]
  (K:Subgroup A) (f:A →* B) (hK:(f '' (K:Set A)).Finite)
  (T:Set A) (hT:((QuotientGroup.mk:A → A ⧸ K) '' T).Finite) :
  (f '' T).Finite:=by
 obtain ⟨F,hF,hcov⟩:=(qF K T).mp hT
 apply ((hF.image f).mul hK).subset
 rintro _ ⟨t,ht,rfl⟩
 obtain ⟨a,ha,k,hk,rfl⟩:=hcov ht
 rw [map_mul]
 exact Set.mul_mem_mul ⟨a,ha,rfl⟩ ⟨k,hk,rfl⟩
lemma zEn (S:Set A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (H:Subgroup A) [H.FiniteIndex] :
  ∃ T:Set H,(1:H)∈T∧T⁻¹=T∧Subgroup.closure T=⊤∧Bounded S (H.subtype '' T):=by
 let:=H.fintypeQuotientOfFiniteIndex
 obtain ⟨R,hR,hR1⟩:=H.exists_isComplement_right 1
 have hRf:R.Finite:=by
  let:Fintype R:=Fintype.ofEquiv _ hR.rightQuotientEquiv
  exact Set.toFinite R
 let U:Set H:=(R*S).image (fun g=>⟨g*(hR.toRightFun g:A)⁻¹,hR.mul_inv_toRightFun_mem g⟩)
 have hUgen:Subgroup.closure U=⊤:=Subgroup.closure_mul_image_eq_top hR hR1 hgen
 have hUb:Bounded S (H.subtype '' U):=by
  have hRb:=zGa S h1 hi hgen hRf
  have hSb:Bounded S S:=⟨1,by simp⟩
  exact ((hRb.mul hSb).mul (hRb.inv hi)).mono (by
   rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
   exact Set.mul_mem_mul hg (Set.inv_mem_inv.mpr (hR.toRightFun g).property))
 let T:={1}∪(U∪U⁻¹)
 refine ⟨T,by simp [T],?_,?_,?_⟩
 ·simp [T,Set.union_inv,Set.union_comm]
 ·apply top_unique
  rw [←hUgen]
  exact Subgroup.closure_mono (by intro u hu; exact Or.inr (Or.inl hu))
 ·have he:H.subtype '' T={1}∪((H.subtype '' U)∪(H.subtype '' U)⁻¹):=by
   simp only [T,Set.image_union,Set.image_singleton,map_one,Set.image_inv]
  rw [he]
  exact (bounded_singleton S h1 hi hgen 1).union h1 (hUb.union h1 (hUb.inv hi))
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma zQt (N:Subgroup A):N.map (MulAut.conj (1:A)).toMonoidHom=N:=
 Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.normalizer (N:Set A)).one_mem
lemma zHw (N:Subgroup A) (g r:A) (h:r⁻¹*g∈(Subgroup.normalizer (N:Set A))) :
  N.map (MulAut.conj g).toMonoidHom=N.map (MulAut.conj r).toMonoidHom:=by
 have he:N.map (MulAut.conj (r⁻¹*g)).toMonoidHom=N:=Subgroup.mem_normalizer_iff_map_conj_eq.mp h
 have hh:=congrArg (fun P:Subgroup A=>P.map (MulAut.conj r).toMonoidHom) he
 rw [zCk,mul_inv_cancel_left]at hh
 exact hh
lemma zFm (K:Subgroup A) (S:Set A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) (hf:∀ n,(ball K S n).Finite) (g:A) :
  (K.map (MulAut.conj g).toMonoidHom).relIndex K≠0:=by
 have hk:=(zPb K (K.map (MulAut.conj g⁻¹).toMonoidHom) S h1 hi hgen hK hf).mp (hK.conj h1 hi hgen g⁻¹)
 have he:=Subgroup.relIndex_map_map_of_injective K (K.map (MulAut.conj g⁻¹).toMonoidHom) (f:=(MulAut.conj g).toMonoidHom) (MulAut.conj g).injective
 rw [zCk,mul_inv_cancel,zQt]at he
 rwa [he]
lemma zFi (K N:Subgroup A) (S:Set A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) (hf:∀ n,(ball K S n).Finite)
  (hN:N.relIndex K≠0) (g:A) :
  (N.map (MulAut.conj g).toMonoidHom).relIndex K≠0:=by
 apply Subgroup.relIndex_ne_zero_trans (K:=K.map (MulAut.conj g).toMonoidHom)
 ·rwa [Subgroup.relIndex_map_map_of_injective N K (MulAut.conj g).injective]
 ·exact zFm K S h1 hi hgen hK hf g
lemma jW (H N:Subgroup A)
  [H.FiniteIndex] (hHN:H≤(Subgroup.normalizer (N:Set A))) :
  (Set.range (fun g:A=>N.map (MulAut.conj g).toMonoidHom)).Finite:=by
 let:=H.fintypeQuotientOfFiniteIndex
 obtain ⟨R,hR,hR1⟩:=H.exists_isComplement_left 1
 have hRf:R.Finite:=by
  let:Fintype R:=Fintype.ofEquiv _ hR.leftQuotientEquiv
  exact Set.toFinite R
 apply (hRf.image (fun g=>N.map (MulAut.conj g).toMonoidHom)).subset
 rintro _ ⟨g,rfl⟩
 refine ⟨hR.toLeftFun g,(hR.toLeftFun g).property,?_⟩
 exact (zHw N g (hR.toLeftFun g) (hHN (hR.inv_toLeftFun_mul_mem g))).symm
lemma zH.zLj {K:Subgroup A} {S:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) (hg:zH K S d)
  (H N:Subgroup A) [H.FiniteIndex] (hHN:H≤(Subgroup.normalizer (N:Set A)))
  (hNb:Bounded S (N:Set A)) (hNi:N.relIndex K≠0) :
  ∃ M:Subgroup A,M.Normal∧Bounded S (M:Set A)∧M.relIndex K≠0:=by
 refine ⟨N.normalCore,inferInstance,hNb.mono N.normalCore_le,?_⟩
 let F:=Set.range (fun g:A=>N.map (MulAut.conj g).toMonoidHom)
 let:Finite F:=(jW H N hHN).to_subtype
 have he:N.normalCore=⨅ P:F,P.val:=by
  rw [Subgroup.normalCore_eq_iInf_map_conj]
  apply le_antisymm
  ·apply le_iInf
   rintro ⟨P,⟨g,rfl⟩⟩
   exact iInf_le _ g
  ·apply le_iInf
   intro g
   exact iInf_le (fun P:F=>P.val) (⟨N.map (MulAut.conj g).toMonoidHom,⟨g,rfl⟩⟩:F)
 rw [he]
 apply Subgroup.relIndex_iInf_ne_zero
 rintro ⟨P,⟨g,rfl⟩⟩
 exact zFi K N S h1 hi hgen hK hg.1 hNi g
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma kU (K L:Subgroup A) (hLK:L≤K)
  [Finite (K ⧸ L.subgroupOf K)] (S:Set A) (n:ℕ)
  (hf:(ball K S n).Finite) :
  (ball L S n).Finite∧(ball L S n).ncard≤(ball K S n).ncard*Nat.card (K ⧸ L.subgroupOf K):=by
 let e:=Subgroup.quotientEquivProdOfLE hLK
 have hsub:e '' ball L S n ⊆ ball K S n ×ˢ (Set.univ:Set (K ⧸ L.subgroupOf K)):=by
  rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨⟨g,hg,rfl⟩,Set.mem_univ _⟩
 have hprod:=hf.prod (Set.finite_univ:(Set.univ:Set (K ⧸ L.subgroupOf K)).Finite)
 have hfin:(ball L S n).Finite:=(hprod.subset hsub).of_finite_image e.injective.injOn
 refine ⟨hfin,?_⟩
 have hc:=Set.ncard_le_ncard hsub hprod
 rw [Set.ncard_image_of_injective _ e.injective,Set.ncard_prod,Set.ncard_univ]at hc
 exact hc
lemma zH.zQi {K L:Subgroup A} (hLK:L≤K)
  [Finite (K ⧸ L.subgroupOf K)] {S:Set A} {d:ℕ} (hg:zH K S d) :
  zH L S d:=by
 obtain ⟨hf,C,hC⟩:=hg
 refine ⟨fun n=>(kU K L hLK S n (hf n)).1,
  C*Nat.card (K ⧸ L.subgroupOf K),?_⟩
 intro R
 obtain ⟨n,hn,hbound⟩:=hC R
 refine ⟨n,hn,?_⟩
 have hh:=(kU K L hLK S n (hf n)).2
 calc
  _ ≤ (ball K S n).ncard*Nat.card (K ⧸ L.subgroupOf K):=hh
  _ ≤ (C*n^d)*Nat.card (K ⧸ L.subgroupOf K):=Nat.mul_le_mul_right _ hbound
  _=_:=by ring
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis
structure zS (X:Type*) where
 graph:SimpleGraph X
 connected:graph.Connected
 locallyFinite:∀ x,(graph.neighborSet x).Finite
 transitive:∀ x y,∃ g:graph ≃g graph,g x=y
 root:X
namespace zS
variable {X:Type*} (W:zS X)
abbrev Aut:=W.graph ≃g W.graph
def zD (x:X) (r:ℕ):Finset X:=(GraphTopology.yG W.graph W.locallyFinite x r).toFinset
abbrev ball (r:ℕ):=W.zD W.root r
@[simp] lemma wF {x y:X} {r:ℕ} :
  y∈W.zD x r ↔ y∈GraphTopology.zW W.graph x r:=(GraphTopology.yG W.graph W.locallyFinite x r).mem_toFinset
lemma zTq (x:X):Monotone (W.zD x):=by
 intro r s h y hy
 exact W.wF.mpr (GraphTopology.zNf W.graph x h (W.wF.mp hy))
lemma ball_mono:Monotone W.ball:=W.zTq W.root
lemma wW (x:X) (r:ℕ):x∈W.zD x r:=
 W.wF.mpr (GraphTopology.qJ W.graph x r)
lemma vJ {x y:X} {r:ℕ} (h:y∈W.zD x r):x∈W.zD y r:=
 W.wF.mpr (GraphTopology.zMy W.graph (W.wF.mp h))
lemma yE {x y z:X} {r s:ℕ} (hy:y∈W.zD x r) (hz:z∈W.zD y s) :
  z∈W.zD x (r+s):=
 W.wF.mpr (GraphTopology.zJh W.graph (W.wF.mp hy) (W.wF.mp hz))
lemma uR {x:X} {R r:ℕ} (hx:x∈W.ball R):W.zD x r⊆W.ball (R+r):=
 fun _ hy=>W.yE hx hy
lemma xH (r:ℕ):0<(W.ball r).card:=
 Finset.card_pos.mpr ⟨W.root,W.wW W.root r⟩
lemma yH (g:W.Aut) (x:X) (r:ℕ) :
  (W.zD x r).image g=W.zD (g x) r:=by
 ext y
 constructor
 ·intro hy
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
  exact W.wF.mpr (GraphTopology.vR W.graph g (W.wF.mp hz))
 ·intro hy
  refine Finset.mem_image.mpr ⟨g.symm y,?_,g.apply_symm_apply y⟩
  apply W.wF.mpr
  simpa using GraphTopology.vR W.graph g.symm (W.wF.mp hy)
lemma jN (x:X) (r:ℕ):(W.zD x r).card=(W.ball r).card:=by
 obtain ⟨g,rfl⟩:=W.transitive W.root x
 rw [←W.yH]
 exact Finset.card_image_of_injective _ g.injective
lemma yC (x:X):∃ n,x∈W.ball n:=by
 obtain ⟨p,hp,he⟩:=W.connected.exists_path_of_dist W.root x
 exact ⟨p.length,W.wF.mpr ⟨p,le_rfl⟩⟩
def length (x:X):ℕ:=W.graph.dist W.root x
lemma yD (x:X):x∈W.ball (W.length x):=by
 obtain ⟨p,_,hp⟩:=W.connected.exists_path_of_dist W.root x
 exact W.wF.mpr ⟨p,hp.le⟩
lemma length_le_iff {x:X} {n:ℕ}:W.length x≤n ↔ x∈W.ball n:=by
 constructor
 ·intro h; exact W.ball_mono h (W.yD x)
 ·intro h
  obtain ⟨p,hp⟩:=W.wF.mp h
  exact (SimpleGraph.dist_le p).trans hp
lemma zKc {x y:X} (h:W.graph.Adj x y) :
  W.length x≤W.length y+1∧W.length y≤W.length x+1:=by
 have h1:=W.connected.dist_triangle (u:=W.root) (v:=x) (w:=y)
 have h2:=W.connected.dist_triangle (u:=W.root) (v:=y) (w:=x)
 rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]at h1
 rw [SimpleGraph.dist_eq_one_iff_adj.mpr h.symm]at h2
 exact ⟨h2,h1⟩
lemma zSz (g:W.Aut) (x:X):W.length (g x)≤W.length (g W.root)+W.length x:=by
 apply W.length_le_iff.mpr
 apply W.yE (W.yD (g W.root))
 rw [←W.yH]
 exact Finset.mem_image.mpr ⟨x,W.yD x,rfl⟩
def zC (x:X):Finset X:=(W.locallyFinite x).toFinset
@[simp] lemma zQ {x y:X}:y∈W.zC x ↔ W.graph.Adj x y:=(W.locallyFinite x).mem_toFinset
lemma kJ (g:W.Aut) (x:X):(W.zC x).image g=W.zC (g x):=by
 ext y
 simp only [Finset.mem_image,W.zQ]
 constructor
 ·rintro ⟨z,hz,rfl⟩; exact g.map_adj_iff.mpr hz
 ·intro h; exact ⟨g.symm y,by simpa using g.symm.map_adj_iff.mpr h,g.apply_symm_apply y⟩
lemma yY (x:X):(W.zC x).card=(W.zC W.root).card:=by
 obtain ⟨g,rfl⟩:=W.transitive W.root x
 rw [←W.kJ]
 exact Finset.card_image_of_injective _ g.injective
abbrev degree:=(W.zC W.root).card
def energy (F:Finset X) (u:X → ℝ):=∑ x∈F,∑ y∈W.zC x,(u y-u x)^2
lemma energy_nonneg (F:Finset X) (u:X → ℝ):0≤W.energy F u:=by
 exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
lemma zCs {F H:Finset X} (h:F⊆H) (u:X → ℝ):W.energy F u≤W.energy H u:=by
 apply Finset.sum_le_sum_of_subset_of_nonneg h
 intros; exact Finset.sum_nonneg (fun _ _=>sq_nonneg _)
def wL (u:X → ℝ):Prop:=∀ x,(∑ y∈W.zC x,(u x-u y))=0
def wK (R:ℕ) (x:X):ℝ:=max 0 (2*(R:ℝ)-(W.length x:ℝ))
lemma zHx (R:ℕ) (x:X):0≤W.wK R x:=le_max_left _ _
lemma zKm (R:ℕ) {x:X} (hx:x∈W.ball R):(R:ℝ)≤W.wK R x:=by
 have hl:(W.length x:ℝ)≤R:=by exact_mod_cast W.length_le_iff.mpr hx
 exact (by linarith:(R:ℝ)≤2*R-W.length x).trans (le_max_right _ _)
lemma zGs (R:ℕ) {x:X} (hx:2*R≤W.length x):W.wK R x=0:=by
 have hl:2*(R:ℝ)≤W.length x:=by exact_mod_cast hx
 exact max_eq_left (by linarith)
lemma qD (R:ℕ) {x:X} (hx:W.wK R x≠0):W.length x<2*R:=by
 by_contra! h; exact hx (W.zGs R h)
lemma zQz (R:ℕ) {x y:X} (h:W.graph.Adj x y) :
  |W.wK R y-W.wK R x|≤1:=by
 obtain ⟨h1,h2⟩:=W.zKc h
 have h1':(W.length x:ℝ)≤(W.length y:ℝ)+1:=by exact_mod_cast h1
 have h2':(W.length y:ℝ)≤(W.length x:ℝ)+1:=by exact_mod_cast h2
 unfold wK
 rw [abs_le]
 constructor <;> rcases le_total 0 (2*(R:ℝ)-W.length y) with hx|hx <;>
  rcases le_total 0 (2*(R:ℝ)-W.length x) with hy|hy <;>
  simp only [max_eq_right hx,max_eq_left hx,max_eq_right hy,max_eq_left hy] <;> linarith
end zS
end CriticalPercolation.HomogeneousAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set
open scoped Classical BigOperators
namespace ActionOrbitTransport
variable (Λ X:Type*) [Group Λ] [MulAction Λ X]
structure zEx where
 roots:Finset X
 cover:∀ x:X,∃ u∈roots,∃ φ:Λ,φ•u=x
 unique:∀ u∈roots,∀ v∈roots,∀ φ:Λ,φ•u=v → u=v
abbrev zUh:=MulAction.orbitRel.Quotient Λ (X × X)
def wB (x y:X):zUh Λ X:=Quotient.mk'' (x,y)
def wX (x y:X):Set X:=MulAction.orbit (MulAction.stabilizer Λ x) y
def zK (x y:X):ℕ:=(wX Λ X x y).ncard
lemma wQ {x y z:X}:z∈wX Λ X x y ↔
  ∃ φ:Λ,φ•x=x∧φ•y=z:=by
 simp only [wX,MulAction.mem_orbit_iff]
 constructor
 ·rintro ⟨φ,hφ⟩
  exact ⟨φ,φ.property,hφ⟩
 ·rintro ⟨φ,hx,hy⟩
  exact ⟨⟨φ,hx⟩,hy⟩
lemma jZ {x y u v:X}:wB Λ X x y=wB Λ X u v ↔
  ∃ φ:Λ,φ•x=u∧φ•y=v:=by
 constructor
 ·intro h
  obtain ⟨φ,hφ⟩:=MulAction.mem_orbit_iff.mp (Quotient.exact h.symm)
  exact ⟨φ,congrArg Prod.fst hφ,congrArg Prod.snd hφ⟩
 ·rintro ⟨φ,hx,hy⟩
  apply Eq.symm
  apply Quotient.sound
  exact MulAction.mem_orbit_iff.mpr ⟨φ,Prod.ext hx hy⟩
lemma qL (φ:Λ) (x y:X) :
  wB Λ X (φ•x) (φ•y)=wB Λ X x y:=
 (jZ Λ X |>.mpr ⟨φ,rfl,rfl⟩).symm
lemma kZ (φ:Λ) (x y:X) :
  zK Λ X (φ•x) (φ•y)=zK Λ X x y:=by
 have heq:(fun z=>φ•z) '' wX Λ X x y =
   wX Λ X (φ•x) (φ•y):=by
  ext z
  constructor
  ·rintro ⟨w,hw,rfl⟩
   obtain ⟨ψ,hx,hy⟩:=(wQ Λ X).mp hw
   apply (wQ Λ X).mpr
   refine ⟨φ*ψ*φ⁻¹,?_,?_⟩
   ·simp only [mul_smul,inv_smul_smul,hx]
   ·simp only [mul_smul,inv_smul_smul,hy]
  ·intro hz
   obtain ⟨ψ,hx,hy⟩:=(wQ Λ X).mp hz
   refine ⟨φ⁻¹•z,?_,smul_inv_smul φ z⟩
   apply (wQ Λ X).mpr
   refine ⟨φ⁻¹*ψ*φ,?_,?_⟩
   ·simp only [mul_smul,hx,inv_smul_smul]
   ·simp only [mul_smul,hy]
 rw [zK,←heq,Set.ncard_image_of_injective _ (MulAction.injective φ)]
 rfl
namespace zEx
variable (R:zEx Λ X)
end zEx
end ActionOrbitTransport
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis
universe u v
variable {G:Type u} {X:Type v} [Group G] [MulAction G X]
open ActionOrbitTransport
lemma zCu (x y:X) :
  {w:X | wB G X x w=wB G X x y}=wX G X x y:=by
 ext w
 simp only [Set.mem_ofPred_eq]
 rw [eq_comm,jZ,wQ]
lemma vA (x y:X) :
  {w:X | wB G X w y=wB G X x y}=wX G X y x:=by
 ext w
 simp only [Set.mem_ofPred_eq]
 rw [eq_comm,jZ,wQ]
 exact exists_congr (fun g=>and_comm)
variable (ht:∀ x y:X,∃ g:G,g•x=y)
 (hf:∀ x y:X,(wX G X x y).Finite)
 (hu:∀ x y:X,zK G X x y=zK G X y x)
include ht hf in
lemma kK (o b x:X) :
  {y:X | wB G X x y=wB G X o b}.Finite:=by
 obtain ⟨g,rfl⟩:=ht o x
 rw [←qL G X g o b]
 simpa only [zCu] using hf (g•o) (g•b)
include ht hf in
lemma zBn (o b y:X) :
  {x:X | wB G X x y=wB G X o b}.Finite:=by
 obtain ⟨g,rfl⟩:=ht b y
 rw [←qL G X g o b,vA]
 exact hf (g•b) (g•o)
include ht hu in
lemma zQy (o b y:X) :
  {x:X | wB G X x y=wB G X o b}.ncard=zK G X o b:=by
 obtain ⟨g,rfl⟩:=ht b y
 rw [←qL G X g o b,vA]
 change zK G X (g•b) (g•o)=_
 rw [kZ,hu]
include ht hf hu in
lemma zNz (o b:X) (F Y:Finset X) (f:X → ℝ)
  (hn:∀ y∈Y,0≤f y)
  (hY:∀ x∈F,∀ y,wB G X x y=wB G X o b → y∈Y) :
  (∑ x∈F,∑ y∈(kK ht hf o b x).toFinset,f y) ≤
   (zK G X o b:ℝ)*∑ y∈Y,f y:=by
 have hr (x:X) (hx:x∈F) :
   ∑ y∈(kK ht hf o b x).toFinset,f y=
    ∑ y∈Y,if wB G X x y=wB G X o b then f y else 0:=by
  rw [←Finset.sum_filter]
  apply Finset.sum_congr
  ·ext y
   simp only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq,Finset.mem_filter]
   exact ⟨fun h=>⟨hY x hx y h,h⟩,And.right⟩
  ·intros; rfl
 rw [Finset.sum_congr rfl hr,Finset.sum_comm,Finset.mul_sum]
 apply Finset.sum_le_sum
 intro y hy
 rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
 apply mul_le_mul_of_nonneg_right _ (hn y hy)
 have hsub:F.filter (fun x=>wB G X x y=wB G X o b)⊆
   (zBn ht hf o b y).toFinset:=by
  intro x hx
  exact (zBn ht hf o b y).mem_toFinset.mpr (Finset.mem_filter.mp hx).2
 have hc:=Finset.card_le_card hsub
 rw [←Set.ncard_eq_toFinset_card _ (zBn ht hf o b y),zQy ht hu]at hc
 exact_mod_cast hc
end CriticalPercolation.HomogeneousAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open ActionOrbitTransport
variable {X:Type*} (W:zS X)
abbrev zGb:=MulAction.stabilizer W.Aut W.root
def frame (x:X):W.Aut:=(W.transitive W.root x).choose
lemma kL (x:X):W.frame x W.root=x:=(W.transitive W.root x).choose_spec
lemma zRr (x:X):W.frame x•W.root=x:=W.kL x
lemma vQ:∀ x y:X,∃ g:W.Aut,g•x=y:=W.transitive
lemma vE (x y:X):(wX W.Aut X x y).Finite:=by
 obtain ⟨p,_,_⟩:=W.connected.exists_path_of_dist x y
 apply (W.zD x p.length).finite_toSet.subset
 intro z hz
 obtain ⟨g,hgx,rfl⟩:=(wQ W.Aut X).mp hz
 change g x=x at hgx
 change g y∈W.zD x p.length
 apply W.wF.mpr
 simpa only [hgx] using GraphTopology.vR W.graph g (show y∈GraphTopology.zW W.graph x p.length from ⟨p,le_rfl⟩)
lemma yL (x y:X):0<zK W.Aut X x y:=by
 apply Set.ncard_pos (W.vE x y) |>.mpr
 exact ⟨y,(wQ W.Aut X).mpr ⟨1,one_smul _ _,one_smul _ _⟩⟩
lemma zAu (N:ℕ) (k:W.zGb) (x:X) (hx:x∈W.ball N):k•x∈W.ball N:=by
 have hk:k.val W.root=W.root:=k.property
 change k.val x∈W.zD W.root N
 rw [←hk,←W.yH]
 exact Finset.mem_image.mpr ⟨x,hx,rfl⟩
lemma zUj (b x:X) :
  (W.vE W.root b).toFinset.image (W.frame x)=
   (kK W.vQ W.vE W.root b x).toFinset:=by
 ext y
 simp only [Finset.mem_image,Set.Finite.mem_toFinset]
 constructor
 ·rintro ⟨z,hz,rfl⟩
  obtain ⟨k,hk,hz⟩:=(wQ W.Aut X).mp hz
  apply (jZ W.Aut X).mpr
  refine ⟨(W.frame x*k)⁻¹,?_,?_⟩
  ·have he:(W.frame x*k)•W.root=x:=by
    rw [mul_smul,hk]; exact W.kL x
   calc
    _=(W.frame x*k)⁻¹•((W.frame x*k)•W.root):=congrArg _ he.symm
    _=_:=inv_smul_smul _ _
  ·have he:(W.frame x*k)•b=W.frame x z:=by rw [mul_smul,hz]; rfl
   rw [←he,inv_smul_smul]
 ·intro hy
  obtain ⟨g,hx,hb⟩:=(jZ W.Aut X).mp hy
  refine ⟨(W.frame x)⁻¹•y,?_,smul_inv_smul (W.frame x) y⟩
  apply (wQ W.Aut X).mpr
  refine ⟨(g*W.frame x)⁻¹,?_,?_⟩
  ·have he:(g*W.frame x)•W.root=W.root:=by rw [mul_smul,W.zRr,hx]
   calc
    _=(g*W.frame x)⁻¹•((g*W.frame x)•W.root):=congrArg _ he.symm
    _=_:=inv_smul_smul _ _
  ·rw [mul_inv_rev,mul_smul,←hb,inv_smul_smul]
lemma zTs {H:Type*} [Group H] [Fintype H]
  (N:ℕ) (r:H → W.zGb)
  (hm:∀ a b x,x∈W.ball N → r (a*b)•x=r a•(r b•x))
  (hs:∀ k:W.zGb,∃ h:H,∀ x∈W.ball N,r h•x=k•x)
  (b:X) (hb:b∈W.ball N) (x:X) (f:X → ℝ) :
  (zK W.Aut X W.root b:ℝ)*(∑ h:H,f (W.frame x (r h•b)))=
   (Fintype.card H:ℝ)*∑ y∈(kK W.vQ W.vE W.root b x).toFinset,f y:=by
 have hh:=zKx (G:=W.zGb) (W.ball N:Set X) r hm hs b hb
  (W.vE W.root b) (fun z=>f (W.frame x z))
 change (zK W.Aut X W.root b:ℝ)*_= _ at hh
 rw [←W.zUj,Finset.sum_image]
 ·exact hh
 ·intro a _ b _ he; exact (W.frame x).injective he
lemma zQu
  (hu:∀ x y,zK W.Aut X x y=zK W.Aut X y x)
  {H:Type*} [Group H] [Fintype H] (N:ℕ) (r:H → W.zGb)
  (hm:∀ a b x,x∈W.ball N → r (a*b)•x=r a•(r b•x))
  (hs:∀ k:W.zGb,∃ h:H,∀ x∈W.ball N,r h•x=k•x)
  (b:X) (hb:b∈W.ball N) (R:ℕ) (f:X → ℝ) (hf:∀ x,0≤f x) :
  (∑ x∈W.ball R,∑ h:H,f (W.frame x (r h•b)))≤
   (Fintype.card H:ℝ)*∑ y∈W.ball (R+N),f y:=by
 have hrow:=zNz W.vQ W.vE hu W.root b
  (W.ball R) (W.ball (R+N)) f (fun y _=>hf y) (by
   intro x hx y hy
   obtain ⟨g,hgx,hgy⟩:=(jZ W.Aut X).mp hy
   change g x=W.root at hgx
   change g y=b at hgy
   have hyx:y∈W.zD x N:=by
    have hbx:g y∈W.zD (g x) N:=by rw [hgx,hgy]; exact hb
    rw [←W.yH]at hbx
    obtain ⟨z,hz,hze⟩:=Finset.mem_image.mp hbx
    exact (g.injective hze) ▸ hz
   exact W.yE hx hyx)
 have he:(zK W.Aut X W.root b:ℝ)*
   (∑ x∈W.ball R,∑ h:H,f (W.frame x (r h•b)))=
   (Fintype.card H:ℝ)*∑ x∈W.ball R,
    ∑ y∈(kK W.vQ W.vE W.root b x).toFinset,f y:=by
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simpa only [Finset.mul_sum] using W.zTs N r hm hs b hb x f
 have hi:=mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg (Fintype.card H))
 rw [←he]at hi
 have hp:(0:ℝ)<zK W.Aut X W.root b:=by exact_mod_cast W.yL W.root b
 nlinarith
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical
namespace Subgroup
open scoped _root_.Subgroup
variable {Γ:Type*} [Group Γ]
def vP (A B:Subgroup Γ):ℝ:=(B.relIndex A:ℝ)/(A.relIndex B:ℝ)
lemma qE {I A B:Subgroup Γ} (hIA:I ≤ A) (hIB:I ≤ B)
  (hI:I.relIndex A ≠ 0) :
  vP A B=(I.relIndex A:ℝ)/(I.relIndex B:ℝ):=by
 have ha:=_root_.Subgroup.relIndex_mul_relIndex I (A ⊓ B) A (le_inf hIA hIB) inf_le_left
 have hb:=_root_.Subgroup.relIndex_mul_relIndex I (A ⊓ B) B (le_inf hIA hIB) inf_le_right
 have hi:I.relIndex (A ⊓ B) ≠ 0:=by
  intro hi
  rw [hi,zero_mul]at ha
  exact hI ha.symm
 have hir:(I.relIndex (A ⊓ B):ℝ) ≠ 0:=Nat.cast_ne_zero.mpr hi
 rw [_root_.Subgroup.inf_relIndex_left]at ha
 rw [_root_.Subgroup.inf_relIndex_right]at hb
 unfold vP
 calc
  _=((I.relIndex (A ⊓ B):ℝ)*(B.relIndex A:ℝ)) /
    ((I.relIndex (A ⊓ B):ℝ)*(A.relIndex B:ℝ)):=
   (mul_div_mul_left _ _ hir).symm
  _=_:=by simp only [← Nat.cast_mul,ha,hb]
lemma zNy (A B C:Subgroup Γ)
  (hab:A.relIndex B ≠ 0) (hba:B.relIndex A ≠ 0)
  (hca:C.relIndex A ≠ 0) (hcb:C.relIndex B ≠ 0) :
  vP A B*vP B C=vP A C:=by
 let I:=A ⊓ B ⊓ C
 have hIA:I ≤ A:=inf_le_left.trans inf_le_left
 have hIB:I ≤ B:=inf_le_left.trans inf_le_right
 have hIC:I ≤ C:=inf_le_right
 have hI0A:I.relIndex A ≠ 0:=
  _root_.Subgroup.relIndex_inf_ne_zero (by simpa only [_root_.Subgroup.inf_relIndex_left] using hba) hca
 have hI0B:I.relIndex B ≠ 0:=
  _root_.Subgroup.relIndex_inf_ne_zero (by simpa only [_root_.Subgroup.inf_relIndex_right] using hab) hcb
 rw [qE hIA hIB hI0A,qE hIB hIC hI0B,
  qE hIA hIC hI0A]
 exact div_mul_div_cancel₀ (Nat.cast_ne_zero.mpr hI0B)
lemma zQq (A:Subgroup Γ):vP A A=1:=by
 simp [vP]
end Subgroup
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open ActionOrbitTransport
variable {X:Type*} (W:zS X)
def zH (d:ℕ):Prop:=∃ C:ℕ,∀ R:ℕ,∃ n≥R,(W.ball n).card≤C*n^d
lemma wV
  (d:ℕ) (hg:W.zH d) (L:ℕ) (hL:0<L)
  (hlo:∀ n:ℕ,2^n ≤ (W.ball (L*n^2)).card):False:=by
 obtain ⟨C,hC⟩:=hg
 obtain ⟨N,hN⟩:=SparseGrowth.xX (C*(4*L)^d) (2*d)
 obtain ⟨r,hr,hbound⟩:=hC (L*(max N 1)^2)
 let n:=Nat.sqrt (r/L)
 have hn:max N 1 ≤ n:=Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hL).mpr (by
  simpa only [Nat.mul_comm] using hr))
 have hn1:1 ≤ n:=(le_max_right N 1).trans hn
 have hnr:L*n^2 ≤ r:=by
  calc
   _ ≤ L*(r/L):=Nat.mul_le_mul_left L (Nat.sqrt_le' (r/L))
   _ ≤ r:=by simpa only [Nat.mul_comm] using Nat.div_mul_le_self r L
 have hrn:r ≤ (4*L)*n^2:=by
  have ht:=Nat.lt_mul_div_succ r hL
  have hs:r/L+1 ≤ (n+1)^2:=Nat.succ_le_of_lt (Nat.lt_succ_sqrt' (r/L))
  have hs':(n+1)^2 ≤ 4*n^2:=by nlinarith
  have hj:=(Nat.mul_le_mul_left L hs).trans (Nat.mul_le_mul_left L hs')
  nlinarith
 have hu:2^n ≤ (C*(4*L)^d)*n^(2*d):=by
  calc
   _ ≤ (W.ball (L*n^2)).card:=hlo n
   _ ≤ (W.ball r).card:=Finset.card_le_card (W.ball_mono hnr)
   _ ≤ C*r^d:=hbound
   _ ≤ C*((4*L)*n^2)^d:=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn d)
   _=(C*(4*L)^d)*n^(2*d):=by rw [mul_pow,pow_mul]; ring
 exact (not_le_of_gt (hN n ((le_max_left N 1).trans hn))) hu
lemma zCn (x y:X):zK W.Aut X x y=
  (MulAction.stabilizer W.Aut y).relIndex (MulAction.stabilizer W.Aut x):=by
 have he:(MulAction.stabilizer W.Aut y).subgroupOf (MulAction.stabilizer W.Aut x)=
   MulAction.stabilizer (MulAction.stabilizer W.Aut x) y:=by ext g; rfl
 rw [Subgroup.relIndex,he,MulAction.index_stabilizer]
 rfl
def ratio (x y:X):ℝ:=(zK W.Aut X x y:ℝ)/(zK W.Aut X y x:ℝ)
lemma zGy (x y:X):W.ratio x y=
  Subgroup.vP (MulAction.stabilizer W.Aut x) (MulAction.stabilizer W.Aut y):=by
 simp only [ratio,W.zCn,Subgroup.vP]
lemma ratio_pos (x y:X):0<W.ratio x y:=
 div_pos (Nat.cast_pos.mpr (W.yL x y)) (Nat.cast_pos.mpr (W.yL y x))
lemma zJd (x y z:X):W.ratio x y*W.ratio y z=W.ratio x z:=by
 simp only [W.zGy]
 apply Subgroup.zNy
 all_goals
  rw [←W.zCn]
  exact ne_of_gt (W.yL _ _)
lemma zNx (x:X):W.ratio x x=1:=by
 rw [W.zGy,Subgroup.zQq]
lemma zPm (g:W.Aut) (x y:X):W.ratio (g x) (g y)=W.ratio x y:=by
 change W.ratio (g•x) (g•y)=_
 simp only [ratio,kZ]
lemma ratio_pow (g:W.Aut) (x:X) (n:ℕ):W.ratio x ((g^n) x)=(W.ratio x (g x))^n:=by
 induction n with
 | zero=>change W.ratio x x=(W.ratio x (g x))^0; rw [W.zNx,pow_zero]
 | succ n ih=>
  have he:(g^(n+1)) x=(g^n) (g x):=by rw [pow_succ]; rfl
  rw [he,←W.zJd x ((g^n) x),W.zPm,ih,pow_succ]
lemma zTf (g:W.Aut) (x:X) (L:ℕ) (hl:g x∈W.zD x L) (n:ℕ) :
  (g^n) x∈W.zD x (n*L):=by
 induction n with
 | zero=>change x∈W.zD x (0*L); simpa only [Nat.zero_mul] using W.wW x 0
 | succ n ih=>
  have hstep:(g^n) (g x)∈W.zD ((g^n) x) L:=by
   rw [←W.yH]
   exact Finset.mem_image.mpr ⟨g x,hl,rfl⟩
  have hh:=W.yE ih hstep
  have he:(g^(n+1)) x=(g^n) (g x):=by rw [pow_succ]; rfl
  simpa only [Nat.add_mul,Nat.one_mul,←he] using hh
lemma zMg (g:W.Aut) (x:X) (L:ℕ) (hl:g x∈W.zD x L) (n:ℕ) :
  (W.ratio x (g x))^n≤((W.ball (n*L)).card:ℝ):=by
 rw [←W.ratio_pow]
 have hr:W.ratio x ((g^n) x)≤(zK W.Aut X x ((g^n) x):ℝ):=by
  apply div_le_self (Nat.cast_nonneg _)
  exact_mod_cast W.yL ((g^n) x) x
 apply hr.trans
 have hsub:wX W.Aut X x ((g^n) x)⊆(W.zD x (n*L):Set X):=by
  intro y hy
  obtain ⟨k,hk,rfl⟩:=(wQ W.Aut X).mp hy
  change k x=x at hk
  change k ((g^n) x)∈W.zD x (n*L)
  simpa only [hk] using W.wF.mpr
   (GraphTopology.vR W.graph k (W.wF.mp (W.zTf g x L hl n)))
 have hc:=Set.ncard_le_ncard hsub (W.zD x (n*L)).finite_toSet
 rw [Set.ncard_coe_finset,W.jN x (n*L)]at hc
 exact_mod_cast hc
lemma zPp (d:ℕ) (hg:W.zH d) (x y:X):W.ratio x y≤1:=by
 by_contra! hr
 obtain ⟨g,hgxy⟩:=W.transitive x y
 obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (2:ℝ) hr
 let a:=g^k
 have ha:2≤W.ratio x (a x):=by
  dsimp [a]
  rw [W.ratio_pow,hgxy]
  exact hk.le
 obtain ⟨p,_,_⟩:=W.connected.exists_path_of_dist x (a x)
 let L:=max p.length 1
 have him:a x∈W.zD x L:=W.wF.mpr ⟨p,le_max_left _ _⟩
 apply W.wV d hg L (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
 intro n
 have hb:=W.zMg a x L him n
 have he:(2:ℝ)^n≤((W.ball (n*L)).card:ℝ):=
  (pow_le_pow_left₀ (by norm_num) ha n).trans hb
 have hh:2^n≤(W.ball (n*L)).card:=by exact_mod_cast he
 apply hh.trans (Finset.card_le_card (W.ball_mono ?_))
 have hn:n≤n^2:=by nlinarith
 nlinarith
theorem zPx (d:ℕ) (hg:W.zH d) (x y:X) :
  zK W.Aut X x y=zK W.Aut X y x:=by
 have h1:=W.zPp d hg x y
 have h2:=W.zPp d hg y x
 have hp:(0:ℝ)<zK W.Aut X y x:=by exact_mod_cast W.yL y x
 have hq:(0:ℝ)<zK W.Aut X x y:=by exact_mod_cast W.yL x y
 dsimp [ratio]at h1 h2
 have he:(zK W.Aut X x y:ℝ)=(zK W.Aut X y x:ℝ):=by
  apply le_antisymm
  ·exact (div_le_one hp).mp h1
  ·exact (div_le_one hq).mp h2
 exact_mod_cast he
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
structure Presentation (A:Type*) [Group A] where
 K:Subgroup A
 S:Set A
 one_mem:(1:A)∈S
 inv_eq:S⁻¹=S
 generates:Subgroup.closure S=⊤
 left_stable:(K:Set A)*S⊆S
namespace Presentation
variable (P:Presentation A)
abbrev X:=A ⧸ P.K
abbrev projection (a:A):P.X:=QuotientGroup.mk a
abbrev root:P.X:=P.projection 1
def graph:SimpleGraph P.X where
 Adj x y:=x≠y∧∃ g:A,∃ s∈P.S,P.projection g=x∧P.projection (g*s)=y
 symm:=⟨by
  rintro x y ⟨hne,g,s,hs,rfl,rfl⟩
  refine ⟨hne.symm,g*s,s⁻¹,?_,rfl,?_⟩
  ·rw [←P.inv_eq]; exact Set.inv_mem_inv.mpr hs
  ·simp⟩
 loopless:=⟨by intro x h; exact h.1 rfl⟩
lemma zRv (g:A) (y:P.X) :
  P.graph.Adj (P.projection g) y ↔ P.projection g≠y∧∃ s∈P.S,P.projection (g*s)=y:=by
 constructor
 ·rintro ⟨hne,h,s,hs,hh,he⟩
  have hk:g⁻¹*h∈P.K:=QuotientGroup.eq.mp hh.symm
  refine ⟨hne,(g⁻¹*h)*s,P.left_stable (Set.mul_mem_mul hk hs),?_⟩
  simpa only [mul_assoc,mul_inv_cancel_left] using he
 ·rintro ⟨hne,s,hs,he⟩; exact ⟨hne,g,s,hs,rfl,he⟩
lemma zTg (a:A) (x y:P.X) :
  P.graph.Adj (a•x) (a•y) ↔ P.graph.Adj x y:=by
 have hf (b:A) {x y:P.X} (h:P.graph.Adj x y) :
   P.graph.Adj (b•x) (b•y):=by
  obtain ⟨hne,g,s,hs,rfl,rfl⟩:=h
  refine ⟨fun he=>hne (smul_left_cancel b he),b*g,s,hs,rfl,?_⟩
  change P.projection ((b*g)*s)=P.projection (b*(g*s))
  rw [mul_assoc]
 constructor
 ·intro h; simpa using hf a⁻¹ h
 ·exact hf a
def zHn (a:A):P.graph ≃g P.graph where
 toEquiv:=MulAction.toPerm a
 map_rel_iff':=P.zTg a _ _
def actionHom:A →* (P.graph ≃g P.graph) where
 toFun:=P.zHn
 map_one':=by ext x; exact one_smul A x
 map_mul' a b:=by ext x; exact mul_smul a b x
@[simp] lemma zUz (a b:A):P.zHn a (P.projection b)=P.projection (a*b):=rfl
lemma zQc (a:A):P.graph.Reachable P.root (P.projection a):=by
 have ha:a∈Subgroup.closure P.S:=P.generates.symm ▸ Subgroup.mem_top a
 induction ha using Subgroup.closure_induction with
 | mem a ha=>
  by_cases he:P.root=P.projection a
  ·rw [←he]
  ·apply SimpleGraph.Adj.reachable
   exact ⟨he,1,a,ha,rfl,by simp⟩
 | one=>exact .refl _
 | mul a b _ _ ha hb=>
  have hh:=hb.map (P.zHn a).toHom
  change P.graph.Reachable (P.projection (a*1)) (P.projection (a*b)) at hh
  simp only [mul_one]at hh
  exact ha.trans hh
 | inv a _ ha=>
  have hh:=ha.symm.map (P.zHn a⁻¹).toHom
  change P.graph.Reachable (P.projection (a⁻¹*a)) (P.projection (a⁻¹*1)) at hh
  simpa using hh
lemma connected:P.graph.Connected:=by
 constructor
 ·intro x y
  induction x using Quotient.inductionOn with | _ a=>
   induction y using Quotient.inductionOn with | _ b=>
    exact (P.zQc a).symm.trans (P.zQc b)
lemma zRc (a:A):P.graph.neighborSet (P.projection a)⊆
  (fun x:P.X=>a•x) '' ball P.K P.S 1:=by
 intro y hy
 obtain ⟨hne,s,hs,rfl⟩:=(P.zRv a y).mp hy
 exact ⟨P.projection s,⟨s,by simpa using hs,rfl⟩,rfl⟩
lemma locallyFinite (hf:(ball P.K P.S 1).Finite):∀ x,(P.graph.neighborSet x).Finite:=by
 intro x
 induction x using Quotient.inductionOn with | _ a=>
  exact (hf.image (fun x:P.X=>a•x)).subset (P.zRc a)
lemma transitive (x y:P.X):∃ g:P.graph ≃g P.graph,g x=y:=by
 induction x using Quotient.inductionOn with | _ a=>
  induction y using Quotient.inductionOn with | _ b=>
   exact ⟨P.zHn (b*a⁻¹),by simp⟩
def zNp (hf:(ball P.K P.S 1).Finite):HomogeneousAnalysis.zS P.X:=
 ⟨P.graph,P.connected,P.locallyFinite hf,P.transitive,P.root⟩
lemma zSx {x y:P.X} (p:P.graph.Walk x y) :
  ∀ g:A,P.projection g=x → ∃ h∈P.S^p.length,P.projection (g*h)=y:=by
 induction p with
 | nil=>intro g hg; exact ⟨1,by simp,by simpa using hg⟩
 | @cons x y z h p ih=>
  intro g hg
  obtain ⟨_,s,hs,he⟩:=(P.zRv g y).mp (hg ▸ h)
  obtain ⟨t,ht,hz⟩:=ih (g*s) he
  refine ⟨s*t,?_,?_⟩
  ·rw [SimpleGraph.Walk.length_cons,pow_succ']
   exact Set.mul_mem_mul hs ht
  ·simpa only [mul_assoc] using hz
lemma zRe (n:ℕ):GraphTopology.zW P.graph P.root n⊆ball P.K P.S n:=by
 rintro y ⟨p,hp⟩
 obtain ⟨h,hh,he⟩:=P.zSx p 1 rfl
 exact ⟨h,Set.pow_subset_pow_right P.one_mem hp hh,by simpa using he⟩
lemma zPv (d:ℕ) (hg:zH P.K P.S d) :
  (P.zNp (hg.1 1)).zH d:=by
 obtain ⟨hf,C,hC⟩:=hg
 refine ⟨C,?_⟩
 intro R
 obtain ⟨n,hn,hbound⟩:=hC R
 refine ⟨n,hn,?_⟩
 have hs:((P.zNp (hf 1)).ball n:Set P.X)⊆ball P.K P.S n:=by
  intro y hy
  exact P.zRe n ((P.zNp (hf 1)).wF.mp hy)
 have hc:=Set.ncard_le_ncard hs (hf n)
 rw [Set.ncard_coe_finset]at hc
 exact hc.trans hbound
end Presentation
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A B:Type*} [Group A] [Group B]
lemma zKb (K:Subgroup A) (T:Set A)
  (hf:((QuotientGroup.mk:A → A ⧸ K) '' T).Finite) :
  ∃ F:Set A,F.Finite∧F.ncard=((QuotientGroup.mk:A → A ⧸ K) '' T).ncard∧T⊆F*(K:Set A):=by
 let Q:=(QuotientGroup.mk:A → A ⧸ K) '' T
 have hh:∀ q∈Q,∃ a∈T,(QuotientGroup.mk a:A ⧸ K)=q:=fun q hq=>hq
 choose a ha he using hh
 let F:=Set.range (fun q:Q=>a q.val q.property)
 let:Finite Q:=hf.to_subtype
 have hi:Injective (fun q:Q=>a q.val q.property):=by
  intro q r h
  apply Subtype.ext
  rw [←he q.val q.property,←he r.val r.property]
  exact congrArg (QuotientGroup.mk:A → A ⧸ K) h
 refine ⟨F,Set.finite_range _,?_,?_⟩
 ·rw [Set.ncard_range_of_injective hi]
  rfl
 ·intro t ht
  let q:Q:=⟨QuotientGroup.mk t,⟨t,ht,rfl⟩⟩
  refine ⟨a q.val q.property,⟨q,rfl⟩,(a q.val q.property)⁻¹*t,?_,by simp⟩
  exact QuotientGroup.eq.mp (he q.val q.property)
lemma zQn (K:Subgroup A) (f:A →* B) (hK:(f '' (K:Set A)).Finite)
  (T:Set A) (hT:((QuotientGroup.mk:A → A ⧸ K) '' T).Finite) :
  (f '' T).ncard≤((QuotientGroup.mk:A → A ⧸ K) '' T).ncard*(f '' (K:Set A)).ncard:=by
 obtain ⟨F,hF,hFc,hcov⟩:=zKb K T hT
 have hs:f '' T⊆(f '' F)*(f '' (K:Set A)):=by
  rintro _ ⟨t,ht,rfl⟩
  obtain ⟨a,ha,k,hk,rfl⟩:=hcov ht
  rw [map_mul]
  exact Set.mul_mem_mul ⟨a,ha,rfl⟩ ⟨k,hk,rfl⟩
 calc
  _ ≤ ((f '' F)*(f '' (K:Set A))).ncard:=Set.ncard_le_ncard hs ((hF.image f).mul hK)
  _ ≤ (f '' F).ncard*(f '' (K:Set A)).ncard:=by
   have hh:=@Finset.card_mul_le B _ _ (hF.image f).toFinset hK.toFinset
   simpa only [←Set.ncard_coe_finset,Finset.coe_mul,Set.Finite.coe_toFinset] using hh
  _ ≤ F.ncard*(f '' (K:Set A)).ncard:=Nat.mul_le_mul_right _ (Set.ncard_image_le hF)
  _=_:=by rw [hFc]
lemma zH.zRf {K:Subgroup A} {S:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤) (hg:zH K S d)
  (f:A →* B) (hf:Surjective f) (hK:(f '' (K:Set A)).Finite) :
  SparseGrowth.zB B d:=by
 have hSf:(f '' S).Finite:=xP K f hK S (by simpa only [ball,pow_one] using hg.1 1)
 refine ⟨f '' S,hSf,⟨1,h1,map_one f⟩,?_,?_,?_,?_⟩
 ·rw [←Set.image_inv,hi]
 ·rw [←MonoidHom.map_closure,hgen]
  exact Subgroup.map_top_of_surjective f hf
 ·exact hg.2.choose*(f '' (K:Set A)).ncard
 ·intro R
  obtain ⟨n,hn,hb⟩:=hg.2.choose_spec R
  refine ⟨n,hn,?_⟩
  rw [←Set.image_pow]
  calc
   _ ≤ (ball K S n).ncard*(f '' (K:Set A)).ncard:=zQn K f hK (S^n) (hg.1 n)
   _ ≤ (hg.2.choose*n^d)*(f '' (K:Set A)).ncard:=Nat.mul_le_mul_right _ hb
   _=_:=by ring
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma zMv (K:Subgroup A) (S:Set A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) :
  ∃ P:Presentation A,P.K=K∧Bounded S P.S∧S⊆P.S:=by
 let T:=(K:Set A)*S*(K:Set A)
 have hs:S⊆T:=by
  intro s hs
  have hh:=Set.mul_mem_mul (Set.mul_mem_mul K.one_mem hs) K.one_mem
  simpa only [one_mul,mul_one] using hh
 have hT1:(1:A)∈T:=hs h1
 have hTi:T⁻¹=T:=by
  dsimp [T]
  rw [mul_inv_rev,mul_inv_rev,inv_coe_set,hi,mul_assoc]
 have hTgen:Subgroup.closure T=⊤:=top_unique (hgen ▸ Subgroup.closure_mono hs)
 have hleft:(K:Set A)*T⊆T:=by
  rintro _ ⟨k,hk,_,⟨_,⟨l,hl,s,hs,rfl⟩,m,hm,rfl⟩,rfl⟩
  have hh:=Set.mul_mem_mul (Set.mul_mem_mul (K.mul_mem hk hl) hs) hm
  simpa only [T,mul_assoc] using hh
 refine ⟨⟨K,T,hT1,hTi,hTgen,hleft⟩,rfl,?_,hs⟩
 exact (hK.mul ⟨1,by simp⟩).mul hK
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
variable {X:Type*} (W:zS X)
lemma uU (J:Finset X) (r:ℕ)
  (hJ:(J:Set X).PairwiseDisjoint (fun a=>W.zD a r))
  (F:Finset X) (hF:∀ a∈J,W.zD a r⊆F) :
  J.card*(W.ball r).card≤F.card:=by
 calc
  _=∑ a∈J,(W.zD a r).card:=by simp only [W.jN,Finset.sum_const_nat]
  _=(J.biUnion (fun a=>W.zD a r)).card:=(Finset.card_biUnion hJ).symm
  _ ≤ _:=Finset.card_le_card (by
   intro x hx
   obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hx
   exact hF a ha hx)
theorem jY (R r:ℕ) :
  ∃ J:Finset X,J⊆W.ball R ∧
   (J:Set X).PairwiseDisjoint (fun a=>W.zD a r) ∧
   J.card*(W.ball r).card≤(W.ball (R+r)).card ∧
   ∀ x∈W.ball R,∃ a∈J,x∈W.zD a (2*r):=by
 let C:Finset (Finset X):=(W.ball R).powerset.filter
  (fun (J:Finset X)=>(J:Set X).PairwiseDisjoint (fun a=>W.zD a r))
 obtain ⟨J,hJmax⟩:=C.exists_maximal <| Finset.filter_nonempty_iff.mpr
  ⟨∅,Finset.empty_mem_powerset _,by simp⟩
 simp only [C,Finset.mem_filter,Finset.mem_powerset]at hJmax
 obtain ⟨hJR,hJ⟩:=hJmax.1
 refine ⟨J,hJR,hJ,W.uU J r hJ _ (fun a ha=>W.uR (hJR ha)),?_⟩
 intro x hx
 by_cases hxJ:x∈J
 ·exact ⟨x,hxJ,W.wW _ _⟩
 by_cases! hd:∀ a∈J,Disjoint (W.zD x r) (W.zD a r)
 ·exact False.elim (hJmax.not_gt
   ⟨Finset.insert_subset_iff.mpr ⟨hx,hJR⟩,by
    rw [Finset.coe_insert]
    exact hJ.insert (fun a ha _=>hd a ha)⟩
   (Finset.ssubset_insert hxJ))
 ·obtain ⟨a,ha,hd⟩:=hd
  obtain ⟨y,hyx,hya⟩:=Finset.not_disjoint_iff.mp hd
  refine ⟨a,ha,?_⟩
  simpa only [show r+r=2*r by omega] using W.yE hya (W.vJ hyx)
lemma zEj (J:Finset X) (r t K:ℕ)
  (hJ:(J:Set X).PairwiseDisjoint (fun a=>W.zD a r))
  (hvol:(W.ball (t+r)).card≤K*(W.ball r).card) (x:X) :
  (J.filter (fun a=>x∈W.zD a t)).card≤K:=by
 let I:=J.filter (fun a=>x∈W.zD a t)
 have hIJ:I⊆J:=Finset.filter_subset _ _
 have hId:(I:Set X).PairwiseDisjoint (fun a=>W.zD a r):=fun a ha b hb hab=>hJ (hIJ ha) (hIJ hb) hab
 have hsub (a:X) (ha:a∈I):W.zD a r⊆W.zD x (t+r):=by
  intro y hy
  exact W.yE (W.vJ (Finset.mem_filter.mp ha).2) hy
 have hh:=W.uU I r hId (W.zD x (t+r)) hsub
 rw [W.jN x (t+r)]at hh
 exact le_of_mul_le_mul_right (hh.trans hvol) (W.xH r)
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.HarmonicAnalysis
variable {A:Type*} [Group A]
structure zP (A:Type*) [Group A] where
 generators:Finset A
 one_mem:(1:A)∈generators
 inv_eq:generators⁻¹=generators
 generates:Subgroup.closure (generators:Set A)=⊤
namespace zP
variable (W:zP A)
abbrev ball (n:ℕ):=W.generators^n
lemma yC (a:A):∃ n,a∈W.ball n:=
 SparseGrowth.zGv W.generators W.inv_eq (by rw [W.generates]; trivial)
def length (a:A):ℕ:=Nat.find (W.yC a)
lemma yD (a:A):a∈W.ball (W.length a):=Nat.find_spec (W.yC a)
lemma length_le_iff {a:A} {n:ℕ}:W.length a≤n ↔ a∈W.ball n:=by
 constructor
 ·intro h
  exact Finset.pow_subset_pow_right W.one_mem h (W.yD a)
 ·intro h; exact Nat.find_min' (W.yC a) h
lemma ball_mono:Monotone W.ball:=by
 intro m n h
 exact Finset.pow_subset_pow_right W.one_mem h
lemma length_mul_le (a b:A):W.length (a*b)≤W.length a+W.length b:=by
 apply W.length_le_iff.mpr
 rw [ball,pow_add]
 exact Finset.mem_mul.mpr ⟨a,W.yD a,b,W.yD b,rfl⟩
lemma length_inv (a:A):W.length a⁻¹=W.length a:=by
 have hl (b:A):W.length b⁻¹≤W.length b:=by
  apply W.length_le_iff.mpr
  have hh:=Finset.inv_mem_inv (W.yD b)
  simpa [ball,←inv_pow,W.inv_eq] using hh
 exact le_antisymm (hl a) (by simpa using hl a⁻¹)
lemma zKh {s:A} (hs:s∈W.generators):W.length s≤1:=
 W.length_le_iff.mpr (by simpa [ball] using hs)
lemma qX {s:A} (hs:s∈W.generators) (a:A) :
  W.length (a*s)≤W.length a+1∧W.length a≤W.length (a*s)+1:=by
 constructor
 ·exact (W.length_mul_le a s).trans (Nat.add_le_add_left (W.zKh hs) _)
 ·have hh:=W.length_mul_le (a*s) s⁻¹
  rw [mul_inv_cancel_right,W.length_inv]at hh
  exact hh.trans (Nat.add_le_add_left (W.zKh hs) _)
def wK (R:ℕ) (a:A):ℝ:=max 0 (2*(R:ℝ)-(W.length a:ℝ))
lemma zHx (R:ℕ) (a:A):0≤W.wK R a:=le_max_left _ _
lemma zKm (R:ℕ) {a:A} (ha:a∈W.ball R):(R:ℝ)≤W.wK R a:=by
 have hl:(W.length a:ℝ)≤R:=by exact_mod_cast W.length_le_iff.mpr ha
 exact (by linarith:(R:ℝ)≤2*R-W.length a).trans (le_max_right _ _)
lemma zGs (R:ℕ) {a:A} (ha:2*R≤W.length a):W.wK R a=0:=by
 have hl:2*(R:ℝ)≤W.length a:=by exact_mod_cast ha
 exact max_eq_left (by linarith)
lemma qD (R:ℕ) {a:A} (ha:W.wK R a≠0) :
  W.length a<2*R:=by
 by_contra! h
 exact ha (W.zGs R h)
lemma zJb (R:ℕ) {s:A} (hs:s∈W.generators) (a:A) :
  |W.wK R (a*s)-W.wK R a|≤1:=by
 obtain ⟨h1,h2⟩:=W.qX hs a
 have h1':(W.length (a*s):ℝ)≤(W.length a:ℝ)+1:=by exact_mod_cast h1
 have h2':(W.length a:ℝ)≤(W.length (a*s):ℝ)+1:=by exact_mod_cast h2
 unfold wK
 rw [abs_le]
 constructor <;> rcases le_total 0 (2*(R:ℝ)-W.length (a*s)) with hx|hx <;>
  rcases le_total 0 (2*(R:ℝ)-W.length a) with hy|hy <;>
  simp only [max_eq_right hx,max_eq_left hx,max_eq_right hy,max_eq_left hy] <;> linarith
end zP
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis
variable {A:Type*} [Group A] [DecidableEq A]
def energy (S F:Finset A) (u:A → ℝ):ℝ:=
 ∑ x∈F,∑ s∈S,(u (x*s)-u x)^2
omit [DecidableEq A] in
lemma energy_nonneg (S F:Finset A) (u:A → ℝ):0≤energy S F u:=by
 exact Finset.sum_nonneg (fun x _=>Finset.sum_nonneg (fun s _=>sq_nonneg _))
omit [DecidableEq A] in
lemma zCs (S:Finset A) {F H:Finset A} (h:F⊆H) (u:A → ℝ) :
  energy S F u≤energy S H u:=by
 apply Finset.sum_le_sum_of_subset_of_nonneg h
 intro x _ _
 exact Finset.sum_nonneg (fun s _=>sq_nonneg _)
lemma zHz (S:Finset A) (u:A → ℝ)
  (r n:ℕ) (a s:A) (ha:a∈S^n) (hs:s∈S) :
  (∑ x∈S^r,(u ((x*a)*s)-u (x*a))^2)≤energy S (S^(r+n)) u:=by
 let F:=(S^r).image (fun x=>x*a)
 have hF:F⊆S^(r+n):=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  rw [pow_add]
  exact Finset.mem_mul.mpr ⟨x,hx,a,ha,rfl⟩
 calc
  _=∑ y∈F,(u (y*s)-u y)^2:=by
   rw [Finset.sum_image]
   intro x _ y _ h
   exact mul_right_cancel h
  _ ≤ energy S F u:=by
   apply Finset.sum_le_sum
   intro x hx
   exact Finset.single_le_sum (f:=fun b:A=>(u (x*b)-u x)^2)
    (fun b _=>sq_nonneg _) hs
  _ ≤ energy S (S^(r+n)) u:=zCs S hF u
lemma zLz (S:Finset A) (h1:(1:A)∈S)
  (u:A → ℝ) (r n:ℕ) (a:A) (ha:a∈S^n) :
  (∑ x∈S^r,(u (x*a)-u x)^2)≤(n:ℝ)^2*energy S (S^(r+n)) u:=by
 induction n generalizing a with
 | zero=>
  have he:a=1:=by simpa using ha
  simp [he]
 | succ n ih=>
  rw [pow_succ]at ha
  obtain ⟨b,hb,s,hs,rfl⟩:=Finset.mem_mul.mp ha
  let E:=energy S (S^(r+(n+1))) u
  have hmono:energy S (S^(r+n)) u≤E:=
   zCs S (Finset.pow_subset_pow_right h1 (by omega)) u
  have hbnd:(∑ x∈S^r,(u (x*b)-u x)^2)≤(n:ℝ)^2*E:=
   (ih b hb).trans (mul_le_mul_of_nonneg_left hmono (sq_nonneg _))
  have hsnd:(∑ x∈S^r,(u ((x*b)*s)-u (x*b))^2)≤E:=
   (zHz S u r n b s hb hs).trans hmono
  rcases Nat.eq_zero_or_pos n with hn | hn
  ·subst n
   have he:b=1:=by simpa using hb
   simpa [he,E] using hsnd
  ·have hn':(0:ℝ)<n:=by exact_mod_cast hn
   have hpt (x:A) :
     (n:ℝ)*(u (x*(b*s))-u x)^2 ≤
     ((n:ℝ)+1)*(u (x*b)-u x)^2+
     (n:ℝ)*((n:ℝ)+1)*(u ((x*b)*s)-u (x*b))^2:=by
    have hsq:=sq_nonneg ((u (x*b)-u x)-(n:ℝ)*(u ((x*b)*s)-u (x*b)))
    simp only [mul_assoc]at hsq ⊢
    nlinarith
   have hsum:=Finset.sum_le_sum (fun x (_:x∈S^r)=>hpt x)
   simp only [Finset.sum_add_distrib,←Finset.mul_sum]at hsum
   have hp1:0≤(n:ℝ)+1:=by positivity
   have hstep:=mul_le_mul_of_nonneg_left hbnd hp1
   have hstep':=mul_le_mul_of_nonneg_left hsnd (mul_nonneg hn'.le hp1)
   change _≤((n+1:ℕ):ℝ)^2*E
   push_cast
   nlinarith
omit [Group A] [DecidableEq A] in
lemma zBj (F:Finset A) (u:A → ℝ) :
  (∑ x∈F,∑ y∈F,(u x-u y)^2) =
   2*(F.card:ℝ)*(∑ x∈F,(u x)^2)-2*(∑ x∈F,u x)^2:=by
 simp_rw [sub_sq]
 simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,
  Finset.sum_const,←Finset.sum_mul,←Finset.mul_sum,nsmul_eq_mul]
 ring
theorem zQf (S:Finset A) (h1:(1:A)∈S)
  (hinv:S⁻¹=S) (u:A → ℝ) (r:ℕ)
  (hu:(∑ x∈S^r,u x)=0) :
  (((S^r).card:ℝ)*(∑ x∈S^r,(u x)^2)) ≤
   2*(r:ℝ)^2*((S^(2*r)).card:ℝ)*energy S (S^(3*r)) u:=by
 have hpair (x:A) (hx:x∈S^r) :
   (∑ y∈S^r,(u x-u y)^2) ≤
    ∑ a∈S^(2*r),(u (x*a)-u x)^2:=by
  let F:=(S^r).image (fun y=>x⁻¹*y)
  have hF:F⊆S^(2*r):=by
   intro a ha
   obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp ha
   have hxi:x⁻¹∈S^r:=by
    have hh:x⁻¹∈(S^r)⁻¹:=Finset.inv_mem_inv hx
    simpa [←inv_pow,hinv] using hh
   rw [show 2*r=r+r by omega,pow_add]
   exact Finset.mem_mul.mpr ⟨x⁻¹,hxi,y,hy,rfl⟩
  calc
   _=∑ a∈F,(u (x*a)-u x)^2:=by
    rw [Finset.sum_image]
    ·apply Finset.sum_congr rfl
     intro y _
     simp only [mul_inv_cancel_left]
     ring
    ·intro y _ z _ h
     exact mul_left_cancel h
   _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg hF (by intros; positivity)
 have hsum:=Finset.sum_le_sum hpair
 rw [zBj,hu,pow_two,zero_mul,mul_zero,sub_zero,Finset.sum_comm]at hsum
 have hw:=Finset.sum_le_sum (fun a (ha:a∈S^(2*r))=>
  zLz S h1 u r (2*r) a ha)
 simp only [Finset.sum_const,nsmul_eq_mul]at hw
 rw [show r+2*r=3*r by omega]at hw
 have he:2*((S^r).card:ℝ)*(∑ x∈S^r,(u x)^2)≤
   ((S^(2*r)).card:ℝ)*(2*(r:ℝ))^2*energy S (S^(3*r)) u:=by
  have hh:=hsum.trans hw
  push_cast at hh
  nlinarith
 nlinarith
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped BigOperators
namespace CriticalPercolation.HarmonicAnalysis
variable {V:Type*} [Fintype V]
lemma zMn (w:V → V → ℝ) (hw:∀ x y,w x y=w y x)
  (u v:V → ℝ) :
  (∑ x,∑ y,w x y*(u x-u y)*(v x-v y)) =
   2*∑ x,v x*(∑ y,w x y*(u x-u y)):=by
 have hs:(∑ x,∑ y,w x y*(u x-u y)*v y) =
   -(∑ x,∑ y,w x y*(u x-u y)*v x):=by
  rw [Finset.sum_comm,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rw [←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [hw x y]
  ring
 have hsplit:(∑ x,∑ y,w x y*(u x-u y)*(v x-v y)) =
   (∑ x,∑ y,w x y*(u x-u y)*v x) -
   (∑ x,∑ y,w x y*(u x-u y)*v y):=by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring
 rw [hsplit,hs]
 have he:(∑ x,∑ y,w x y*(u x-u y)*v x) =
   (∑ x,v x*(∑ y,w x y*(u x-u y))):=by
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring
 rw [he]
 ring
lemma zFk (w:V → V → ℝ)
  (hw:∀ x y,w x y=w y x) (u η:V → ℝ)
  (hh:∀ x,η x=0 ∨ (∑ y,w x y*(u x-u y))=0) :
  (∑ x,∑ y,w x y*(η x*u x-η y*u y)^2) =
   (∑ x,∑ y,w x y*(u x*u y)*(η x-η y)^2):=by
 have hg:=zMn w hw u (fun x=>η x^2*u x)
 have hz:(∑ x,∑ y,w x y*(u x-u y)*(η x^2*u x-η y^2*u y))=0:=by
  rw [hg]
  have hs:(∑ x,(η x^2*u x)*(∑ y,w x y*(u x-u y)))=0:=by
   apply Finset.sum_eq_zero
   intro x _
   rcases hh x with h | h <;> simp [h]
  rw [hs,mul_zero]
 have he:(∑ x,∑ y,w x y*(u x-u y)*(η x^2*u x-η y^2*u y)) =
   (∑ x,∑ y,w x y*(η x*u x-η y*u y)^2) -
   (∑ x,∑ y,w x y*(u x*u y)*(η x-η y)^2):=by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  ring
 exact sub_eq_zero.mp (he.symm.trans hz)
theorem zHc (w:V → V → ℝ)
  (hw:∀ x y,w x y=w y x) (hw0:∀ x y,0≤w x y)
  (u η:V → ℝ)
  (hh:∀ x,η x=0 ∨ (∑ y,w x y*(u x-u y))=0) :
  (∑ x,∑ y,w x y*(η x)^2*(u x-u y)^2) ≤
   4*(∑ x,∑ y,w x y*(u x)^2*(η x-η y)^2):=by
 let E:=∑ x,∑ y,w x y*(η x*u x-η y*u y)^2
 let B:=∑ x,∑ y,w x y*(u x)^2*(η x-η y)^2
 have hswap:(∑ x,∑ y,w x y*(u y)^2*(η x-η y)^2)=B:=by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [hw x y]
  ring
 have hE:2*E≤2*B:=by
  rw [show E=(∑ x,∑ y,w x y*(u x*u y)*(η x-η y)^2) from
   zFk w hw u η hh]
  have hb:2*B=B+(∑ x,∑ y,w x y*(u y)^2*(η x-η y)^2):=by rw [hswap]; ring
  rw [hb]
  unfold B
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have hhxy:=mul_nonneg (hw0 x y) (sq_nonneg (u x-u y))
  have hhxy':=mul_nonneg hhxy (sq_nonneg (η x-η y))
  nlinarith
 have hgrad:(∑ x,∑ y,w x y*(η x)^2*(u x-u y)^2) ≤
   2*E+2*(∑ x,∑ y,w x y*(u y)^2*(η x-η y)^2):=by
  unfold E
  simp_rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  have hsq:=mul_nonneg (hw0 x y)
   (sq_nonneg ((η x*u x-η y*u y)+(u y*(η x-η y))))
  nlinarith
 rw [hswap]at hgrad
 change _≤4*B
 linarith
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped BigOperators
namespace CriticalPercolation.HarmonicAnalysis
variable {X:Type*}
def jD (D:Submodule ℝ (X → ℝ)) (F:Set X):Submodule ℝ D where
 carrier:={u | ∀ x∈F,(u:X → ℝ) x=0}
 zero_mem':=by intro x hx; rfl
 add_mem':=by intro u v hu hv x hx; change u.val x+v.val x=0; rw [hu x hx,hv x hx,add_zero]
 smul_mem':=by intro a u hu x hx; change a*u.val x=0; rw [hu x hx,mul_zero]
lemma zJi (D:Submodule ℝ (X → ℝ)) :
  Antitone (jD D):=by
 intro s t h u hu x hx
 exact hu x (h hx)
theorem qH (F:ℕ → Set X) (hmono:Monotone F)
  (hex:∀ x,∃ n,x∈F n) (D:Submodule ℝ (X → ℝ))
  [FiniteDimensional ℝ D] :
  ∃ n,∀ u:D,(∀ x∈F n,(u:X → ℝ) x=0) → u=0:=by
 let K:ℕ →o (Submodule ℝ D)ᵒᵈ:=
  ⟨fun n=>jD D (F n),
   fun m n h=>zJi D (hmono h)⟩
 obtain ⟨n,hn⟩:=IsArtinian.monotone_stabilizes K
 refine ⟨n,?_⟩
 intro u hu
 apply Subtype.ext
 funext x
 obtain ⟨m,hm⟩:=hex x
 have he:jD D (F n)=jD D (F (max n m)):=
  hn (max n m) (le_max_left _ _)
 have hum:u∈jD D (F (max n m)):=he ▸ hu
 exact hum x (hmono (le_max_right _ _) hm)
def zU (F:Finset X) (u:X → ℝ):ℝ:=∑ x∈F,(u x)^2
lemma zQs (F:Finset X) (u:X → ℝ):0≤ zU F u:=
 Finset.sum_nonneg (fun vertex _=>sq_nonneg (u vertex))
lemma zLy (F:Finset X) (u:X → ℝ) :
  zU F u=0 ↔ ∀ x∈F,u x=0:=by
 rw [zU,Finset.sum_eq_zero_iff_of_nonneg (fun x _=>sq_nonneg (u x))]
 simp only [sq_eq_zero_iff]
lemma zEh {F H:Finset X} (h:F⊆H) (u:X → ℝ) :
  zU F u≤ zU H u:=
 Finset.sum_le_sum_of_subset_of_nonneg h (by intros; positivity)
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis
variable {A:Type*} [Group A]
omit [Group A] in
lemma qR (F:Finset A) (f:A → A → ℝ) :
  (∑ x:F,∑ y:F,f x.val y.val)=∑ x∈F,∑ y∈F,f x y:=by
 simp only [Finset.sum_coe_sort]
 exact Finset.sum_coe_sort F (fun x=>∑ y∈F,f x y)
lemma jC (S F:Finset A) (x:A) (f:A → ℝ)
  (hF:∀ s∈S,x*s∈F) :
  (∑ y∈F,if x⁻¹*y∈S then f y else 0)=∑ s∈S,f (x*s):=by
 have he:F.filter (fun y=>x⁻¹*y∈S)=S.image (fun s=>x*s):=by
  ext y
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  ·rintro ⟨hy,hs⟩
   exact ⟨x⁻¹*y,hs,mul_inv_cancel_left x y⟩
  ·rintro ⟨s,hs,rfl⟩
   exact ⟨hF s hs,by simpa⟩
 rw [←Finset.sum_filter,he,Finset.sum_image]
 intro a _ b _ h
 exact mul_left_cancel h
lemma qV (S F:Finset A) (x:A) (f:A → ℝ)
  (hf:∀ y,0≤f y) :
  (∑ y∈F,if x⁻¹*y∈S then f y else 0) ≤ ∑ s∈S,f (x*s):=by
 have he:F.filter (fun y=>x⁻¹*y∈S)⊆S.image (fun s=>x*s):=by
  intro y hy
  exact Finset.mem_image.mpr ⟨x⁻¹*y,(Finset.mem_filter.mp hy).2,mul_inv_cancel_left x y⟩
 rw [←Finset.sum_filter]
 calc
  _ ≤ ∑ y∈S.image (fun s=>x*s),f y:=
   Finset.sum_le_sum_of_subset_of_nonneg he (by intros; apply hf)
  _=_:=Finset.sum_image (fun a _ b _ h=>mul_left_cancel h)
namespace zP
variable (W:zP A)
def wL (u:A → ℝ):Prop:=∀ x,(∑ s∈W.generators,(u x-u (x*s)))=0
lemma zMa (s:A):s⁻¹∈W.generators ↔ s∈W.generators:=by
 constructor
 ·intro hs
  have hh:=Finset.inv_mem_inv hs
  simpa only [W.inv_eq,inv_inv] using hh
 ·intro hs
  have hh:=Finset.inv_mem_inv hs
  simpa only [W.inv_eq] using hh
lemma zSv (x y:A):x⁻¹*y∈W.generators ↔ y⁻¹*x∈W.generators:=by
 have hh:=W.zMa (x⁻¹*y)
 simpa only [mul_inv_rev,inv_inv] using hh.symm
lemma jX (R:ℕ) {x:A} (hx:W.wK R x≠0)
  {s:A} (hs:s∈W.generators):x*s∈W.ball (2*R+1):=by
 apply W.length_le_iff.mp
 have hlen:=W.qD R hx
 have hh:=(W.qX hs x).1
 omega
theorem zMi (u:A → ℝ) (hu:W.wL u) (R:ℕ) :
  (R:ℝ)^2*energy W.generators (W.ball R) u ≤
   4*(W.generators.card:ℝ)*zU (W.ball (2*R+1)) u:=by
 let F:=W.ball (2*R+1)
 let w:F → F → ℝ:=fun x y=>if x.val⁻¹*y.val∈W.generators then 1 else 0
 let η:F → ℝ:=fun x=>W.wK R x.val
 have hw (x y:F):w x y=w y x:=by
  dsimp [w]
  simp only [W.zSv x.val y.val]
 have hw0 (x y:F):0≤w x y:=by dsimp [w]; split <;> positivity
 have hh (x:F):η x=0 ∨ (∑ y:F,w x y*(u x.val-u y.val))=0:=by
  by_cases hx:η x=0
  ·exact Or.inl hx
  right
  have hx':W.wK R x.val≠0:=hx
  simp only [w,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_coe_sort F (fun y:A=>
   if x.val⁻¹*y∈W.generators then u x.val-u y else 0)]
  rw [jC W.generators F x.val (fun y=>u x.val-u y)
   (fun s hs=>W.jX R hx' hs)]
  exact hu x.val
 have hc:=zHc w hw hw0 (fun x:F=>u x.val) η hh
 have hL:(R:ℝ)^2*energy W.generators (W.ball R) u ≤
   ∑ x:F,∑ y:F,w x y*(η x)^2*(u x.val-u y.val)^2:=by
  simp only [w,η,ite_mul,one_mul,zero_mul]
  rw [show (∑ x:F,∑ y:F,if x.val⁻¹*y.val∈W.generators then
   (W.wK R x.val)^2*(u x.val-u y.val)^2 else 0) =
   ∑ x∈F,∑ y∈F,if x⁻¹*y∈W.generators then
   (W.wK R x)^2*(u x-u y)^2 else 0 from
   qR F (fun x y=>if x⁻¹*y∈W.generators then
    (W.wK R x)^2*(u x-u y)^2 else 0)]
  have hsub:W.ball R⊆F:=W.ball_mono (by omega)
  calc
   _=∑ x∈W.ball R,(R:ℝ)^2*(∑ s∈W.generators,(u x-u (x*s))^2):=by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    ring
   _ ≤ ∑ x∈W.ball R,(W.wK R x)^2*(∑ s∈W.generators,(u x-u (x*s))^2):=by
    apply Finset.sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_right
    ·exact sq_le_sq₀ (by positivity) (W.zHx R x) |>.mpr (W.zKm R hx)
    ·exact Finset.sum_nonneg (fun s _=>sq_nonneg _)
   _=∑ x∈W.ball R,∑ y∈F,
     if x⁻¹*y∈W.generators then (W.wK R x)^2*(u x-u y)^2 else 0:=by
    apply Finset.sum_congr rfl
    intro x hx
    rw [jC]
    ·exact Finset.mul_sum _ _ _
    ·intro s hs
     apply W.length_le_iff.mp
     have hlx:=W.length_le_iff.mpr hx
     have hhx:=(W.qX hs x).1
     omega
   _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg hsub (by
    intro x hx hxn
    exact Finset.sum_nonneg (fun y hy=>by split <;> positivity))
 have hU:(∑ x:F,∑ y:F,w x y*(u x.val)^2*(η x-η y)^2) ≤
   (W.generators.card:ℝ)*zU F u:=by
  simp only [w,η,ite_mul,one_mul,zero_mul]
  rw [show (∑ x:F,∑ y:F,if x.val⁻¹*y.val∈W.generators then
   (u x.val)^2*(W.wK R x.val-W.wK R y.val)^2 else 0) =
   ∑ x∈F,∑ y∈F,if x⁻¹*y∈W.generators then
   (u x)^2*(W.wK R x-W.wK R y)^2 else 0 from
   qR F (fun x y=>if x⁻¹*y∈W.generators then
    (u x)^2*(W.wK R x-W.wK R y)^2 else 0)]
  unfold zU
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  calc
   _ ≤ ∑ y∈F,if x⁻¹*y∈W.generators then (u x)^2 else 0:=by
    apply Finset.sum_le_sum
    intro y hy
    by_cases hs:x⁻¹*y∈W.generators
    ·simp only [if_pos hs]
     have ha:=W.zJb R hs x
     simp only [mul_inv_cancel_left,abs_sub_comm]at ha
     have hsquare:=(sq_le_one_iff_abs_le_one _).mpr ha
     simpa only [mul_one] using mul_le_mul_of_nonneg_left hsquare (sq_nonneg (u x))
    ·simp only [if_neg hs,le_refl]
   _ ≤ ∑ s∈W.generators,(u x)^2:=qV _ _ _ _ (by intro y; positivity)
   _=_:=by simp
 have hU':=mul_le_mul_of_nonneg_left hU (by norm_num:(0:ℝ)≤4)
 change _≤4*(W.generators.card:ℝ)*zU F u
 calc
  _ ≤ _:=hL.trans hc
  _ ≤ _:=by simpa only [mul_assoc] using hU'
end zP
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis
variable {X:Type*} (W:zS X)
lemma jC (F:Finset X) (x:X) (f:X → ℝ)
  (hF:∀ y∈W.zC x,y∈F) :
  (∑ y∈F,if W.graph.Adj x y then f y else 0)=∑ y∈W.zC x,f y:=by
 rw [←Finset.sum_filter]
 apply Finset.sum_congr
 ·ext y
  simp only [Finset.mem_filter,W.zQ]
  exact ⟨And.right,fun h=>⟨hF y (W.zQ.mpr h),h⟩⟩
 ·intros; rfl
lemma qV (F:Finset X) (x:X) (f:X → ℝ)
  (hf:∀ y,0≤f y) :
  (∑ y∈F,if W.graph.Adj x y then f y else 0)≤∑ y∈W.zC x,f y:=by
 rw [←Finset.sum_filter]
 apply Finset.sum_le_sum_of_subset_of_nonneg
 ·intro y hy; exact W.zQ.mpr (Finset.mem_filter.mp hy).2
 ·intros; apply hf
lemma jX (R:ℕ) {x:X} (hx:W.wK R x≠0)
  {y:X} (hy:y∈W.zC x):y∈W.ball (2*R+1):=by
 apply W.length_le_iff.mp
 have hl:=W.qD R hx
 have hh:=(W.zKc (W.zQ.mp hy)).2
 omega
theorem zMi (u:X → ℝ) (hu:W.wL u) (R:ℕ) :
  (R:ℝ)^2*W.energy (W.ball R) u ≤
   4*(W.degree:ℝ)*zU (W.ball (2*R+1)) u:=by
 let F:=W.ball (2*R+1)
 let w:F → F → ℝ:=fun x y=>if W.graph.Adj x.val y.val then 1 else 0
 let η:F → ℝ:=fun x=>W.wK R x.val
 have hw (x y:F):w x y=w y x:=by
  dsimp [w]
  exact if_congr (W.graph.adj_comm _ _) rfl rfl
 have hw0 (x y:F):0≤w x y:=by dsimp [w]; split <;> positivity
 have hh (x:F):η x=0 ∨ (∑ y:F,w x y*(u x.val-u y.val))=0:=by
  by_cases hx:η x=0
  ·exact Or.inl hx
  right
  have hx':W.wK R x.val≠0:=hx
  simp only [w,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_coe_sort F (fun y:X=>
   if W.graph.Adj x.val y then u x.val-u y else 0)]
  rw [W.jC F x.val (fun y=>u x.val-u y)
   (fun s hs=>W.jX R hx' hs)]
  exact hu x.val
 have hc:=zHc w hw hw0 (fun x:F=>u x.val) η hh
 have hL:(R:ℝ)^2*W.energy (W.ball R) u ≤
   ∑ x:F,∑ y:F,w x y*(η x)^2*(u x.val-u y.val)^2:=by
  simp only [w,η,ite_mul,one_mul,zero_mul]
  rw [show (∑ x:F,∑ y:F,if W.graph.Adj x.val y.val then
   (W.wK R x.val)^2*(u x.val-u y.val)^2 else 0) =
   ∑ x∈F,∑ y∈F,if W.graph.Adj x y then
   (W.wK R x)^2*(u x-u y)^2 else 0 from
   qR F (fun x y=>if W.graph.Adj x y then
    (W.wK R x)^2*(u x-u y)^2 else 0)]
  have hsub:W.ball R⊆F:=W.ball_mono (by omega)
  calc
   _=∑ x∈W.ball R,(R:ℝ)^2*(∑ y∈W.zC x,(u x-u y)^2):=by
    unfold energy
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    congr 1
    apply Finset.sum_congr rfl
    intro s hs
    ring
   _ ≤ ∑ x∈W.ball R,(W.wK R x)^2*(∑ y∈W.zC x,(u x-u y)^2):=by
    apply Finset.sum_le_sum
    intro x hx
    apply mul_le_mul_of_nonneg_right
    ·exact sq_le_sq₀ (by positivity) (W.zHx R x) |>.mpr (W.zKm R hx)
    ·exact Finset.sum_nonneg (fun s _=>sq_nonneg _)
   _=∑ x∈W.ball R,∑ y∈F,
     if W.graph.Adj x y then (W.wK R x)^2*(u x-u y)^2 else 0:=by
    apply Finset.sum_congr rfl
    intro x hx
    rw [W.jC]
    ·exact Finset.mul_sum _ _ _
    ·intro y hy
     apply W.length_le_iff.mp
     have hlx:=W.length_le_iff.mpr hx
     have hhx:=(W.zKc (W.zQ.mp hy)).2
     omega
   _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg hsub (by
    intro x hx hxn
    exact Finset.sum_nonneg (fun y hy=>by split <;> positivity))
 have hU:(∑ x:F,∑ y:F,w x y*(u x.val)^2*(η x-η y)^2) ≤
   (W.degree:ℝ)*zU F u:=by
  simp only [w,η,ite_mul,one_mul,zero_mul]
  rw [show (∑ x:F,∑ y:F,if W.graph.Adj x.val y.val then
   (u x.val)^2*(W.wK R x.val-W.wK R y.val)^2 else 0) =
   ∑ x∈F,∑ y∈F,if W.graph.Adj x y then
   (u x)^2*(W.wK R x-W.wK R y)^2 else 0 from
   qR F (fun x y=>if W.graph.Adj x y then
    (u x)^2*(W.wK R x-W.wK R y)^2 else 0)]
  unfold zU
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  calc
   _ ≤ ∑ y∈F,if W.graph.Adj x y then (u x)^2 else 0:=by
    apply Finset.sum_le_sum
    intro y hy
    by_cases hs:W.graph.Adj x y
    ·simp only [if_pos hs]
     have ha:=W.zQz R hs
     rw [abs_sub_comm]at ha
     have hsquare:=(sq_le_one_iff_abs_le_one _).mpr ha
     simpa only [mul_one] using mul_le_mul_of_nonneg_left hsquare (sq_nonneg (u x))
    ·simp only [if_neg hs,le_refl]
   _ ≤ ∑ y∈W.zC x,(u x)^2:=W.qV _ _ _ (by intro y; positivity)
   _=_:=by simp [W.yY]
 have hU':=mul_le_mul_of_nonneg_left hU (by norm_num:(0:ℝ)≤4)
 change _≤4*(W.degree:ℝ)*zU F u
 calc
  _ ≤ _:=hL.trans hc
  _ ≤ _:=by simpa only [mul_assoc] using hU'
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open ActionOrbitTransport
variable {X:Type*} (W:zS X)
lemma zRg {b:X} (p:W.graph.Walk W.root b) (N i:ℕ) (hp:p.length≤N) :
  p.getVert i∈W.ball N:=by
 apply W.wF.mpr
 exact ⟨p.take i,(p.take_length i).le.trans (min_le_right _ _) |>.trans hp⟩
lemma zQm {a b:X} (p:W.graph.Walk a b) (f:X → ℝ) :
  (f b-f a)^2≤(p.length:ℝ)*∑ i∈Finset.range p.length,(f (p.getVert (i+1))-f (p.getVert i))^2:=by
 have hh:=sq_sum_le_card_mul_sum_sq (s:=Finset.range p.length)
  (f:=fun i=>f (p.getVert (i+1))-f (p.getVert i))
 rw [Finset.sum_range_sub (fun i=>f (p.getVert i)),Finset.card_range,p.getVert_zero,p.getVert_length]at hh
 exact hh
lemma zFt
  (hu:∀ x y,zK W.Aut X x y=zK W.Aut X y x)
  {H:Type*} [Group H] [Fintype H] (N:ℕ) (r:H → W.zGb)
  (hm:∀ a b x,x∈W.ball N → r (a*b)•x=r a•(r b•x))
  (hs:∀ k:W.zGb,∃ h:H,∀ x∈W.ball N,r h•x=k•x)
  (b:X) (p:W.graph.Walk W.root b) (hp:p.length≤N) (R:ℕ) (u:X → ℝ) :
  (∑ x∈W.ball R,∑ h:H,(u (W.frame x (r h•b))-u x)^2)≤
   (N:ℝ)^2*(Fintype.card H:ℝ)*W.energy (W.ball (R+N)) u:=by
 let e:X → ℝ:=fun y=>∑ z∈W.zC y,(u z-u y)^2
 have he (y:X):0≤e y:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
 have hg (i:ℕ) (hi:i∈Finset.range p.length) :
   (∑ x∈W.ball R,∑ h:H,
    (u (W.frame x (r h•p.getVert (i+1)))-u (W.frame x (r h•p.getVert i)))^2)≤
    (Fintype.card H:ℝ)*W.energy (W.ball (R+N)) u:=by
  have hav:=W.zQu hu N r hm hs (p.getVert i) (W.zRg p N i hp) R e he
  apply le_trans _ hav
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro h hh
  have hadj:=(W.frame x).map_adj_iff.mpr ((r h).val.map_adj_iff.mpr (p.adj_getVert_succ (Finset.mem_range.mp hi)))
  exact Finset.single_le_sum (f:=fun z=>(u z-u (W.frame x (r h•p.getVert i)))^2)
   (fun _ _=>sq_nonneg _) (W.zQ.mpr hadj)
 have hb (x:X) (h:H):=W.zQm p (fun z=>u (W.frame x (r h•z)))
 have hb' (x:X) (h:H) :
   (u (W.frame x (r h•b))-u x)^2≤(p.length:ℝ)*
    ∑ i∈Finset.range p.length,
     (u (W.frame x (r h•p.getVert (i+1)))-u (W.frame x (r h•p.getVert i)))^2:=by
  have hk:r h•W.root=W.root:=(r h).property
  simpa only [hk,W.kL] using hb x h
 have hsum:=Finset.sum_le_sum (fun x (_:x∈W.ball R)=>
  Finset.sum_le_sum (fun h (_:h∈Finset.univ)=>hb' x h))
 simp only [←Finset.mul_sum]at hsum
 simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.range p.length)]at hsum
 rw [Finset.sum_comm (s:=W.ball R) (t:=Finset.range p.length)]at hsum
 have hgrad:=Finset.sum_le_sum hg
 simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]at hgrad
 have hn:(p.length:ℝ)≤N:=by exact_mod_cast hp
 have hnn:(0:ℝ)≤p.length:=Nat.cast_nonneg _
 have hNn:(0:ℝ)≤N:=Nat.cast_nonneg _
 have hc:(0:ℝ)≤Fintype.card H:=Nat.cast_nonneg _
 have hE:=W.energy_nonneg (W.ball (R+N)) u
 have hh:=mul_le_mul_of_nonneg_left hgrad hnn
 have hsquare:=(sq_le_sq₀ hnn hNn).mpr hn
 have hh':=mul_le_mul_of_nonneg_right hsquare (mul_nonneg hc hE)
 nlinarith
lemma zRk (u:X → ℝ) (r:ℕ) (x:X) (hx:x∈W.ball r)
  (a:W.Aut) (ha:a W.root=x) :
  (∑ y∈W.ball r,(u y-u x)^2)≤∑ b∈W.ball (2*r),(u (a b)-u x)^2:=by
 have hsub:W.ball r⊆W.zD x (2*r):=by
  intro y hy
  simpa only [show r+r=2*r by omega] using W.yE (W.vJ hx) hy
 calc
  _ ≤ ∑ y∈W.zD x (2*r),(u y-u x)^2:=
   Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)
  _=_:=by
   rw [←ha,←W.yH,Finset.sum_image]
   intro b _ c _ he; exact a.injective he
theorem zSs
  (hun:∀ x y,zK W.Aut X x y=zK W.Aut X y x)
  (u:X → ℝ) (r:ℕ) (hu:(∑ x∈W.ball r,u x)=0) :
  (W.ball r).card*(∑ x∈W.ball r,(u x)^2)≤
   2*(r:ℝ)^2*((W.ball (2*r)).card:ℝ)*W.energy (W.ball (3*r)) u:=by
 obtain ⟨H,hH,hHF,t,htm,hts⟩:=jJ (G:=W.zGb)
  (W.ball (2*r):Set X) (W.ball (2*r)).finite_toSet (W.zAu (2*r))
 let:=hH
 let:=hHF
 have hav (b:X) (hb:b∈W.ball (2*r)) :
   (∑ x∈W.ball r,∑ h:H,(u (W.frame x (t h•b))-u x)^2)≤
    (2*(r:ℝ))^2*(Fintype.card H:ℝ)*W.energy (W.ball (3*r)) u:=by
  obtain ⟨p,hp⟩:=W.wF.mp hb
  simpa only [show r+2*r=3*r by omega,Nat.cast_mul,Nat.cast_ofNat] using
   W.zFt hun (2*r) t htm hts b p hp r u
 have hlower (x:X) (hx:x∈W.ball r) (h:H) :
   (∑ y∈W.ball r,(u y-u x)^2)≤∑ b∈W.ball (2*r),(u (W.frame x (t h•b))-u x)^2:=by
  apply W.zRk u r x hx (W.frame x*(t h).val)
  change W.frame x ((t h).val W.root)=x
  rw [show (t h).val W.root=W.root from (t h).property,W.kL]
 have hl:=Finset.sum_le_sum (fun x (hx:x∈W.ball r)=>
  Finset.sum_le_sum (fun h (_:h∈Finset.univ)=>hlower x hx h))
 simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum]at hl
 simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=W.ball (2*r))]at hl
 rw [Finset.sum_comm (s:=W.ball r) (t:=W.ball (2*r))]at hl
 have hs:=Finset.sum_le_sum hav
 simp only [Finset.sum_const,nsmul_eq_mul]at hs
 have hid:=HarmonicAnalysis.zBj (W.ball r) u
 have hswap:(∑ x∈W.ball r,∑ y∈W.ball r,(u y-u x)^2)=
   2*((W.ball r).card:ℝ)*(∑ x∈W.ball r,(u x)^2):=by
  rw [Finset.sum_comm,hid,hu]; ring
 rw [hswap]at hl
 have hpos:(0:ℝ)<Fintype.card H:=by exact_mod_cast Fintype.card_pos
 nlinarith [hl.trans hs]
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis ActionOrbitTransport
variable {A:Type*} (W:zS A)
lemma zCe (a:A) (r:ℕ) (u:A → ℝ) :
  zU (W.zD a r) u=zU (W.ball r) (fun x=>u (W.frame a x)):=by
 unfold zU
 have him:W.zD a r=(W.ball r).image (W.frame a):=by
  rw [W.yH,W.kL]
 rw [him]
 rw [Finset.sum_image]
 intro x _ y _ h
 exact (W.frame a).injective h
lemma zPa (a:A) (r:ℕ) (u:A → ℝ) :
  (∑ x∈W.zD a r,u x)=∑ y∈W.ball r,u (W.frame a y):=by
 have him:W.zD a r=(W.ball r).image (W.frame a):=by
  rw [W.yH,W.kL]
 rw [him]
 rw [Finset.sum_image]
 intro x _ y _ h
 exact (W.frame a).injective h
lemma zJe (a:A) (r:ℕ) (u:A → ℝ) :
  W.energy (W.zD a r) u=W.energy (W.ball r) (fun x=>u (W.frame a x)):=by
 unfold energy
 have him:W.zD a r=(W.ball r).image (W.frame a):=by
  rw [W.yH,W.kL]
 rw [him,Finset.sum_image]
 ·apply Finset.sum_congr rfl
  intro x hx
  rw [←W.kJ,Finset.sum_image]
  intro x _ y _ h; exact (W.frame a).injective h
 ·intro x _ y _ h; exact (W.frame a).injective h
variable (hun:∀ x y,zK W.Aut A x y=zK W.Aut A y x)
include hun
lemma zAr (a:A) (r K:ℕ) (u:A → ℝ)
  (hvol:(W.ball (7*r)).card≤K*(W.ball r).card)
  (hu:(∑ x∈W.zD a (2*r),u x)=0) :
  zU (W.zD a (2*r)) u ≤
   8*(r:ℝ)^2*(K:ℝ)*W.energy (W.zD a (6*r)) u:=by
 rw [W.zPa]at hu
 have hp:=W.zSs hun
  (fun x=>u (W.frame a x)) (2*r) hu
 change ((W.ball (2*r)).card:ℝ)*zU (W.ball (2*r)) (fun x=>u (W.frame a x)) ≤ _ at hp
 rw [←W.zCe]at hp
 have he:W.energy (W.ball (3*(2*r))) (fun x=>u (W.frame a x)) =
   W.energy (W.zD a (6*r)) u:=by
  rw [W.zJe a (6*r) u]
  rw [show 3*(2*r)=6*r by omega]
 rw [he]at hp
 have hv:(W.ball (2*(2*r))).card≤K*(W.ball (2*r)).card:=by
  calc
   _ ≤ (W.ball (7*r)).card:=Finset.card_le_card (W.ball_mono (by omega))
   _ ≤ _:=hvol.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (W.ball_mono (by omega))))
 have hv':((W.ball (2*(2*r))).card:ℝ)≤(K:ℝ)*((W.ball (2*r)).card:ℝ):=by exact_mod_cast hv
 have hbpos:(0:ℝ)<(W.ball (2*r)).card:=by exact_mod_cast W.xH (2*r)
 have hepos:=W.energy_nonneg (W.zD a (6*r)) u
 have hm:=mul_le_mul_of_nonneg_right hv' (mul_nonneg (sq_nonneg (r:ℝ)) hepos)
 push_cast at hp
 nlinarith
lemma zCf (R r K:ℕ) (J:Finset A)
  (hJR:J⊆W.ball R)
  (hJ:(J:Set A).PairwiseDisjoint (fun a=>W.zD a r))
  (hcover:∀ x∈W.ball R,∃ a∈J,x∈W.zD a (2*r))
  (hvol:(W.ball (7*r)).card≤K*(W.ball r).card)
  (u:A → ℝ) (hu:∀ a∈J,(∑ x∈W.zD a (2*r),u x)=0) :
  zU (W.ball R) u ≤
   8*(r:ℝ)^2*(K:ℝ)^2*W.energy (W.ball (R+6*r)) u:=by
 have hcover':=zAf J (fun a=>W.zD a (2*r))
  (W.ball R) hcover (fun x=>(u x)^2) (fun x=>sq_nonneg _)
 have hpsum:=Finset.sum_le_sum (fun a (ha:a∈J)=>W.zAr hun a r K u hvol (hu a ha))
 have hsub:∀ a∈J,W.zD a (6*r)⊆W.ball (R+6*r):=
  fun a ha=>W.uR (hJR ha)
 have hover:∀ x∈W.ball (R+6*r),(J.filter (fun a=>x∈W.zD a (6*r))).card≤K:=by
  intro x _
  apply W.zEj J r (6*r) K hJ
  simpa only [show 6*r+r=7*r by omega] using hvol
 have he:=uF J (fun a=>W.zD a (6*r))
  (W.ball (R+6*r)) hsub K hover
  (fun x=>∑ y∈W.zC x,(u y-u x)^2)
  (fun x=>Finset.sum_nonneg (fun s _=>sq_nonneg _))
 change (∑ a∈J,W.energy (W.zD a (6*r)) u)≤
  (K:ℝ)*W.energy (W.ball (R+6*r)) u at he
 simp only [←Finset.mul_sum]at hpsum
 change zU (W.ball R) u≤∑ a∈J,zU (W.zD a (2*r)) u at hcover'
 have hm:=mul_le_mul_of_nonneg_left he (by positivity:0≤8*(r:ℝ)^2*(K:ℝ))
 calc
  _ ≤ _:=hcover'.trans hpsum
  _ ≤ _:=by nlinarith
theorem uN (R r K:ℕ) (hR:1≤R) (hrR:6*r≤R)
  (J:Finset A) (hJR:J⊆W.ball R)
  (hJ:(J:Set A).PairwiseDisjoint (fun a=>W.zD a r))
  (hcover:∀ x∈W.ball R,∃ a∈J,x∈W.zD a (2*r))
  (hvol:(W.ball (7*r)).card≤K*(W.ball r).card)
  (u:A → ℝ) (hharm:W.wL u)
  (hu:∀ a∈J,(∑ x∈W.zD a (2*r),u x)=0) :
  (R:ℝ)^2*zU (W.ball R) u ≤
   8*(K:ℝ)^2*(W.degree:ℝ)*(r:ℝ)^2*zU (W.ball (5*R)) u:=by
 have hp:=W.zCf hun R r K J hJR hJ hcover hvol u hu
 have hem:=W.zCs (W.ball_mono (show R+6*r≤2*R by omega)) u
 have hm:=mul_le_mul_of_nonneg_left hem (by positivity:0≤8*(r:ℝ)^2*(K:ℝ)^2)
 have hp':zU (W.ball R) u≤8*(r:ℝ)^2*(K:ℝ)^2*W.energy (W.ball (2*R)) u:=hp.trans hm
 have hc:=W.zMi u hharm (2*R)
 have hqm:=zEh (W.ball_mono (show 2*(2*R)+1≤5*R by omega)) u
 have hq:=mul_le_mul_of_nonneg_left hqm (by positivity:0≤4*(W.degree:ℝ))
 have hc':(R:ℝ)^2*W.energy (W.ball (2*R)) u≤
   (W.degree:ℝ)*zU (W.ball (5*R)) u:=by
  push_cast at hc
  nlinarith
 have hm':=mul_le_mul_of_nonneg_left hp' (sq_nonneg (R:ℝ))
 have hm'':=mul_le_mul_of_nonneg_left hc' (by positivity:0≤8*(r:ℝ)^2*(K:ℝ)^2)
 nlinarith
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
variable {A:Type*} (W:zS A)
def xW:Submodule ℝ (A → ℝ) where
 carrier:={u | W.wL u}
 zero_mem':=by intro x; simp
 add_mem':=by
  intro u v hu hv x
  change (∑ s∈W.zC x,((u x+v x)-(u s+v s)))=0
  simp_rw [show ∀ s:A,(u x+v x)-(u s+v s)=(u x-u s)+(v x-v s) by intro s; ring]
  rw [Finset.sum_add_distrib,hu x,hv x,add_zero]
 smul_mem':=by
  intro c u hu x
  change (∑ s∈W.zC x,(c*u x-c*u s))=0
  simp_rw [←mul_sub]
  rw [←Finset.mul_sum,hu x,mul_zero]
def zY (k:ℕ) (u:A → ℝ):Prop:=
 ∃ C:ℝ,0 ≤ C∧∀ n,∀ x∈W.ball n,|u x| ≤ C*((n:ℝ)+1)^k
def qG (k:ℕ):Submodule ℝ (A → ℝ) where
 carrier:={u | W.zY k u}
 zero_mem':=⟨0,le_rfl,by simp⟩
 add_mem':=by
  rintro u v ⟨C,hC,hu⟩ ⟨D,hD,hv⟩
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro n x hx
  change |u x+v x| ≤ _
  calc
   _ ≤ |u x|+|v x|:=abs_add_le _ _
   _ ≤ C*((n:ℝ)+1)^k+D*((n:ℝ)+1)^k:=add_le_add (hu n x hx) (hv n x hx)
   _=_:=by ring
 smul_mem':=by
  rintro c u ⟨C,hC,hu⟩
  refine ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,?_⟩
  intro n x hx
  change |c*u x| ≤ _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu n x hx) (abs_nonneg _)
def zN (k:ℕ):Submodule ℝ (A → ℝ):=
 W.xW ⊓ W.qG k
lemma wT (k:ℕ) (u:A → ℝ) :
  W.zY k u ↔ ∃ C:ℝ,0 ≤ C ∧
   ∀ x,|u x| ≤ C*((W.length x:ℝ)+1)^k:=by
 constructor
 ·rintro ⟨C,hC,hu⟩
  exact ⟨C,hC,fun x=>hu _ _ (W.yD x)⟩
 ·rintro ⟨C,hC,hu⟩
  refine ⟨C,hC,?_⟩
  intro n x hx
  apply (hu x).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast Nat.add_le_add_right (W.length_le_iff.mpr hx) 1
lemma uY {ι:Type*} [Fintype ι] (k:ℕ) (v:ι → A → ℝ)
  (hv:∀ i,W.zY k (v i)) :
  ∃ M:ℝ,0 ≤ M∧∀ n,1 ≤ n → ∀ i,∀ x∈W.ball n,
   |v i x| ≤ M*(n:ℝ)^k:=by
 choose C hC hCv using hv
 let M:=(∑ i,C i)*2^k
 have hm0:0 ≤ M:=mul_nonneg (Finset.sum_nonneg (fun i _=>hC i)) (by positivity)
 refine ⟨M,hm0,?_⟩
 intro n hn i x hx
 have hn':(1:ℝ) ≤ n:=by exact_mod_cast hn
 have hCi:C i ≤ ∑ j,C j:=Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)
 calc
  _ ≤ C i*((n:ℝ)+1)^k:=hCv i n x hx
  _ ≤ (∑ j,C j)*((n:ℝ)+1)^k:=mul_le_mul_of_nonneg_right hCi (by positivity)
  _ ≤ (∑ j,C j)*(2*(n:ℝ))^k:=mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (by positivity) (by linarith) k) (Finset.sum_nonneg (fun j _=>hC j))
  _=M*(n:ℝ)^k:=by dsimp [M]; rw [mul_pow]; ring
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
def zD (a:A) (r:ℕ):Finset A:=(W.ball r).image (fun x=>a*x)
lemma zGt {a x:A} {r:ℕ}:x∈W.zD a r ↔ a⁻¹*x∈W.ball r:=by
 constructor
 ·intro h
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp h
  simpa using hy
 ·intro h
  exact Finset.mem_image.mpr ⟨a⁻¹*x,h,mul_inv_cancel_left a x⟩
lemma zTd {x:A} {r:ℕ} (hx:x∈W.ball r):x⁻¹∈W.ball r:=by
 have hh:=Finset.inv_mem_inv hx
 simpa [ball,←inv_pow,W.inv_eq] using hh
lemma wW (a:A) (r:ℕ):a∈W.zD a r:=by
 rw [W.zGt]
 simp only [inv_mul_cancel]
 exact Finset.one_mem_pow W.one_mem
lemma jN (a:A) (r:ℕ):(W.zD a r).card=(W.ball r).card:=by
 unfold zD
 exact Finset.card_image_of_injective _ (fun _ _ h=>mul_left_cancel h)
lemma vJ {a x:A} {r:ℕ} (hx:x∈W.zD a r):a∈W.zD x r:=by
 rw [W.zGt]at hx ⊢
 simpa only [mul_inv_rev,inv_inv] using W.zTd hx
lemma yE {a x y:A} {r s:ℕ}
  (hx:x∈W.zD a r) (hy:y∈W.zD x s):y∈W.zD a (r+s):=by
 rw [W.zGt]at hx hy ⊢
 rw [ball,pow_add]
 exact Finset.mem_mul.mpr ⟨a⁻¹*x,hx,x⁻¹*y,hy,by simp [mul_assoc]⟩
lemma uR {a:A} {R r:ℕ} (ha:a∈W.ball R) :
  W.zD a r⊆W.ball (R+r):=by
 intro x hx
 obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
 rw [ball,pow_add]
 exact Finset.mem_mul.mpr ⟨a,ha,y,hy,rfl⟩
lemma xH (r:ℕ):0<(W.ball r).card:=
 Finset.card_pos.mpr ⟨1,Finset.one_mem_pow W.one_mem⟩
lemma uU (J:Finset A) (r:ℕ)
  (hJ:(J:Set A).PairwiseDisjoint (fun a=>W.zD a r))
  (F:Finset A) (hF:∀ a∈J,W.zD a r⊆F) :
  J.card*(W.ball r).card≤F.card:=by
 calc
  _=∑ a∈J,(W.zD a r).card:=by simp only [W.jN,Finset.sum_const_nat]
  _=(J.biUnion (fun a=>W.zD a r)).card:=(Finset.card_biUnion hJ).symm
  _ ≤ _:=Finset.card_le_card (by
   intro x hx
   obtain ⟨a,ha,hx⟩:=Finset.mem_biUnion.mp hx
   exact hF a ha hx)
theorem jY (R r:ℕ) :
  ∃ J:Finset A,J⊆W.ball R ∧
   (J:Set A).PairwiseDisjoint (fun a=>W.zD a r) ∧
   J.card*(W.ball r).card≤(W.ball (R+r)).card ∧
   ∀ x∈W.ball R,∃ a∈J,x∈W.zD a (2*r):=by
 let C:Finset (Finset A):=(W.ball R).powerset.filter
  (fun (J:Finset A)=>(J:Set A).PairwiseDisjoint (fun a=>W.zD a r))
 obtain ⟨J,hJmax⟩:=C.exists_maximal <| Finset.filter_nonempty_iff.mpr
  ⟨∅,Finset.empty_mem_powerset _,by simp⟩
 simp only [C,Finset.mem_filter,Finset.mem_powerset]at hJmax
 obtain ⟨hJR,hJ⟩:=hJmax.1
 refine ⟨J,hJR,hJ,W.uU J r hJ _ (fun a ha=>W.uR (hJR ha)),?_⟩
 intro x hx
 by_cases hxJ:x∈J
 ·exact ⟨x,hxJ,W.wW _ _⟩
 by_cases! hd:∀ a∈J,Disjoint (W.zD x r) (W.zD a r)
 ·exact False.elim (hJmax.not_gt
   ⟨Finset.insert_subset_iff.mpr ⟨hx,hJR⟩,by
    rw [Finset.coe_insert]
    exact hJ.insert (fun a ha _=>hd a ha)⟩
   (Finset.ssubset_insert hxJ))
 ·obtain ⟨a,ha,hd⟩:=hd
  obtain ⟨y,hyx,hya⟩:=Finset.not_disjoint_iff.mp hd
  refine ⟨a,ha,?_⟩
  simpa only [show r+r=2*r by omega] using W.yE hya (W.vJ hyx)
lemma zEj (J:Finset A) (r t K:ℕ)
  (hJ:(J:Set A).PairwiseDisjoint (fun a=>W.zD a r))
  (hvol:(W.ball (t+r)).card≤K*(W.ball r).card) (x:A) :
  (J.filter (fun a=>x∈W.zD a t)).card≤K:=by
 let I:=J.filter (fun a=>x∈W.zD a t)
 have hIJ:I⊆J:=Finset.filter_subset _ _
 have hId:(I:Set A).PairwiseDisjoint (fun a=>W.zD a r):=fun a ha b hb hab=>hJ (hIJ ha) (hIJ hb) hab
 have hsub (a:A) (ha:a∈I):W.zD a r⊆W.zD x (t+r):=by
  intro y hy
  exact W.yE (W.vJ (Finset.mem_filter.mp ha).2) hy
 have hh:=W.uU I r hId (W.zD x (t+r)) hsub
 rw [W.jN]at hh
 exact le_of_mul_le_mul_right (hh.trans hvol) (W.xH r)
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical BigOperators Matrix InnerProductSpace
namespace CriticalPercolation.HarmonicAnalysis
variable {ι:Type*} [Fintype ι]
def wJ (M:Matrix ι ι ℝ) (v:ι → ℝ):ℝ:=v ⬝ᵥ M *ᵥ v
lemma zQg (M:Matrix ι ι ℝ) (hM:M.IsHermitian) (x y:ι → ℝ) :
  x ⬝ᵥ M *ᵥ y=y ⬝ᵥ M *ᵥ x:=by
 have ht:Mᵀ=M:=Matrix.isHermitian_iff_isSymm.mp hM
 calc
  _=Matrix.vecMul x M ⬝ᵥ y:=Matrix.dotProduct_mulVec x M y
  _=Matrix.vecMul x Mᵀ ⬝ᵥ y:=by rw [ht]
  _=_:=by rw [Matrix.vecMul_transpose,dotProduct_comm]
theorem zAy (A B:Matrix ι ι ℝ) (hA:A.PosDef)
    (hB:B.IsHermitian) (hmono:∀ x,wJ A x≤ wJ B x) :
    ∃ (μ:Fin (Fintype.card ι) → ℝ) (b:Module.Basis (Fin (Fintype.card ι)) ℝ (ι → ℝ)),
      (∀ i,1≤μ i)∧B.det=A.det*(∏ i,μ i) ∧
      (∀ x,wJ A x=∑ i,(b.repr x i)^2) ∧
      (∀ x,wJ B x=∑ i,μ i*(b.repr x i)^2):=by
  let:=A.toNormedAddCommGroup hA
  let:SeminormedAddCommGroup (ι → ℝ):=(A.toNormedAddCommGroup hA).toSeminormedAddCommGroup
  let:=A.toInnerProductSpace hA.posSemidef
  let T:(ι → ℝ) →ₗ[ℝ] (ι → ℝ):=Matrix.toLin' (A⁻¹*B)
  have hdet:IsUnit A.det:=isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hinner (x y:ι → ℝ):⟪x,y⟫_ℝ=x ⬝ᵥ A *ᵥ y:=by
    change (A *ᵥ y) ⬝ᵥ star x=_
    simp only [star_trivial,dotProduct_comm]
  have hTinner (x y:ι → ℝ):⟪x,T y⟫_ℝ=x ⬝ᵥ B *ᵥ y:=by
    rw [hinner]
    change x ⬝ᵥ A *ᵥ ((A⁻¹*B) *ᵥ y)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv_cancel_left A B hdet]
  have hT:LinearMap.IsSymmetric (𝕜:=ℝ) (E:=ι → ℝ) T:=by
    intro x y
    rw [real_inner_comm y (T x),hTinner,hTinner]
    exact zQg B hB y x
  have hn:Module.finrank ℝ (ι → ℝ)=Fintype.card ι:=Module.finrank_fintype_fun_eq_card ℝ
  let b:=hT.eigenvectorBasis hn
  let μ:=hT.eigenvalues hn
  have hQa (x:ι → ℝ):wJ A x=⟪x,x⟫_ℝ:=(hinner x x).symm
  have hQb (x:ι → ℝ):wJ B x=⟪x,T x⟫_ℝ:=(hTinner x x).symm
  have hμ (i:Fin (Fintype.card ι)):1≤μ i:=by
    have hh:=hmono (b i)
    rw [hQa,hQb,hT.apply_eigenvectorBasis hn i,inner_smul_right]at hh
    change ⟪b i,b i⟫_ℝ ≤ μ i*⟪b i,b i⟫_ℝ at hh
    simpa only [real_inner_self_eq_norm_sq,OrthonormalBasis.norm_eq_one,one_pow,mul_one] using hh
  refine ⟨μ,b.toBasis,hμ,?_,?_,?_⟩
  · have hh:=hT.det_eq_prod_eigenvalues hn
    change (Matrix.toLin' (A⁻¹*B)).det=∏ i,μ i at hh
    rw [LinearMap.det_toLin',Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]at hh
    calc
      B.det=A.det*(A.det⁻¹*B.det):=by field_simp [hA.det_pos.ne']
      _=_:=congrArg (A.det*·) hh
  · intro x
    rw [hQa,←b.sum_inner_mul_inner x x]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.coe_toBasis_repr_apply,b.repr_apply_apply,real_inner_comm x (b i)]
    ring
  · intro x
    rw [hQb,←b.sum_inner_mul_inner x (T x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [b.coe_toBasis_repr_apply,b.repr_apply_apply,←hT (b i) x,
      hT.apply_eigenvectorBasis hn i,inner_smul_left,real_inner_comm x (b i)]
    change ⟪x,b i⟫_ℝ * (μ i*⟪x,b i⟫_ℝ)=μ i*⟪x,b i⟫_ℝ^2
    ring
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical BigOperators Matrix
namespace CriticalPercolation.HarmonicAnalysis
variable {ι X:Type*} [Fintype ι]
def zR (F:Finset X) (v:ι → X → ℝ):Matrix ι ι ℝ:=
 fun i j=>∑ x∈F,v i x*v j x
def zX (v:ι → X → ℝ) (a:ι → ℝ):X → ℝ:=
 fun x=>∑ i,a i*v i x
omit [Fintype ι] in
lemma uK (F:Finset X) (v:ι → X → ℝ) :
  (zR F v).IsHermitian:=by
 apply Matrix.IsHermitian.ext
 intro i j
 simp only [star_trivial,zR,mul_comm]
lemma wU (F:Finset X) (v:ι → X → ℝ) (a:ι → ℝ) :
  wJ (zR F v) a=zU F (zX v a):=by
 simp only [wJ,zR,Matrix.mulVec,dotProduct,
  zU,zX,pow_two,Finset.mul_sum,Finset.sum_mul]
 calc
  _=∑ i,∑ x∈F,∑ j,a i*(v i x*v j x*a j):=by
   apply Finset.sum_congr rfl
   intro i _
   exact Finset.sum_comm
  _=∑ x∈F,∑ i,∑ j,a i*(v i x*v j x*a j):=Finset.sum_comm
  _=_:=by
   apply Finset.sum_congr rfl
   intro x _
   apply Finset.sum_congr rfl
   intro i _
   apply Finset.sum_congr rfl
   intro j _
   ring
lemma zFr (F:Finset X) (v:ι → X → ℝ)
  (hdetect:∀ a,(∀ x∈F,zX v a x=0) → a=0) :
  (zR F v).PosDef:=by
 rw [Matrix.posDef_iff_dotProduct_mulVec]
 refine ⟨uK F v,?_⟩
 intro a ha
 simp only [star_trivial]
 change 0 < wJ (zR F v) a
 rw [wU]
 apply lt_of_le_of_ne (zQs _ _)
 intro hz
 exact ha (hdetect a ((zLy _ _).mp hz.symm))
lemma uM {F H:Finset X} (hFH:F⊆H)
  (v:ι → X → ℝ) (a:ι → ℝ) :
  wJ (zR F v) a ≤ wJ (zR H v) a:=by
 rw [wU,wU]
 exact zEh hFH _
lemma zDv {F H:Finset X} (hFH:F⊆H)
  (v:ι → X → ℝ) (hF:(zR F v).PosDef) :
  (zR F v).det ≤ (zR H v).det:=by
 obtain ⟨μ,b,hμ,hdet,_,_⟩:=zAy
  (zR F v) (zR H v) hF (uK H v)
  (uM hFH v)
 rw [hdet]
 have hp:(1:ℝ) ≤ ∏ i,μ i:=Finset.one_le_prod (fun index _=>hμ index)
 exact le_mul_of_one_le_right hF.det_pos.le hp
omit [Fintype ι] in
lemma zKn (F:Finset X) (v:ι → X → ℝ) (M:ℝ)
  (hM:0 ≤ M) (hv:∀ i,∀ x∈F,|v i x| ≤ M) (i j:ι) :
  |zR F v i j| ≤ (F.card:ℝ)*M^2:=by
 calc
  _ ≤ ∑ x∈F,|v i x*v j x|:=Finset.abs_sum_le_sum_abs _ _
  _ ≤ ∑ x∈F,M^2:=by
   apply Finset.sum_le_sum
   intro x hx
   rw [abs_mul,pow_two]
   exact mul_le_mul (hv i x hx) (hv j x hx) (abs_nonneg _) hM
  _=_:=by simp
lemma zCy (F:Finset X) (v:ι → X → ℝ) (M:ℝ)
  (hM:0 ≤ M) (hv:∀ i,∀ x∈F,|v i x| ≤ M) :
  |(zR F v).det| ≤ ((Fintype.card ι).factorial:ℝ)*((F.card:ℝ)*M^2)^(Fintype.card ι):=by
 have hh:=Matrix.det_le (abv:=AbsoluteValue.abs) (zKn F v M hM hv)
 simpa only [AbsoluteValue.abs_apply,nsmul_eq_mul] using hh
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
def xW:Submodule ℝ (A → ℝ) where
 carrier:={u | W.wL u}
 zero_mem':=by intro x; simp
 add_mem':=by
  intro u v hu hv x
  change (∑ s∈W.generators,((u x+v x)-(u (x*s)+v (x*s))))=0
  simp_rw [show ∀ s:A,(u x+v x)-(u (x*s)+v (x*s))=(u x-u (x*s))+(v x-v (x*s)) by intro s; ring]
  rw [Finset.sum_add_distrib,hu x,hv x,add_zero]
 smul_mem':=by
  intro c u hu x
  change (∑ s∈W.generators,(c*u x-c*u (x*s)))=0
  simp_rw [←mul_sub]
  rw [←Finset.mul_sum,hu x,mul_zero]
def zY (k:ℕ) (u:A → ℝ):Prop:=
 ∃ C:ℝ,0 ≤ C∧∀ n,∀ x∈W.ball n,|u x| ≤ C*((n:ℝ)+1)^k
def qG (k:ℕ):Submodule ℝ (A → ℝ) where
 carrier:={u | W.zY k u}
 zero_mem':=⟨0,le_rfl,by simp⟩
 add_mem':=by
  rintro u v ⟨C,hC,hu⟩ ⟨D,hD,hv⟩
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro n x hx
  change |u x+v x| ≤ _
  calc
   _ ≤ |u x|+|v x|:=abs_add_le _ _
   _ ≤ C*((n:ℝ)+1)^k+D*((n:ℝ)+1)^k:=add_le_add (hu n x hx) (hv n x hx)
   _=_:=by ring
 smul_mem':=by
  rintro c u ⟨C,hC,hu⟩
  refine ⟨|c| * C,mul_nonneg (abs_nonneg _) hC,?_⟩
  intro n x hx
  change |c*u x| ≤ _
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hu n x hx) (abs_nonneg _)
def zN (k:ℕ):Submodule ℝ (A → ℝ):=
 W.xW ⊓ W.qG k
lemma wT (k:ℕ) (u:A → ℝ) :
  W.zY k u ↔ ∃ C:ℝ,0 ≤ C ∧
   ∀ x,|u x| ≤ C*((W.length x:ℝ)+1)^k:=by
 constructor
 ·rintro ⟨C,hC,hu⟩
  exact ⟨C,hC,fun x=>hu _ _ (W.yD x)⟩
 ·rintro ⟨C,hC,hu⟩
  refine ⟨C,hC,?_⟩
  intro n x hx
  apply (hu x).trans
  apply mul_le_mul_of_nonneg_left _ hC
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast Nat.add_le_add_right (W.length_le_iff.mpr hx) 1
lemma uY {ι:Type*} [Fintype ι] (k:ℕ) (v:ι → A → ℝ)
  (hv:∀ i,W.zY k (v i)) :
  ∃ M:ℝ,0 ≤ M∧∀ n,1 ≤ n → ∀ i,∀ x∈W.ball n,
   |v i x| ≤ M*(n:ℝ)^k:=by
 choose C hC hCv using hv
 let M:=(∑ i,C i)*2^k
 have hm0:0 ≤ M:=mul_nonneg (Finset.sum_nonneg (fun i _=>hC i)) (by positivity)
 refine ⟨M,hm0,?_⟩
 intro n hn i x hx
 have hn':(1:ℝ) ≤ n:=by exact_mod_cast hn
 have hCi:C i ≤ ∑ j,C j:=Finset.single_le_sum (fun j _=>hC j) (Finset.mem_univ i)
 calc
  _ ≤ C i*((n:ℝ)+1)^k:=hCv i n x hx
  _ ≤ (∑ j,C j)*((n:ℝ)+1)^k:=mul_le_mul_of_nonneg_right hCi (by positivity)
  _ ≤ (∑ j,C j)*(2*(n:ℝ))^k:=mul_le_mul_of_nonneg_left
   (pow_le_pow_left₀ (by positivity) (by linarith) k) (Finset.sum_nonneg (fun j _=>hC j))
  _=M*(n:ℝ)^k:=by dsimp [M]; rw [mul_pow]; ring
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical Pointwise BigOperators Matrix
namespace CriticalPercolation.HarmonicAnalysis
variable {A ι:Type*} [Group A] [Fintype ι]
omit [Group A] in
lemma wZ (v:ι → A → ℝ) (a:ι → ℝ) :
  zX v a=Fintype.linearCombination ℝ v a:=by
 funext x
 simp only [zX,Fintype.linearCombination_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
namespace zP
variable (W:zP A)
lemma jA (v:ι → A → ℝ) (hv:LinearIndependent ℝ v) :
  ∃ n₀:ℕ,∀ n≥n₀,(zR (W.ball n) v).PosDef:=by
 let f:=Fintype.linearCombination ℝ v
 obtain ⟨n₀,hn₀⟩:=qH (fun n=>(W.ball n:Set A))
  (fun i j h=>W.ball_mono h) W.yC f.range
 refine ⟨n₀,?_⟩
 intro n hn
 apply zFr
 intro a ha
 have hzero:f a=0:=by
  have hh:=hn₀ ⟨f a,⟨a,rfl⟩⟩ (fun x hx=>by
   change f a x=0
   rw [←wZ]
   exact ha x (W.ball_mono hn hx))
  exact congrArg Subtype.val hh
 exact hv.fintypeLinearCombination_injective (by simpa only [map_zero] using hzero)
lemma uZ (d k:ℕ) (hg:SparseGrowth.zH W.generators d)
  (v:ι → A → ℝ) (hv:∀ i,W.zY k (v i)) (n₀:ℕ) :
  ∃ C:ℝ,0 ≤ C∧∀ R,∃ n≥R,
   ((W.ball (max n n₀)).card:ℝ)^(Fintype.card ι) *
     (zR (W.ball (max n n₀)) v).det ≤
    C*(n:ℝ)^((Fintype.card ι)*(2*d+2*k)):=by
 obtain ⟨C,hC⟩:=hg
 obtain ⟨M,hM,hvM⟩:=W.uY k v hv
 let m:=Fintype.card ι
 let D:ℝ:=(m.factorial:ℝ)*((C:ℝ)*M^2)^m
 refine ⟨(C:ℝ)^m*D,by dsimp [D]; positivity,?_⟩
 intro R
 obtain ⟨n,hn,hvn⟩:=hC (max R (max n₀ 1))
 have hnR:R ≤ n:=by omega
 have hn₀:n₀ ≤ n:=by omega
 have hn1:1 ≤ n:=by omega
 have hvol:((W.ball n).card:ℝ) ≤ (C:ℝ)*(n:ℝ)^d:=by exact_mod_cast hvn
 have hbase:((W.ball n).card:ℝ)*(M*(n:ℝ)^k)^2 ≤
   ((C:ℝ)*M^2)*(n:ℝ)^(d+2*k):=by
  calc
   _ ≤ ((C:ℝ)*(n:ℝ)^d)*(M*(n:ℝ)^k)^2:=
    mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
   _=_:=by rw [mul_pow,←pow_mul,pow_add]; ring_nf
 have hdet:(zR (W.ball n) v).det ≤ D*(n:ℝ)^(m*(d+2*k)):=by
  calc
   _ ≤ |(zR (W.ball n) v).det|:=le_abs_self _
   _ ≤ (m.factorial:ℝ)*(((W.ball n).card:ℝ)*(M*(n:ℝ)^k)^2)^m:=
    zCy _ _ _ (mul_nonneg hM (by positivity)) (hvM n hn1)
   _ ≤ (m.factorial:ℝ)*(((C:ℝ)*M^2)*(n:ℝ)^(d+2*k))^m:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase m) (by positivity)
   _=_:=by
    rw [mul_pow,←pow_mul (n:ℝ),Nat.mul_comm (d+2*k) m]
    dsimp [D]
    ring
 refine ⟨n,hnR,?_⟩
 rw [max_eq_left hn₀]
 calc
  _ ≤ ((W.ball n).card:ℝ)^m*(D*(n:ℝ)^(m*(d+2*k))):=
   mul_le_mul_of_nonneg_left hdet (by positivity)
  _ ≤ ((C:ℝ)*(n:ℝ)^d)^m*(D*(n:ℝ)^(m*(d+2*k))):=
   mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hvol m)
    (by dsimp [D]; positivity)
  _=_:=by
   rw [mul_pow,←pow_mul]
   calc
    _=((C:ℝ)^m*D)*((n:ℝ)^(d*m)*(n:ℝ)^(m*(d+2*k))):=by ring
    _=_:=by rw [←pow_add]; congr 2; ring
theorem uT (d k:ℕ) (hg:SparseGrowth.zH W.generators d)
  (v:ι → A → ℝ) (hv:∀ i,W.zY k (v i))
  (hli:LinearIndependent ℝ v) (hm:0 < Fintype.card ι)
  (L:ℕ) (hL:0 < L) (N:ℕ) :
  ∃ r R:ℕ,N ≤ r∧1 ≤ R∧6*r ≤ R∧10^(2*L)*r ≤ R ∧
   (W.ball (7*r)).card ≤ 10^(4*(2*d+2*k+1))*(W.ball r).card ∧
   (zR (W.ball (5*R)) v).det ≤
    ((10:ℝ)^(4*(2*d+2*k+1)))^(Fintype.card ι)*(zR (W.ball R) v).det ∧
   (W.ball (R+r)).card ≤ (10^(4*(2*d+2*k+1)))^L*(W.ball r).card ∧
   (zR (W.ball R) v).PosDef:=by
 obtain ⟨n₀,hn₀⟩:=W.jA v hli
 let V:ℕ → ℝ:=fun n=>(W.ball (max n n₀)).card
 let D:ℕ → ℝ:=fun n=>(zR (W.ball (max n n₀)) v).det
 have hV:Monotone V:=by
  intro i j hij
  dsimp [V]
  exact_mod_cast Finset.card_le_card (W.ball_mono (max_le_max hij (le_refl n₀)))
 have hD:Monotone D:=by
  intro i j hij
  exact zDv (W.ball_mono (max_le_max hij le_rfl)) v
   (hn₀ _ (le_max_right _ _))
 have hVp:∀ n,0 < V n:=by intro n; dsimp [V]; exact_mod_cast W.xH (max n n₀)
 have hDp:∀ n,0 < D n:=fun n=>(hn₀ _ (le_max_right _ _)).det_pos
 obtain ⟨C,hC,hpoly⟩:=W.uZ d k hg v hv n₀
 obtain ⟨r,R,hr,hR,hrR,hscale,hvr,hdr,hvR⟩:=zEq V D hV hD hVp hDp
  (Fintype.card ι) (2*d+2*k) hm C hC hpoly L hL (max N n₀)
 have hr₀:n₀ ≤ r:=by omega
 have hR₀:n₀ ≤ R:=by omega
 simp only [V,D,max_eq_left hr₀,max_eq_left hR₀,
  max_eq_left (show n₀ ≤ 7*r by omega),max_eq_left (show n₀ ≤ 5*R by omega),
  max_eq_left (show n₀ ≤ R+r by omega)]at hvr hdr hvR
 refine ⟨r,R,by omega,hR,hrR,hscale,?_,hdr,?_,hn₀ R hR₀⟩
 ·exact_mod_cast hvr
 ·exact_mod_cast hvR
end zP
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open scoped Classical BigOperators Matrix
namespace CriticalPercolation.HomogeneousAnalysis
open HarmonicAnalysis
variable {A ι:Type*} [Fintype ι]
namespace zS
variable (W:zS A)
lemma jA (v:ι → A → ℝ) (hv:LinearIndependent ℝ v) :
  ∃ n₀:ℕ,∀ n≥n₀,(zR (W.ball n) v).PosDef:=by
 let f:=Fintype.linearCombination ℝ v
 obtain ⟨n₀,hn₀⟩:=qH (fun n=>(W.ball n:Set A))
  (fun i j h=>W.ball_mono h) W.yC f.range
 refine ⟨n₀,?_⟩
 intro n hn
 apply zFr
 intro a ha
 have hzero:f a=0:=by
  have hh:=hn₀ ⟨f a,⟨a,rfl⟩⟩ (fun x hx=>by
   change f a x=0
   rw [←wZ]
   exact ha x (W.ball_mono hn hx))
  exact congrArg Subtype.val hh
 exact hv.fintypeLinearCombination_injective (by simpa only [map_zero] using hzero)
lemma uZ (d k:ℕ) (hg:W.zH d)
  (v:ι → A → ℝ) (hv:∀ i,W.zY k (v i)) (n₀:ℕ) :
  ∃ C:ℝ,0 ≤ C∧∀ R,∃ n≥R,
   ((W.ball (max n n₀)).card:ℝ)^(Fintype.card ι) *
     (zR (W.ball (max n n₀)) v).det ≤
    C*(n:ℝ)^((Fintype.card ι)*(2*d+2*k)):=by
 obtain ⟨C,hC⟩:=hg
 obtain ⟨M,hM,hvM⟩:=W.uY k v hv
 let m:=Fintype.card ι
 let D:ℝ:=(m.factorial:ℝ)*((C:ℝ)*M^2)^m
 refine ⟨(C:ℝ)^m*D,by dsimp [D]; positivity,?_⟩
 intro R
 obtain ⟨n,hn,hvn⟩:=hC (max R (max n₀ 1))
 have hnR:R ≤ n:=by omega
 have hn₀:n₀ ≤ n:=by omega
 have hn1:1 ≤ n:=by omega
 have hvol:((W.ball n).card:ℝ) ≤ (C:ℝ)*(n:ℝ)^d:=by exact_mod_cast hvn
 have hbase:((W.ball n).card:ℝ)*(M*(n:ℝ)^k)^2 ≤
   ((C:ℝ)*M^2)*(n:ℝ)^(d+2*k):=by
  calc
   _ ≤ ((C:ℝ)*(n:ℝ)^d)*(M*(n:ℝ)^k)^2:=
    mul_le_mul_of_nonneg_right hvol (sq_nonneg _)
   _=_:=by rw [mul_pow,←pow_mul,pow_add]; ring_nf
 have hdet:(zR (W.ball n) v).det ≤ D*(n:ℝ)^(m*(d+2*k)):=by
  calc
   _ ≤ |(zR (W.ball n) v).det|:=le_abs_self _
   _ ≤ (m.factorial:ℝ)*(((W.ball n).card:ℝ)*(M*(n:ℝ)^k)^2)^m:=
    zCy _ _ _ (mul_nonneg hM (by positivity)) (hvM n hn1)
   _ ≤ (m.factorial:ℝ)*(((C:ℝ)*M^2)*(n:ℝ)^(d+2*k))^m:=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase m) (by positivity)
   _=_:=by
    rw [mul_pow,←pow_mul (n:ℝ),Nat.mul_comm (d+2*k) m]
    dsimp [D]
    ring
 refine ⟨n,hnR,?_⟩
 rw [max_eq_left hn₀]
 calc
  _ ≤ ((W.ball n).card:ℝ)^m*(D*(n:ℝ)^(m*(d+2*k))):=
   mul_le_mul_of_nonneg_left hdet (by positivity)
  _ ≤ ((C:ℝ)*(n:ℝ)^d)^m*(D*(n:ℝ)^(m*(d+2*k))):=
   mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hvol m)
    (by dsimp [D]; positivity)
  _=_:=by
   rw [mul_pow,←pow_mul]
   calc
    _=((C:ℝ)^m*D)*((n:ℝ)^(d*m)*(n:ℝ)^(m*(d+2*k))):=by ring
    _=_:=by rw [←pow_add]; congr 2; ring
theorem uT (d k:ℕ) (hg:W.zH d)
  (v:ι → A → ℝ) (hv:∀ i,W.zY k (v i))
  (hli:LinearIndependent ℝ v) (hm:0 < Fintype.card ι)
  (L:ℕ) (hL:0 < L) (N:ℕ) :
  ∃ r R:ℕ,N ≤ r∧1 ≤ R∧6*r ≤ R∧10^(2*L)*r ≤ R ∧
   (W.ball (7*r)).card ≤ 10^(4*(2*d+2*k+1))*(W.ball r).card ∧
   (zR (W.ball (5*R)) v).det ≤
    ((10:ℝ)^(4*(2*d+2*k+1)))^(Fintype.card ι)*(zR (W.ball R) v).det ∧
   (W.ball (R+r)).card ≤ (10^(4*(2*d+2*k+1)))^L*(W.ball r).card ∧
   (zR (W.ball R) v).PosDef:=by
 obtain ⟨n₀,hn₀⟩:=W.jA v hli
 let V:ℕ → ℝ:=fun n=>(W.ball (max n n₀)).card
 let D:ℕ → ℝ:=fun n=>(zR (W.ball (max n n₀)) v).det
 have hV:Monotone V:=by
  intro i j hij
  dsimp [V]
  exact_mod_cast Finset.card_le_card (W.ball_mono (max_le_max hij (le_refl n₀)))
 have hD:Monotone D:=by
  intro i j hij
  exact zDv (W.ball_mono (max_le_max hij le_rfl)) v
   (hn₀ _ (le_max_right _ _))
 have hVp:∀ n,0 < V n:=by intro n; dsimp [V]; exact_mod_cast W.xH (max n n₀)
 have hDp:∀ n,0 < D n:=fun n=>(hn₀ _ (le_max_right _ _)).det_pos
 obtain ⟨C,hC,hpoly⟩:=W.uZ d k hg v hv n₀
 obtain ⟨r,R,hr,hR,hrR,hscale,hvr,hdr,hvR⟩:=zEq V D hV hD hVp hDp
  (Fintype.card ι) (2*d+2*k) hm C hC hpoly L hL (max N n₀)
 have hr₀:n₀ ≤ r:=by omega
 have hR₀:n₀ ≤ R:=by omega
 simp only [V,D,max_eq_left hr₀,max_eq_left hR₀,
  max_eq_left (show n₀ ≤ 7*r by omega),max_eq_left (show n₀ ≤ 5*R by omega),
  max_eq_left (show n₀ ≤ R+r by omega)]at hvr hdr hvR
 refine ⟨r,R,by omega,hR,hrR,hscale,?_,hdr,?_,hn₀ R hR₀⟩
 ·exact_mod_cast hvr
 ·exact_mod_cast hvR
end zS
end CriticalPercolation.HomogeneousAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical BigOperators Matrix
namespace CriticalPercolation.HarmonicAnalysis
variable {ι:Type*} [Fintype ι]
lemma zPr (μ:ι → ℝ) (hμ:∀ i,1 ≤ μ i)
  (C:ℝ) (hC:1 < C) (hprod:(∏ i,μ i) ≤ C^(Fintype.card ι)) :
  Fintype.card ι ≤ 2*(Finset.univ.filter (fun i=>μ i ≤ C^2)).card:=by
 let I:=Finset.univ.filter (fun i=>μ i ≤ C^2)
 let J:=Finset.univ.filter (fun i=>C^2 < μ i)
 have hj (i:ι):(if i∈J then C^2 else 1) ≤ μ i:=by
  split_ifs with hi
  ·exact (Finset.mem_filter.mp hi).2.le
  ·exact hμ i
 have hp:=Finset.prod_le_prod (fun i (_:i∈Finset.univ)=>by
   split_ifs <;> positivity) (fun i (_:i∈Finset.univ)=>hj i)
 have he:(∏ i:ι,if i∈J then C^2 else 1)=(C^2)^J.card:=by
  rw [←Finset.prod_filter]
  simp
 rw [he,←pow_mul]at hp
 have hcard:2*J.card ≤ Fintype.card ι:=(pow_le_pow_iff_right₀ hC).mp (hp.trans hprod)
 have hIJ:I.card+J.card=Fintype.card ι:=by
  have hh:=Finset.card_filter_add_card_filter_not
   (s:=(Finset.univ:Finset ι)) (p:=fun i=>μ i ≤ C^2)
  simpa only [not_le,Finset.card_univ] using hh
 change Fintype.card ι ≤ 2*I.card
 omega
omit [Fintype ι] in
lemma zPq {E:Type*} [AddCommGroup E] [Module ℝ E] (b:Basis ι ℝ E) (I:Finset ι)
  {x:E} (hx:x∈Submodule.span ℝ (Set.range (fun i:I=>b i.val))) :
  ∀ i∉I,b.repr x i=0:=by
 induction hx using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨j,rfl⟩:=hx
  intro i hi
  have hj:j.val≠i:=by intro he; exact hi (he ▸ j.property)
  simp [hj]
 | zero=>simp
 | add x y hx hy ix iy=>
  intro i hi
  simp only [map_add,Finsupp.add_apply,ix i hi,iy i hi,add_zero]
 | smul a x hx ix=>
  intro i hi
  simp only [map_smul,Finsupp.smul_apply,smul_eq_mul,ix i hi,mul_zero]
theorem zAd (A B:Matrix ι ι ℝ) (hA:A.PosDef)
  (hB:B.IsHermitian) (hmono:∀ x,wJ A x ≤ wJ B x)
  (C:ℝ) (hC:1 < C) (hdet:B.det ≤ C^(Fintype.card ι)*A.det) :
  ∃ V:Submodule ℝ (ι → ℝ),
   Fintype.card ι ≤ 2*Module.finrank ℝ V ∧
   ∀ x∈V,wJ B x ≤ C^2*wJ A x:=by
 obtain ⟨μ,b,hμ,hd,hqa,hqb⟩:=zAy A B hA hB hmono
 have hp:(∏ i,μ i) ≤ C^(Fintype.card ι):=by
  rw [hd,mul_comm (C^(Fintype.card ι))]at hdet
  exact (mul_le_mul_iff_right₀ hA.det_pos).mp (by simpa only [mul_comm A.det] using hdet)
 let I:=Finset.univ.filter (fun i=>μ i ≤ C^2)
 let V:=Submodule.span ℝ (Set.range (fun i:I=>b i.val))
 have hind:LinearIndependent ℝ (fun i:I=>b i.val):=
  b.linearIndependent.comp Subtype.val Subtype.val_injective
 have hvdim:Module.finrank ℝ V=I.card:=by
  exact (finrank_span_eq_card hind).trans (Fintype.card_coe I)
 refine ⟨V,?_,?_⟩
 ·rw [hvdim]
  simpa only [Fintype.card_fin] using zPr μ hμ C hC (by simpa using hp)
 ·intro x hx
  rw [hqb,hqa,Finset.mul_sum]
  have hs:=zPq b I hx
  apply Finset.sum_le_sum
  intro i hi
  by_cases hiI:i∈I
  ·exact mul_le_mul_of_nonneg_right (Finset.mem_filter.mp hiI).2 (sq_nonneg _)
  ·rw [hs i hiI,pow_two,zero_mul,mul_zero,mul_zero]
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical Pointwise BigOperators Matrix
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis
variable {A ι:Type*} [Fintype ι] (W:zS A)
lemma uE (v:ι → A → ℝ) (hv:∀ i,W.wL (v i))
  (a:ι → ℝ):W.wL (zX v a):=by
 rw [wZ,Fintype.linearCombination_apply]
 change (∑ i,a i•v i)∈W.xW
 exact W.xW.sum_mem (fun i _=>W.xW.smul_mem (a i) (hv i))
lemma zBs (K s L r R:ℕ) (hr:1 ≤ r)
  (hscale:10^(2*L)*r ≤ R) (hL:8*K^4*s < 10^(4*L)) :
  8*(K:ℝ)^4*(s:ℝ)*(r:ℝ)^2 < (R:ℝ)^2:=by
 have hr':(0:ℝ) < r:=by exact_mod_cast (show 0 < r by omega)
 have hs:(10:ℝ)^(2*L)*(r:ℝ) ≤ R:=by exact_mod_cast hscale
 have hp:=pow_le_pow_left₀ (by positivity:0 ≤ (10:ℝ)^(2*L)*(r:ℝ)) hs 2
 have hLp:8*(K:ℝ)^4*(s:ℝ) < (10:ℝ)^(4*L):=by exact_mod_cast hL
 have hh:=mul_lt_mul_of_pos_right hLp (sq_pos_of_pos hr')
 have he:((10:ℝ)^(2*L)*(r:ℝ))^2=(10:ℝ)^(4*L)*(r:ℝ)^2:=by
  rw [mul_pow,←pow_mul (10:ℝ)]
  congr 2
  ring
 rw [he]at hp
 exact hh.trans_le hp
theorem vC (d k:ℕ) (hg:W.zH d)
    (v:ι → A → ℝ) (hharm:∀ i,W.wL (v i))
    (hpol:∀ i,W.zY k (v i)) (hli:LinearIndependent ℝ v)
    (L:ℕ) (hL:0 < L)
    (hgap:8*(10^(4*(2*d+2*k+1)))^4*W.degree < 10^(4*L)) :
    Fintype.card ι ≤ 2*(10^(4*(2*d+2*k+1)))^L:=by
  by_cases hm:Fintype.card ι=0
  · simp only [hm]; positivity
  have hm':0 < Fintype.card ι:=Nat.pos_of_ne_zero hm
  let K:ℕ:=10^(4*(2*d+2*k+1))
  have hK:1 < (K:ℝ):=by
    have hh:10 ≤ K:=by
      change 10 ≤ 10^(4*(2*d+2*k+1))
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega:0 < 10)
        (by omega:1 ≤ 4*(2*d+2*k+1))
    have hh':(10:ℝ) ≤ K:=by exact_mod_cast hh
    linarith
  obtain ⟨r,R,hr,hR,hrR,hscale,hvol,hdet,hpack,hPD⟩:=
    W.uT d k hg v hpol hli hm' L hL 1
  have hdet':(zR (W.ball (5*R)) v).det ≤
      (K:ℝ)^(Fintype.card ι)*(zR (W.ball R) v).det:=by
    simpa only [K,Nat.cast_pow,Nat.cast_ofNat] using hdet
  obtain ⟨V,hVdim,hVratio⟩:=zAd
    (zR (W.ball R) v) (zR (W.ball (5*R)) v) hPD
    (uK _ _) (uM (W.ball_mono (by omega)) v)
    (K:ℝ) hK hdet'
  obtain ⟨J,hJR,hJ,hJcard,hcover⟩:=W.jY R r
  have hJbound:J.card ≤ K^L:=
    le_of_mul_le_mul_right (hJcard.trans hpack) (W.xH r)
  have hstrict:=zBs K W.degree L r R hr hscale hgap
  let avg:V →ₗ[ℝ] (J → ℝ):=
    { toFun:=fun a c=>∑ x∈W.zD c.val (2*r),zX v a.val x
      map_add':=by
        intro a b
        funext c
        simp only [Submodule.coe_add,zX,Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul':=by
        intro a b
        funext c
        simp only [Submodule.coe_smul,zX,Pi.smul_apply,smul_eq_mul,
          mul_assoc,←Finset.mul_sum,RingHom.id_apply] }
  have hInjective:Injective avg:=by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    apply Subtype.ext
    by_contra hane
    have hane':a.val≠0:=hane
    have hQ:0 < zU (W.ball R) (zX v a.val):=by
      have hh:=(Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hane'
      simpa only [star_trivial,←wU,wJ] using hh
    have havg:∀ c∈J,(∑ x∈W.zD c (2*r),zX v a.val x)=0:=by
      intro c hc
      exact congrFun ha ⟨c,hc⟩
    have hc:=W.uN (W.zPx d hg) R r K hR hrR J hJR hJ hcover hvol
      (zX v a.val) (W.uE v hharm _) havg
    have hl:=hVratio a.val a.property
    rw [wU,wU]at hl
    have hm:=mul_le_mul_of_nonneg_left hl
      (by positivity:0 ≤ 8*(K:ℝ)^2*(W.degree:ℝ)*(r:ℝ)^2)
    have hlow:=mul_lt_mul_of_pos_right hstrict hQ
    nlinarith
  have hdim:Module.finrank ℝ V ≤ J.card:=by
    have hh:=LinearMap.finrank_le_finrank_of_injective hInjective
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using hh
  exact hVdim.trans (Nat.mul_le_mul_left 2 (hdim.trans hJbound))
omit [Fintype ι] in
theorem yQ (d k:ℕ)
  (hg:W.zH d) :
  FiniteDimensional ℝ (W.zN k):=by
 let K:ℕ:=10^(4*(2*d+2*k+1))
 let L:ℕ:=8*K^4*W.degree+1
 have hL:0 < L:=by dsimp [L]; omega
 have hgap:8*K^4*W.degree < 10^(4*L):=by
  have hpow:L < 10^L:=L.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) L)
  have hm:10^L ≤ 10^(4*L):=Nat.pow_le_pow_right (by omega) (by omega)
  exact (by dsimp [L]; omega:8*K^4*W.degree < L).trans (hpow.trans_le hm)
 let B:=2*K^L
 let H:=W.zN k
 let b:=Module.Free.chooseBasis ℝ H
 have hbound {n:ℕ} (w:Fin n → H) (hw:LinearIndependent ℝ w):n ≤ B:=by
  have hj:LinearIndependent ℝ (fun i=>(w i:A → ℝ)):=
   hw.map' H.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hh:=W.vC d k hg (fun i=>(w i:A → ℝ))
   (fun i=>(w i).property.1) (fun i=>(w i).property.2) hj L hL hgap
  simpa only [Fintype.card_fin] using hh
 have hfinite:Finite (Module.Free.ChooseBasisIndex ℝ H):=by
  by_contra h
  let:Infinite (Module.Free.ChooseBasisIndex ℝ H):=not_finite_iff_infinite.mp h
  let e:Fin (B+1) ↪ Module.Free.ChooseBasisIndex ℝ H:=
   (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  have hh:=hbound (fun i=>b (e i)) (b.linearIndependent.comp e e.injective)
  omega
 let:=hfinite
 exact Module.Finite.of_basis b
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Finset
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis
lemma zMc (f:ℕ → ℝ) (hf:Monotone f)
  (hp:∀ n,0<f n) (C:ℝ) (hC:0≤C) (d:ℕ)
  (hg:∀ R,∃ n≥R,f n≤C*(n:ℝ)^d)
  (ε:ℝ) (hε:0<ε) (R:ℕ) :
  ∃ n≥R,f (n+1)-f n≤ε*f n:=by
 obtain ⟨N,hN⟩:=exists_nat_gt ((2:ℝ)^(d+1)/ε)
 obtain ⟨r,hr,hgood⟩:=qS f hf 0 (fun n _=>hp n)
  C hC d 2 (by omega) hg (max R N)
 have hR:R≤r:=by omega
 have hlarge:(2:ℝ)^(d+1)<(r:ℝ)*ε:=by
  have hn:(N:ℝ)≤r:=by exact_mod_cast (show N≤r by omega)
  have he:=(div_lt_iff₀ hε).mp hN
  nlinarith
 by_contra! hbad
 have ht:∀ i≤r,(i:ℝ)*ε*f r≤f (r+i)-f r:=by
  intro i hi
  induction i with
  | zero=>simp
  | succ i ih=>
   have h:=ih (by omega)
   have hh:=(hbad (r+i) (by omega)).le
   have hm:=hf (show r≤r+i by omega)
   have him:=mul_le_mul_of_nonneg_left hm hε.le
   push_cast
   have he:r+(i+1)=r+i+1:=by omega
   rw [he]
   nlinarith
 have h:=ht r le_rfl
 rw [←two_mul]at h
 have hh:=mul_lt_mul_of_pos_right hlarge (hp r)
 norm_num only [Nat.cast_ofNat]at hgood
 nlinarith [hp r]
lemma zCx {A:Type*} (T U V:Finset A)
  (hUT:U⊆T) (hVT:V⊆T) (hcard:U.card=V.card)
  (f:A → ℝ) (M:ℝ) (hM:0≤M) (hb:∀ x∈T,|f x|≤M) :
  |(∑ x∈U,f x)-(∑ x∈V,f x)|≤2*((T.card:ℝ)-U.card)*M:=by
 have hu:(∑ x∈U,f x)+(∑ x∈T\U,f x)=∑ x∈T,f x:=
  by rw [Finset.sum_sdiff_eq_sub hUT]; ring
 have hv:(∑ x∈V,f x)+(∑ x∈T\V,f x)=∑ x∈T,f x:=
  by rw [Finset.sum_sdiff_eq_sub hVT]; ring
 have hs (W:Finset A) (hWT:W⊆T):|∑ x∈T\W,f x|≤((T.card:ℝ)-W.card)*M:=by
  calc
   _ ≤ ∑ x∈T\W,|f x|:=Finset.abs_sum_le_sum_abs _ _
   _ ≤ ∑ x∈T\W,M:=Finset.sum_le_sum (fun x hx=>hb x (Finset.mem_sdiff.mp hx).1)
   _=_:=by
    rw [Finset.sum_const,Finset.card_sdiff_of_subset hWT,nsmul_eq_mul,Nat.cast_sub (Finset.card_le_card hWT)]
 have he:(∑ x∈U,f x)-(∑ x∈V,f x)=(∑ x∈T\V,f x)-(∑ x∈T\U,f x):=by linarith
 rw [he]
 apply (abs_sub _ _).trans
 calc
  _ ≤ (((T.card:ℝ)-V.card)+((T.card:ℝ)-U.card))*M:=by
   linarith [hs V hVT,hs U hUT]
  _ ≤ _:=mul_le_mul_of_nonneg_right (by rw [←hcard]; linarith) hM
end CriticalPercolation.HarmonicAnalysis
namespace CriticalPercolation.SparseGrowth
variable {G:Type*} [Group G] [DecidableEq G]
lemma zNv (S:Finset G) (h1:(1:G)∈S) (d:ℕ)
  (hg:zH S d) (ε:ℝ) (hε:0<ε) (R:ℕ) :
  ∃ n≥R,((S^(n+1)).card:ℝ)-(S^n).card≤ε*(S^n).card:=by
 obtain ⟨C,hC⟩:=hg
 apply HarmonicAnalysis.zMc (fun n=>((S^n).card:ℝ))
  (fun i j hij=>by dsimp; exact_mod_cast Finset.card_le_card (Finset.pow_subset_pow_right h1 hij))
  (fun n=>by exact_mod_cast Finset.card_pos.mpr ⟨1,Finset.one_mem_pow h1⟩)
  C (Nat.cast_nonneg C) d ?_ ε hε R
 intro T
 obtain ⟨n,hn,hb⟩:=hC T
 exact ⟨n,hn,by exact_mod_cast hb⟩
lemma zJq (S:Finset G) (h1:(1:G)∈S)
  (n:ℕ) (s:G) (hs:s∈S) (f:G → ℝ) (M:ℝ)
  (hM:0≤M) (hb:∀ x,|f x|≤M) :
  |(∑ x∈S^n,f (s*x))-(∑ x∈S^n,f x)|≤
   2*(((S^(n+1)).card:ℝ)-(S^n).card)*M:=by
 have hT:(S^n).image (fun x=>s*x)⊆S^(n+1):=by
  intro x hx
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
  rw [pow_succ']
  exact Finset.mul_mem_mul hs ha
 have hU:S^n⊆S^(n+1):=Finset.pow_subset_pow_right h1 (Nat.le_succ n)
 have he:((S^n).image (fun x=>s*x)).card=(S^n).card:=
  Finset.card_image_of_injective _ (mul_right_injective s)
 have H:=HarmonicAnalysis.zCx
  (S^(n+1)) ((S^n).image (fun x=>s*x)) (S^n) hT hU he f M hM (fun x _=>hb x)
 rw [he,Finset.sum_image (fun x _ y _ h=>mul_left_cancel h)]at H
 exact H
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
namespace CriticalPercolation.HarmonicAnalysis
lemma jS (E N:ℕ → ℝ)
  (hpos:∀ n,0<E n) (hm:Antitone E)
  (hdis:∀ n,N n≤E n-E (n+1))
  (d:ℕ) (C:ℝ) (hC:0≤C)
  (hg:∀ R,∃ n≥R,(E n)⁻¹≤C*(n:ℝ)^d)
  (ε:ℝ) (hε:0<ε):∃ n,N n≤ε*E n:=by
 by_contra! hbad
 have hmono:Monotone (fun n=>(E n)⁻¹):=by
  intro i j hij
  exact (inv_le_inv₀ (hpos i) (hpos j)).mpr (hm hij)
 obtain ⟨R,hR⟩:=exists_nat_gt ((2:ℝ)^(d+1)/ε)
 obtain ⟨r,hr,hgood⟩:=qS (fun n=>(E n)⁻¹) hmono
  0 (fun n _=>inv_pos.mpr (hpos n)) C hC d 2 (by omega) hg R
 have hratio:E r≤(2:ℝ)^(d+1)*E (2*r):=by
  have hh:1/E (2*r)≤(2:ℝ)^(d+1)/E r:=by
   simpa only [Nat.cast_ofNat,one_div,div_eq_mul_inv,one_mul] using hgood
  have hh':=(div_le_div_iff₀ (hpos (2*r)) (hpos r)).mp hh
  simpa only [one_mul] using hh'
 have hεr:(2:ℝ)^(d+1)<(r:ℝ)*ε:=by
  have hh:(R:ℝ)≤r:=by exact_mod_cast (le_max_left R 0).trans hr
  have hh':=(div_lt_iff₀ hε).mp hR
  nlinarith
 have ht:∀ i≤r,(i:ℝ)*ε*E (2*r)≤E r-E (r+i):=by
  intro i hi
  induction i with
  | zero=>simp
  | succ i ih=>
   have H:=ih (by omega)
   have HD:=(hbad (r+i)).le.trans (hdis (r+i))
   have HM:=mul_le_mul_of_nonneg_left (hm (by omega:r+i≤2*r)) hε.le
   push_cast
   have he:r+(i+1)=r+i+1:=by omega
   rw [he]
   nlinarith
 have hh:=ht r le_rfl
 rw [←two_mul]at hh
 have hh':=mul_lt_mul_of_pos_right hεr (hpos (2*r))
 nlinarith [hpos (2*r)]
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis
variable {A:Type*} [Group A]
abbrev zJ (A:Type*):=lp (fun _:A=>ℝ) 2
private lemma zSt (a:A) (f:zJ A) :
  Memℓp (fun x=>f (a*x)) 2:=by
 apply (memℓp_gen_iff (by norm_num:0 < (2:ENNReal).toReal)).mpr
 have hf:Summable (fun x:A=>‖f x‖^(2:ENNReal).toReal):=
  (lp.memℓp f).summable (by norm_num)
 exact (Equiv.mulLeft a).summable_iff.mpr hf
private def zLr (a:A) (f:zJ A):zJ A:=
 ⟨fun x=>f (a*x),zSt a f⟩
private def zQj (a:A):zJ A ≃ₗ[ℝ] zJ A where
 toFun:=zLr a⁻¹
 invFun:=zLr a
 left_inv f:=by
  apply Subtype.ext
  funext x
  change f (a⁻¹*(a*x))=f x
  rw [inv_mul_cancel_left]
 right_inv f:=by
  apply Subtype.ext
  funext x
  change f (a*(a⁻¹*x))=f x
  rw [mul_inv_cancel_left]
 map_add' f g:=by apply Subtype.ext; rfl
 map_smul' c f:=by apply Subtype.ext; rfl
def regular (a:A):zJ A ≃ₗᵢ[ℝ] zJ A:=
 (zQj a).isometryOfInner (by
  intro f g
  change (∑' x,inner ℝ (f (a⁻¹*x)) (g (a⁻¹*x)))=∑' x,inner ℝ (f x) (g x)
  exact (Equiv.mulLeft a⁻¹).tsum_eq (fun x:A=>inner ℝ (f x) (g x)))
@[simp] lemma zPd (a:A) (f:zJ A) (x:A) :
  regular a f x=f (a⁻¹*x):=rfl
@[simp] lemma zTt (f:zJ A):regular 1 f=f:=by ext x; simp
@[simp] lemma zGw (a b:A) (f:zJ A) :
  regular (a*b) f=regular a (regular b f):=by ext x; simp [mul_assoc]
lemma zSr (a:A) (f g:zJ A) :
  inner ℝ (regular a f) g=inner ℝ f (regular a⁻¹ g):=by
 have h:=(regular a).inner_map_map f (regular a⁻¹ g)
 simpa only [←zGw,mul_inv_cancel,zTt] using h
namespace zP
variable (W:zP A)
def uJ:zJ A →ₗ[ℝ] zJ A:=
 (W.generators.card:ℝ)⁻¹ • ∑ s∈W.generators,(regular s).toLinearEquiv.toLinearMap
def zG:zJ A →ₗ[ℝ] zJ A:=
 (1/2:ℝ)•(LinearMap.id+W.uJ)
def zE (f:zJ A):ℝ:=inner ℝ f (f-W.zG f)
lemma wY:0 < W.generators.card:=
 Finset.card_pos.mpr ⟨1,W.one_mem⟩
lemma jG (f:zJ A) :
  W.uJ f=(W.generators.card:ℝ)⁻¹ • ∑ s∈W.generators,regular s f:=by
 simp [uJ,LinearMap.sum_apply]
lemma wS (f:zJ A) :
  W.zG f=(1/2:ℝ)•(f+W.uJ f):=rfl
lemma zFp (f:zJ A):‖W.uJ f‖≤‖f‖:=by
 have hc:(0:ℝ)<W.generators.card:=by exact_mod_cast W.wY
 rw [W.jG,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc)]
 calc
  _ ≤ (W.generators.card:ℝ)⁻¹*∑ s∈W.generators,‖regular s f‖:=
   mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)
  _ = ‖f‖:=by simp [hc.ne']
lemma zNd (f g:zJ A) :
  inner ℝ (W.uJ f) g=inner ℝ f (W.uJ g):=by
 simp only [W.jG,real_inner_smul_left,real_inner_smul_right,sum_inner,inner_sum]
 congr 1
 simp only [zSr]
 apply Finset.sum_bij (fun s _=>s⁻¹)
 ·intro s hs
  rw [←W.inv_eq]
  exact Finset.inv_mem_inv hs
 ·intro a _ b _ h; exact inv_injective h
 ·intro b hb
  refine ⟨b⁻¹,?_,inv_inv b⟩
  rw [←W.inv_eq]
  exact Finset.inv_mem_inv hb
 ·intro s hs; rfl
lemma uS (f g:zJ A) :
  inner ℝ (W.zG f) g=inner ℝ f (W.zG g):=by
 simp only [W.wS,real_inner_smul_left,real_inner_smul_right,
  inner_add_left,inner_add_right,W.zNd]
lemma zDr (f:zJ A):‖W.zG f‖≤‖f‖:=by
 rw [W.wS,norm_smul]
 norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
 have ht:=norm_add_le f (W.uJ f)
 have ha:=W.zFp f
 linarith
lemma zCi (f:zJ A):0 ≤ inner ℝ f (W.zG f):=by
 have hb:=abs_real_inner_le_norm f (W.uJ f)
 have h:=mul_le_mul_of_nonneg_left (W.zFp f) (norm_nonneg f)
 have hl:=(abs_le.mp (hb.trans h)).1
 simp only [W.wS,real_inner_smul_right,inner_add_right,
  real_inner_self_eq_norm_sq]
 nlinarith
lemma xN (f:zJ A):0≤W.zE f:=by
 have hb:=real_inner_le_norm f (W.zG f)
 have h:=mul_le_mul_of_nonneg_left (W.zDr f) (norm_nonneg f)
 unfold zE
 rw [inner_sub_right,real_inner_self_eq_norm_sq]
 nlinarith
lemma xT (f:zJ A) :
  ‖f-W.zG f‖^2 ≤ W.zE f-W.zE (W.zG f):=by
 have hp:=W.zCi (f-W.zG f)
 rw [map_sub]at hp
 simp only [inner_sub_left,inner_sub_right]at hp
 rw [←W.uS f (W.zG f)]at hp
 have hcomm:inner ℝ (W.zG f) f=inner ℝ f (W.zG f):=real_inner_comm _ _
 unfold zE
 simp only [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real]
 nlinarith [real_inner_self_eq_norm_sq (W.zG f)]
lemma xC (f:zJ A) :
  (∑ s∈W.generators,‖regular s f-f‖^2) =
   4*(W.generators.card:ℝ)*W.zE f:=by
 have hc:(W.generators.card:ℝ)≠0:=by exact_mod_cast W.wY.ne'
 simp only [norm_sub_sq_real,LinearIsometryEquiv.norm_map,
  Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
  nsmul_eq_mul,←Finset.mul_sum]
 unfold zE
 simp only [inner_sub_right,W.wS,real_inner_smul_right,
  inner_add_right,real_inner_self_eq_norm_sq,W.jG,inner_sum]
 simp_rw [real_inner_comm (regular _ f) f]
 field_simp
 ring
end zP
end CriticalPercolation.HarmonicAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
lemma yK (f:zJ A) (x:A) :
  W.zG f x=(1/2:ℝ)*(f x+
   (W.generators.card:ℝ)⁻¹*∑ s∈W.generators,f (s⁻¹*x)):=by
 simp only [W.wS,W.jG,lp.coeFn_smul,lp.coeFn_add,
  lp.coeFn_sum,Pi.smul_apply,Pi.add_apply,Finset.sum_apply,zPd,smul_eq_mul]
lemma qZ (f:zJ A) (hf:∀ x,0≤f x) :
  ∀ x,0≤W.zG f x:=by
 intro x
 rw [W.yK]
 exact mul_nonneg (by norm_num) (add_nonneg (hf x)
  (mul_nonneg (by positivity) (Finset.sum_nonneg (fun s _=>hf _))))
lemma zJf (f:zJ A) (m:ℝ) (hf:HasSum (fun x=>f x) m) :
  HasSum (fun x=>W.zG f x) m:=by
 have hs:HasSum (fun x=>∑ s∈W.generators,f (s⁻¹*x))
   ((W.generators.card:ℝ)*m):=by
  simpa only [Finset.sum_const,nsmul_eq_mul,Function.comp_apply,Equiv.coe_mulLeft] using
   hasSum_sum (s:=W.generators) (fun s _=>
    (Equiv.mulLeft s⁻¹).hasSum_iff.mpr hf)
 have hc:(W.generators.card:ℝ)≠0:=by exact_mod_cast W.wY.ne'
 have hh:=HasSum.mul_left (1/2:ℝ) (hf.add (HasSum.mul_left (W.generators.card:ℝ)⁻¹ hs))
 have he:(1/2:ℝ)*(m+(W.generators.card:ℝ)⁻¹*((W.generators.card:ℝ)*m))=m:=by
  field_simp; ring
 rw [he]at hh
 simpa only [W.yK] using hh
def zA (n:ℕ):zJ A:=
 (W.zG^n) (lp.single 2 (1:A) (1:ℝ))
@[simp] lemma zMz:W.zA 0=lp.single 2 (1:A) (1:ℝ):=rfl
lemma yB (n:ℕ):W.zA (n+1)=W.zG (W.zA n):=by
 simp only [zA,pow_succ',Module.End.mul_apply]
lemma qK (n:ℕ):∀ x,0≤W.zA n x:=by
 induction n with
 | zero=>intro x; simp only [zMz,lp.single_apply,Pi.single_apply]; split <;> norm_num
 | succ n ih=>rw [W.yB]; exact W.qZ _ ih
lemma zFz (n:ℕ):HasSum (fun x=>W.zA n x) 1:=by
 induction n with
 | zero=>
  simpa only [zMz,lp.single_apply,Pi.single_apply] using hasSum_ite_eq (1:A) (1:ℝ)
 | succ n ih=>rw [W.yB]; exact W.zJf _ _ ih
lemma zQv (n:ℕ):0<W.zA n 1:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [W.yB,W.yK]
  have hs:0≤(W.generators.card:ℝ)⁻¹*∑ s∈W.generators,W.zA n (s⁻¹*1):=by
   apply mul_nonneg (by positivity)
   exact Finset.sum_nonneg (fun s _=>W.qK n _)
  positivity
lemma xB (n:ℕ) {x:A} (hx:x∉W.ball n):W.zA n x=0:=by
 induction n generalizing x with
 | zero=>
  have hh:x≠1:=by simpa [ball] using hx
  simp [hh]
 | succ n ih=>
  rw [W.yB,W.yK]
  have hxn:x∉W.ball n:=fun h=>hx (W.ball_mono (by omega) h)
  rw [ih hxn]
  have hs:(∑ s∈W.generators,W.zA n (s⁻¹*x))=0:=by
   apply Finset.sum_eq_zero
   intro s hs
   apply ih
   intro h
   apply hx
   change x∈W.generators^(n+1)
   rw [pow_succ']
   exact Finset.mem_mul.mpr ⟨s,hs,s⁻¹*x,h,mul_inv_cancel_left s x⟩
  rw [hs]; ring
lemma kC (n:ℕ) (f g:zJ A) :
  inner ℝ ((W.zG^n) f) g=inner ℝ f ((W.zG^n) g):=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih=>
  calc
   _=inner ℝ ((W.zG^n) (W.zG f)) g:=by
    rw [pow_succ,Module.End.mul_apply]
   _=inner ℝ (W.zG f) ((W.zG^n) g):=ih _ _
   _=inner ℝ f (W.zG ((W.zG^n) g)):=W.uS _ _
   _=_:=by rw [pow_succ',Module.End.mul_apply]
lemma zKy (n:ℕ):W.zA (2*n) 1=‖W.zA n‖^2:=by
 have hh:=W.kC n (lp.single 2 (1:A) (1:ℝ)) (W.zA n)
 rw [lp.inner_single_left]at hh
 have he:(W.zG^n) (W.zA n)=W.zA (2*n):=by
  simp only [zA,←Module.End.mul_apply,←pow_add,two_mul]
 rw [he]at hh
 change inner ℝ (W.zA n) (W.zA n)=inner ℝ 1 (W.zA (2*n) 1) at hh
 simpa only [real_inner_self_eq_norm_sq,Real.inner_apply,one_mul] using hh.symm
lemma zCd (n:ℕ) :
  ‖W.zA n‖^2=∑ x∈W.ball n,(W.zA n x)^2:=by
 rw [←real_inner_self_eq_norm_sq]
 change (∑' x:A,inner ℝ (W.zA n x) (W.zA n x))=_
 simp only [Real.inner_apply]
 rw [tsum_eq_sum (s:=W.ball n)]
 ·apply Finset.sum_congr rfl; intro x _; ring
 ·intro x hx; rw [W.xB n hx]; simp
lemma qW (n:ℕ) :
  1≤((W.ball n).card:ℝ)*‖W.zA n‖^2:=by
 have hmass:(∑ x∈W.ball n,W.zA n x)=1:=by
  rw [←(W.zFz n).tsum_eq]
  exact (tsum_eq_sum (f:=fun x=>W.zA n x) (s:=W.ball n)
   (fun x hx=>W.xB n (x:=x) hx)).symm
 have hcs:=Finset.sum_mul_sq_le_sq_mul_sq (W.ball n) (fun _=>(1:ℝ))
  (fun x=>W.zA n x)
 simpa only [one_mul,hmass,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,
  ←W.zCd] using hcs
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
lemma zJn [Infinite A] (r:ℕ) :
  ∃ a∈W.ball (r+1),a∉W.ball r:=by
 by_contra! hbad
 have he:W.ball (r+1)=W.ball r:=
  Finset.Subset.antisymm hbad (W.ball_mono (by omega))
 have hs:∀ n,W.ball n⊆W.ball r:=by
  intro n
  induction n with
  | zero=>
   apply W.ball_mono
   omega
  | succ n ih=>
   change W.generators^(n+1)⊆W.ball r
   rw [pow_succ]
   have hh:=Finset.mul_subset_mul ih (Finset.Subset.refl W.generators)
   exact hh.trans (by simpa only [ball,←pow_succ] using he.le)
 have hfinite:(Set.univ:Set A).Finite:=(W.ball r).finite_toSet.subset (by
  intro a _
  obtain ⟨n,hn⟩:=W.yC a
  exact hs n hn)
 exact Set.infinite_univ hfinite
lemma zJx (f:zJ A) (C:ℝ)
  (hgen:∀ s∈W.generators,‖regular s f-f‖≤C) (r:ℕ)
  {a:A} (ha:a∈W.ball r):‖regular a f-f‖≤(r:ℝ)*C:=by
 induction r generalizing a with
 | zero=>
  have he:a=1:=by simpa [ball] using ha
  simp [he]
 | succ r ih=>
  change a∈W.generators^(r+1) at ha
  rw [pow_succ]at ha
  obtain ⟨b,hb,s,hs,rfl⟩:=Finset.mem_mul.mp ha
  have he:regular (b*s) f-f=regular b (regular s f-f)+(regular b f-f):=by
   rw [zGw,map_sub]
   abel
  rw [he]
  calc
   _ ≤ ‖regular b (regular s f-f)‖+‖regular b f-f‖:=norm_add_le _ _
   _ = ‖regular s f-f‖+‖regular b f-f‖:=by rw [LinearIsometryEquiv.norm_map]
   _ ≤ C+(r:ℝ)*C:=add_le_add (hgen s hs) (ih hb)
   _=_:=by push_cast; ring
lemma xR (f:zJ A) (r:ℕ)
  {a:A} (ha:a∈W.ball r) :
  ‖regular a f-f‖≤(r:ℝ)*Real.sqrt (4*(W.generators.card:ℝ)*W.zE f):=by
 apply W.zJx f _ ?_ r ha
 intro s hs
 have h:=(Finset.single_le_sum (f:=fun t=>‖regular t f-f‖^2)
  (fun _ _=>sq_nonneg _) hs).trans_eq (W.xC f)
 have he:0≤4*(W.generators.card:ℝ)*W.zE f:=by
  exact mul_nonneg (by positivity) (W.xN f)
 have hsqrt:=Real.sq_sqrt he
 nlinarith [norm_nonneg (regular s f-f),Real.sqrt_nonneg (4*(W.generators.card:ℝ)*W.zE f)]
lemma xS [Infinite A] (r:ℕ) (f:zJ A)
  (hsupp:∀ a∉W.ball r,f a=0) :
  f 1^2≤(r+1:ℝ)^2*4*(W.generators.card:ℝ)*W.zE f:=by
 obtain ⟨a,ha,ha'⟩:=W.zJn r
 have hai:a⁻¹∉W.ball r:=by
  intro hh
  have hi:=Finset.inv_mem_inv hh
  apply ha'
  simpa only [ball,←inv_pow,W.inv_eq,inv_inv] using hi
 have hp:=lp.norm_apply_le_norm (by norm_num:(2:ENNReal)≠0) (regular a f-f) 1
 have hb:=W.xR f (r+1) ha
 have hv:‖(regular a f-f) 1‖=|f 1|:=by
  simp only [lp.coeFn_sub,Pi.sub_apply,zPd,mul_one,hsupp a⁻¹ hai,
   zero_sub,norm_neg,Real.norm_eq_abs]
 rw [hv]at hp
 have h:=hp.trans hb
 have ht:=pow_le_pow_left₀ (abs_nonneg (f 1)) h 2
 have he:0≤4*(W.generators.card:ℝ)*W.zE f:=
  mul_nonneg (by positivity) (W.xN f)
 rw [mul_pow,Real.sq_sqrt he,sq_abs]at ht
 push_cast at ht
 nlinarith
lemma wH [Infinite A] (n:ℕ):0<W.zE (W.zA n):=by
 have hp:=W.zQv n
 have hb:=W.xS n (W.zA n) (fun _ ha=>W.xB n ha)
 have hn:=W.xN (W.zA n)
 by_contra! h
 have he:W.zE (W.zA n)=0:=le_antisymm h hn
 rw [he,mul_zero]at hb
 nlinarith
lemma kP [Infinite A] (n:ℕ) :
  1≤((W.ball n).card:ℝ)^2*(2*(n:ℝ)+1)^2*4*(W.generators.card:ℝ)*
   W.zE (W.zA (2*n)):=by
 have hn:=W.qW n
 have hb:=W.xS (2*n) (W.zA (2*n))
  (fun _ ha=>W.xB _ ha)
 rw [W.zKy]at hb
 have hsq:1≤((W.ball n).card:ℝ)^2*(‖W.zA n‖^2)^2:=by
  nlinarith [mul_self_le_mul_self (by norm_num:(0:ℝ)≤1) hn]
 have hh:=mul_le_mul_of_nonneg_left hb (sq_nonneg ((W.ball n).card:ℝ))
 push_cast at hh
 nlinarith
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
def zM (f:zJ A) (t:A) (x:A):ℝ:=
 inner ℝ (regular x f-f) (regular t f-f)/(4*(W.generators.card:ℝ)*W.zE f)
lemma zDz (f:zJ A) :
  ∃ t∈W.generators,4*W.zE f≤‖regular t f-f‖^2:=by
 by_contra! h
 have hh:=Finset.sum_lt_sum_of_nonempty (show W.generators.Nonempty from ⟨1,W.one_mem⟩)
  (fun s hs=>h s hs)
 rw [W.xC]at hh
 simp only [Finset.sum_const,nsmul_eq_mul]at hh
 nlinarith
lemma zMx (f:zJ A) (t:A) :
  W.zM f t 1=0:=by simp [zM]
lemma uH (f:zJ A) (hf:0<W.zE f)
  (t:A) (ht:t∈W.generators) (x s:A) (hs:s∈W.generators) :
  |W.zM f t (x*s)-W.zM f t x|≤1:=by
 let q:=4*(W.generators.card:ℝ)*W.zE f
 have hc:(0:ℝ)<W.generators.card:=by exact_mod_cast W.wY
 have hq:0<q:=mul_pos (mul_pos (by norm_num) hc) hf
 have hg (a:A) (ha:a∈W.generators):‖regular a f-f‖≤Real.sqrt q:=by
  have h:=W.xR f 1 (by simpa [ball] using ha)
  simpa only [Nat.cast_one,one_mul] using h
 have he:(regular (x*s) f-f)-(regular x f-f)=regular x (regular s f-f):=by
  rw [zGw,map_sub]
  abel
 unfold zM
 rw [←sub_div,←inner_sub_left,he,abs_div,abs_of_pos hq]
 apply (div_le_one hq).mpr
 calc
  _ ≤ ‖regular x (regular s f-f)‖*‖regular t f-f‖:=abs_real_inner_le_norm _ _
  _ = ‖regular s f-f‖*‖regular t f-f‖:=by rw [LinearIsometryEquiv.norm_map]
  _ ≤ Real.sqrt q*Real.sqrt q:=mul_le_mul (hg s hs) (hg t ht) (norm_nonneg _) (Real.sqrt_nonneg _)
  _=q:=Real.mul_self_sqrt hq.le
lemma vD (f:zJ A) (hf:0<W.zE f)
  (t:A) (ht:t∈W.generators) (x:A) :
  |W.zM f t x|≤(W.length x:ℝ):=by
 let q:=4*(W.generators.card:ℝ)*W.zE f
 have hc:(0:ℝ)<W.generators.card:=by exact_mod_cast W.wY
 have hq:0<q:=mul_pos (mul_pos (by norm_num) hc) hf
 have hx:=W.xR f (W.length x) (W.yD x)
 have ht':=W.xR f 1 (by simpa [ball] using ht)
 simp only [Nat.cast_one,one_mul]at ht'
 unfold zM
 rw [abs_div,abs_of_pos hq]
 apply (div_le_iff₀ hq).mpr
 calc
  _ ≤ ‖regular x f-f‖*‖regular t f-f‖:=abs_real_inner_le_norm _ _
  _ ≤ ((W.length x:ℝ)*Real.sqrt q)*Real.sqrt q:=
   mul_le_mul hx ht' (norm_nonneg _) (by positivity)
  _=(W.length x:ℝ)*q:=by rw [mul_assoc,Real.mul_self_sqrt hq.le]
lemma zCp (f:zJ A) (hf:0<W.zE f)
  (t:A) (ht:4*W.zE f≤‖regular t f-f‖^2) :
  (W.generators.card:ℝ)⁻¹≤W.zM f t t:=by
 have hc:(0:ℝ)<W.generators.card:=by exact_mod_cast W.wY
 have hq:0<4*(W.generators.card:ℝ)*W.zE f:=by positivity
 unfold zM
 rw [real_inner_self_eq_norm_sq]
 apply (le_div_iff₀ hq).mpr
 have he:(W.generators.card:ℝ)⁻¹*(4*(W.generators.card:ℝ)*W.zE f)=4*W.zE f:=by
  field_simp
 rw [he]
 exact ht
lemma zNa (f:zJ A) :
  (∑ s∈W.generators,(f-regular s f))=(2*(W.generators.card:ℝ))•(f-W.zG f):=by
 have hc:(W.generators.card:ℝ)≠0:=by exact_mod_cast W.wY.ne'
 rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,W.wS,W.jG]
 simp only [smul_sub,smul_add,smul_smul]
 have h1:(2*(W.generators.card:ℝ))*(1/2)=W.generators.card:=by ring
 have h2:(2*(W.generators.card:ℝ))*(1/2)*(W.generators.card:ℝ)⁻¹=1:=by field_simp
 rw [h1,←mul_assoc (2*(W.generators.card:ℝ)) (1/2) (W.generators.card:ℝ)⁻¹,h2,one_smul]
 module
lemma uX (f:zJ A) (t x:A) :
  (∑ s∈W.generators,(W.zM f t x-W.zM f t (x*s)))=
   (2*(W.generators.card:ℝ))* inner ℝ (regular x (f-W.zG f)) (regular t f-f) /
    (4*(W.generators.card:ℝ)*W.zE f):=by
 simp only [zM,←sub_div,←Finset.sum_div,←inner_sub_left,←sum_inner]
 have he:(∑ s∈W.generators,(regular x f-f-(regular (x*s) f-f)))=
   regular x (∑ s∈W.generators,(f-regular s f)):=by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [zGw,map_sub]
  abel
 rw [he,W.zNa,map_smul,real_inner_smul_left]
lemma vU (f:zJ A) (hf:0<W.zE f)
  (t:A) (ht:t∈W.generators) (x:A) :
  (∑ s∈W.generators,(W.zM f t x-W.zM f t (x*s)))^2≤
   (W.generators.card:ℝ)*‖f-W.zG f‖^2/W.zE f:=by
 have hc:(0:ℝ)<W.generators.card:=by exact_mod_cast W.wY
 have hgrad:=(Finset.single_le_sum (f:=fun s=>‖regular s f-f‖^2)
  (fun s hs=>sq_nonneg _) ht).trans_eq (W.xC f)
 have hi:=abs_real_inner_le_norm (regular x (f-W.zG f)) (regular t f-f)
 rw [LinearIsometryEquiv.norm_map]at hi
 have hisq:=pow_le_pow_left₀ (abs_nonneg _) hi 2
 rw [sq_abs,mul_pow]at hisq
 have hb:=mul_le_mul_of_nonneg_left hgrad (sq_nonneg ‖f-W.zG f‖)
 rw [W.uX]
 rw [div_pow]
 apply (div_le_div_iff₀ (sq_pos_of_pos (show 0<4*(W.generators.card:ℝ)*W.zE f by positivity)) hf).mpr
 have hm:=mul_le_mul_of_nonneg_left (hisq.trans hb)
  (show 0≤4*(W.generators.card:ℝ)^2*W.zE f by positivity)
 nlinarith only [hm]
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
lemma jK:Antitone (fun n=>W.zE (W.zA n)):=by
 apply antitone_nat_of_succ_le
 intro n
 have h:=W.xT (W.zA n)
 rw [←W.yB]at h
 nlinarith [sq_nonneg ‖W.zA n-W.zG (W.zA n)‖]
lemma jB [Infinite A] (d:ℕ)
  (hg:SparseGrowth.zH W.generators d) :
  ∃ C:ℝ,0≤C∧∀ R,∃ m≥R,
   (W.zE (W.zA m))⁻¹≤C*(m:ℝ)^(2*d+2):=by
 obtain ⟨C,hC⟩:=hg
 refine ⟨36*(W.generators.card:ℝ)*(C:ℝ)^2,by positivity,?_⟩
 intro R
 obtain ⟨n,hn,hvol⟩:=hC (max R 1)
 have hn1:1≤n:=(le_max_right R 1).trans hn
 have hnR:R≤n:=(le_max_left R 1).trans hn
 refine ⟨2*n,by omega,?_⟩
 have hV:((W.ball n).card:ℝ)≤(C:ℝ)*(n:ℝ)^d:=by exact_mod_cast hvol
 have hn':(1:ℝ)≤n:=by exact_mod_cast hn1
 have hpoly:((W.ball n).card:ℝ)^2*(2*(n:ℝ)+1)^2*4*(W.generators.card:ℝ)≤
   (36*(W.generators.card:ℝ)*(C:ℝ)^2)*((2*n:ℕ):ℝ)^(2*d+2):=by
  calc
   _ ≤ ((C:ℝ)*(n:ℝ)^d)^2*(3*(n:ℝ))^2*4*(W.generators.card:ℝ):=by
    gcongr
    linarith
   _=(36*(W.generators.card:ℝ)*(C:ℝ)^2)*(n:ℝ)^(2*d+2):=by
    rw [pow_add,pow_mul]
    ring
   _ ≤ _:=by
    gcongr
    linarith
 have hb:=W.kP n
 have hh:=mul_le_mul_of_nonneg_right hpoly (W.wH (2*n)).le
 have hf:1≤((36*(W.generators.card:ℝ)*(C:ℝ)^2)*((2*n:ℕ):ℝ)^(2*d+2))*
   W.zE (W.zA (2*n)):=hb.trans hh
 exact (inv_le_iff_one_le_mul₀ (W.wH (2*n))).mpr hf
theorem xK [Infinite A] (d:ℕ)
  (hg:SparseGrowth.zH W.generators d) (ε:ℝ) (hε:0<ε) :
  ∃ n,0<W.zE (W.zA n) ∧
   ‖W.zA n-W.zG (W.zA n)‖^2≤ε*W.zE (W.zA n):=by
 obtain ⟨C,hC,hpoly⟩:=W.jB d hg
 obtain ⟨n,hn⟩:=jS
  (fun n=>W.zE (W.zA n))
  (fun n=>‖W.zA n-W.zG (W.zA n)‖^2)
  W.wH W.jK
  (fun n=>by simpa only [W.yB] using W.xT (W.zA n))
  (2*d+2) C hC hpoly ε hε
 exact ⟨n,W.wH n,hn⟩
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter
open scoped Classical Pointwise BigOperators Topology
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
include W in
lemma zRp:Countable A:=by
 apply Set.countable_univ_iff.mp
 have hc:(⋃ n:ℕ,(W.ball n:Set A)).Countable:=
  Set.countable_iUnion (fun n=>(W.ball n).finite_toSet.countable)
 apply hc.mono
 intro a _
 obtain ⟨n,hn⟩:=W.yC a
 exact Set.mem_iUnion.mpr ⟨n,hn⟩
lemma vG [Infinite A] (d:ℕ)
  (hg:SparseGrowth.zH W.generators d) (δ:ℝ) (hδ:0<δ) :
  ∃ u:A → ℝ,u 1=0∧(∀ x,|u x|≤(W.length x:ℝ)) ∧
   (∀ x s,s∈W.generators → |u (x*s)-u x|≤1) ∧
   (W.generators.card:ℝ)⁻¹^2≤∑ s∈W.generators,(u s)^2 ∧
   ∀ x,|∑ s∈W.generators,(u x-u (x*s))|≤δ:=by
 have hc:(0:ℝ)<W.generators.card:=by exact_mod_cast W.wY
 obtain ⟨n,hE,hres⟩:=W.xK d hg
  (δ^2/(W.generators.card:ℝ)) (div_pos (sq_pos_of_pos hδ) hc)
 let f:=W.zA n
 obtain ⟨t,ht,hlarge⟩:=W.zDz f
 let u:=W.zM f t
 have hlow:=W.zCp f hE t hlarge
 refine ⟨u,W.zMx f t,W.vD f hE t ht,
  W.uH f hE t ht,?_,?_⟩
 ·have hs:(W.generators.card:ℝ)⁻¹^2≤(u t)^2:=
   pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hlow 2
  exact hs.trans (Finset.single_le_sum (fun s hs=>sq_nonneg (u s)) ht)
 ·intro x
  have h:=W.vU f hE t ht x
  have hb:(W.generators.card:ℝ)*‖f-W.zG f‖^2/W.zE f≤δ^2:=by
   apply (div_le_iff₀ hE).mpr
   have hh:=mul_le_mul_of_nonneg_left hres hc.le
   have he:(W.generators.card:ℝ)*(δ^2/(W.generators.card:ℝ)*W.zE f)=δ^2*W.zE f:=by
    field_simp
   rw [he]at hh
   exact hh
  have hh:(∑ s∈W.generators,(u x-u (x*s)))^2≤δ^2:=h.trans hb
  nlinarith [sq_abs (∑ s∈W.generators,(u x-u (x*s))),abs_nonneg (∑ s∈W.generators,(u x-u (x*s)))]
theorem xE [Infinite A] (d:ℕ)
  (hg:SparseGrowth.zH W.generators d) :
  ∃ u:A → ℝ,W.wL u∧u 1=0 ∧
   (∀ x,|u x|≤(W.length x:ℝ)) ∧
   (∀ x s,s∈W.generators → |u (x*s)-u x|≤1) ∧
   ∃ s∈W.generators,u s≠0:=by
 let _:Countable A:=W.zRp
 have hδ (n:ℕ):(0:ℝ)<1/((n:ℝ)+1):=by positivity
 choose v hv1 hvbound hvedge hvgrad hvres using
  (fun n:ℕ=>W.vG d hg (1/((n:ℝ)+1)) (hδ n))
 let K:Set (A → ℝ):=Set.pi Set.univ (fun x=>Set.Icc (-(W.length x:ℝ)) (W.length x:ℝ))
 have hK:IsCompact K:=isCompact_univ_pi (fun _=>isCompact_Icc)
 have hvK (n:ℕ):v n∈K:=by
  intro x hx
  exact abs_le.mp (hvbound n x)
 obtain ⟨u,huK,φ,hφ,hlim⟩:=hK.tendsto_subseq hvK
 have hxlim (x:A):Tendsto (fun n=>v (φ n) x) atTop (𝓝 (u x)):=
  (continuous_apply x).continuousAt.tendsto.comp hlim
 have hu1:u 1=0:=by
  have hh:Tendsto (fun n=>v (φ n) 1) atTop (𝓝 0):=by
   simpa only [hv1] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique (hxlim 1) hh
 have hbound (x:A):|u x|≤(W.length x:ℝ):=abs_le.mpr (huK x (Set.mem_univ x))
 have hedge (x s:A) (hs:s∈W.generators):|u (x*s)-u x|≤1:=
  le_of_tendsto ((hxlim (x*s)).sub (hxlim x)).abs (Filter.Eventually.of_forall (fun n=>hvedge (φ n) x s hs))
 have hgrad:(W.generators.card:ℝ)⁻¹^2≤∑ s∈W.generators,(u s)^2:=by
  have hl:=tendsto_finsetSum W.generators (fun s hs=>(hxlim s).pow 2)
  exact ge_of_tendsto hl (Filter.Eventually.of_forall (fun n=>hvgrad (φ n)))
 have hharm:W.wL u:=by
  intro x
  have hl:=tendsto_finsetSum W.generators (fun s hs=>(hxlim x).sub (hxlim (x*s)))
  have hz:Tendsto (fun n:ℕ=>1/((φ n:ℝ)+1)) atTop (𝓝 0):=
   (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hnonneg:(0:ℝ)≤ |∑ s∈W.generators,(u x-u (x*s))|:=abs_nonneg _
  have hle:|∑ s∈W.generators,(u x-u (x*s))|≤0:=
   le_of_tendsto_of_tendsto hl.abs hz (Filter.Eventually.of_forall (fun n=>hvres (φ n) x))
  exact abs_eq_zero.mp (le_antisymm hle hnonneg)
 refine ⟨u,hharm,hu1,hbound,hedge,?_⟩
 by_contra! hn
 have hz:(∑ s∈W.generators,(u s)^2)=0:=by
  apply Finset.sum_eq_zero
  intro s hs
  rw [hn s hs]
  norm_num
 rw [hz]at hgrad
 have hc:(0:ℝ)<W.generators.card:=by exact_mod_cast W.wY
 have hp:=sq_pos_of_pos (inv_pos.mpr hc)
 linarith
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A:Type*} [Group A] (W:zP A)
lemma zCe (a:A) (r:ℕ) (u:A → ℝ) :
  zU (W.zD a r) u=zU (W.ball r) (fun x=>u (a*x)):=by
 unfold zU zD
 rw [Finset.sum_image]
 intro x _ y _ h
 exact mul_left_cancel h
lemma zJe (a:A) (r:ℕ) (u:A → ℝ) :
  energy W.generators (W.zD a r) u =
   energy W.generators (W.ball r) (fun x=>u (a*x)):=by
 unfold energy zD
 rw [Finset.sum_image]
 ·simp only [mul_assoc]
 ·intro x _ y _ h
  exact mul_left_cancel h
lemma zPa (a:A) (r:ℕ) (u:A → ℝ) :
  (∑ x∈W.zD a r,u x)=∑ y∈W.ball r,u (a*y):=by
 unfold zD
 rw [Finset.sum_image]
 intro x _ y _ h
 exact mul_left_cancel h
lemma zAr (a:A) (r K:ℕ) (u:A → ℝ)
  (hvol:(W.ball (7*r)).card≤K*(W.ball r).card)
  (hu:(∑ x∈W.zD a (2*r),u x)=0) :
  zU (W.zD a (2*r)) u ≤
   8*(r:ℝ)^2*(K:ℝ)*energy W.generators (W.zD a (6*r)) u:=by
 rw [W.zPa]at hu
 have hp:=zQf W.generators W.one_mem W.inv_eq
  (fun x=>u (a*x)) (2*r) hu
 change ((W.ball (2*r)).card:ℝ)*zU (W.ball (2*r)) (fun x=>u (a*x)) ≤ _ at hp
 rw [←W.zCe]at hp
 have he:energy W.generators (W.generators^(3*(2*r))) (fun x=>u (a*x)) =
   energy W.generators (W.zD a (6*r)) u:=by
  rw [W.zJe]
  congr 1
  change W.generators^(3*(2*r))=W.generators^(6*r)
  congr 1; omega
 rw [he]at hp
 have hv:(W.generators^(2*(2*r))).card≤K*(W.ball (2*r)).card:=by
  calc
   _ ≤ (W.ball (7*r)).card:=Finset.card_le_card (W.ball_mono (by omega))
   _ ≤ _:=hvol.trans (Nat.mul_le_mul_left _ (Finset.card_le_card (W.ball_mono (by omega))))
 have hv':((W.generators^(2*(2*r))).card:ℝ)≤(K:ℝ)*((W.ball (2*r)).card:ℝ):=by exact_mod_cast hv
 have hbpos:(0:ℝ)<(W.ball (2*r)).card:=by exact_mod_cast W.xH (2*r)
 have hepos:=energy_nonneg W.generators (W.zD a (6*r)) u
 have hm:=mul_le_mul_of_nonneg_right hv' (mul_nonneg (sq_nonneg (r:ℝ)) hepos)
 push_cast at hp
 nlinarith
lemma zCf (R r K:ℕ) (J:Finset A)
  (hJR:J⊆W.ball R)
  (hJ:(J:Set A).PairwiseDisjoint (fun a=>W.zD a r))
  (hcover:∀ x∈W.ball R,∃ a∈J,x∈W.zD a (2*r))
  (hvol:(W.ball (7*r)).card≤K*(W.ball r).card)
  (u:A → ℝ) (hu:∀ a∈J,(∑ x∈W.zD a (2*r),u x)=0) :
  zU (W.ball R) u ≤
   8*(r:ℝ)^2*(K:ℝ)^2*energy W.generators (W.ball (R+6*r)) u:=by
 have hcover':=zAf J (fun a=>W.zD a (2*r))
  (W.ball R) hcover (fun x=>(u x)^2) (fun x=>sq_nonneg _)
 have hpsum:=Finset.sum_le_sum (fun a (ha:a∈J)=>W.zAr a r K u hvol (hu a ha))
 have hsub:∀ a∈J,W.zD a (6*r)⊆W.ball (R+6*r):=
  fun a ha=>W.uR (hJR ha)
 have hover:∀ x∈W.ball (R+6*r),(J.filter (fun a=>x∈W.zD a (6*r))).card≤K:=by
  intro x _
  apply W.zEj J r (6*r) K hJ
  simpa only [show 6*r+r=7*r by omega] using hvol
 have he:=uF J (fun a=>W.zD a (6*r))
  (W.ball (R+6*r)) hsub K hover
  (fun x=>∑ s∈W.generators,(u (x*s)-u x)^2)
  (fun x=>Finset.sum_nonneg (fun s _=>sq_nonneg _))
 change (∑ a∈J,energy W.generators (W.zD a (6*r)) u)≤
  (K:ℝ)*energy W.generators (W.ball (R+6*r)) u at he
 simp only [←Finset.mul_sum]at hpsum
 change zU (W.ball R) u≤∑ a∈J,zU (W.zD a (2*r)) u at hcover'
 have hm:=mul_le_mul_of_nonneg_left he (by positivity:0≤8*(r:ℝ)^2*(K:ℝ))
 calc
  _ ≤ _:=hcover'.trans hpsum
  _ ≤ _:=by nlinarith
theorem uN (R r K:ℕ) (hR:1≤R) (hrR:6*r≤R)
  (J:Finset A) (hJR:J⊆W.ball R)
  (hJ:(J:Set A).PairwiseDisjoint (fun a=>W.zD a r))
  (hcover:∀ x∈W.ball R,∃ a∈J,x∈W.zD a (2*r))
  (hvol:(W.ball (7*r)).card≤K*(W.ball r).card)
  (u:A → ℝ) (hharm:W.wL u)
  (hu:∀ a∈J,(∑ x∈W.zD a (2*r),u x)=0) :
  (R:ℝ)^2*zU (W.ball R) u ≤
   8*(K:ℝ)^2*(W.generators.card:ℝ)*(r:ℝ)^2*zU (W.ball (5*R)) u:=by
 have hp:=W.zCf R r K J hJR hJ hcover hvol u hu
 have hem:=zCs W.generators (W.ball_mono (show R+6*r≤2*R by omega)) u
 have hm:=mul_le_mul_of_nonneg_left hem (by positivity:0≤8*(r:ℝ)^2*(K:ℝ)^2)
 have hp':zU (W.ball R) u≤8*(r:ℝ)^2*(K:ℝ)^2*energy W.generators (W.ball (2*R)) u:=hp.trans hm
 have hc:=W.zMi u hharm (2*R)
 have hqm:=zEh (W.ball_mono (show 2*(2*R)+1≤5*R by omega)) u
 have hq:=mul_le_mul_of_nonneg_left hqm (by positivity:0≤4*(W.generators.card:ℝ))
 have hc':(R:ℝ)^2*energy W.generators (W.ball (2*R)) u≤
   (W.generators.card:ℝ)*zU (W.ball (5*R)) u:=by
  push_cast at hc
  nlinarith
 have hm':=mul_le_mul_of_nonneg_left hp' (sq_nonneg (R:ℝ))
 have hm'':=mul_le_mul_of_nonneg_left hc' (by positivity:0≤8*(r:ℝ)^2*(K:ℝ)^2)
 nlinarith
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis
open HarmonicAnalysis
variable {X:Type*}
def zSu:Submodule ℝ (zJ X) where
 carrier:={f | (Function.support (fun x=>f x)).Finite}
 zero_mem':=by simp
 add_mem':=by
  intro f g hf hg
  apply (hf.union hg).subset
  intro x hx
  by_contra hn
  have hx':f x+g x≠0:=hx
  simp only [Set.mem_union,Function.mem_support,not_or,not_not]at hn
  exact hx' (by rw [hn.1,hn.2]; ring)
 smul_mem':=by
  intro c f hf
  apply hf.subset
  intro x hx
  by_contra hn
  have hx':c*f x≠0:=hx
  simp only [Function.mem_support,not_not]at hn
  exact hx' (by rw [hn,mul_zero])
abbrev FH (X:Type*):=↥(zSu (X:=X))
namespace FH
instance:CoeFun (FH X) (fun _=>X → ℝ):=⟨fun f=>(f.val:X → ℝ)⟩
lemma ext {f g:FH X} (h:∀ x,f x=g x):f=g:=
 Subtype.ext (by ext x; exact h x)
@[simp] lemma zero_apply (x:X):(0:FH X) x=0:=rfl
@[simp] lemma add_apply (f g:FH X) (x:X):(f+g) x=f x+g x:=rfl
@[simp] lemma sub_apply (f g:FH X) (x:X):(f-g) x=f x-g x:=rfl
@[simp] lemma smul_apply (c:ℝ) (f:FH X) (x:X):(c•f) x=c*f x:=rfl
lemma sum_apply {ι:Type*} (s:Finset ι) (f:ι → FH X) (x:X) :
  (∑ i∈s,f i) x=∑ i∈s,f i x:=by
 simp only [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
def support (f:FH X):Finset X:=f.property.toFinset
@[simp] lemma mem_support (f:FH X) (x:X):x∈f.support ↔ f x≠0:=
 f.property.mem_toFinset
lemma zHm (f:FH X) {x:X} (h:x∉f.support):f x=0:=
 not_not.mp ((f.mem_support x).not.mp h)
def ofFunction (f:X → ℝ) (hf:(Function.support f).Finite):FH X:=
 ⟨⟨f,(memℓp_zero_iff.mpr hf).of_exponent_ge (by norm_num)⟩,hf⟩
@[simp] lemma ofFunction_apply (f:X → ℝ) (hf:(Function.support f).Finite) (x:X) :
  ofFunction f hf x=f x:=rfl
def delta (x:X):FH X:=
 ofFunction (Pi.single x 1) ((Set.finite_singleton x).subset (by
  intro y hy
  by_contra hn
  simp only [Set.mem_singleton_iff]at hn
  exact hy (by simp [hn])))
@[simp] lemma delta_apply (x y:X):delta x y=if y=x then 1 else 0:=by
 simp [delta,Pi.single_apply,eq_comm]
lemma zCz (x:X) (f:FH X):inner ℝ (delta x) f=f x:=by
 change inner ℝ (lp.single 2 x (1:ℝ)) f.val=f x
 rw [lp.inner_single_left]
 simp
lemma zTn (f g:FH X) (F:Finset X) (hF:f.support⊆F) :
  inner ℝ f g=∑ x∈F,f x*g x:=by
 change (∑' x,inner ℝ (f x) (g x))=_
 simp only [Real.inner_apply]
 apply tsum_eq_sum
 intro x hx
 rw [f.zHm (fun h=>hx (hF h)),zero_mul]
lemma zGq (f:FH X) (F:Finset X) (hF:f.support⊆F) :
  ‖f‖^2=∑ x∈F,(f x)^2:=by
 rw [←real_inner_self_eq_norm_sq,f.zTn f F hF]
 simp only [pow_two]
lemma zQd (f:FH X) (x:X):|f x|≤‖f‖:=by
 exact lp.norm_apply_le_norm (by norm_num:(2:ENNReal)≠0) f.val x
def zRs (g:Equiv.Perm X):FH X ≃ₗ[ℝ] FH X where
 toFun f:=ofFunction (fun x=>f (g.symm x)) (by
  have he:Function.support (fun x=>f (g.symm x))=g '' Function.support (fun x=>f x):=by
   ext x; simp [Function.mem_support]
  rw [he]; exact f.property.image g)
 invFun f:=ofFunction (fun x=>f (g x)) (by
  have he:Function.support (fun x=>f (g x))=g.symm '' Function.support (fun x=>f x):=by
   ext x; simp [Function.mem_support]
  rw [he]; exact f.property.image g.symm)
 left_inv f:=by ext x; simp
 right_inv f:=by ext x; simp
 map_add' f h:=by ext x; rfl
 map_smul' c f:=by ext x; rfl
def transport (g:Equiv.Perm X):FH X ≃ₗᵢ[ℝ] FH X:=
 (zRs g).isometryOfInner (by
  intro f h
  change (∑' x,inner ℝ (f (g.symm x)) (h (g.symm x)))=∑' x,inner ℝ (f x) (h x)
  exact g.symm.tsum_eq (fun x=>inner ℝ (f x) (h x)))
@[simp] lemma zLt (g:Equiv.Perm X) (f:FH X) (x:X) :
  transport g f x=f (g.symm x):=rfl
@[simp] lemma zUu (f:FH X):transport 1 f=f:=by ext x; rfl
@[simp] lemma zUt (a b:Equiv.Perm X) (f:FH X) :
  transport (a*b) f=transport a (transport b f):=by ext x; rfl
@[simp] lemma zRn (g:Equiv.Perm X) (x:X) :
  transport g (delta x)=delta (g x):=by
 ext y
 simp only [zLt,delta_apply]
 congr 1
 exact propext g.symm_apply_eq
lemma zAp (f:FH X) :
  (∑ x∈f.support,f x•delta x)=f:=by
 ext y
 rw [sum_apply]
 by_cases hy:y∈f.support
 ·simp [delta_apply,hy]
 ·simp [delta_apply,hy,f.zHm hy]
lemma zQr (f:FH X) (F:Finset X) :
  (∑ x∈F,(f x)^2)≤‖f‖^2:=by
 rw [f.zGq (F∪f.support) Finset.subset_union_right]
 exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; positivity)
lemma summable (f:FH X):Summable (fun x=>f x):=summable_of_hasFiniteSupport f.property
def mass:FH X →ₗ[ℝ] ℝ where
 toFun f:=∑' x,f x
 map_add' f g:=by simp only [add_apply]; exact Summable.tsum_add f.summable g.summable
 map_smul' c f:=by simp only [smul_apply,RingHom.id_apply,smul_eq_mul,tsum_mul_left]
@[simp] lemma zNr (x:X):mass (delta x)=1:=by
 change (∑' y,delta x y)=1
 simp only [delta_apply]
 exact tsum_ite_eq _ _
end FH
end CriticalPercolation.HomogeneousAnalysis
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis
variable {X:Type*} (W:zS X)
lemma zNs (f:FH X) :
  (Function.support (fun y=>(W.degree:ℝ)⁻¹*∑ z∈W.zC y,f z)).Finite:=by
 apply (f.support.biUnion W.zC).finite_toSet.subset
 intro y hy
 have hz:(∑ z∈W.zC y,f z)≠0:=by
  intro h; apply hy; change (W.degree:ℝ)⁻¹*(∑ z∈W.zC y,f z)=0; rw [h,mul_zero]
 obtain ⟨z,hz,hfz⟩:=Finset.exists_ne_zero_of_sum_ne_zero hz
 exact Finset.mem_biUnion.mpr ⟨z,(f.mem_support z).mpr hfz,
  W.zQ.mpr (W.zQ.mp hz).symm⟩
def wD:FH X →ₗ[ℝ] FH X where
 toFun f:=FH.ofFunction (fun x=>(W.degree:ℝ)⁻¹*∑ y∈W.zC x,f y)
  (W.zNs f)
 map_add' f g:=by
  ext x
  simp only [FH.ofFunction_apply,FH.add_apply,Finset.sum_add_distrib,mul_add]
 map_smul' c f:=by
  ext x
  simp only [FH.ofFunction_apply,FH.smul_apply,←Finset.mul_sum,RingHom.id_apply]
  ring
lemma jH (f:FH X) (x:X) :
  W.wD f x=(W.degree:ℝ)⁻¹*∑ y∈W.zC x,f y:=rfl
lemma zEf (x:X):W.wD (FH.delta x)=
  (W.degree:ℝ)⁻¹ • ∑ y∈W.zC x,FH.delta y:=by
 ext z
 simp only [W.jH,FH.smul_apply,FH.sum_apply,FH.delta_apply,
  Finset.sum_ite_eq,Finset.sum_ite_eq',W.zQ]
 congr 1
 congr 1
 exact propext (W.graph.adj_comm _ _)
lemma zJm (x:X) (f:FH X) :
  inner ℝ (W.wD (FH.delta x)) f=inner ℝ (FH.delta x) (W.wD f):=by
 rw [W.zEf,(real_inner_smul_left (F:=FH X)),sum_inner,FH.zCz]
 simp only [FH.zCz,W.jH]
lemma zFq (f g:FH X):inner ℝ (W.wD f) g=inner ℝ f (W.wD g):=by
 calc
  _=inner ℝ (W.wD (∑ x∈f.support,f x•FH.delta x)) g:=by rw [f.zAp]
  _=∑ x∈f.support,f x*inner ℝ (W.wD (FH.delta x)) g:=by
   simp only [map_sum,map_smul,sum_inner,(real_inner_smul_left (F:=FH X))]
  _=inner ℝ (∑ x∈f.support,f x•FH.delta x) (W.wD g):=by
   simp only [sum_inner,(real_inner_smul_left (F:=FH X)),W.zJm]
  _=_:=by rw [f.zAp]
lemma zMq (F:Finset X) (f:FH X) :
  (∑ x∈F,∑ y∈W.zC x,(f y)^2)≤(W.degree:ℝ)*‖f‖^2:=by
 let J:=F.biUnion W.zC
 have hof:∀ y∈J,(F.filter (fun x=>y∈W.zC x)).card≤W.degree:=by
  intro y hy
  calc
   _ ≤ (W.zC y).card:=Finset.card_le_card (by
    intro x hx
    exact W.zQ.mpr (W.zQ.mp (Finset.mem_filter.mp hx).2).symm)
   _=_:=W.yY y
 have hh:=uF F W.zC J
  (fun x hx y hy=>Finset.mem_biUnion.mpr ⟨x,hx,hy⟩) W.degree hof
  (fun y=>(f y)^2) (fun y=>sq_nonneg _)
 exact hh.trans (mul_le_mul_of_nonneg_left (f.zQr J) (Nat.cast_nonneg _))
lemma zJk (hD:0<W.degree) (f:FH X):‖W.wD f‖≤‖f‖:=by
 have hD':(0:ℝ)<W.degree:=by exact_mod_cast hD
 have hpoint (x:X):(W.wD f x)^2≤(W.degree:ℝ)⁻¹*∑ y∈W.zC x,(f y)^2:=by
  have hh:=sq_sum_le_card_mul_sum_sq (s:=W.zC x) (f:=fun y=>f y)
  rw [W.yY]at hh
  rw [W.jH,mul_pow]
  have he:(W.degree:ℝ)⁻¹^2*(W.degree:ℝ)=(W.degree:ℝ)⁻¹:=by field_simp
  calc
   _ ≤ (W.degree:ℝ)⁻¹^2*((W.degree:ℝ)*∑ y∈W.zC x,(f y)^2):=
    mul_le_mul_of_nonneg_left hh (sq_nonneg _)
   _=_:=by rw [←mul_assoc,he]
 have hsum:=Finset.sum_le_sum (fun x (_:x∈(W.wD f).support)=>hpoint x)
 rw [←(W.wD f).zGq _ (Finset.Subset.refl _),←Finset.mul_sum]at hsum
 have hbound:=mul_le_mul_of_nonneg_left (W.zMq (W.wD f).support f)
  (inv_nonneg.mpr hD'.le)
 rw [←mul_assoc,inv_mul_cancel₀ hD'.ne',one_mul]at hbound
 exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsum.trans hbound)
def zG:FH X →ₗ[ℝ] FH X:=(1/2:ℝ)•(LinearMap.id+W.wD)
def zE (f:FH X):ℝ:=inner ℝ f (f-W.zG f)
lemma wS (f:FH X):W.zG f=(1/2:ℝ)•(f+W.wD f):=rfl
lemma yK (f:FH X) (x:X):W.zG f x=
  (1/2:ℝ)*(f x+(W.degree:ℝ)⁻¹*∑ y∈W.zC x,f y):=rfl
lemma uS (f g:FH X) :
  inner ℝ (W.zG f) g=inner ℝ f (W.zG g):=by
 simp only [W.wS,(real_inner_smul_left (F:=FH X)),(real_inner_smul_right (F:=FH X)),
  inner_add_left,inner_add_right,W.zFq]
lemma zDr (hD:0<W.degree) (f:FH X):‖W.zG f‖≤‖f‖:=by
 rw [W.wS,norm_smul]
 norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/2)]
 have ht:=norm_add_le f (W.wD f)
 have ha:=W.zJk hD f
 linarith
lemma zCi (hD:0<W.degree) (f:FH X):0 ≤ inner ℝ f (W.zG f):=by
 have hb:=abs_real_inner_le_norm f (W.wD f)
 have h:=mul_le_mul_of_nonneg_left (W.zJk hD f) (norm_nonneg f)
 have hl:=(abs_le.mp (hb.trans h)).1
 simp only [W.wS,(real_inner_smul_right (F:=FH X)),inner_add_right,real_inner_self_eq_norm_sq]
 nlinarith
lemma xN (hD:0<W.degree) (f:FH X):0≤W.zE f:=by
 have hb:=real_inner_le_norm f (W.zG f)
 have h:=mul_le_mul_of_nonneg_left (W.zDr hD f) (norm_nonneg f)
 unfold zE
 rw [inner_sub_right,real_inner_self_eq_norm_sq]
 nlinarith
lemma xT (hD:0<W.degree) (f:FH X) :
  ‖f-W.zG f‖^2≤W.zE f-W.zE (W.zG f):=by
 have hp:=W.zCi hD (f-W.zG f)
 rw [map_sub]at hp
 simp only [inner_sub_left,inner_sub_right]at hp
 rw [←W.uS f (W.zG f)]at hp
 have hcomm:inner ℝ (W.zG f) f=inner ℝ f (W.zG f):=real_inner_comm _ _
 unfold zE
 simp only [inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real]
 nlinarith [real_inner_self_eq_norm_sq (W.zG f)]
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis
variable {X:Type*} (W:zS X)
lemma degree_pos [Infinite X]:0<W.degree:=by
 obtain ⟨x,hx⟩:=exists_ne W.root
 obtain ⟨p⟩:=W.connected W.root x
 cases p with
 | nil=>exact (hx rfl).elim
 | @cons a y z h p=>exact Finset.card_pos.mpr ⟨y,W.zQ.mpr h⟩
lemma zSe (hD:0<W.degree) (f:FH X):FH.mass (W.wD f)=FH.mass f:=by
 have hc:(W.degree:ℝ)≠0:=by exact_mod_cast hD.ne'
 have hdelta (x:X):FH.mass (W.wD (FH.delta x))=1:=by
  rw [W.zEf,map_smul,map_sum]
  simp only [FH.zNr,Finset.sum_const,nsmul_eq_mul,mul_one,smul_eq_mul,W.yY]
  exact inv_mul_cancel₀ hc
 rw [←f.zAp]
 simp only [map_sum,map_smul,hdelta,FH.zNr]
lemma qZ (f:FH X) (hf:∀ x,0≤f x):∀ x,0≤W.zG f x:=by
 intro x
 rw [W.yK]
 exact mul_nonneg (by norm_num) (add_nonneg (hf x)
  (mul_nonneg (by positivity) (Finset.sum_nonneg (fun y hy=>hf y))))
lemma zJf (hD:0<W.degree) (f:FH X):FH.mass (W.zG f)=FH.mass f:=by
 rw [W.wS,map_smul,map_add,W.zSe hD]
 simp only [smul_eq_mul]; ring
def zF (n:ℕ) (x:X):FH X:=(W.zG^n) (FH.delta x)
abbrev zA (n:ℕ):=W.zF n W.root
@[simp] lemma zRi (x:X):W.zF 0 x=FH.delta x:=rfl
lemma zDn (n:ℕ) (x:X):W.zF (n+1) x=W.zG (W.zF n x):=by
 simp only [zF,pow_succ',Module.End.mul_apply]
lemma yB (n:ℕ):W.zA (n+1)=W.zG (W.zA n):=W.zDn n W.root
lemma qK (n:ℕ):∀ x,0≤W.zA n x:=by
 induction n with
 | zero=>intro x; simp only [zA,zRi,FH.delta_apply]; split <;> norm_num
 | succ n ih=>rw [W.yB]; exact W.qZ _ ih
lemma zFz (hD:0<W.degree) (n:ℕ):FH.mass (W.zA n)=1:=by
 induction n with
 | zero=>exact FH.zNr _
 | succ n ih=>rw [W.yB,W.zJf hD,ih]
lemma zPt (n:ℕ):0<W.zA n W.root:=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [W.yB,W.yK]
  have hs:0≤(W.degree:ℝ)⁻¹*∑ y∈W.zC W.root,W.zA n y:=by
   exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun y hy=>W.qK n y))
  positivity
lemma xB (n:ℕ) {x:X} (hx:x∉W.ball n):W.zA n x=0:=by
 induction n generalizing x with
 | zero=>
  have hne:x≠W.root:=by intro h; apply hx; rw [h]; exact W.wW _ _
  simp [hne]
 | succ n ih=>
  rw [W.yB,W.yK,ih (fun h=>hx (W.ball_mono (by omega) h))]
  have hs:(∑ y∈W.zC x,W.zA n y)=0:=by
   apply Finset.sum_eq_zero
   intro y hy
   apply ih
   intro hn
   apply hx
   apply W.yE hn
   exact W.wF.mpr ⟨SimpleGraph.Walk.cons (W.zQ.mp hy).symm .nil,by simp⟩
  rw [hs]; ring
lemma kC (n:ℕ) (f g:FH X) :
  inner ℝ ((W.zG^n) f) g=inner ℝ f ((W.zG^n) g):=by
 induction n generalizing f g with
 | zero=>rfl
 | succ n ih=>
  calc
   _=inner ℝ ((W.zG^n) (W.zG f)) g:=by rw [pow_succ,Module.End.mul_apply]
   _=inner ℝ (W.zG f) ((W.zG^n) g):=ih _ _
   _=inner ℝ f (W.zG ((W.zG^n) g)):=W.uS _ _
   _=_:=by rw [pow_succ',Module.End.mul_apply]
lemma zKf (n:ℕ):W.zA (2*n) W.root=‖W.zA n‖^2:=by
 have hh:=W.kC n (FH.delta W.root) (W.zA n)
 rw [FH.zCz]at hh
 have he:(W.zG^n) (W.zA n)=W.zA (2*n):=by
  simp only [zA,zF,←Module.End.mul_apply,←pow_add,two_mul]
 rw [he]at hh
 change inner ℝ (W.zA n) (W.zA n)=_ at hh
 rw [real_inner_self_eq_norm_sq]at hh
 exact hh.symm
lemma zCd (n:ℕ):‖W.zA n‖^2=∑ x∈W.ball n,(W.zA n x)^2:=
 (W.zA n).zGq _ (by
  intro x hx; by_contra hn; exact ((W.zA n).mem_support x).mp hx (W.xB n hn))
lemma qW (hD:0<W.degree) (n:ℕ):1≤((W.ball n).card:ℝ)*‖W.zA n‖^2:=by
 have hmass:(∑ x∈W.ball n,W.zA n x)=1:=by
  rw [←W.zFz hD n]
  exact (tsum_eq_sum (f:=fun x=>W.zA n x) (s:=W.ball n)
   (fun x hx=>W.xB n hx)).symm
 have hc:=Finset.sum_mul_sq_le_sq_mul_sq (W.ball n) (fun _=>(1:ℝ)) (fun x=>W.zA n x)
 simpa only [one_mul,hmass,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,←W.zCd] using hc
lemma zPh (g:W.Aut) (f:FH X) :
  FH.transport g.toEquiv (W.wD f)=W.wD (FH.transport g.toEquiv f):=by
 ext x
 simp only [FH.zLt,W.jH]
 congr 1
 change (∑ y∈W.zC (g.symm x),f y)=∑ y∈W.zC x,f (g.symm y)
 rw [←W.kJ g.symm x,Finset.sum_image]
 exact fun a ha b hb h=>g.symm.injective h
lemma zHr (g:W.Aut) (f:FH X) :
  FH.transport g.toEquiv (W.zG f)=W.zG (FH.transport g.toEquiv f):=by
 simp only [W.wS,map_smul,map_add,W.zPh]
lemma uV (g:W.Aut) (n:ℕ) (x:X) :
  FH.transport g.toEquiv (W.zF n x)=W.zF n (g x):=by
 induction n with
 | zero=>exact FH.zRn _ _
 | succ n ih=>rw [W.zDn,W.zHr,ih,W.zDn]
lemma zRd (n:ℕ) (x:X):‖W.zF n x‖=‖W.zA n‖:=by
 obtain ⟨g,rfl⟩:=W.transitive W.root x
 rw [←W.uV,LinearIsometryEquiv.norm_map]
lemma zFw (n:ℕ) (x:X) :
  (∑ y∈W.zC x,W.zF n y)=(W.degree:ℝ)•W.wD (W.zF n x):=by
 have hc:W.wD.comp W.zG=W.zG.comp W.wD:=by
  ext f y
  simp only [LinearMap.comp_apply,W.wS,map_smul,map_add]
 have hcomm:∀ n,W.wD.comp (W.zG^n)=(W.zG^n).comp W.wD:=by
  intro n
  induction n with
  | zero=>rfl
  | succ n ih=>
   change W.wD*(W.zG^(n+1))=(W.zG^(n+1))*W.wD
   rw [pow_succ',←mul_assoc,show W.wD*W.zG=W.zG*W.wD from hc,
    mul_assoc,show W.wD*W.zG^n=W.zG^n*W.wD from ih,←mul_assoc,←pow_succ']
 have hd (x:X):(W.degree:ℝ)•W.wD (FH.delta x)=∑ y∈W.zC x,FH.delta y:=by
  by_cases hD:W.degree=0
  ·have he:W.zC x=∅:=Finset.card_eq_zero.mp (by exact (W.yY x).trans hD)
   simp [hD,he]
  ·rw [W.zEf,smul_smul,mul_inv_cancel₀ (by exact_mod_cast hD),one_smul]
 calc
  _=(W.zG^n) (∑ y∈W.zC x,FH.delta y):=(map_sum _ _ _).symm
  _=(W.zG^n) ((W.degree:ℝ)•W.wD (FH.delta x)):=by rw [hd]
  _=_:=by rw [map_smul,←LinearMap.comp_apply,←hcomm,LinearMap.comp_apply]; rfl
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis
variable {X:Type*} (W:zS X)
lemma zNu [Infinite X] (r:ℕ):∃ x∈W.ball (r+1),x∉W.ball r:=by
 by_contra! hbad
 have hb (n:ℕ):W.ball n⊆W.ball r:=by
  intro x hx
  obtain ⟨p,hp⟩:=W.wF.mp hx
  have hw:∀ {a b:X},(p:W.graph.Walk a b) → a∈W.ball r → b∈W.ball r:=by
   intro a b p
   induction p with
   | nil=>exact id
   | @cons a y b h p ih=>
    intro ha
    apply ih
    apply hbad
    exact W.yE ha (W.wF.mpr ⟨.cons h .nil,by simp⟩)
  exact hw p (W.wW _ _)
 have hf:(Set.univ:Set X).Finite:=(W.ball r).finite_toSet.subset (by
  intro x _; obtain ⟨n,hn⟩:=W.yC x; exact hb n hn)
 exact Set.infinite_univ hf
lemma zNk (n:ℕ) (x y:X):W.zF n x y=W.zF n y x:=by
 have h:=W.kC n (FH.delta x) (FH.delta y)
 rw [real_inner_comm,FH.zCz,FH.zCz]at h
 exact h
lemma xC (n:ℕ) :
  (∑ y∈W.zC W.root,‖W.zF n y-W.zA n‖^2)=
   4*(W.degree:ℝ)*W.zE (W.zA n):=by
 simp only [norm_sub_sq_real,W.zRd,Finset.sum_sub_distrib,Finset.sum_add_distrib,
  Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum,←sum_inner,W.zFw,
  real_inner_smul_left (F:=FH X)]
 unfold zE
 rw [inner_sub_right,W.wS,real_inner_smul_right (F:=FH X),inner_add_right,
  real_inner_self_eq_norm_sq,W.zFq]
 dsimp only [zA,degree]
 ring
lemma kR (hD:0<W.degree) (n:ℕ) {y:X} (hy:y∈W.zC W.root) :
  ‖W.zF n y-W.zA n‖≤Real.sqrt (4*(W.degree:ℝ)*W.zE (W.zA n)):=by
 have hh:=(Finset.single_le_sum (f:=fun y=>‖W.zF n y-W.zA n‖^2)
  (fun y hy=>sq_nonneg _) hy).trans_eq (W.xC n)
 have he:0≤4*(W.degree:ℝ)*W.zE (W.zA n):=
  mul_nonneg (by positivity) (W.xN hD _)
 nlinarith [Real.sq_sqrt he,Real.sqrt_nonneg (4*(W.degree:ℝ)*W.zE (W.zA n)),
  norm_nonneg (W.zF n y-W.zA n)]
lemma zHt (hD:0<W.degree) (n:ℕ) {x y:X} (h:W.graph.Adj x y) :
  ‖W.zF n y-W.zF n x‖≤Real.sqrt (4*(W.degree:ℝ)*W.zE (W.zA n)):=by
 obtain ⟨g,rfl⟩:=W.transitive W.root x
 have he:W.zF n y-W.zF n (g W.root)=
   FH.transport g.toEquiv (W.zF n (g.symm y)-W.zA n):=by
  rw [map_sub,W.uV,W.uV,g.apply_symm_apply]
 rw [he,LinearIsometryEquiv.norm_map]
 apply W.kR hD
 exact W.zQ.mpr (by simpa using g.symm.map_adj_iff.mpr h)
lemma zPy (hD:0<W.degree) (n:ℕ) {x y:X} (p:W.graph.Walk x y) :
  ‖W.zF n y-W.zF n x‖≤(p.length:ℝ)*Real.sqrt (4*(W.degree:ℝ)*W.zE (W.zA n)):=by
 induction p with
 | nil=>simp
 | @cons x y z h p ih=>
  have he:W.zF n z-W.zF n x=
    (W.zF n z-W.zF n y)+(W.zF n y-W.zF n x):=by abel
  rw [he]
  have ht:=norm_add_le (W.zF n z-W.zF n y) (W.zF n y-W.zF n x)
  have hb:=W.zHt hD n h
  simp only [SimpleGraph.Walk.length_cons,Nat.cast_add,Nat.cast_one]
  nlinarith
lemma zHa (hD:0<W.degree) (n r:ℕ) {x:X} (hx:x∈W.ball r) :
  ‖W.zF n x-W.zA n‖≤(r:ℝ)*Real.sqrt (4*(W.degree:ℝ)*W.zE (W.zA n)):=by
 obtain ⟨p,hp⟩:=W.wF.mp hx
 exact (W.zPy hD n p).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (Real.sqrt_nonneg _))
lemma xS [Infinite X] (n:ℕ) :
  W.zA n W.root^2≤(n+1:ℝ)^2*4*(W.degree:ℝ)*W.zE (W.zA n):=by
 obtain ⟨x,hx,hx'⟩:=W.zNu n
 have hp:=(W.zF n x-W.zA n).zQd W.root
 have hb:=W.zHa W.degree_pos n (n+1) hx
 have hv:|(W.zF n x-W.zA n) W.root|=|W.zA n W.root|:=by
  rw [FH.sub_apply,W.zNk,W.xB n hx',zero_sub,abs_neg]
 rw [hv]at hp
 have ht:=pow_le_pow_left₀ (abs_nonneg _) (hp.trans hb) 2
 have he:0≤4*(W.degree:ℝ)*W.zE (W.zA n):=
  mul_nonneg (by positivity) (W.xN W.degree_pos _)
 rw [mul_pow,Real.sq_sqrt he,sq_abs]at ht
 push_cast at ht
 nlinarith
lemma wH [Infinite X] (n:ℕ):0<W.zE (W.zA n):=by
 have hp:=W.zPt n
 have hb:=W.xS n
 have hn:=W.xN W.degree_pos (W.zA n)
 by_contra! h
 have he:=le_antisymm h hn
 rw [he,mul_zero]at hb
 nlinarith
lemma kP [Infinite X] (n:ℕ) :
  1≤((W.ball n).card:ℝ)^2*(2*(n:ℝ)+1)^2*4*(W.degree:ℝ)*W.zE (W.zA (2*n)):=by
 have hn:=W.qW W.degree_pos n
 have hb:=W.xS (2*n)
 rw [W.zKf]at hb
 have hsq:1≤((W.ball n).card:ℝ)^2*(‖W.zA n‖^2)^2:=by
  nlinarith [mul_self_le_mul_self (by norm_num:(0:ℝ)≤1) hn]
 have hh:=mul_le_mul_of_nonneg_left hb (sq_nonneg ((W.ball n).card:ℝ))
 push_cast at hh
 nlinarith
lemma jK (hD:0<W.degree):Antitone (fun n=>W.zE (W.zA n)):=by
 apply antitone_nat_of_succ_le
 intro n
 have h:=W.xT hD (W.zA n)
 rw [←W.yB]at h
 nlinarith [sq_nonneg ‖W.zA n-W.zG (W.zA n)‖]
lemma jB [Infinite X] (d:ℕ)
  (hg:W.zH d) :
  ∃ C:ℝ,0≤C∧∀ R,∃ m≥R,
   (W.zE (W.zA m))⁻¹≤C*(m:ℝ)^(2*d+2):=by
 obtain ⟨C,hC⟩:=hg
 refine ⟨36*(W.degree:ℝ)*(C:ℝ)^2,by positivity,?_⟩
 intro R
 obtain ⟨n,hn,hvol⟩:=hC (max R 1)
 have hn1:1≤n:=(le_max_right R 1).trans hn
 have hnR:R≤n:=(le_max_left R 1).trans hn
 refine ⟨2*n,by omega,?_⟩
 have hV:((W.ball n).card:ℝ)≤(C:ℝ)*(n:ℝ)^d:=by exact_mod_cast hvol
 have hn':(1:ℝ)≤n:=by exact_mod_cast hn1
 have hpoly:((W.ball n).card:ℝ)^2*(2*(n:ℝ)+1)^2*4*(W.degree:ℝ)≤
   (36*(W.degree:ℝ)*(C:ℝ)^2)*((2*n:ℕ):ℝ)^(2*d+2):=by
  calc
   _ ≤ ((C:ℝ)*(n:ℝ)^d)^2*(3*(n:ℝ))^2*4*(W.degree:ℝ):=by
    gcongr
    linarith
   _=(36*(W.degree:ℝ)*(C:ℝ)^2)*(n:ℝ)^(2*d+2):=by
    rw [pow_add,pow_mul]
    ring
   _ ≤ _:=by
    gcongr
    linarith
 have hb:=W.kP n
 have hh:=mul_le_mul_of_nonneg_right hpoly (W.wH (2*n)).le
 have hf:1≤((36*(W.degree:ℝ)*(C:ℝ)^2)*((2*n:ℕ):ℝ)^(2*d+2))*
   W.zE (W.zA (2*n)):=hb.trans hh
 exact (inv_le_iff_one_le_mul₀ (W.wH (2*n))).mpr hf
theorem xK [Infinite X] (d:ℕ)
  (hg:W.zH d) (ε:ℝ) (hε:0<ε) :
  ∃ n,0<W.zE (W.zA n) ∧
   ‖W.zA n-W.zG (W.zA n)‖^2≤ε*W.zE (W.zA n):=by
 obtain ⟨C,hC,hpoly⟩:=W.jB d hg
 obtain ⟨n,hn⟩:=jS
  (fun n=>W.zE (W.zA n))
  (fun n=>‖W.zA n-W.zG (W.zA n)‖^2)
  W.wH (W.jK W.degree_pos)
  (fun n=>by simpa only [W.yB] using W.xT W.degree_pos (W.zA n))
  (2*d+2) C hC hpoly ε hε
 exact ⟨n,W.wH n,hn⟩
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis
variable {X:Type*} (W:zS X)
def zM (n:ℕ) (t x:X):ℝ:=
 inner ℝ (W.zF n x-W.zA n) (W.zF n t-W.zA n) /
  (4*(W.degree:ℝ)*W.zE (W.zA n))
lemma zEg (hD:0<W.degree) (n:ℕ) :
  ∃ t∈W.zC W.root,4*W.zE (W.zA n)≤‖W.zF n t-W.zA n‖^2:=by
 by_contra! h
 have hh:=Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hD) (fun t ht=>h t ht)
 rw [W.xC]at hh
 simp only [Finset.sum_const,nsmul_eq_mul]at hh
 nlinarith
lemma zMk (n:ℕ) (t:X):W.zM n t W.root=0:=by
 simp [zM,zA]
lemma uH [Infinite X] (n:ℕ) (t:X)
  (ht:t∈W.zC W.root) {x y:X} (hxy:W.graph.Adj x y) :
  |W.zM n t y-W.zM n t x|≤1:=by
 let q:=4*(W.degree:ℝ)*W.zE (W.zA n)
 have hc:(0:ℝ)<W.degree:=by exact_mod_cast W.degree_pos
 have hf:=W.wH n
 have hq:0<q:=by dsimp [q]; positivity
 have he:(W.zF n y-W.zA n)-(W.zF n x-W.zA n)=
   W.zF n y-W.zF n x:=by abel
 unfold zM
 rw [←sub_div,←inner_sub_left,he,abs_div,abs_of_pos hq]
 apply (div_le_one hq).mpr
 calc
  _ ≤ ‖W.zF n y-W.zF n x‖*‖W.zF n t-W.zA n‖:=abs_real_inner_le_norm _ _
  _ ≤ Real.sqrt q*Real.sqrt q:=mul_le_mul (W.zHt W.degree_pos n hxy)
   (W.kR W.degree_pos n ht) (norm_nonneg _) (Real.sqrt_nonneg _)
  _=q:=Real.mul_self_sqrt hq.le
lemma vD [Infinite X] (n:ℕ) (t:X)
  (ht:t∈W.zC W.root) (x:X):|W.zM n t x|≤(W.length x:ℝ):=by
 let q:=4*(W.degree:ℝ)*W.zE (W.zA n)
 have hc:(0:ℝ)<W.degree:=by exact_mod_cast W.degree_pos
 have hf:=W.wH n
 have hq:0<q:=by dsimp [q]; positivity
 unfold zM
 rw [abs_div,abs_of_pos hq]
 apply (div_le_iff₀ hq).mpr
 calc
  _ ≤ ‖W.zF n x-W.zA n‖*‖W.zF n t-W.zA n‖:=abs_real_inner_le_norm _ _
  _ ≤ ((W.length x:ℝ)*Real.sqrt q)*Real.sqrt q:=
   mul_le_mul (W.zHa W.degree_pos n _ (W.yD x))
    (W.kR W.degree_pos n ht) (norm_nonneg _) (by positivity)
  _=(W.length x:ℝ)*q:=by rw [mul_assoc,Real.mul_self_sqrt hq.le]
lemma zDk [Infinite X] (n:ℕ) (t:X)
  (ht:4*W.zE (W.zA n)≤‖W.zF n t-W.zA n‖^2) :
  (W.degree:ℝ)⁻¹≤W.zM n t t:=by
 have hc:(0:ℝ)<W.degree:=by exact_mod_cast W.degree_pos
 have hf:=W.wH n
 have hq:0<4*(W.degree:ℝ)*W.zE (W.zA n):=by positivity
 unfold zM
 rw [real_inner_self_eq_norm_sq]
 apply (le_div_iff₀ hq).mpr
 have he:(W.degree:ℝ)⁻¹*(4*(W.degree:ℝ)*W.zE (W.zA n))=4*W.zE (W.zA n):=by field_simp
 rw [he]; exact ht
lemma zKw (n:ℕ) (x:X) :
  (∑ y∈W.zC x,(W.zF n x-W.zF n y))=
   (2*(W.degree:ℝ))•(W.zF n x-W.zG (W.zF n x)):=by
 rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,
  W.yY,W.zFw,W.wS]
 module
lemma uX (n:ℕ) (t x:X) :
  (∑ y∈W.zC x,(W.zM n t x-W.zM n t y))=
   (2*(W.degree:ℝ))*inner ℝ (W.zF n x-W.zG (W.zF n x))
    (W.zF n t-W.zA n)/(4*(W.degree:ℝ)*W.zE (W.zA n)):=by
 simp only [zM,←sub_div,←Finset.sum_div,←inner_sub_left,←sum_inner]
 have he:(∑ y∈W.zC x,(W.zF n x-W.zA n-(W.zF n y-W.zA n)))=
   ∑ y∈W.zC x,(W.zF n x-W.zF n y):=by
  apply Finset.sum_congr rfl; intros; abel
 rw [he,W.zKw,real_inner_smul_left (F:=FH X)]
lemma zMr (n:ℕ) (x:X) :
  ‖W.zF n x-W.zG (W.zF n x)‖=‖W.zA n-W.zG (W.zA n)‖:=by
 obtain ⟨g,rfl⟩:=W.transitive W.root x
 rw [←W.uV,←W.zHr,←map_sub,LinearIsometryEquiv.norm_map]
lemma vU [Infinite X] (n:ℕ) (t:X)
  (ht:t∈W.zC W.root) (x:X) :
  (∑ y∈W.zC x,(W.zM n t x-W.zM n t y))^2≤
   (W.degree:ℝ)*‖W.zA n-W.zG (W.zA n)‖^2/W.zE (W.zA n):=by
 have hc:(0:ℝ)<W.degree:=by exact_mod_cast W.degree_pos
 have hf:=W.wH n
 have hgrad:=(Finset.single_le_sum (f:=fun y=>‖W.zF n y-W.zA n‖^2)
  (fun y hy=>sq_nonneg _) ht).trans_eq (W.xC n)
 have hi:=abs_real_inner_le_norm (W.zF n x-W.zG (W.zF n x))
  (W.zF n t-W.zA n)
 rw [W.zMr]at hi
 have hisq:=pow_le_pow_left₀ (abs_nonneg _) hi 2
 rw [sq_abs,mul_pow]at hisq
 have hb:=mul_le_mul_of_nonneg_left hgrad (sq_nonneg ‖W.zA n-W.zG (W.zA n)‖)
 rw [W.uX,div_pow]
 apply (div_le_div_iff₀ (sq_pos_of_pos (show 0<4*(W.degree:ℝ)*W.zE (W.zA n) by positivity)) hf).mpr
 have hm:=mul_le_mul_of_nonneg_left (hisq.trans hb)
  (show 0≤4*(W.degree:ℝ)^2*W.zE (W.zA n) by positivity)
 nlinarith only [hm]
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter
open scoped Classical Pointwise BigOperators Topology
namespace CriticalPercolation.HomogeneousAnalysis.zS
variable {A:Type*} (W:zS A)
include W in
lemma zPs:Countable A:=by
 apply Set.countable_univ_iff.mp
 have hc:(⋃ n:ℕ,(W.ball n:Set A)).Countable:=
  Set.countable_iUnion (fun n=>(W.ball n).finite_toSet.countable)
 apply hc.mono
 intro a _
 obtain ⟨n,hn⟩:=W.yC a
 exact Set.mem_iUnion.mpr ⟨n,hn⟩
lemma vG [Infinite A] (d:ℕ)
  (hg:W.zH d) (δ:ℝ) (hδ:0<δ) :
  ∃ u:A → ℝ,u W.root=0∧(∀ x,|u x|≤(W.length x:ℝ)) ∧
   (∀ x y,W.graph.Adj x y → |u y-u x|≤1) ∧
   (W.degree:ℝ)⁻¹^2≤∑ s∈W.zC W.root,(u s)^2 ∧
   ∀ x,|∑ s∈W.zC x,(u x-u s)|≤δ:=by
 have hc:(0:ℝ)<W.degree:=by exact_mod_cast W.degree_pos
 obtain ⟨n,hE,hres⟩:=W.xK d hg
  (δ^2/(W.degree:ℝ)) (div_pos (sq_pos_of_pos hδ) hc)
 let f:=W.zA n
 obtain ⟨t,ht,hlarge⟩:=W.zEg W.degree_pos n
 let u:=W.zM n t
 have hlow:=W.zDk n t hlarge
 refine ⟨u,W.zMk n t,W.vD n t ht,
  fun x y h=>W.uH n t ht h,?_,?_⟩
 ·have hs:(W.degree:ℝ)⁻¹^2≤(u t)^2:=
   pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hlow 2
  exact hs.trans (Finset.single_le_sum (fun s hs=>sq_nonneg (u s)) ht)
 ·intro x
  have h:=W.vU n t ht x
  have hb:(W.degree:ℝ)*‖f-W.zG f‖^2/W.zE f≤δ^2:=by
   apply (div_le_iff₀ hE).mpr
   have hh:=mul_le_mul_of_nonneg_left hres hc.le
   have he:(W.degree:ℝ)*(δ^2/(W.degree:ℝ)*W.zE f)=δ^2*W.zE f:=by
    field_simp
   rw [he]at hh
   exact hh
  have hh:(∑ s∈W.zC x,(u x-u s))^2≤δ^2:=h.trans hb
  nlinarith [sq_abs (∑ s∈W.zC x,(u x-u s)),abs_nonneg (∑ s∈W.zC x,(u x-u s))]
theorem xE [Infinite A] (d:ℕ)
  (hg:W.zH d) :
  ∃ u:A → ℝ,W.wL u∧u W.root=0 ∧
   (∀ x,|u x|≤(W.length x:ℝ)) ∧
   (∀ x y,W.graph.Adj x y → |u y-u x|≤1) ∧
   ∃ s∈W.zC W.root,u s≠0:=by
 let _:Countable A:=W.zPs
 have hδ (n:ℕ):(0:ℝ)<1/((n:ℝ)+1):=by positivity
 choose v hv1 hvbound hvedge hvgrad hvres using
  (fun n:ℕ=>W.vG d hg (1/((n:ℝ)+1)) (hδ n))
 let K:Set (A → ℝ):=Set.pi Set.univ (fun x=>Set.Icc (-(W.length x:ℝ)) (W.length x:ℝ))
 have hK:IsCompact K:=isCompact_univ_pi (fun _=>isCompact_Icc)
 have hvK (n:ℕ):v n∈K:=by
  intro x hx
  exact abs_le.mp (hvbound n x)
 obtain ⟨u,huK,φ,hφ,hlim⟩:=hK.tendsto_subseq hvK
 have hxlim (x:A):Tendsto (fun n=>v (φ n) x) atTop (𝓝 (u x)):=
  (continuous_apply x).continuousAt.tendsto.comp hlim
 have hu1:u W.root=0:=by
  have hh:Tendsto (fun n=>v (φ n) W.root) atTop (𝓝 0):=by
   simpa only [hv1] using (tendsto_const_nhds:Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique (hxlim W.root) hh
 have hbound (x:A):|u x|≤(W.length x:ℝ):=abs_le.mpr (huK x (Set.mem_univ x))
 have hedge (x y:A) (h:W.graph.Adj x y):|u y-u x|≤1:=
  le_of_tendsto ((hxlim y).sub (hxlim x)).abs (Filter.Eventually.of_forall (fun n=>hvedge (φ n) x y h))
 have hgrad:(W.degree:ℝ)⁻¹^2≤∑ s∈W.zC W.root,(u s)^2:=by
  have hl:=tendsto_finsetSum (W.zC W.root) (fun s hs=>(hxlim s).pow 2)
  exact ge_of_tendsto hl (Filter.Eventually.of_forall (fun n=>hvgrad (φ n)))
 have hharm:W.wL u:=by
  intro x
  have hl:=tendsto_finsetSum (W.zC x) (fun s hs=>(hxlim x).sub (hxlim s))
  have hz:Tendsto (fun n:ℕ=>1/((φ n:ℝ)+1)) atTop (𝓝 0):=
   (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have hnonneg:(0:ℝ)≤ |∑ s∈W.zC x,(u x-u s)|:=abs_nonneg _
  have hle:|∑ s∈W.zC x,(u x-u s)|≤0:=
   le_of_tendsto_of_tendsto hl.abs hz (Filter.Eventually.of_forall (fun n=>hvres (φ n) x))
  exact abs_eq_zero.mp (le_antisymm hle hnonneg)
 refine ⟨u,hharm,hu1,hbound,hedge,?_⟩
 by_contra! hn
 have hz:(∑ s∈W.zC W.root,(u s)^2)=0:=by
  apply Finset.sum_eq_zero
  intro s hs
  rw [hn s hs]
  norm_num
 rw [hz]at hgrad
 have hc:(0:ℝ)<W.degree:=by exact_mod_cast W.degree_pos
 have hp:=sq_pos_of_pos (inv_pos.mpr hc)
 linarith
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical BigOperators
namespace CriticalPercolation.HomogeneousAnalysis.zS
open HarmonicAnalysis
variable {X:Type*} (W:zS X)
lemma xV {u:X → ℝ} (hu:W.wL u)
  (a:X) (hmax:∀ x,u x≤u a):∀ x,u x=u a:=by
 have hstep {x y:X} (hx:u x=u a) (hxy:W.graph.Adj x y):u y=u a:=by
  have hn (z:X) (hz:z∈W.zC x):0≤u x-u z:=by rw [hx]; exact sub_nonneg.mpr (hmax z)
  have hz:=(Finset.sum_eq_zero_iff_of_nonneg hn).mp (hu x) y (W.zQ.mpr hxy)
  linarith
 have hw:∀ {x y:X},W.graph.Walk x y → u x=u a → u y=u a:=by
  intro x y p
  induction p with
  | nil=>exact id
  | @cons x y z h p ih=>exact fun hx=>ih (hstep hx h)
 intro x
 obtain ⟨p⟩:=W.connected a x
 exact hw p rfl
lemma xU {u:X → ℝ} (hu:W.wL u)
  (hf:(Set.range u).Finite):∀ x,u x=u W.root:=by
 let:Nonempty X:=⟨W.root⟩
 obtain ⟨m,⟨a,rfl⟩,hm⟩:=Set.exists_max_image (Set.range u) id hf (Set.range_nonempty u)
 have he:=W.xV hu a (fun x=>hm (u x) ⟨x,rfl⟩)
 exact fun x=>(he x).trans (he W.root).symm
def wM (a:W.Aut) (u:X → ℝ):X → ℝ:=fun x=>u (a.symm x)
lemma uQ (a:W.Aut) {u:X → ℝ} (hu:W.wL u) :
  W.wL (W.wM a u):=by
 intro x
 have h:=hu (a.symm x)
 rw [←W.kJ a.symm x,Finset.sum_image]at h
 ·exact h
 ·exact fun b hb c hc he=>a.symm.injective he
lemma yS (a:W.Aut) (k:ℕ) {u:X → ℝ}
  (hu:W.zY k u):W.zY k (W.wM a u):=by
 obtain ⟨C,hC,hu⟩:=(W.wT k u).mp hu
 apply (W.wT k _).mpr
 refine ⟨C*((W.length (a.symm W.root):ℝ)+1)^k,by positivity,?_⟩
 intro x
 have hl:=W.zSz a.symm x
 have hl':(W.length (a.symm x):ℝ)≤(W.length (a.symm W.root):ℝ)+(W.length x:ℝ):=by exact_mod_cast hl
 change |u (a.symm x)|≤_
 calc
  _ ≤ C*((W.length (a.symm x):ℝ)+1)^k:=hu _
  _ ≤ C*(((W.length (a.symm W.root):ℝ)+1)*((W.length x:ℝ)+1))^k:=by
   gcongr
   nlinarith [Nat.cast_nonneg (α:=ℝ) (W.length (a.symm W.root)),Nat.cast_nonneg (α:=ℝ) (W.length x)]
  _=_:=by rw [mul_pow]; ring
def vX (k:ℕ) (a:W.Aut) :
  W.zN k ≃ₗ[ℝ] W.zN k where
 toFun u:=⟨W.wM a u,W.uQ a u.property.1,
  W.yS a k u.property.2⟩
 invFun u:=⟨W.wM a.symm u,W.uQ a.symm u.property.1,
  W.yS a.symm k u.property.2⟩
 left_inv u:=by apply Subtype.ext; funext x; simp [wM]
 right_inv u:=by apply Subtype.ext; funext x; simp [wM]
 map_add' u v:=rfl
 map_smul' c u:=rfl
@[simp] lemma zJz (k:ℕ) (a:W.Aut) (u:W.zN k) (x:X) :
  (W.vX k a u:X → ℝ) x=(u:X → ℝ) (a.symm x):=rfl
def wE (k:ℕ):W.Aut →*
  (W.zN k ≃ₗ[ℝ] W.zN k) where
 toFun:=W.vX k
 map_one':=by ext u x; rfl
 map_mul' a b:=by ext u x; rfl
lemma zEa (k r:ℕ)
  (hdet:∀ u:W.zN k,(∀ x∈W.ball r,(u:X → ℝ) x=0) → u=0)
  (a b:W.Aut) (hab:∀ x∈W.ball r,a.symm x=b.symm x) :
  W.wE k a=W.wE k b:=by
 apply LinearEquiv.ext
 intro u
 apply sub_eq_zero.mp
 apply hdet
 intro x hx
 change (u:X → ℝ) (a.symm x)-(u:X → ℝ) (b.symm x)=0
 rw [hab x hx,sub_self]
lemma zDs (d k:ℕ) (hg:W.zH d) :
  (Set.range (fun a:W.zGb=>W.wE k a.val)).Finite:=by
 let _:=W.yQ d k hg
 obtain ⟨r,hr⟩:=qH (fun r=>(W.ball r:Set X)) W.ball_mono W.yC
  (W.zN k)
 obtain ⟨H,iH,fH,t,ht,hs⟩:=jJ (G:=W.zGb) (W.ball r:Set X)
  (W.ball r).finite_toSet (W.zAu r)
 let _:=iH
 let _:=fH
 apply (Set.finite_range (fun h:H=>W.wE k (t h).val⁻¹)).subset
 rintro _ ⟨a,rfl⟩
 obtain ⟨h,hh⟩:=hs a⁻¹
 refine ⟨h,?_⟩
 apply W.zEa k r hr
 intro x hx
 exact hh x hx
variable {G:Type*} [Group G] (τ:G →* W.Aut)
lemma xD (k:ℕ)
  (htrans:∀ x,∃ a:G,τ a W.root=x)
  (hf:(Set.range ((W.wE k).comp τ)).Finite) (u:W.zN k) :
  (Set.range (u:X → ℝ)).Finite:=by
 apply (hf.image (fun e=>(e u:X → ℝ) W.root)).subset
 rintro y ⟨x,rfl⟩
 obtain ⟨a,ha⟩:=htrans x
 refine ⟨(W.wE k).comp τ a⁻¹,⟨a⁻¹,rfl⟩,?_⟩
 change (u:X → ℝ) ((τ a⁻¹).symm W.root)=(u:X → ℝ) x
 rw [map_inv]
 change (u:X → ℝ) (τ a W.root)=(u:X → ℝ) x
 rw [ha]
lemma vF [Infinite X] (d:ℕ) (hg:W.zH d)
  (htrans:∀ x,∃ a:G,τ a W.root=x) :
  (Set.range ((W.wE 1).comp τ)).Infinite:=by
 obtain ⟨u,hu,hu1,hbound,hedge,s,hs,hne⟩:=W.xE d hg
 have hupol:W.zY 1 u:=by
  apply (W.wT 1 u).mpr
  refine ⟨1,by norm_num,?_⟩
  intro x
  simpa only [pow_one,one_mul] using (hbound x).trans (by linarith:(W.length x:ℝ)≤(W.length x:ℝ)+1)
 let v:W.zN 1:=⟨u,hu,hupol⟩
 intro hf
 have hconst:=W.xU hu
  (W.xD τ 1 htrans hf v)
 exact hne ((hconst s).trans hu1)
end CriticalPercolation.HomogeneousAnalysis.zS
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical Pointwise BigOperators Matrix
namespace CriticalPercolation.HarmonicAnalysis.zP
variable {A ι:Type*} [Group A] [Fintype ι] (W:zP A)
lemma uE (v:ι → A → ℝ) (hv:∀ i,W.wL (v i))
  (a:ι → ℝ):W.wL (zX v a):=by
 rw [wZ,Fintype.linearCombination_apply]
 change (∑ i,a i•v i)∈W.xW
 exact W.xW.sum_mem (fun i _=>W.xW.smul_mem (a i) (hv i))
lemma zBs (K s L r R:ℕ) (hr:1 ≤ r)
  (hscale:10^(2*L)*r ≤ R) (hL:8*K^4*s < 10^(4*L)) :
  8*(K:ℝ)^4*(s:ℝ)*(r:ℝ)^2 < (R:ℝ)^2:=by
 have hr':(0:ℝ) < r:=by exact_mod_cast (show 0 < r by omega)
 have hs:(10:ℝ)^(2*L)*(r:ℝ) ≤ R:=by exact_mod_cast hscale
 have hp:=pow_le_pow_left₀ (by positivity:0 ≤ (10:ℝ)^(2*L)*(r:ℝ)) hs 2
 have hLp:8*(K:ℝ)^4*(s:ℝ) < (10:ℝ)^(4*L):=by exact_mod_cast hL
 have hh:=mul_lt_mul_of_pos_right hLp (sq_pos_of_pos hr')
 have he:((10:ℝ)^(2*L)*(r:ℝ))^2=(10:ℝ)^(4*L)*(r:ℝ)^2:=by
  rw [mul_pow,←pow_mul (10:ℝ)]
  congr 2
  ring
 rw [he]at hp
 exact hh.trans_le hp
theorem vC (d k:ℕ) (hg:SparseGrowth.zH W.generators d)
    (v:ι → A → ℝ) (hharm:∀ i,W.wL (v i))
    (hpol:∀ i,W.zY k (v i)) (hli:LinearIndependent ℝ v)
    (L:ℕ) (hL:0 < L)
    (hgap:8*(10^(4*(2*d+2*k+1)))^4*W.generators.card < 10^(4*L)) :
    Fintype.card ι ≤ 2*(10^(4*(2*d+2*k+1)))^L:=by
  by_cases hm:Fintype.card ι=0
  · simp only [hm]; positivity
  have hm':0 < Fintype.card ι:=Nat.pos_of_ne_zero hm
  let K:ℕ:=10^(4*(2*d+2*k+1))
  have hK:1 < (K:ℝ):=by
    have hh:10 ≤ K:=by
      change 10 ≤ 10^(4*(2*d+2*k+1))
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega:0 < 10)
        (by omega:1 ≤ 4*(2*d+2*k+1))
    have hh':(10:ℝ) ≤ K:=by exact_mod_cast hh
    linarith
  obtain ⟨r,R,hr,hR,hrR,hscale,hvol,hdet,hpack,hPD⟩:=
    W.uT d k hg v hpol hli hm' L hL 1
  have hdet':(zR (W.ball (5*R)) v).det ≤
      (K:ℝ)^(Fintype.card ι)*(zR (W.ball R) v).det:=by
    simpa only [K,Nat.cast_pow,Nat.cast_ofNat] using hdet
  obtain ⟨V,hVdim,hVratio⟩:=zAd
    (zR (W.ball R) v) (zR (W.ball (5*R)) v) hPD
    (uK _ _) (uM (W.ball_mono (by omega)) v)
    (K:ℝ) hK hdet'
  obtain ⟨J,hJR,hJ,hJcard,hcover⟩:=W.jY R r
  have hJbound:J.card ≤ K^L:=
    le_of_mul_le_mul_right (hJcard.trans hpack) (W.xH r)
  have hstrict:=zBs K W.generators.card L r R hr hscale hgap
  let avg:V →ₗ[ℝ] (J → ℝ):=
    { toFun:=fun a c=>∑ x∈W.zD c.val (2*r),zX v a.val x
      map_add':=by
        intro a b
        funext c
        simp only [Submodule.coe_add,zX,Pi.add_apply,add_mul,Finset.sum_add_distrib]
      map_smul':=by
        intro a b
        funext c
        simp only [Submodule.coe_smul,zX,Pi.smul_apply,smul_eq_mul,
          mul_assoc,←Finset.mul_sum,RingHom.id_apply] }
  have hInjective:Injective avg:=by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro a ha
    apply Subtype.ext
    by_contra hane
    have hane':a.val≠0:=hane
    have hQ:0 < zU (W.ball R) (zX v a.val):=by
      have hh:=(Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hane'
      simpa only [star_trivial,←wU,wJ] using hh
    have havg:∀ c∈J,(∑ x∈W.zD c (2*r),zX v a.val x)=0:=by
      intro c hc
      exact congrFun ha ⟨c,hc⟩
    have hc:=W.uN R r K hR hrR J hJR hJ hcover hvol
      (zX v a.val) (W.uE v hharm _) havg
    have hl:=hVratio a.val a.property
    rw [wU,wU]at hl
    have hm:=mul_le_mul_of_nonneg_left hl
      (by positivity:0 ≤ 8*(K:ℝ)^2*(W.generators.card:ℝ)*(r:ℝ)^2)
    have hlow:=mul_lt_mul_of_pos_right hstrict hQ
    nlinarith
  have hdim:Module.finrank ℝ V ≤ J.card:=by
    have hh:=LinearMap.finrank_le_finrank_of_injective hInjective
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using hh
  exact hVdim.trans (Nat.mul_le_mul_left 2 (hdim.trans hJbound))
omit [Fintype ι] in
theorem yQ (d k:ℕ)
  (hg:SparseGrowth.zH W.generators d) :
  FiniteDimensional ℝ (W.zN k):=by
 let K:ℕ:=10^(4*(2*d+2*k+1))
 let L:ℕ:=8*K^4*W.generators.card+1
 have hL:0 < L:=by dsimp [L]; omega
 have hgap:8*K^4*W.generators.card < 10^(4*L):=by
  have hpow:L < 10^L:=L.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by omega) L)
  have hm:10^L ≤ 10^(4*L):=Nat.pow_le_pow_right (by omega) (by omega)
  exact (by dsimp [L]; omega:8*K^4*W.generators.card < L).trans (hpow.trans_le hm)
 let B:=2*K^L
 let H:=W.zN k
 let b:=Module.Free.chooseBasis ℝ H
 have hbound {n:ℕ} (w:Fin n → H) (hw:LinearIndependent ℝ w):n ≤ B:=by
  have hj:LinearIndependent ℝ (fun i=>(w i:A → ℝ)):=
   hw.map' H.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hh:=W.vC d k hg (fun i=>(w i:A → ℝ))
   (fun i=>(w i).property.1) (fun i=>(w i).property.2) hj L hL hgap
  simpa only [Fintype.card_fin] using hh
 have hfinite:Finite (Module.Free.ChooseBasisIndex ℝ H):=by
  by_contra h
  let:Infinite (Module.Free.ChooseBasisIndex ℝ H):=not_finite_iff_infinite.mp h
  let e:Fin (B+1) ↪ Module.Free.ChooseBasisIndex ℝ H:=
   (Fin.valEmbedding).trans (Infinite.natEmbedding _)
  have hh:=hbound (fun i=>b (e i)) (b.linearIndependent.comp e e.injective)
  omega
 let:=hfinite
 exact Module.Finite.of_basis b
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.HarmonicAnalysis.zP
universe u
variable {A:Type u} [Group A] (W:zP A)
lemma xV {u:A → ℝ} (hu:W.wL u)
  (a:A) (hmax:∀ x,u x≤u a):∀ x,u x=u a:=by
 have hstep (x:A) (hx:u x=u a) (s:A) (hs:s∈W.generators):u (x*s)=u a:=by
  have hn (t:A) (ht:t∈W.generators):0≤u x-u (x*t):=by rw [hx]; exact sub_nonneg.mpr (hmax _)
  have hzero:=(Finset.sum_eq_zero_iff_of_nonneg hn).mp (hu x) s hs
  linarith
 have hball (n:ℕ):∀ b∈W.ball n,u (a*b)=u a:=by
  induction n with
  | zero=>
   intro b hb
   have he:b=1:=by simpa [ball] using hb
   simp [he]
  | succ n ih=>
   intro b hb
   change b∈W.generators^(n+1) at hb
   rw [pow_succ]at hb
   obtain ⟨c,hc,s,hs,rfl⟩:=Finset.mem_mul.mp hb
   simpa only [mul_assoc] using hstep (a*c) (ih c hc) s hs
 intro x
 obtain ⟨n,hn⟩:=W.yC (a⁻¹*x)
 simpa using hball n (a⁻¹*x) hn
lemma xU {u:A → ℝ} (hu:W.wL u)
  (hf:(Set.range u).Finite):∀ x,u x=u 1:=by
 obtain ⟨m,⟨a,rfl⟩,hm⟩:=Set.exists_max_image (Set.range u) id hf (Set.range_nonempty u)
 have he:=W.xV hu a (fun x=>hm (u x) ⟨x,rfl⟩)
 intro x
 exact (he x).trans (he 1).symm
def wM (a:A) (u:A → ℝ):A → ℝ:=fun x=>u (a⁻¹*x)
lemma uQ (a:A) {u:A → ℝ} (hu:W.wL u) :
  W.wL (wM a u):=by
 intro x
 simpa only [wM,mul_assoc] using hu (a⁻¹*x)
lemma yS (a:A) (k:ℕ) {u:A → ℝ}
  (hu:W.zY k u):W.zY k (wM a u):=by
 obtain ⟨C,hC,hu⟩:=(W.wT k u).mp hu
 apply (W.wT k _).mpr
 refine ⟨C*((W.length a:ℝ)+1)^k,by positivity,?_⟩
 intro x
 have hl:=W.length_mul_le a⁻¹ x
 rw [W.length_inv]at hl
 have hl':(W.length (a⁻¹*x):ℝ)≤(W.length a:ℝ)+(W.length x:ℝ):=by exact_mod_cast hl
 change |u (a⁻¹*x)|≤_
 calc
  _ ≤ C*((W.length (a⁻¹*x):ℝ)+1)^k:=hu _
  _ ≤ C*(((W.length a:ℝ)+1)*((W.length x:ℝ)+1))^k:=by
   gcongr
   nlinarith [Nat.cast_nonneg (α:=ℝ) (W.length a),Nat.cast_nonneg (α:=ℝ) (W.length x)]
  _=_:=by rw [mul_pow]; ring
def vX (k:ℕ) (a:A) :
  W.zN k ≃ₗ[ℝ] W.zN k where
 toFun u:=⟨wM a u,W.uQ a u.property.1,
  W.yS a k u.property.2⟩
 invFun u:=⟨wM a⁻¹ u,W.uQ a⁻¹ u.property.1,
  W.yS a⁻¹ k u.property.2⟩
 left_inv u:=by apply Subtype.ext; funext x; simp [wM]
 right_inv u:=by apply Subtype.ext; funext x; simp [wM]
 map_add' u v:=rfl
 map_smul' c u:=rfl
@[simp] lemma zJz (k:ℕ) (a:A) (u:W.zN k) (x:A) :
  (W.vX k a u:A → ℝ) x=(u:A → ℝ) (a⁻¹*x):=rfl
def wE (k:ℕ):A →*
  (W.zN k ≃ₗ[ℝ] W.zN k) where
 toFun:=W.vX k
 map_one':=by ext u x; simp
 map_mul' a b:=by ext u x; simp [mul_assoc]
lemma xD (k:ℕ)
  (hf:(Set.range (W.wE k)).Finite) (u:W.zN k) :
  (Set.range (u:A → ℝ)).Finite:=by
 apply (hf.image (fun e=>(e u:A → ℝ) 1)).subset
 rintro y ⟨x,rfl⟩
 refine ⟨W.wE k x⁻¹,⟨x⁻¹,rfl⟩,?_⟩
 change (u:A → ℝ) ((x⁻¹)⁻¹*1)=(u:A → ℝ) x
 simp
lemma vF [Infinite A] (d:ℕ)
  (hg:SparseGrowth.zH W.generators d) :
  (Set.range (W.wE 1)).Infinite:=by
 obtain ⟨u,hu,hu1,hbound,hedge,s,hs,hne⟩:=W.xE d hg
 have hupol:W.zY 1 u:=by
  apply (W.wT 1 u).mpr
  refine ⟨1,by norm_num,?_⟩
  intro x
  simpa only [pow_one,one_mul] using (hbound x).trans (by linarith:(W.length x:ℝ)≤(W.length x:ℝ)+1)
 let v:W.zN 1:=⟨u,hu,hupol⟩
 intro hf
 have hconst:=W.xU hu (W.xD 1 hf v)
 exact hne ((hconst s).trans hu1)
theorem kF [Infinite A] (d:ℕ)
  (hg:SparseGrowth.zH W.generators d) :
  ∃ (V:Type u) (_:AddCommGroup V) (_:Module ℝ V),
   FiniteDimensional ℝ V∧∃ ρ:A →* (V ≃ₗ[ℝ] V),(Set.range ρ).Infinite:=by
 refine ⟨W.zN 1,inferInstance,inferInstance,?_,W.wE 1,
  W.vF d hg⟩
 exact W.yQ d 1 hg
end CriticalPercolation.HarmonicAnalysis.zP
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical BigOperators
namespace CriticalPercolation.LinearGrowth
variable {K L T i J:Type*} [Field K] [Field L] [Field T] [Fintype i]
lemma zRq (f:K →+* T) (v:J → i → K)
  (hv:Submodule.span K (Set.range v)=⊤) :
  Submodule.span T (Set.range (fun j k=>f (v j k)))=⊤:=by
 let P:=Submodule.span T (Set.range (fun j k=>f (v j k)))
 have hm (x:i → K):(fun k=>f (x k))∈P:=by
  have hx:x∈Submodule.span K (Set.range v):=hv ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx=>obtain ⟨j,rfl⟩:=hx; exact Submodule.subset_span ⟨j,rfl⟩
  | zero=>simpa only [Pi.zero_def,Pi.zero_apply,map_zero] using P.zero_mem
  | add x y hx hy ihx ihy=>simpa only [Pi.add_def,Pi.add_apply,map_add] using P.add_mem ihx ihy
  | smul c x hx ih=>simpa only [Pi.smul_def,Pi.smul_apply,smul_eq_mul,map_mul] using P.smul_mem (f c) ih
 apply top_unique
 rw [←(Pi.basisFun T i).span_eq]
 apply Submodule.span_le.mpr
 rintro x ⟨k,rfl⟩
 have he:(Pi.basisFun T i) k=(fun l=>f ((Pi.single k (1:K):i → K) l)):=by
  ext l
  simp [Pi.basisFun_apply,Pi.single_apply]
 rw [he]
 exact hm (Pi.single k 1)
lemma zRb (f:L →+* T) (w:J → i → L)
  (hw:Submodule.span T (Set.range (fun j k=>f (w j k)))=⊤) :
  Submodule.span L (Set.range w)=⊤:=by
 by_contra hn
 obtain ⟨φ,hφ,hker⟩:=(Submodule.span L (Set.range w)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
 let c (k:i):=φ (Pi.single k 1)
 have hφsum (x:i → L):φ x=∑ k,x k*c k:=by
  conv_lhs=>rw [←(Pi.basisFun L i).sum_repr x]
  simp [c,Pi.basisFun_apply,Pi.basisFun_repr,map_sum,map_smul,smul_eq_mul]
 let ψ:(i → T) →ₗ[T] T:={
  toFun x:=∑ k,x k*f (c k)
  map_add' x y:=by simp [add_mul,Finset.sum_add_distrib]
  map_smul' a x:=by simp [smul_eq_mul,Finset.mul_sum,mul_assoc] }
 have hker':Submodule.span T (Set.range (fun j k=>f (w j k)))≤ψ.ker:=by
  apply Submodule.span_le.mpr
  rintro x ⟨j,rfl⟩
  change (∑ k,f (w j k)*f (c k))=0
  simp_rw [←map_mul]
  rw [←map_sum,←hφsum]
  have he:φ (w j)=0:=hker (Submodule.subset_span ⟨j,rfl⟩)
  rw [he,map_zero]
 have hψ:ψ=0:=LinearMap.ker_eq_top.mp (top_unique (hw ▸ hker'))
 apply hφ
 apply LinearMap.ext
 intro x
 change φ x=0
 rw [hφsum]
 apply Finset.sum_eq_zero
 intro k hk
 have he:=congrArg (fun a:(i → T) →ₗ[T] T=>a (Pi.single k 1)) hψ
 have hc:c k=0:=f.injective (by simpa [ψ,Pi.single_apply] using he)
 rw [hc,mul_zero]
lemma zRh (f:K →+* T) (e:L →+* T)
  (v:J → i → K) (w:J → i → L)
  (hm:∀ j k,f (v j k)=e (w j k))
  (hv:Submodule.span K (Set.range v)=⊤):Submodule.span L (Set.range w)=⊤:=by
 apply zRb e w
 simpa only [hm] using zRq f v hv
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
abbrev zSh (ρ:G →* (V ≃ₗ[K] V)):MulAction G (Submodule K V) where
 smul g W:=W.map (ρ g).toLinearMap
 one_smul W:=by
  change W.map (ρ 1).toLinearMap=W
  rw [map_one]
  exact W.map_id
 mul_smul g h W:=by
  change W.map (ρ (g*h)).toLinearMap=(W.map (ρ h).toLinearMap).map (ρ g).toLinearMap
  rw [map_mul]
  exact (Submodule.map_comp _ _ W)
lemma zEc (ρ:G →* (V ≃ₗ[K] V))
  (W:Submodule K V)
  (hf:(Set.range (fun g=>W.map (ρ g).toLinearMap)).Finite) :
  ∃ H:Subgroup G,H.FiniteIndex∧∀ h:H,W.map (ρ h).toLinearMap=W:=by
 let:=zSh ρ
 let H:=MulAction.stabilizer G W
 have horb:(MulAction.orbit G W).Finite:=hf
 let:Finite (MulAction.orbit G W):=horb.to_subtype
 let:Finite (G ⧸ H):=Finite.of_equiv _ (MulAction.orbitEquivQuotientStabilizer G W)
 refine ⟨H,Subgroup.finiteIndex_of_finite_quotient,?_⟩
 intro h
 exact h.property
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter Finset MeasureTheory
open scoped Classical Topology BigOperators Pointwise ENNReal NNReal BoundedContinuousFunction
namespace CriticalPercolation.SparseGrowth
variable {G X:Type*} [Group G] [DecidableEq G]
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MulAction G X] [ContinuousConstSMul G X]
lemma kG (S:Finset G) (h1:(1:G)∈S) (n:ℕ):(S^n).Nonempty:=
 ⟨1,Finset.one_mem_pow h1⟩
def zEe (T:Finset G) (hT:T.Nonempty) (x:X):ProbabilityMeasure X:=
 ⟨((T.card:ℝ≥0∞)⁻¹) • ∑ g∈T,Measure.dirac (g•x),by
  constructor
  simp only [Measure.smul_apply,Measure.finsetSum_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),
   Finset.sum_const,nsmul_eq_mul,smul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (Finset.card_ne_zero.mpr hT)) (by simp)⟩
omit [DecidableEq G] [ContinuousConstSMul G X] in
lemma zDt (T:Finset G) (hT:T.Nonempty) (x:X)
  (f:X → ℝ) :
  ∫ y,f y ∂(zEe T hT x:Measure X) =
   (T.card:ℝ)⁻¹*∑ g∈T,f (g•x):=by
 change ∫ y,f y ∂(((T.card:ℝ≥0∞)⁻¹) • ∑ g∈T,Measure.dirac (g•x))=_
 rw [integral_smul_measure,integral_finsetSum_measure (fun g _=>integrable_dirac (by finiteness))]
 simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul]
omit [ContinuousConstSMul G X] in
lemma zGe (S:Finset G) (h1:(1:G)∈S)
  (n:ℕ) (x:X) (s:G) (hs:s∈S) (f:X →ᵇ ℝ) :
  |(∫ y,f (s•y) ∂(zEe (S^n) (kG S h1 n) x:Measure X))-
   (∫ y,f y ∂(zEe (S^n) (kG S h1 n) x:Measure X))| ≤
   ((S^n).card:ℝ)⁻¹*(2*(((S^(n+1)).card:ℝ)-(S^n).card)*‖f‖):=by
 rw [zDt (S^n) _ x (fun y=>f (s•y)),
  zDt (S^n) _ x f,←mul_sub,abs_mul,
  abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
 apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
 simpa only [mul_smul] using zJq S h1 n s hs
  (fun g=>f (g•x)) ‖f‖ (norm_nonneg _) (fun g=>by
   simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (g•x))
lemma kD [CompactSpace X]
  (S:Finset G) (h1:(1:G)∈S) (d:ℕ) (hg:zH S d) (x:X) :
  ∃ μ:ProbabilityMeasure X,∀ s∈S,∀ f:X →ᵇ ℝ,
   (∫ y,f (s•y) ∂(μ:Measure X))=∫ y,f y ∂(μ:Measure X):=by
 have hex:∀ k:ℕ,∃ n≥k,
   ((S^(n+1)).card:ℝ)-(S^n).card≤((k:ℝ)+1)⁻¹*(S^n).card:=by
  intro k
  exact zNv S h1 d hg _ (by positivity) k
 choose r hr hsmall using hex
 let ν:ℕ → ProbabilityMeasure X:=fun k=>zEe (S^(r k)) (kG S h1 (r k)) x
 obtain ⟨μ,_,φ,hφ,hlim⟩:=(isCompact_univ:IsCompact (Set.univ:Set (ProbabilityMeasure X))).tendsto_subseq
  (x:=ν) (fun _=>Set.mem_univ _)
 refine ⟨μ,?_⟩
 intro s hs f
 let fs:X →ᵇ ℝ:=f.compContinuous ⟨fun y=>s•y,continuous_const_smul s⟩
 have he0:Tendsto (fun k:ℕ=>((k:ℝ)+1)⁻¹) atTop (𝓝 0):=by
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
 have he:Tendsto (fun k=>2*‖f‖*((φ k:ℝ)+1)⁻¹) atTop (𝓝 0):=by
  simpa using (he0.comp hφ.tendsto_atTop).const_mul (2*‖f‖)
 have hb (k:ℕ) :
   |(∫ y,fs y ∂(ν (φ k):Measure X))-(∫ y,f y ∂(ν (φ k):Measure X))|≤
    2*‖f‖*((φ k:ℝ)+1)⁻¹:=by
  apply (zGe S h1 (r (φ k)) x s hs f).trans
  have hc:(0:ℝ)<(S^(r (φ k))).card:=by
   exact_mod_cast Finset.card_pos.mpr ⟨1,Finset.one_mem_pow h1⟩
  have hm:=mul_le_mul_of_nonneg_left (hsmall (φ k))
   (show 0≤((S^(r (φ k))).card:ℝ)⁻¹*(2*‖f‖) by positivity)
  calc
   _=((S^(r (φ k))).card:ℝ)⁻¹*(2*‖f‖) *
     (((S^(r (φ k)+1)).card:ℝ)-(S^(r (φ k))).card):=by ring
   _ ≤ ((S^(r (φ k))).card:ℝ)⁻¹*(2*‖f‖) *
     (((φ k:ℝ)+1)⁻¹*(S^(r (φ k))).card):=hm
   _=_:=by field_simp
 have hz:Tendsto (fun k=>(∫ y,fs y ∂(ν (φ k):Measure X))-
   (∫ y,f y ∂(ν (φ k):Measure X))) atTop (𝓝 0):=
  squeeze_zero_norm (fun k=>by simpa only [Real.norm_eq_abs] using hb k) he
 have hfs:=(ProbabilityMeasure.continuous_integral_boundedContinuousFunction fs).tendsto μ |>.comp hlim
 have hf:=(ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).tendsto μ |>.comp hlim
 exact sub_eq_zero.mp (tendsto_nhds_unique (hfs.sub hf) hz)
end CriticalPercolation.SparseGrowth
namespace CriticalPercolation.SparseGrowth
variable {G X:Type*} [Group G] [DecidableEq G]
variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MulAction G X] [ContinuousConstSMul G X]
def zKd (μ:ProbabilityMeasure X):Subgroup G where
 carrier:={g | ∀ f:X →ᵇ ℝ,(∫ y,f (g•y) ∂(μ:Measure X))=∫ y,f y ∂(μ:Measure X)}
 one_mem':=by intro f; simp
 mul_mem':=by
  intro a b ha hb f
  let fa:X →ᵇ ℝ:=f.compContinuous ⟨fun y=>a•y,continuous_const_smul a⟩
  calc
   _=∫ y,fa (b•y) ∂(μ:Measure X):=by simp only [fa,BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk,mul_smul]
   _=∫ y,fa y ∂(μ:Measure X):=hb fa
   _=∫ y,f y ∂(μ:Measure X):=ha f
 inv_mem':=by
  intro a ha f
  let fi:X →ᵇ ℝ:=f.compContinuous ⟨fun y=>a⁻¹•y,continuous_const_smul _⟩
  have hh:=ha fi
  simpa only [fi,BoundedContinuousFunction.compContinuous_apply,ContinuousMap.coe_mk,inv_smul_smul] using hh.symm
lemma zBq [CompactSpace X]
  (S:Finset G) (h1:(1:G)∈S) (hgen:Subgroup.closure (S:Set G)=⊤)
  (d:ℕ) (hg:zH S d) (x:X) :
  ∃ μ:ProbabilityMeasure X,∀ g:G,
   Measure.map (fun y=>g•y) (μ:Measure X)=(μ:Measure X):=by
 obtain ⟨μ,hμ⟩:=kD S h1 d hg x
 have hle:Subgroup.closure (S:Set G) ≤ zKd μ:=
  (Subgroup.closure_le _).mpr (fun s hs=>hμ s hs)
 rw [hgen]at hle
 refine ⟨μ,?_⟩
 intro g
 have hi:∀ f:X →ᵇ ℝ,(∫ y,f (g•y) ∂(μ:Measure X))=∫ y,f y ∂(μ:Measure X):=
  hle (Subgroup.mem_top g)
 let ν:ProbabilityMeasure X:=μ.map (f:=fun point=>g•point) (continuous_const_smul g).measurable.aemeasurable
 have he:ν.toFiniteMeasure=μ.toFiniteMeasure:=by
  apply FiniteMeasure.ext_of_forall_integral_eq
  intro f
  change (∫ y,f y ∂(Measure.map (fun y=>g•y) (μ:Measure X)))=_
  rw [integral_map (continuous_const_smul g).measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact hi f
 exact congrArg FiniteMeasure.toMeasure he
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory Module Metric TopologicalSpace
open scoped Classical Topology
namespace CriticalPercolation.LocalProjective
variable {K V:Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]
def zSf (a:V ≃L[K] V) (v:NZ V):NZ V:=
 ⟨a v,fun he=>v.property (a.injective (he.trans a.map_zero.symm))⟩
def action (a:V ≃L[K] V):Space K V → Space K V:=
 Quotient.map (zSf a) (by
  intro v w h
  obtain ⟨c,hc⟩:=h
  refine ⟨c,Subtype.ext ?_⟩
  change (c:K)•a (w:V)=a (v:V)
  rw [←map_smul]
  exact congrArg a (congrArg Subtype.val hc))
@[simp] lemma zPz (a:V ≃L[K] V) (v:NZ V) :
  action a (point K V v)=point K V (zSf a v):=rfl
@[simp] lemma zUd (q:Space K V):action (1:V ≃L[K] V) q=q:=by
 obtain ⟨v,rfl⟩:=xF K V q
 rfl
lemma zUg (a b:V ≃L[K] V) (q:Space K V) :
  action (a*b) q=action a (action b q):=by
 obtain ⟨v,rfl⟩:=xF K V q
 rfl
lemma qA (a:V ≃L[K] V):Continuous (action a):=by
 apply (zBk K V).isQuotientMap.continuous_iff.mpr
 exact (zDh K V).comp ((a.continuous.comp continuous_subtype_val).subtype_mk _)
variable {G:Type*} [Group G]
abbrev mulAction (ρ:G →* (V ≃L[K] V)):MulAction G (Space K V) where
 smul g q:=action (ρ g) q
 one_smul q:=by change action (ρ 1) q=q; rw [map_one,zUd]
 mul_smul g h q:=by change action (ρ (g*h)) q=action (ρ g) (action (ρ h) q); rw [map_mul,zUg]
lemma continuousConstSMul (ρ:G →* (V ≃L[K] V)) :
  letI:=mulAction ρ; ContinuousConstSMul G (Space K V):=by
 let:=mulAction ρ
 exact ⟨fun g=>qA (ρ g)⟩
instance zUp:MeasurableSpace (Space K V):=borel _
instance zVc:BorelSpace (Space K V):=⟨rfl⟩
lemma zKg [ProperSpace K] [FiniteDimensional K V] [Nontrivial V]
  [DecidableEq G] (ρ:G →* (V ≃L[K] V)) (S:Finset G)
  (h1:(1:G)∈S) (hgen:Subgroup.closure (S:Set G)=⊤)
  (d:ℕ) (hg:SparseGrowth.zH S d) :
  ∃ μ:Measure (Space K V),IsProbabilityMeasure μ ∧
   ∀ g,Measure.map (action (ρ g)) μ=μ:=by
 let:MetricSpace (Space K V):=metrizableSpaceMetric _
 let:=mulAction ρ
 let:=continuousConstSMul ρ
 obtain ⟨v,hv⟩:=exists_ne (0:V)
 obtain ⟨μ,hμ⟩:=SparseGrowth.zBq S h1 hgen d hg (point K V ⟨v,hv⟩)
 exact ⟨μ,inferInstance,hμ⟩
def wG (W:Submodule K V):Set (Space K V):=
 point K V '' {v:NZ V | (v:V)∈W}
lemma yR (W:Submodule K V) (v:NZ V) :
  point K V v∈wG W ↔ (v:V)∈W:=by
 constructor
 ·rintro ⟨w,hw,he⟩
  obtain ⟨a,ha⟩:=(zEi v w).mp he.symm
  exact ha ▸ W.smul_mem a hw
 ·intro hv
  exact ⟨v,hv,rfl⟩
lemma zLm (W:Submodule K V) :
  point K V ⁻¹' wG W={v:NZ V | (v:V)∈W}:=by
 ext v
 exact yR W v
lemma zLv [CompleteSpace K] [FiniteDimensional K V] (W:Submodule K V) :
  IsClosed (wG W):=by
 apply (zBk K V).isQuotientMap.isClosed_preimage.mp
 rw [zLm]
 exact W.closed_of_finiteDimensional.preimage continuous_subtype_val
lemma zFn [CompleteSpace K] [FiniteDimensional K V] (W:Submodule K V) :
  MeasurableSet (wG W):=(zLv W).measurableSet
@[simp] lemma zTk (U W:Submodule K V) :
  wG (U⊓W)=wG U∩wG W:=by
 ext q
 obtain ⟨v,rfl⟩:=xF K V q
 simp only [mem_inter_iff,yR,Submodule.mem_inf]
@[simp] lemma zUw:wG (⊥:Submodule K V)=∅:=by
 ext q
 obtain ⟨v,rfl⟩:=xF K V q
 simp only [yR,Submodule.mem_bot,mem_empty_iff_false,iff_false]
 exact v.property
@[simp] lemma zUx:wG (⊤:Submodule K V)=univ:=by
 ext q
 obtain ⟨v,rfl⟩:=xF K V q
 simp only [yR,Submodule.mem_top,mem_univ]
lemma zKp (a:V ≃L[K] V) (W:Submodule K V) :
  action a ⁻¹' wG (W.map a.toLinearEquiv.toLinearMap)=wG W:=by
 ext q
 obtain ⟨v,rfl⟩:=xF K V q
 simp only [mem_preimage,zPz,yR]
 change a (v:V)∈W.map a.toLinearEquiv.toLinearMap ↔ (v:V)∈W
 constructor
 ·rintro ⟨w,hw,he⟩
  exact a.injective he ▸ hw
 ·intro hv
  exact ⟨v,hv,rfl⟩
end CriticalPercolation.LocalProjective
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory NormedSpace Module Metric TopologicalSpace
open scoped Classical Topology ENNReal
namespace CriticalPercolation.LocalProjective
variable {K V:Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]
variable [ProperSpace K] [FiniteDimensional K V]
lemma zEd
  (μ:Measure (Space K V)) [IsProbabilityMeasure μ]
  (a:ℕ → V ≃L[K] V) (c:ℕ → K) (hc:∀ n,c n≠0)
  (A:V →L[K] V) (hA:A≠0)
  (hlim:Tendsto (fun n=>c n•(a n).toContinuousLinearMap) atTop (𝓝 A))
  (hμ:∀ n,Measure.map (action (a n)) μ=μ)
  (hker:μ (wG A.toLinearMap.ker)=0) :
  ∀ᵐ q ∂μ,q∈wG A.toLinearMap.range:=by
 let:MetricSpace (Space K V):=metrizableSpaceMetric _
 let L:Set (Space K V):=wG A.toLinearMap.range
 have hL:IsClosed L:=zLv _
 have hLne:L.Nonempty:=by
  have hex:∃ x:V,A x≠0:=by
   by_contra hn
   push Not at hn
   exact hA (ContinuousLinearMap.ext hn)
  obtain ⟨x,hx⟩:=hex
  exact ⟨point K V ⟨A x,hx⟩,(yR _ _).mpr ⟨x,rfl⟩⟩
 let f:Space K V → ℝ:=fun q=>min 1 (infDist q L)
 have hfcont:Continuous f:=continuous_const.min (continuous_infDist_pt L)
 have hfnonneg (q:Space K V):0≤f q:=le_min zero_le_one infDist_nonneg
 have hfbound (q:Space K V):‖f q‖≤1:=by
  rw [Real.norm_eq_abs,abs_of_nonneg (hfnonneg q)]
  exact min_le_left _ _
 have hfi:Integrable f μ:=(integrable_const (1:ℝ)).mono' hfcont.aestronglyMeasurable
  (Filter.Eventually.of_forall hfbound)
 have hx:∀ᵐ q ∂μ,q∉wG A.toLinearMap.ker:=by
  rw [ae_iff]
  simpa only [not_not,Set.ofPred_mem_eq] using hker
 have hpoint:∀ᵐ q ∂μ,Tendsto (fun n=>f (action (a n) q)) atTop (𝓝 0):=by
  filter_upwards [hx]with q hq
  obtain ⟨v,rfl⟩:=xF K V q
  have hv:A (v:V)≠0:=by
   simpa only [yR,LinearMap.mem_ker,ContinuousLinearMap.coe_coe] using hq
  let w:ℕ → NZ V:=fun n=>⟨(c n•(a n).toContinuousLinearMap) (v:V),
   smul_ne_zero (hc n) (zSf (a n) v).property⟩
  have hev:Tendsto (fun n=>(c n•(a n).toContinuousLinearMap) (v:V)) atTop (𝓝 (A v)):=
   ((continuous_id.clm_apply continuous_const).tendsto A).comp hlim
  have hw:Tendsto w atTop (𝓝 ⟨A v,hv⟩):=tendsto_subtype_rng.mpr hev
  have hp:=(zDh K V).continuousAt.tendsto.comp hw
  have he (n:ℕ):point K V (w n)=action (a n) (point K V v):=by
   rw [zPz,zEi]
   exact ⟨c n,rfl⟩
  change Tendsto (fun n=>point K V (w n)) atTop (𝓝 (point K V ⟨A v,hv⟩)) at hp
  simp_rw [he]at hp
  have hf:=hfcont.continuousAt.tendsto.comp hp
  have hin:point K V ⟨A v,hv⟩∈L:=(yR _ _).mpr ⟨v,rfl⟩
  have hz:f (point K V ⟨A v,hv⟩)=0:=by
   simp only [f,infDist_zero_of_mem hin,min_eq_right zero_le_one]
  rw [hz]at hf
  exact hf
 have hconv:=tendsto_integral_of_dominated_convergence (μ:=μ)
  (F:=fun n q=>f (action (a n) q)) (f:=fun _=>(0:ℝ)) (fun _=>(1:ℝ))
  (fun n=>(hfcont.comp (qA (a n))).aestronglyMeasurable)
  (integrable_const 1) (fun n=>Filter.Eventually.of_forall (fun q=>hfbound _)) hpoint
 have he (n:ℕ):(∫ q,f (action (a n) q) ∂μ)=∫ q,f q ∂μ:=by
  rw [←integral_map (qA (a n)).measurable.aemeasurable hfcont.aestronglyMeasurable,
   hμ n]
 simp_rw [he]at hconv
 have hint:(∫ q,f q ∂μ)=0:=by
  exact tendsto_nhds_unique tendsto_const_nhds (by simpa only [integral_zero] using hconv)
 have hz:=(integral_eq_zero_iff_of_nonneg hfnonneg hfi).mp hint
 filter_upwards [hz]with q hq
 apply (hL.mem_iff_infDist_zero hLne).mpr
 change min 1 (infDist q L)=0 at hq
 rcases min_choice (1:ℝ) (infDist q L) with he|he
 ·rw [he]at hq
  norm_num at hq
 ·exact he.symm.trans hq
lemma zBd
  (μ:Measure (Space K V)) [IsProbabilityMeasure μ]
  (hn:∀ W:Submodule K V,W≠⊤ → μ (wG W)=0)
  (a:ℕ → V ≃L[K] V) (c:ℕ → K) (hc:∀ n,c n≠0)
  (A:V →L[K] V) (hA:A≠0)
  (hlim:Tendsto (fun n=>c n•(a n).toContinuousLinearMap) atTop (𝓝 A))
  (hμ:∀ n,Measure.map (action (a n)) μ=μ):Injective A:=by
 have hk:A.toLinearMap.ker≠⊤:=by
  intro he
  apply hA
  ext x
  have hx:x∈A.toLinearMap.ker:=he ▸ Submodule.mem_top
  exact hx
 have hae:=zEd μ a c hc A hA hlim hμ (hn _ hk)
 have hr:A.toLinearMap.range=⊤:=by
  by_contra hr
  have hnot:∀ᵐ q ∂μ,q∉wG A.toLinearMap.range:=by
   rw [ae_iff]
   simpa only [not_not,Set.ofPred_mem_eq] using hn _ hr
  obtain ⟨q,hq,hq'⟩:=(hae.and hnot).exists
  exact hq' hq
 exact LinearMap.injective_iff_surjective.mpr (LinearMap.range_eq_top.mp hr)
end CriticalPercolation.LocalProjective
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory NormedSpace Module
open scoped Classical Topology ENNReal
namespace CriticalPercolation.LocalProjective
variable {K V:Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]
variable [CompleteSpace K] [FiniteDimensional K V]
omit [CompleteSpace K] in
lemma zLn (U W:Submodule K V)
  (he:finrank K U=finrank K W) (hne:U≠W) :
  finrank K ↥(U⊓W)<finrank K U:=by
 apply Submodule.finrank_lt_finrank_of_lt
 refine lt_of_le_of_ne inf_le_left ?_
 intro hi
 have hle:U≤W:=by rw [←hi]; exact inf_le_right
 exact hne (Submodule.eq_of_le_of_finrank_eq hle he)
lemma zJy (μ:Measure (Space K V)) [IsFiniteMeasure μ]
  (d:ℕ) (ε:ℝ≥0∞) (hε:ε≠0)
  (hnull:∀ W:Submodule K V,finrank K W<d → μ (wG W)=0) :
  {W:Submodule K V | finrank K W=d∧ε≤μ (wG W)}.Finite:=by
 let T:={W:Submodule K V | finrank K W=d∧ε≤μ (wG W)}
 by_contra hfin
 have hinf:T.Infinite:=hfin
 let:Infinite T:=hinf.to_subtype
 have hdis:Pairwise (AEDisjoint μ on (fun W:T=>wG W.val)):=by
  intro U W hne
  change μ (wG U.val∩wG W.val)=0
  rw [←zTk]
  apply hnull
  rw [←U.property.1]
  apply zLn _ _ (U.property.1.trans W.property.1.symm)
  exact fun he=>hne (Subtype.ext he)
 have hs:=tsum_measure_le_measure_univ
  (fun W:T=>(zFn W.val).nullMeasurableSet) hdis
 have hc:(∑' _:T,ε)≤∑' W:T,μ (wG W.val):=
  ENNReal.tsum_le_tsum (fun W=>W.property.2)
 rw [ENNReal.tsum_const_eq_top_of_ne_zero hε]at hc
 exact (measure_ne_top μ Set.univ) (top_unique (hc.trans hs))
omit [CompleteSpace K] in
lemma zDd (μ:Measure (Space K V)) [IsProbabilityMeasure μ]
  (h:∃ W:Submodule K V,W≠⊤∧μ (wG W)≠0) :
  ∃ W:Submodule K V,W≠⊥∧W≠⊤∧μ (wG W)≠0 ∧
   ∀ U:Submodule K V,finrank K U<finrank K W → μ (wG U)=0:=by
 have hex:∃ d:ℕ,∃ W:Submodule K V,
   finrank K W=d∧W≠⊤∧μ (wG W)≠0:=by
  obtain ⟨W,hW,hμ⟩:=h
  exact ⟨finrank K W,W,rfl,hW,hμ⟩
 obtain ⟨W,hWd,hWt,hWμ⟩:=Nat.find_spec hex
 refine ⟨W,?_,hWt,hWμ,?_⟩
 ·intro he
  exact hWμ (by simp [he])
 ·intro U hU
  by_contra hUμ
  have hut:U≠⊤:=by
   intro he
   have hh:=Submodule.finrank_le W
   rw [he,finrank_top]at hU
   omega
  have hi:=Nat.find_min' hex ⟨U,rfl,hut,hUμ⟩
  omega
lemma zLh (μ:Measure (Space K V))
  (a:V ≃L[K] V) (hμ:Measure.map (action a) μ=μ)
  (W:Submodule K V) :
  μ (wG (W.map a.toLinearEquiv.toLinearMap))=μ (wG W):=by
 conv_lhs=>rw [←hμ]
 rw [Measure.map_apply (qA a).measurable
  (zFn _),zKp]
lemma zBa {G:Type*} [Group G]
  (ρ:G →* (V ≃L[K] V)) (μ:Measure (Space K V)) [IsProbabilityMeasure μ]
  (hμ:∀ g,Measure.map (action (ρ g)) μ=μ)
  (h:∃ W:Submodule K V,W≠⊤∧μ (wG W)≠0) :
  ∃ W:Submodule K V,W≠⊥∧W≠⊤ ∧
   (Set.range (fun g=>W.map (ρ g).toLinearEquiv.toLinearMap)).Finite:=by
 obtain ⟨W,hWb,hWt,hWμ,hnull⟩:=zDd μ h
 refine ⟨W,hWb,hWt,?_⟩
 apply (zJy μ (finrank K W) _ hWμ hnull).subset
 rintro U ⟨g,rfl⟩
 refine ⟨(ρ g).toLinearEquiv.finrank_map_eq W,?_⟩
 exact (zLh μ (ρ g) (hμ g) W).ge
end CriticalPercolation.LocalProjective
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Filter MeasureTheory NormedSpace Module Metric TopologicalSpace
open scoped Classical Topology ENNReal
namespace CriticalPercolation.LocalProjective
variable {K V:Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]
lemma yW [Nontrivial V] (a:V ≃L[K] V) :
  a.toContinuousLinearMap≠0:=by
 intro he
 obtain ⟨x,hx⟩:=exists_ne (0:V)
 apply hx
 apply a.injective
 have hh:=congrArg (fun f:V →L[K] V=>f x) he
 exact hh.trans a.map_zero.symm
variable (t:K) (ht:1<‖t‖)
include ht
lemma zFu {U:Type*} [NormedAddCommGroup U] [NormedSpace K U]
  (x:U) (hx:x≠0):∃ c:K,c≠0∧1/‖t‖≤‖c•x‖ ∧ ‖c•x‖≤1:=by
 obtain ⟨c,hc,hlt,hle,_⟩:=rescale_to_shell ht zero_lt_one hx
 exact ⟨c,hc,hle,hlt.le⟩
noncomputable def jR {U:Type*} [NormedAddCommGroup U] [NormedSpace K U]
  (x:U) (hx:x≠0):K:=Classical.choose (zFu t ht x hx)
lemma uG {U:Type*} [NormedAddCommGroup U] [NormedSpace K U]
  (x:U) (hx:x≠0):jR t ht x hx≠0 ∧
   1/‖t‖≤‖jR t ht x hx•x‖ ∧ ‖jR t ht x hx•x‖≤1:=
 Classical.choose_spec (zFu t ht x hx)
variable [Nontrivial V]
def normalized (a:V ≃L[K] V):V →L[K] V:=
 jR t ht a.toContinuousLinearMap (yW a)•a.toContinuousLinearMap
def shell (U:Type*) [NormedAddCommGroup U]:Set U:={x | 1/‖t‖≤‖x‖ ∧ ‖x‖≤1}
omit ht in
lemma zDa {U:Type*} [NormedAddCommGroup U] [ProperSpace U]:IsCompact (shell t U):=by
 have he:shell t U=closedBall (0:U) 1 ∩ {x | 1/‖t‖≤‖x‖}:=by
  ext x
  simp only [shell,mem_ofPred_eq,mem_inter_iff,mem_closedBall,dist_zero_right,and_comm]
 rw [he]
 exact (isCompact_closedBall (0:U) 1).inter_right (isClosed_le continuous_const continuous_norm)
lemma zNe (a:V ≃L[K] V):normalized t ht a∈shell t (V →L[K] V):=
 (uG t ht _ (yW a)).2
variable [ProperSpace K] [FiniteDimensional K V]
variable {G:Type*} [Group G]
lemma zKa (ρ:G →* (V ≃L[K] V)) :
  IsCompact (closure (Set.range (fun g=>normalized t ht (ρ g)))):=by
 let:ProperSpace (V →L[K] V):=FiniteDimensional.proper K _
 apply (zDa t).of_isClosed_subset isClosed_closure
 apply closure_minimal _ (zDa t).isClosed
 rintro A ⟨g,rfl⟩
 exact zNe t ht _
lemma zHf (ρ:G →* (V ≃L[K] V))
  (μ:Measure (Space K V)) [IsProbabilityMeasure μ]
  (hn:∀ W:Submodule K V,W≠⊤ → μ (wG W)=0)
  (hμ:∀ g,Measure.map (action (ρ g)) μ=μ)
  (A:V →L[K] V) (hA:A∈closure (Set.range (fun g=>normalized t ht (ρ g)))) :
  Injective A:=by
 let:ProperSpace (V →L[K] V):=FiniteDimensional.proper K _
 obtain ⟨B,hB,hlim⟩:=mem_closure_iff_seq_limit.mp hA
 choose g hg using hB
 have hnorm:A∈shell t (V →L[K] V):=by
  apply closure_minimal _ (zDa t).isClosed hA
  rintro B ⟨g,rfl⟩
  exact zNe t ht _
 have hne:A≠0:=by
  intro he
  have hp:0<1/‖t‖:=div_pos zero_lt_one (lt_trans zero_lt_one ht)
  have hh:=hnorm.1
  rw [he,norm_zero]at hh
  exact hp.not_ge hh
 apply zBd μ hn (fun n=>ρ (g n))
  (fun n=>jR t ht _ (yW (ρ (g n))))
  (fun n=>(uG t ht _ (yW _)).1) A hne _ (fun n=>hμ _)
 change Tendsto (fun n=>normalized t ht (ρ (g n))) atTop (𝓝 A)
 convert hlim using 1
 funext n
 exact hg n
lemma qU
  (ρ:G →* (V ≃L[K] V)) (μ:Measure (Space K V)) [IsProbabilityMeasure μ]
  (hn:∀ W:Submodule K V,W≠⊤ → μ (wG W)=0)
  (hμ:∀ g,Measure.map (action (ρ g)) μ=μ) :
  ∃ δ:ℝ,0<δ∧∀ g:G,∀ x:V,
   δ*‖(ρ g).toContinuousLinearMap‖*‖x‖≤‖ρ g x‖:=by
 let:ProperSpace V:=FiniteDimensional.proper K V
 let:ProperSpace (V →L[K] V):=FiniteDimensional.proper K _
 let C:=closure (Set.range (fun g=>normalized t ht (ρ g)))
 have hC:IsCompact C:=zKa t ht ρ
 obtain ⟨v,hv⟩:=exists_ne (0:V)
 have hne:(C×ˢshell t V).Nonempty:=
  ⟨(normalized t ht (ρ 1),jR t ht v hv•v),subset_closure ⟨1,rfl⟩,
   (uG t ht v hv).2⟩
 have hcont:Continuous (fun z:(V →L[K] V)×V=>‖z.1 z.2‖):=
  (continuous_fst.clm_apply continuous_snd).norm
 obtain ⟨z,hz,hmin⟩:=(hC.prod (zDa t)).exists_isMinOn hne hcont.continuousOn
 have hzinj:Injective z.1:=zHf t ht ρ μ hn hμ z.1 hz.1
 have hz2:z.2≠0:=by
  intro he
  have hh:=hz.2.1
  rw [he,norm_zero]at hh
  exact (div_pos zero_lt_one (lt_trans zero_lt_one ht)).not_ge hh
 have hδ:0<‖z.1 z.2‖:=norm_pos_iff.mpr
  (fun he=>hz2 (hzinj (he.trans z.1.map_zero.symm)))
 refine ⟨‖z.1 z.2‖,hδ,?_⟩
 intro g x
 by_cases hx:x=0
 ·simp [hx]
 let b:=jR t ht _ (yW (ρ g))
 let c:=jR t ht x hx
 have hb:=(uG t ht _ (yW (ρ g))).2.2
 have hc:=(uG t ht x hx).2.2
 have hsmall:=hmin (a:=(normalized t ht (ρ g),c•x))
  ⟨subset_closure ⟨g,rfl⟩,(uG t ht x hx).2⟩
 change ‖z.1 z.2‖≤‖(b•(ρ g).toContinuousLinearMap) (c•x)‖ at hsmall
 simp only [smul_apply,map_smul,norm_smul]at hsmall
 change ‖b•(ρ g).toContinuousLinearMap‖≤1 at hb
 change ‖c•x‖≤1 at hc
 rw [norm_smul]at hb hc
 have hp:=mul_le_mul hb hc (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
 have hh:=mul_le_mul_of_nonneg_right hsmall (mul_nonneg (norm_nonneg (ρ g).toContinuousLinearMap) (norm_nonneg x))
 calc
  _ = ‖z.1 z.2‖*(‖(ρ g).toContinuousLinearMap‖*‖x‖):=by ring
  _ ≤ _:=hh
  _=(‖b‖*‖(ρ g).toContinuousLinearMap‖*(‖c‖*‖x‖))*‖ρ g x‖:=by
   change ‖c‖*(‖b‖ * ‖ρ g x‖)*(‖(ρ g).toContinuousLinearMap‖*‖x‖)=_
   ring
  _ ≤ 1*‖ρ g x‖:=mul_le_mul_of_nonneg_right (by simpa only [one_mul] using hp) (norm_nonneg _)
  _=_:=one_mul _
omit ht in
lemma zBf [DecidableEq G]
  (ρ:G →* (V ≃L[K] V)) (S:Finset G)
  (h1:(1:G)∈S) (hgen:Subgroup.closure (S:Set G)=⊤)
  (d:ℕ) (hg:SparseGrowth.zH S d) :
  (∃ W:Submodule K V,W≠⊥∧W≠⊤ ∧
   (Set.range (fun g=>W.map (ρ g).toLinearEquiv.toLinearMap)).Finite) ∨
  (∃ δ:ℝ,0<δ∧∀ g:G,∀ x:V,
   δ*‖(ρ g).toContinuousLinearMap‖*‖x‖≤‖ρ g x‖):=by
 obtain ⟨t,ht⟩:=NormedField.exists_one_lt_norm K
 obtain ⟨μ,hprob,hμ⟩:=zKg ρ S h1 hgen d hg
 let:IsProbabilityMeasure μ:=hprob
 by_cases hn:∀ W:Submodule K V,W≠⊤ → μ (wG W)=0
 ·exact Or.inr (qU t ht ρ μ hn hμ)
 ·push Not at hn
  exact Or.inl (zBa ρ μ hμ hn)
end CriticalPercolation.LocalProjective
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
def zKt (ρ:G →* (V ≃ₗ[K] V)):Prop:=
 Submodule.span K (Set.range (fun g=>(ρ g).toLinearMap))=⊤
def xJ (ρ:G →* (V ≃ₗ[K] V)):Prop:=
 ∀ H:Subgroup G,H.FiniteIndex → zKt (ρ.comp H.subtype)
lemma zBy (ρ:G →* (V ≃ₗ[K] V)) (hfull:zKt ρ)
  (W:Submodule K V) (hinv:∀ g,W.map (ρ g).toLinearMap=W):W=⊥ ∨ W=⊤:=by
 by_cases hW:W=⊥
 ·exact Or.inl hW
 right
 obtain ⟨w,hw,hw0⟩:=Submodule.exists_mem_ne_zero_of_ne_bot hW
 obtain ⟨φ,hφ⟩:=Projective.exists_dual_eq_one K hw0
 apply top_unique
 intro y _
 let T:=φ.smulRight y
 have hT:T∈Submodule.span K (Set.range (fun g=>(ρ g).toLinearMap)):=hfull ▸ Submodule.mem_top
 have hm:∀ A∈Submodule.span K (Set.range (fun g=>(ρ g).toLinearMap)),A w∈W:=by
  intro A hA
  induction hA using Submodule.span_induction with
  | mem A hA=>
   obtain ⟨g,rfl⟩:=hA
   rw [←hinv g]
   exact Submodule.mem_map.mpr ⟨w,hw,rfl⟩
  | zero=>exact W.zero_mem
  | add A B hA hB ihA ihB=>exact W.add_mem ihA ihB
  | smul c A hA ihA=>exact W.smul_mem c ihA
 simpa only [T,LinearMap.smulRight_apply,hφ,one_smul] using hm T hT
lemma qC (ρ:G →* (V ≃ₗ[K] V))
  (hρ:xJ ρ) (W:Submodule K V) (hW0:W≠⊥) (hW1:W≠⊤) :
  ¬(Set.range (fun g=>W.map (ρ g).toLinearMap)).Finite:=by
 intro hf
 obtain ⟨H,hHi,hH⟩:=zEc ρ W hf
 exact (zBy (ρ.comp H.subtype) (hρ H hHi) W hH).elim hW0 hW1
end CriticalPercolation.LinearGrowth
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type*} [NontriviallyNormedField K] [NormedAddCommGroup V]
variable [NormedSpace K V] [ProperSpace K] [FiniteDimensional K V] [Group G]
def vH (ρ:G →* (V ≃ₗ[K] V)):G →* (V ≃L[K] V) where
 toFun g:=(ρ g).toContinuousLinearEquiv
 map_one':=by ext x; change ρ 1 x=x; rw [map_one]; rfl
 map_mul' g h:=by ext x; change ρ (g*h) x=ρ g (ρ h x); rw [map_mul]; rfl
lemma jE [Nontrivial V] [DecidableEq G]
  (ρ:G →* (V ≃ₗ[K] V)) (hρ:xJ ρ)
  (S:Finset G) (h1:(1:G)∈S) (hgen:Subgroup.closure (S:Set G)=⊤)
  (d:ℕ) (hg:SparseGrowth.zH S d) :
  ∃ δ:ℝ,0<δ∧∀ g:G,∀ x:V,
   δ*‖(vH ρ g).toContinuousLinearMap‖*‖x‖≤‖ρ g x‖:=by
 rcases LocalProjective.zBf (vH ρ)
  S h1 hgen d hg with horb | hb
 ·obtain ⟨W,hW0,hW1,hW⟩:=horb
  exact False.elim (qC ρ hρ W hW0 hW1 hW)
 ·exact hb
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K L T G n:Type*} [Field K] [Field L] [Field T] [Group G]
variable [Fintype n] [DecidableEq n]
def wA (ρ:G →* GL n K):G →* ((n → K) ≃ₗ[K] (n → K)):=
 (LinearMap.GeneralLinearGroup.generalLinearEquiv K (n → K)).toMonoidHom.comp
  (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)
@[simp] lemma zAj (ρ:G →* GL n K) (g:G) (v:n → K) :
  wA ρ g v=(ρ g).val.mulVec v:=rfl
def zPe:Matrix n n K ≃ₗ[K] (n × n → K) where
 toFun M p:=M p.1 p.2
 invFun f i j:=f (i,j)
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def xY (ρ:G →* GL n K):Prop:=
 Submodule.span K (Set.range (fun g (p:n×n)=>ρ g p.1 p.2))=⊤
def yA (ρ:G →* GL n K):Prop:=
 ∀ H:Subgroup G,H.FiniteIndex → xY (ρ.comp H.subtype)
lemma zNb {K V W J:Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (e:V ≃ₗ[K] W) (v:J → V)
  (hv:Submodule.span K (Set.range v)=⊤) :
  Submodule.span K (Set.range (fun j=>e (v j)))=⊤:=by
 rw [show Set.range (fun j=>e (v j))=e '' Set.range v from (Set.range_comp _ _)]
 change Submodule.span K (e.toLinearMap '' Set.range v)=⊤
 rw [←Submodule.map_span e.toLinearMap,hv,Submodule.map_top]
 exact e.range
lemma xY.zUk (ρ:G →* GL n K) (hρ:xY ρ) :
  zKt (wA ρ):=by
 let e:=(zPe (K:=K) (n:=n)).symm.trans Matrix.toLin'
 exact zNb e (fun g (p:n×n)=>ρ g p.1 p.2) hρ
lemma yA.zNj (ρ:G →* GL n K) (hρ:yA ρ) :
  xJ (wA ρ):=by
 intro H hH
 exact xY.zUk (ρ.comp H.subtype) (hρ H hH)
lemma xY.transfer (f:K →+* T) (e:L →+* T)
  (ρ:G →* GL n K) (τ:G →* GL n L)
  (hm:∀ g i j,f (ρ g i j)=e (τ g i j)) (hρ:xY ρ):xY τ:=
 zRh f e (fun g (p:n×n)=>ρ g p.1 p.2)
  (fun g (p:n×n)=>τ g p.1 p.2) (fun g p=>hm g p.1 p.2) hρ
lemma yA.transfer (f:K →+* T) (e:L →+* T)
  (ρ:G →* GL n K) (τ:G →* GL n L)
  (hm:∀ g i j,f (ρ g i j)=e (τ g i j)) (hρ:yA ρ) :
  yA τ:=by
 intro H hH
 exact xY.transfer f e (ρ.comp H.subtype) (τ.comp H.subtype)
  (fun g i j=>hm g i j) (hρ H hH)
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Cardinal
open scoped Classical
namespace CriticalPercolation.Arithmetic
lemma zAk {k K F:Type} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Countable k] [Countable K] [IsAlgClosed F] [Uncountable F] :
  Nonempty (K →ₐ[k] F):=by
 obtain ⟨S,hS⟩:=exists_isTranscendenceBasis k K
 obtain ⟨T,hT⟩:=exists_isTranscendenceBasis k F
 have hcard:#F=#T:=IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
  _ hT mk_le_aleph0 aleph0_lt_mk
 have hle:#S≤#T:=by
  rw [←hcard]
  exact mk_le_aleph0.trans aleph0_lt_mk.le
 obtain ⟨e⟩:=(Cardinal.le_def S T).mp hle
 let y:S → F:=fun s=>(e s: F)
 have hy:AlgebraicIndependent k y:=hT.1.comp e e.injective
 let A:=IntermediateField.adjoin k (Set.range (Subtype.val:S → K))
 let φ:A →ₐ[k] F:=(IsFractionRing.liftAlgHom
  (algebraicIndependent_iff_injective_aeval.mp hy)).comp hS.1.reprField
 let:Algebra A F:=φ.toRingHom.toAlgebra
 let:IsScalarTower k A F:=IsScalarTower.of_algebraMap_eq (fun x=>(φ.commutes x).symm)
 let:Algebra.IsAlgebraic A K:=hS.isAlgebraic_field
 exact ⟨(IsAlgClosed.lift (R:=A) (S:=K) (M:=F)).restrictScalars k⟩
lemma vS {k K F:Type} [Field k] [Field K] [Field F]
  [Algebra k K] [Countable k] [Countable K] [IsAlgClosed F] [Uncountable F]
  (f:k →+* F):∃ g:K →+* F,g.comp (algebraMap k K)=f:=by
 let:Algebra k F:=f.toAlgebra
 obtain ⟨g⟩:=zAk (k:=k) (K:=K) (F:=F)
 exact ⟨g.toRingHom,g.comp_algebraMap⟩
lemma yP (F:Type*) [NontriviallyNormedField F] [CompleteSpace F] :
  Uncountable F:=by
 obtain ⟨f,_,_,hf⟩:=(PerfectSpace.univ_perfect (α:=F)).exists_nat_bool_injection Set.univ_nonempty
 let:Uncountable (ℕ → Bool):=Cardinal.aleph0_lt_mk_iff.mp (by
  simpa only [Cardinal.mk_arrow,Cardinal.mk_bool,Cardinal.mk_nat,Cardinal.lift_id,Cardinal.two_power_aleph0]
   using Cardinal.aleph0_lt_continuum)
 exact hf.uncountable
end CriticalPercolation.Arithmetic
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Cardinal
open scoped Classical
namespace CriticalPercolation.Arithmetic
lemma qM:∃ z:ℂ,Transcendental ℚ z∧1<‖z‖:=by
 have hex:∃ y:ℝ,Transcendental ℚ y:=by
  by_contra hn
  push Not at hn
  let:Algebra.IsAlgebraic ℚ ℝ:=⟨fun x=>Classical.not_not.mp (hn x)⟩
  have hh:=Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ
  have hq:#(ℚ)≤ℵ₀:=mk_le_aleph0
  rw [max_eq_right hq]at hh
  exact (aleph0_lt_mk (α:=ℝ)).not_ge hh
 obtain ⟨y,hy⟩:=hex
 obtain ⟨n,hn⟩:=exists_nat_gt (‖y‖+2)
 have hpos:1<y+(n:ℝ):=by
  have hab:-‖y‖≤y:=by simpa only [Real.norm_eq_abs] using neg_abs_le y
  linarith
 have ht:Transcendental ℚ (y+(n:ℝ)):=by
  intro halg
  exact hy (by simpa only [add_sub_cancel_right] using halg.sub (isAlgebraic_natCast (R:=ℚ) n))
 refine ⟨(y+(n:ℝ):ℝ),?_,?_⟩
 ·exact (transcendental_algebraMap_iff (R:=ℚ) (S:=ℝ) (A:=ℂ) (algebraMap ℝ ℂ).injective).mpr ht
 ·simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_trans zero_lt_one hpos)] using hpos
lemma zAh {k K F:Type} [Field k] [Field K] [Field F]
  [Algebra k K] [Algebra k F] [Countable k] [Countable K] [IsAlgClosed F] [Uncountable F]
  (x:K) (hx:Transcendental k x) (y:F) (hy:Transcendental k y) :
  ∃ f:K →+* F,f x=y:=by
 let v:Unit → K:=fun _=>x
 let w:Unit → F:=fun _=>y
 have hv:AlgebraicIndependent k v:=algebraicIndependent_unique_type_iff.mpr hx
 have hw:AlgebraicIndependent k w:=algebraicIndependent_unique_type_iff.mpr hy
 let A:=IntermediateField.adjoin k (Set.range v)
 let φ:A →+* F:=(IsFractionRing.lift
  (algebraicIndependent_iff_injective_aeval.mp hw)).comp hv.reprField.toRingHom
 let a:A:=⟨x,IntermediateField.subset_adjoin k (Set.range v) ⟨(),rfl⟩⟩
 have hφ:φ a=y:=by
  let q:FractionRing (MvPolynomial Unit k):=algebraMap (MvPolynomial Unit k) _ (MvPolynomial.X ())
  have ha:hv.aevalEquivField q=a:=by
   apply Subtype.ext
   rw [hv.aevalEquivField_algebraMap_apply_coe]
   simp only [MvPolynomial.aeval_X]
   rfl
  rw [←ha]
  change IsFractionRing.lift (algebraicIndependent_iff_injective_aeval.mp hw)
   (hv.aevalEquivField.symm (hv.aevalEquivField q))=y
  rw [hv.aevalEquivField.symm_apply_apply]
  simp only [q,IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X w ()
 obtain ⟨f,hf⟩:=vS (k:=A) (K:=K) φ
 refine ⟨f,?_⟩
 exact (RingHom.congr_fun hf a).trans hφ
lemma zBh {K:Type} [Field K] [CharZero K] [Countable K]
  (x:K) (hx:Transcendental ℚ x):∃ f:K →+* ℂ,1<‖f x‖:=by
 let:Uncountable ℂ:=yP ℂ
 obtain ⟨y,hy,hyNorm⟩:=qM
 obtain ⟨f,hf⟩:=zAh x hx y hy
 exact ⟨f,hf ▸ hyNorm⟩
end CriticalPercolation.Arithmetic
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Cardinal Polynomial
open scoped Classical
namespace CriticalPercolation.Arithmetic
lemma zGg (q:ℚ) (hq:q.den≠1) :
  ∃ p:ℕ,p.Prime∧1<padicNorm p q:=by
 obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd hq
 let:Fact p.Prime:=⟨hp⟩
 have hpn:¬p∣q.num.natAbs:=by
  intro hd
  have hh:=Nat.dvd_gcd hd hpd
  rw [q.reduced]at hh
  exact hp.not_dvd_one hh
 have hnum:padicNorm p (q.num:ℚ)=1:=
  (padicNorm.int_eq_one_iff _).mpr (by simpa only [Int.natCast_dvd] using hpn)
 have hden:padicNorm p (q.den:ℚ)<1:=(padicNorm.nat_lt_one_iff _).mpr hpd
 have hpos:0<padicNorm p (q.den:ℚ):=lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm
  (padicNorm.nonzero (by exact_mod_cast q.den_nz)))
 refine ⟨p,hp,?_⟩
 conv_rhs=>rw [←Rat.num_div_den q]
 rw [padicNorm.div,hnum]
 exact (one_lt_div hpos).mpr (by simpa only [one_mul] using hden)
lemma zBi (q:ℚ)
  (h:∀ p:ℕ,p.Prime → padicNorm p q≤1):∃ z:ℤ,(z:ℚ)=q:=by
 have hd:q.den=1:=by
  by_contra hn
  obtain ⟨p,hp,hpq⟩:=zGg q hn
  exact hpq.not_ge (h p hp)
 exact ⟨q.num,by simpa only [hd,Nat.cast_one,div_one] using (Rat.num_div_den q)⟩
lemma zHv {F:Type*} [NormedField F]
  (hna:IsNonarchimedean (norm:F → ℝ)) (P:F[X]) (hm:P.Monic) (hs:P.Splits)
  (hr:∀ z∈P.roots,‖z‖≤1) (i:ℕ):‖P.coeff i‖≤1:=by
 let R:Subring F:={
  carrier:={z | ‖z‖≤1}
  zero_mem':=by simp
  one_mem':=by simp
  add_mem':=fun hx hy=>(hna _ _).trans (max_le hx hy)
  mul_mem':=fun hx hy=>by
   change ‖_*_‖≤1
   rw [norm_mul]
   exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  neg_mem':=fun hx=>by simpa only [Set.mem_ofPred_eq,norm_neg] using hx }
 have hP:=hs.mem_lift_of_roots_mem_range hm R.subtype (fun z hz=>⟨⟨z,hr z hz⟩,rfl⟩)
 obtain ⟨Q,hQ⟩:=hP
 change Q.map R.subtype=P at hQ
 rw [←hQ,coeff_map]
 exact (Q.coeff i).property
lemma zDj {A:Type} [Field A] [NumberField A] (x:A)
  (h:∀ (p:ℕ) (_:Fact p.Prime) (f:A →+* AlgebraicClosure (Padic p)),
   spectralNorm (Padic p) (AlgebraicClosure (Padic p)) (f x)≤1):IsIntegral ℤ x:=by
 have hcoeff:∀ i,∃ z:ℤ,(z:ℚ)=(minpoly ℚ x).coeff i:=by
  intro i
  apply zBi
  intro p hp
  let:Fact p.Prime:=⟨hp⟩
  let F:=AlgebraicClosure (Padic p)
  let:NontriviallyNormedField F:=spectralNorm.nontriviallyNormedField (Padic p) F
  let:NormedAlgebra (Padic p) F:=spectralNorm.normedAlgebra (Padic p) F
  have hh:‖((minpoly ℚ x).map (algebraMap ℚ F)).coeff i‖≤1:=by
   apply zHv (isNonarchimedean_spectralNorm (K:=Padic p) (L:=F))
    _ ((minpoly.monic (Algebra.IsSeparable.isIntegral ℚ x)).map _) (IsAlgClosed.splits _)
   intro z hz
   have hroot:z∈(minpoly ℚ x).rootSet F:=by
    exact Multiset.mem_toFinset.mpr hz
   obtain ⟨f,hf⟩:=(NumberField.Embeddings.range_eval_eq_rootSet_minpoly A F x).symm.subset hroot
   rw [←hf]
   exact h p inferInstance f
  have he:‖algebraMap ℚ F ((minpoly ℚ x).coeff i)‖ =
    (padicNorm p ((minpoly ℚ x).coeff i):ℝ):=by
   rw [IsScalarTower.algebraMap_apply ℚ (Padic p) F,norm_algebraMap']
   exact Padic.eq_padicNorm _
  rw [coeff_map,he]at hh
  exact_mod_cast hh
 have hl:minpoly ℚ x∈Polynomial.lifts (Int.castRingHom ℚ):=by
  apply (Polynomial.lifts_iff_coeff_lifts _).mpr
  intro i
  exact hcoeff i
 obtain ⟨P,hP⟩:=hl
 change P.map (Int.castRingHom ℚ)=minpoly ℚ x at hP
 refine ⟨P,?_,?_⟩
 ·apply Polynomial.monic_of_injective (f:=Int.castRingHom ℚ) (Int.cast_injective (α:=ℚ))
  simpa only [hP] using minpoly.monic (Algebra.IsSeparable.isIntegral ℚ x)
 ·change Polynomial.aeval x P=0
  rw [←Polynomial.aeval_map_algebraMap ℚ]
  change Polynomial.aeval x (P.map (Int.castRingHom ℚ))=0
  rw [hP]
  exact minpoly.aeval ℚ x
end CriticalPercolation.Arithmetic
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Cardinal Polynomial
open scoped Classical
namespace CriticalPercolation.Arithmetic
lemma kW {K:Type} [Field K] [CharZero K]
  [Countable K] (x:K) (h:∀ f:K →+* ℂ,‖f x‖≤1):IsAlgebraic ℚ x:=by
 by_contra hn
 obtain ⟨f,hf⟩:=zBh x hn
 exact hf.not_ge (h f)
lemma zJp (p:ℕ) [Fact p.Prime] :
  Uncountable (AlgebraicClosure (Padic p)):=by
 let:Uncountable (Padic p):=yP (Padic p)
 exact (algebraMap (Padic p) (AlgebraicClosure (Padic p))).injective.uncountable
lemma zHg {K:Type} [Field K] [CharZero K] [Countable K]
  (x:K) (hx:x≠0)
  (hc:∀ f:K →+* ℂ,‖f x‖≤1)
  (hp:∀ (p:ℕ) (_:Fact p.Prime) (f:K →+* AlgebraicClosure (Padic p)),
   spectralNorm (Padic p) (AlgebraicClosure (Padic p)) (f x)≤1) :
  ∃ n:ℕ,0<n∧x^n=1:=by
 have halg:IsAlgebraic ℚ x:=kW x hc
 let A:=IntermediateField.adjoin ℚ ({x}:Set K)
 let:FiniteDimensional ℚ A:=IntermediateField.adjoin.finiteDimensional halg.isIntegral
 let:NumberField A:=⟨⟩
 let a:A:=⟨x,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton x)⟩
 have hcA:∀ f:A →+* ℂ,‖f a‖≤1:=by
  intro f
  let:Uncountable ℂ:=yP ℂ
  obtain ⟨g,hg⟩:=vS (K:=K) f
  have he:g x=f a:=RingHom.congr_fun hg a
  exact he ▸ hc g
 have hi:IsIntegral ℤ a:=by
  apply zDj
  intro p hp' f
  let:Fact p.Prime:=hp'
  let:Uncountable (AlgebraicClosure (Padic p)):=zJp p
  obtain ⟨g,hg⟩:=vS (K:=K) f
  have he:g x=f a:=RingHom.congr_fun hg a
  exact he ▸ hp p hp' g
 obtain ⟨n,hn,he⟩:=NumberField.Embeddings.pow_eq_one_of_norm_le_one A ℂ
  (x:=a) (fun hz=>hx (congrArg Subtype.val hz)) hi hcA
 exact ⟨n,hn,congrArg Subtype.val he⟩
end CriticalPercolation.Arithmetic
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
lemma zDc {K A V:Type*} [Field K] [IsAlgClosed K]
  [Ring A] [Algebra K A] [AddCommGroup V] [Module K V] [Module A V]
  [IsScalarTower K A V] [IsSimpleModule A V] [FiniteDimensional K V] :
  Surjective (Module.toModuleEnd K (S:=A) V):=by
 let E:=Module.End A V
 have he:Surjective (algebraMap K E):=
  (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2
 let:Module.Finite E V:=Module.Finite.of_restrictScalars_finite K E V
 intro T
 let T':Module.End E V:={
  toFun:=T
  map_add':=T.map_add
  map_smul':=by
   intro e x
   obtain ⟨c,rfl⟩:=he e
   change T (c•x)=c•T x
   exact T.map_smul c x }
 obtain ⟨a,ha⟩:=Module.Finite.toModuleEnd_moduleEnd_surjective (R:=A) (M:=V) T'
 refine ⟨a,?_⟩
 ext x
 exact congrArg (fun f:Module.End E V=>f x) ha
lemma zHb {K V:Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (A:Subalgebra K (Module.End K V))
  [IsSimpleModule A V]:A=⊤:=by
 apply top_unique
 intro T _
 obtain ⟨a,ha⟩:=zDc (K:=K) (A:=A) (V:=V) T
 have he:(a:Module.End K V)=T:=by
  ext v
  exact congrArg (fun f:Module.End K V=>f v) ha
 exact he ▸ a.property
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped BigOperators
namespace CriticalPercolation.LinearGrowth
variable {R:Type*} [CommRing R]
lemma zMe {B:Type*} [Ring B] (b:B) (hb:b*b=0) (q:ℕ) :
  (1+b)^q=1+q•b:=by
 induction q with
 | zero=>simp
 | succ q ih=>
  rw [pow_succ,ih,add_mul,one_mul,smul_mul_assoc,mul_add,mul_one,hb,add_zero,
   add_nsmul,one_nsmul]
  abel
lemma zQe (I:Ideal R) [I.IsMaximal] (q:ℕ) (hq:(q:R)∉I) :
  ∃ r:R,1-r*(q:R)∈I:=by
 let:=Ideal.Quotient.field I
 have hqn:Ideal.Quotient.mk I (q:R)≠0:=by exact mt Ideal.Quotient.eq_zero_iff_mem.mp hq
 obtain ⟨r,hr⟩:=Ideal.Quotient.mk_surjective ((Ideal.Quotient.mk I (q:R))⁻¹)
 refine ⟨r,Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
 rw [map_sub,map_one,map_mul,hr,inv_mul_cancel₀ hqn,sub_self]
lemma zMp {n:Type*} [Fintype n] [DecidableEq n]
  (I:Ideal R) [I.IsMaximal] (A:Matrix n n R) (k q:ℕ)
  (hk:1≤k) (hq:(q:R)∉I) (hpow:A^q=1)
  (hA:∀ i j,(A-1) i j∈I^k):∀ i j,(A-1) i j∈I^(k+1):=by
 let J:=I^(k+1)
 let f:=(Ideal.Quotient.mk J).mapMatrix (m:=n)
 let B:=A-1
 have hsquare:f (B*B)=0:=by
  ext i j
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  change (∑ l,B i l*B l j)∈I^(k+1)
  apply Ideal.sum_mem
  intro l hl
  apply Ideal.pow_le_pow_right (show k+1≤k+k by omega)
  rw [pow_add]
  exact Ideal.mul_mem_mul (hA i l) (hA l j)
 have hsquare':f B*f B=0:=by simpa using hsquare
 have hsum:1+q•f B=1:=by
  rw [←zMe (f B) hsquare']
  have he:1+f B=f A:=by dsimp only [B]; rw [map_sub,map_one]; abel
  rw [he,←map_pow,hpow,map_one]
 have hz:q•f B=0:=add_left_cancel (hsum.trans (add_zero _).symm)
 have hqB (i j):(q:R)*B i j∈J:=by
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have he:=congrArg (fun M:Matrix n n (R ⧸ J)=>M i j) hz
  simpa [f,nsmul_eq_mul,map_mul] using he
 obtain ⟨r,hr⟩:=zQe I q hq
 intro i j
 have h1:=J.mul_mem_left r (hqB i j)
 have h2:(1-r*(q:R))*B i j∈J:=by
  change _∈I^(k+1)
  rw [pow_succ']
  exact Ideal.mul_mem_mul hr (hA i j)
 have h:=J.add_mem h1 h2
 convert h using 1; ring
lemma zDm {n:Type*} [Fintype n] [DecidableEq n]
  [IsDomain R] [IsNoetherianRing R] (I:Ideal R) [I.IsMaximal]
  (A:Matrix n n R) (q:ℕ) (hq:(q:R)∉I) (hpow:A^q=1)
  (hA:∀ i j,(A-1) i j∈I):A=1:=by
 have hall (k:ℕ):∀ i j,(A-1) i j∈I^k:=by
  induction k with
  | zero=>simp
  | succ k ih=>
   by_cases hk:k=0
   ·simpa [hk] using hA
   ·exact zMp I A k q (by omega) hq hpow ih
 have he (i j):(A-1) i j=0:=by
  have hm:(A-1) i j∈⨅ k:ℕ,I^k:=by simpa using (fun k=>hall k i j)
  rw [Ideal.iInf_pow_eq_bot_of_isDomain I (Ideal.IsMaximal.ne_top inferInstance)]at hm
  exact hm
 exact sub_eq_zero.mp (Matrix.ext he)
lemma zHd:IsJacobsonRing ℤ:=by
 apply isJacobsonRing_iff_prime_eq.mpr
 intro P hP
 by_cases hP0:P=⊥
 ·subst P
  apply le_antisymm _ Ideal.le_jacobson
  intro x hx
  obtain ⟨z,hz⟩:=Ideal.mem_jacobson_iff.mp hx (3*x)
  change z*(3*x)*x+z-1=0 at hz
  have hu:IsUnit (3*x*x+1):=⟨⟨3*x*x+1,z,by nlinarith [hz],by nlinarith [hz]⟩,rfl⟩
  rcases Int.isUnit_iff.mp hu with h|h <;> change x=0 <;> nlinarith [sq_nonneg x]
 ·let:P.IsPrime:=hP
  let:P.IsMaximal:=Ideal.IsPrime.isMaximal inferInstance hP0
  exact Ideal.jacobson_eq_self_of_isMaximal
lemma zEu (F:Type*) [Field F] [a:Algebra ℤ F] [Algebra.FiniteType ℤ F] :
  Finite F:=by
 cases Subsingleton.elim a (Ring.toIntAlgebra F)
 let:IsJacobsonRing ℤ:=zHd
 let:Module.Finite ℤ F:=finite_of_finite_type_of_isJacobsonRing ℤ F
 let J:Ideal ℤ:=Ideal.under ℤ (⊥:Ideal F)
 have hJ:J.IsMaximal:=Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (⊥:Ideal F)
 have hJ0:J≠⊥:=Ring.ne_bot_of_isMaximal_of_not_isField hJ Int.not_isField
 let:Finite (ℤ ⧸ J):=Ring.HasFiniteQuotients.finiteQuotient hJ0
 let:Module.Finite (ℤ ⧸ J) (F ⧸ (⊥:Ideal F)):=
  Module.Finite.of_restrictScalars_finite ℤ _ _
 let:Finite (F ⧸ (⊥:Ideal F)):=Module.finite_of_finite (ℤ ⧸ J)
 exact Finite.of_injective (Ideal.Quotient.mk (⊥:Ideal F)) (by
  intro x y h
  exact sub_eq_zero.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mp h))
lemma kA [Algebra.FiniteType ℤ R]
  (I:Ideal R) [I.IsMaximal]:Finite (R ⧸ I):=by
 let:=Ideal.Quotient.field I
 let:Algebra.FiniteType ℤ (R ⧸ I):=Algebra.FiniteType.quotient ℤ I
 exact zEu (R ⧸ I)
lemma zLk [IsDomain R] [IsJacobsonRing R] (x:R) (hx:x≠0) :
  ∃ I:Ideal R,I.IsMaximal∧x∉I:=by
 by_contra! h
 have hm:x∈(⊥:Ideal R).jacobson:=by
  rw [Ideal.jacobson,Submodule.mem_sInf]
  exact fun I hI=>h I hI.2
 rw [IsJacobsonRing.out inferInstance (Ideal.isRadical_bot)]at hm
 exact hx hm
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise BigOperators
namespace CriticalPercolation.LinearGrowth
variable {G R:Type*} [Group G] [CommRing R]
variable {n:Type*} [Fintype n] [DecidableEq n]
lemma vT [Group.FG G] (ρ:G →* GL n R) :
  ∃ D:Subalgebra ℤ R,Algebra.FiniteType ℤ D∧∀ g i j,ρ g i j∈D:=by
 obtain ⟨S,hS,hSf⟩:=Group.fg_iff.mp (inferInstance:Group.FG G)
 let T:=hSf.toFinset ∪ hSf.toFinset⁻¹
 let E:=T.biUnion (fun g=>Finset.univ.biUnion (fun i=>Finset.univ.image (fun j=>ρ g i j)))
 let D:=Algebra.adjoin ℤ (E:Set R)
 have hD:Algebra.FiniteType ℤ D:=(Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset E)
 have hgen (g:G) (hg:g∈T) (i j:n):ρ g i j∈D:=by
  apply Algebra.subset_adjoin
  exact Finset.mem_biUnion.mpr ⟨g,hg,Finset.mem_biUnion.mpr
   ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩⟩
 refine ⟨D,hD,?_⟩
 intro g
 have hg:g∈Subgroup.closure S:=by rw [hS]; trivial
 induction hg using Subgroup.closure_induction'' with
 | mem a ha=>exact hgen a (Finset.mem_union_left _ (hSf.mem_toFinset.mpr ha))
 | inv_mem a ha=>
  apply hgen a⁻¹
  apply Finset.mem_union_right
  simpa using hSf.mem_toFinset.mpr ha
 | one=>
  intro i j
  rw [map_one]
  by_cases h:i=j <;> simp [h,D.zero_mem,D.one_mem]
 | mul a b ha hb iha ihb=>
  intro i j
  rw [map_mul]
  change (∑ l,ρ a i l*ρ b l j)∈D
  exact D.sum_mem (fun l _=>D.mul_mem (iha i l) (ihb l j))
variable (ρ:G →* GL n R) (D:Subalgebra ℤ R) (hD:∀ g i j,ρ g i j∈D)
def jL (g:G):Matrix n n D:=fun i j=>⟨ρ g i j,hD g i j⟩
@[simp] lemma zUq (g:G) :
  (D.val.toRingHom.mapMatrix) (jL ρ D hD g)=(ρ g).val:=rfl
lemma zGd:jL ρ D hD 1=1:=by
 apply Matrix.map_injective (f:=D.val) Subtype.val_injective
 change D.val.toRingHom.mapMatrix (jL ρ D hD 1)=D.val.toRingHom.mapMatrix 1
 rw [map_one]
 change (ρ 1).val=1
 rw [map_one]
 rfl
lemma zGj (g h:G):jL ρ D hD (g*h)=jL ρ D hD g*jL ρ D hD h:=by
 apply Matrix.map_injective (f:=D.val) Subtype.val_injective
 change D.val.toRingHom.mapMatrix (jL ρ D hD (g*h))=D.val.toRingHom.mapMatrix _
 rw [map_mul]
 change (ρ (g*h)).val=(ρ g).val*(ρ h).val
 rw [map_mul]
 rfl
def kN:G →* GL n D where
 toFun g:=⟨jL ρ D hD g,jL ρ D hD g⁻¹,
  by rw [←zGj,mul_inv_cancel,zGd],
  by rw [←zGj,inv_mul_cancel,zGd]⟩
 map_one':=Units.ext (zGd ρ D hD)
 map_mul' g h:=Units.ext (zGj ρ D hD g h)
@[simp] lemma zPg (g:G) :
  Matrix.GeneralLinearGroup.map D.val.toRingHom (kN ρ D hD g)=ρ g:=by
 apply Units.ext
 rfl
lemma zAw (hρ:Injective ρ):Injective (kN ρ D hD):=by
 intro x y he
 apply hρ
 apply Units.ext
 ext i j
 exact congrArg (fun M:GL n D=>((M i j:D):R)) he
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Module Function
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type*} [Field K] [AddCommGroup V] [Module K V] [Group G]
def yZ (ρ:G →* (V ≃ₗ[K] V)) (W:Submodule K V)
  (hW:∀ g,W.map (ρ g).toLinearMap=W):G →* (W ≃ₗ[K] W) where
 toFun g:=(ρ g).ofSubmodules W W (hW g)
 map_one':=by ext x; simp
 map_mul' g h:=by ext x; simp
def yV (ρ:G →* (V ≃ₗ[K] V)) (W:Submodule K V)
  (hW:∀ g,W.map (ρ g).toLinearMap=W):G →* ((V ⧸ W) ≃ₗ[K] (V ⧸ W)) where
 toFun g:=Submodule.Quotient.equiv W W (ρ g) (hW g)
 map_one':=by
  ext x
  induction x using Submodule.Quotient.induction_on
  simp
 map_mul' g h:=by
  ext x
  induction x using Submodule.Quotient.induction_on
  simp
@[simp] lemma zRz (ρ:G →* (V ≃ₗ[K] V)) (W:Submodule K V)
  (hW:∀ g,W.map (ρ g).toLinearMap=W) (g:G) (w:W) :
  (yZ ρ W hW g w:V)=ρ g w:=rfl
@[simp] lemma zSb (ρ:G →* (V ≃ₗ[K] V)) (W:Submodule K V)
  (hW:∀ g,W.map (ρ g).toLinearMap=W) (g:G) (v:V) :
  yV ρ W hW g (Submodule.Quotient.mk v)=Submodule.Quotient.mk (ρ g v):=rfl
lemma zAc (W:Submodule K V) (e f:V ≃ₗ[K] V)
  (heW:∀ w∈W,e w=w) (hfW:∀ w∈W,f w=w)
  (heQ:∀ v,e v-v∈W) (hfQ:∀ v,f v-v∈W):e*f=f*e:=by
 ext v
 have he:=heW (f v-v) (hfQ v)
 have hf:=hfW (e v-v) (heQ v)
 rw [map_sub]at he hf
 change e (f v)=f (e v)
 have h1:e (f v)=f v-v+e v:=(sub_eq_iff_eq_add).mp he
 have h2:f (e v)=e v-v+f v:=(sub_eq_iff_eq_add).mp hf
 rw [h1,h2]
 abel
lemma zFc (ρ:G →* (V ≃ₗ[K] V)) (hρ:Injective ρ)
  (W:Submodule K V) (hW:∀ g,W.map (ρ g).toLinearMap=W)
  [Group.IsSolvable (yZ ρ W hW).range]
  [Group.IsSolvable (yV ρ W hW).range]:Group.IsSolvable G:=by
 let σ:=yZ ρ W hW
 let τ:=yV ρ W hW
 let ψ:=σ.rangeRestrict.prod τ.rangeRestrict
 have hker:Group.IsSolvable ψ.ker:=by
  apply Group.isSolvable_of_comm
  intro x y
  apply Subtype.ext
  apply hρ
  change ρ (x.val*y.val)=ρ (y.val*x.val)
  rw [map_mul,map_mul]
  have hs (g:ψ.ker):σ g.val=1:=by
   have he:=congrArg (fun z:σ.range × τ.range=>(z.1:W ≃ₗ[K] W)) g.property
   exact he
  have ht (g:ψ.ker):τ g.val=1:=by
   have he:=congrArg (fun z:σ.range × τ.range=>(z.2:(V ⧸ W) ≃ₗ[K] (V ⧸ W))) g.property
   exact he
  have hsub (g:ψ.ker) (w:V) (hw:w∈W):ρ g.val w=w:=
   congrArg (fun e:W ≃ₗ[K] W=>(e ⟨w,hw⟩:V)) (hs g)
  have hquot (g:ψ.ker) (v:V):ρ g.val v-v∈W:=by
   apply (Submodule.Quotient.eq W).mp
   exact congrArg (fun e:(V ⧸ W) ≃ₗ[K] (V ⧸ W)=>e (Submodule.Quotient.mk v)) (ht g)
  exact zAc W (ρ x.val) (ρ y.val)
   (hsub x) (hsub y) (hquot x) (hquot y)
 let:=hker
 exact Group.isSolvable_of_ker_le_range ψ.ker.subtype ψ (by simp)
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Nontrivial V] [Group G]
lemma zCc (ρ:G →* (V ≃ₗ[K] V)) (hρ:¬zKt ρ) :
  ∃ W:Submodule K V,W≠⊥∧W≠⊤∧∀ g,W.map (ρ g).toLinearMap=W:=by
 let σ:G →* End K V:=LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ
 let A:=Algebra.adjoin K ((MonoidHom.mrange σ):Set (End K V))
 have hAspan:A.toSubmodule=Submodule.span K (Set.range (fun g=>(ρ g).toLinearMap)):=by
  rw [Algebra.adjoin_eq_span,Submonoid.closure_eq]
  rfl
 have hA:A≠⊤:=by
  intro he
  apply hρ
  change Submodule.span K (Set.range (fun g=>(ρ g).toLinearMap))=⊤
  rw [←hAspan,he]
  rfl
 have hns:¬IsSimpleModule A V:=by
  intro h
  exact hA (zHb A)
 have he:∃ P:Submodule A V,P≠⊥∧P≠⊤:=by
  by_contra hn
  push Not at hn
  have:IsSimpleOrder (Submodule A V):=IsSimpleOrder.of_forall_eq_top hn
  exact hns ⟨⟩
 obtain ⟨P,hP0,hP1⟩:=he
 let W:=P.restrictScalars K
 have hρmem (g:G):(ρ g).toLinearMap∈A:=
  Algebra.subset_adjoin (show σ g∈(MonoidHom.mrange σ) from ⟨g,rfl⟩)
 have hstable (g:G) {v:V} (hv:v∈W):ρ g v∈W:=
  P.smul_mem ⟨(ρ g).toLinearMap,hρmem g⟩ hv
 refine ⟨W,?_,?_,?_⟩
 ·intro hw
  apply hP0
  apply Submodule.restrictScalars_injective K A V
  simpa only [Submodule.restrictScalars_bot] using hw
 ·intro hw
  apply hP1
  apply Submodule.restrictScalars_injective K A V
  simpa only [Submodule.restrictScalars_top] using hw
 ·intro g
  ext v
  constructor
  ·rintro ⟨x,hx,rfl⟩
   exact hstable g hx
  ·intro hv
   refine ⟨ρ g⁻¹ v,hstable g⁻¹ hv,?_⟩
   simp only [map_inv,LinearEquiv.coe_coe,LinearEquiv.coe_inv,
    LinearEquiv.apply_symm_apply]
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Polynomial Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
lemma zHu {R:Type*} [CommMonoid R] (s:Multiset R) (a:R)
  (h:∀ b∈s,b∣a):s.prod∣a^s.card:=by
 induction s using Multiset.induction_on with
 | empty=>simp
 | cons b s ih=>
  simp only [Multiset.prod_cons,Multiset.card_cons,pow_succ']
  exact mul_dvd_mul (h b (Multiset.mem_cons_self _ _))
   (ih (fun c hc=>h c (Multiset.mem_cons_of_mem hc)))
lemma zCg {K R:Type*} [Field K] [Ring R] [Algebra K R]
  (a:R) (hp:(minpoly K a).Monic) (hs:(minpoly K a).Splits)
  (q:K[X]) (hq:∀ x∈(minpoly K a).roots,q.IsRoot x):IsNilpotent (aeval a q):=by
 have hd:minpoly K a ∣ q^(minpoly K a).roots.card:=by
  nth_rw 1 [hs.eq_prod_roots_of_monic hp]
  convert zHu ((minpoly K a).roots.map (fun x=>X-C x)) q ?_ using 1
  ·simp only [Multiset.card_map]
  ·intro b hb
   obtain ⟨x,hx,rfl⟩:=Multiset.mem_map.mp hb
   exact dvd_iff_isRoot.mpr (hq x hx)
 exact ⟨_,by rw [←map_pow]; exact minpoly.dvd_iff.mp hd⟩
lemma zFb {K V:Type*} [Field K] [IsAlgClosed K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  (A:End K V) (a:K) (ha:a≠0)
  (hr:∀ r,(minpoly K A).IsRoot r → ∃ m:ℕ,0 < m∧(r/a)^m=1) :
  ∃ m:ℕ,0 < m∧IsNilpotent (A^m-a^m•(1:End K V)):=by
 let s:=(minpoly K A).roots.toFinset
 have he (r:s):∃ m:ℕ,0 < m∧(r.val/a)^m=1:=
  hr r.val (isRoot_of_mem_roots (Multiset.mem_toFinset.mp r.property))
 choose m hm hm1 using he
 let N:=∏ r:s,m r
 have hN:0 < N:=Finset.prod_pos (fun r _=>hm r)
 have hpow (r:s):(r.val/a)^N=1:=by
  have hd:m r∣N:=Finset.dvd_prod_of_mem m (Finset.mem_univ r)
  obtain ⟨k,hk⟩:=hd
  rw [hk,pow_mul,hm1 r,one_pow]
 refine ⟨N,hN,?_⟩
 have hn:=zCg A (minpoly.monic (Algebra.IsIntegral.isIntegral A))
  (IsAlgClosed.splits (minpoly K A)) (X^N-C (a^N)) ?_
 ·simpa only [map_sub,map_pow,aeval_X,aeval_C,Algebra.algebraMap_eq_smul_one,_root_.smul_pow,one_pow] using hn
 ·intro r hr'
  have hrN:=hpow ⟨r,Multiset.mem_toFinset.mpr hr'⟩
  have hep:r^N=a^N:=by
   apply (div_eq_one_iff_eq (pow_ne_zero _ ha)).mp
   simpa only [div_pow] using hrN
  simp only [IsRoot,eval_sub,eval_pow,eval_X,eval_C,hep,sub_self]
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Function
namespace CriticalPercolation.LinearGrowth
variable {R:Type*} [NormedRing R] [NormedAlgebra ℝ R]
lemma zDb (x:R) (C:ℝ)
  (h:∀ n:ℕ,‖(n:ℝ)•x‖≤C):x=0:=by
 by_contra hx
 have hxpos:0<‖x‖:=norm_pos_iff.mpr hx
 obtain ⟨n,hn⟩:=exists_nat_gt (C/‖x‖)
 have hh:=h n
 rw [norm_smul,Real.norm_natCast]at hh
 exact ((div_lt_iff₀ hxpos).mp hn).not_ge hh
lemma zMh (a b c:R) (hab:a*b=b+c) (hac:a*c=c) :
  ∀ n:ℕ,a^n*b=b+(n:ℝ)•c:=by
 intro n
 induction n with
 | zero=>simp
 | succ n ih=>
  rw [pow_succ',mul_assoc,ih,mul_add,mul_smul_comm,hab,hac]
  simp only [Nat.cast_add,Nat.cast_one,add_smul,one_smul]
  abel
lemma zCq (a:R) (hni:IsNilpotent (a-1))
  (C:ℝ) (hb:∀ n:ℕ,‖a^n‖≤C):a=1:=by
 let N:=a-1
 have hdrop:∀ k:ℕ,N^k=0 → N=0:=by
  intro k
  induction k with
  | zero=>
   intro hz
   have ho:(1:R)=0:=by simpa only [pow_zero] using hz
   exact (mul_one N).symm.trans ((congrArg (N*·) ho).trans (mul_zero N))
  | succ k ih=>
   intro hz
   by_cases hk:k=0
   ·simpa only [hk,zero_add,pow_one] using hz
   have hp:1≤k:=Nat.one_le_iff_ne_zero.mpr hk
   let b:=N^(k-1)
   let c:=N^k
   have hab:a*b=b+c:=by
    have he:a=1+N:=by dsimp [N]; noncomm_ring
    rw [he,add_mul,one_mul]
    congr 1
    dsimp [b,c]
    rw [←pow_succ',Nat.sub_add_cancel hp]
   have hac:a*c=c:=by
    have he:a=1+N:=by dsimp [N]; noncomm_ring
    rw [he,add_mul,one_mul]
    have hn:N*c=0:=by simpa only [c,←pow_succ'] using hz
    rw [hn,add_zero]
   have he:c=0:=by
    apply zDb c ((C+1)*‖b‖)
    intro n
    have heq:(n:ℝ)•c=a^n*b-b:=by
     rw [zMh a b c hab hac n,add_sub_cancel_left]
    rw [heq]
    calc
     ‖a^n*b-b‖ ≤ ‖a^n*b‖+‖b‖:=norm_sub_le _ _
     _ ≤ C*‖b‖+‖b‖:=add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))) le_rfl
     _=(C+1)*‖b‖:=by ring
   exact ih he
 obtain ⟨k,hk⟩:=hni
 exact sub_eq_zero.mp (hdrop k hk)
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Function
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type*} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V] [Group G]
lemma zKq (T:V ≃L[K] V) {v:V} (hv:v≠0) {a:K}
  (he:T v=a•v):a≠0:=by
 intro ha
 apply hv
 apply T.injective
 simpa only [ha,zero_smul,map_zero] using he
lemma kM (ρ:G →* (V ≃L[K] V)) (g:G)
  {v:V} {a:K} (he:ρ g v=a•v) (n:ℕ):ρ (g^n) v=a^n•v:=by
 induction n with
 | zero=>rw [pow_zero,map_one,pow_zero,one_smul]; rfl
 | succ n ih=>
  rw [pow_succ,map_mul]
  change ρ (g^n) (ρ g v)=_
  rw [he,map_smul,ih,smul_smul]
  congr 1
  rw [pow_succ,mul_comm]
lemma zGn (ρ:G →* (V ≃L[K] V))
  (δ:ℝ) (hδ:0<δ)
  (hb:∀ g:G,∀ x:V,δ*‖(ρ g).toContinuousLinearMap‖*‖x‖≤‖ρ g x‖)
  (g:G) {v w:V} (hv:v≠0) (hw:w≠0) {a b:K}
  (ha:ρ g v=a•v) (hb':ρ g w=b•w):‖a/b‖≤1:=by
 have hb0:b≠0:=zKq _ hw hb'
 have hvp:0<‖v‖:=norm_pos_iff.mpr hv
 have hwp:0<‖w‖:=norm_pos_iff.mpr hw
 have hbp:0<‖b‖:=norm_pos_iff.mpr hb0
 have hpow (n:ℕ):‖a/b‖^n≤1/δ:=by
  have hu:=(ρ (g^n)).toContinuousLinearMap.le_opNorm v
  change ‖ρ (g^n) v‖≤‖(ρ (g^n)).toContinuousLinearMap‖*‖v‖ at hu
  rw [kM ρ g ha n,norm_smul,norm_pow]at hu
  have hu':‖a‖^n≤‖(ρ (g^n)).toContinuousLinearMap‖:=(mul_le_mul_iff_left₀ hvp).mp hu
  have hl:=hb (g^n) w
  rw [kM ρ g hb' n,norm_smul,norm_pow]at hl
  have hl':δ*‖(ρ (g^n)).toContinuousLinearMap‖≤‖b‖^n:=(mul_le_mul_iff_left₀ hwp).mp hl
  rw [norm_div,div_pow]
  apply (div_le_div_iff₀ (pow_pos hbp n) hδ).mpr
  nlinarith [mul_le_mul_of_nonneg_left hu' hδ.le]
 by_contra hn
 obtain ⟨n,hn'⟩:=pow_unbounded_of_one_lt (1/δ) (lt_of_not_ge hn)
 exact hn'.not_ge (hpow n)
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Module
namespace CriticalPercolation.LinearGrowth
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
def zMt:End ℂ V ≃ₐ[ℂ] (V →L[ℂ] V):=
 AlgEquiv.ofLinearEquiv LinearMap.toContinuousLinearMap rfl (fun _ _=>rfl)
omit [FiniteDimensional ℂ V] in
lemma zDe (T:V →L[ℂ] V)
  (δ:ℝ) (hδ:0<δ)
  (hb:∀ n:ℕ,∀ x:V,δ*‖T^n‖*‖x‖≤‖(T^n) x‖)
  {v:V} (hv:v≠0) {a:ℂ} (ha:a≠0) (he:T v=a•v)
  (m:ℕ) (hni:IsNilpotent (T^m-a^m•(1:V →L[ℂ] V))) :
  T^m=a^m•(1:V →L[ℂ] V):=by
 let U:=(a^m)⁻¹•T^m
 have hU:IsNilpotent (U-1):=by
  have hh:=hni.smul ((a^m)⁻¹)
  simpa only [U,smul_sub,smul_smul,inv_mul_cancel₀ (pow_ne_zero m ha),one_smul] using hh
 have hepow (n:ℕ):(T^n) v=a^n•v:=by
  induction n with
  | zero=>simp
  | succ n ih=>
   rw [pow_succ']
   change T ((T^n) v)=_
   rw [ih,map_smul,he,smul_smul,pow_succ]
 have hnorm (n:ℕ):δ*‖T^n‖≤‖a‖^n:=by
  have hh:=hb n v
  rw [hepow,norm_smul,norm_pow a n]at hh
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hv)).mp hh
 have hUb (n:ℕ):‖U^n‖≤1/δ:=by
  dsimp [U]
  rw [smul_pow,norm_smul,norm_pow ((a^m)⁻¹) n,norm_inv,norm_pow a m,inv_pow,←pow_mul,←pow_mul]
  have hh:=hnorm (m*n)
  have hpos:0<‖a‖^(m*n):=pow_pos (norm_pos_iff.mpr ha) _
  rw [inv_mul_eq_div]
  apply (div_le_div_iff₀ hpos hδ).mpr
  nlinarith
 have hU1:U=1:=zCq U hU (1/δ) hUb
 have hh:=congrArg (fun x:V →L[ℂ] V=>a^m•x) hU1
 simpa only [U,smul_smul,mul_inv_cancel₀ (pow_ne_zero m ha),one_smul] using hh
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {R:Type*} [CommRing R] {n:Type*} [Fintype n] [DecidableEq n]
lemma uW [IsDomain R] [IsNoetherianRing R]
  (I:Ideal R) [I.IsMaximal] (g:GL n R) (q:ℕ) (hq:(q:R)∉I)
  (hpow:g^q=1) (hmod:Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g=1) :
  g=1:=by
 apply Units.ext
 apply zDm I g.val q hq
 ·exact congrArg Units.val hpow
 ·intro i j
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have he:=congrArg (fun M:GL n (R ⧸ I)=>M i j) hmod
  rw [Matrix.GeneralLinearGroup.map_apply]at he
  have he1:(Ideal.Quotient.mk I) ((1:Matrix n n R) i j)=(1:Matrix n n (R ⧸ I)) i j:=by
   by_cases h:i=j <;> simp [Matrix.one_apply,h]
  change (Ideal.Quotient.mk I) (g.val i j-(1:Matrix n n R) i j)=0
  rw [map_sub,he1,he]
  simp
lemma zKj {G:Type*} [Group G]
  (h:∀ (g:G) (p:ℕ),p.Prime → g^p=1 → g=1)
  (g:G) (hg:IsOfFinOrder g):g=1:=by
 by_contra hne
 have ho:orderOf g≠1:=by simpa using hne
 obtain ⟨p,hp,hpd⟩:=Nat.exists_prime_and_dvd ho
 let y:=g^(orderOf g/p)
 have hyord:orderOf y=p:=orderOf_pow_orderOf_div hg.orderOf_pos.ne' hpd
 have hy:y^p=1:=hyord ▸ pow_orderOf_eq_one y
 have he:=h y p hp hy
 have he1:p=1:=by simpa [he] using hyord.symm
 exact hp.ne_one he1
theorem zCh [IsDomain R] [CharZero R]
  [Algebra.FiniteType ℤ R] :
  ∃ H:Subgroup (GL n R),H.Normal∧H.FiniteIndex ∧
   ∀ h:H,IsOfFinOrder h → h=1:=by
 let:IsJacobsonRing ℤ:=zHd
 let:IsJacobsonRing R:=isJacobsonRing_of_finiteType (A:=ℤ) (B:=R)
 let:IsNoetherianRing R:=Algebra.FiniteType.isNoetherianRing ℤ R
 obtain ⟨I,hI⟩:=Ideal.exists_maximal R
 let:I.IsMaximal:=hI
 let:=Ideal.Quotient.field I
 let:Finite (R ⧸ I):=kA I
 let p:=ringChar (R ⧸ I)
 have hp:p.Prime:=CharP.char_is_prime (R ⧸ I) p
 obtain ⟨J,hJ,hpJ⟩:=zLk (p:R) (Nat.cast_ne_zero.mpr hp.ne_zero)
 let:J.IsMaximal:=hJ
 let:Finite (R ⧸ J):=kA J
 let f:=(Matrix.GeneralLinearGroup.map (n:=n) (Ideal.Quotient.mk I)).prod
  (Matrix.GeneralLinearGroup.map (n:=n) (Ideal.Quotient.mk J))
 let H:=f.ker
 refine ⟨H,inferInstance,Subgroup.finiteIndex_ker f,?_⟩
 apply zKj
 intro g q hq hpow
 have hmods:=g.property
 change (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) g.val,
  Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk J) g.val)=(1,1) at hmods
 apply Subtype.ext
 change g.val=1
 have hpow':g.val^q=1:=congrArg Subtype.val hpow
 by_cases hqp:q=p
 ·subst q
  exact uW J g.val p hpJ hpow' (congrArg Prod.snd hmods)
 ·have hqI:(q:R)∉I:=by
   intro hm
   have hc:(q:R ⧸ I)=0:=by simpa using Ideal.Quotient.eq_zero_iff_mem.mpr hm
   have hd:p∣q:=(CharP.cast_eq_zero_iff (R ⧸ I) p q).mp hc
   rcases (Nat.dvd_prime hq).mp hd with he|he
   ·exact hp.ne_one he
   ·exact hqp he.symm
  exact uW I g.val q hqI hpow' (congrArg Prod.fst hmods)
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {G R:Type*} [Group G] [CommRing R] [IsDomain R] [CharZero R]
variable {n:Type*} [Fintype n] [DecidableEq n]
theorem zAe [Group.FG G]
  (ρ:G →* GL n R) (hρ:Injective ρ) :
  ∃ H:Subgroup G,H.Normal∧H.FiniteIndex ∧
   ∀ h:H,IsOfFinOrder h → h=1:=by
 obtain ⟨D,hD,hm⟩:=vT ρ
 let:Algebra.FiniteType ℤ D:=hD
 let φ:=kN ρ D hm
 have hφ:Injective φ:=zAw ρ D hm hρ
 obtain ⟨K,hKn,hKi,hKt⟩:=zCh (R:=D) (n:=n)
 let:K.Normal:=hKn
 let H:=K.comap φ
 have hHi:H.FiniteIndex:=by
  constructor
  rw [Subgroup.index_comap]
  intro hz
  exact hKi.index_ne_zero (Nat.eq_zero_of_zero_dvd (hz ▸ K.relIndex_dvd_index_of_normal φ.range))
 let ψ:H →* K:=(φ.comp H.subtype).codRestrict K (fun h=>h.property)
 refine ⟨H,inferInstance,hHi,?_⟩
 intro h hh
 have hψ:IsOfFinOrder (ψ h):=by
  obtain ⟨m,hm,he⟩:=hh.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,by rw [←map_pow,he,map_one]⟩
 have he:ψ h=1:=hKt _ hψ
 apply Subtype.ext
 apply hφ
 exact (congrArg Subtype.val he).trans φ.map_one.symm
theorem zHy [Group.FG G] (ρ:G →* GL n R) (hρ:Injective ρ)
  (ht:∀ g:G,IsOfFinOrder g):Finite G:=by
 obtain ⟨H,hHn,hHi,hHt⟩:=zAe ρ hρ
 have hsub:Subsingleton H:=by
  constructor
  intro x y
  have htx:IsOfFinOrder x:=H.subtype_injective.isOfFinOrder_iff.mp (ht x)
  have hty:IsOfFinOrder y:=H.subtype_injective.isOfFinOrder_iff.mp (ht y)
  exact (hHt _ htx).trans (hHt _ hty).symm
 let:Subsingleton H:=hsub
 exact H.finite_iff_finite_and_finiteIndex.mpr ⟨inferInstance,hHi⟩
theorem zLq [Group.FG G] (ρ:G →* GL n R)
  (ht:∀ g:G,IsOfFinOrder (ρ g)):Finite ρ.range:=by
 let:Group.FG ρ.range:=Group.fg_of_surjective ρ.rangeRestrict_surjective
 apply zHy ρ.range.subtype ρ.range.subtype_injective
 intro g
 obtain ⟨x,hx⟩:=g.property
 apply ρ.range.subtype_injective.isOfFinOrder_iff.mp
 change IsOfFinOrder (g:GL n R)
 rw [←hx]
 exact ht x
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Group G]
def xA:(V ≃ₗ[K] V) ≃* GL (Fin (finrank K V)) K:=
 (LinearMap.GeneralLinearGroup.generalLinearEquiv K V).symm.trans
  (Units.mapEquiv (LinearMap.toMatrixAlgEquiv (Module.finBasis K V)).toMulEquiv)
lemma zBw [Group.FG G] (ρ:G →* (V ≃ₗ[K] V))
  (ht:∀ g,IsOfFinOrder (ρ g)):Finite ρ.range:=by
 let τ:=xA.toMonoidHom.comp ρ
 have ht' (g:G):IsOfFinOrder (τ g):=by
  obtain ⟨m,hm,he⟩:=(ht g).exists_pow_eq_one
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨m,hm,?_⟩
  change (xA (ρ g))^m=1
  rw [←map_pow,he,map_one]
 let:Finite τ.range:=zLq τ ht'
 let f:ρ.range → τ.range:=fun x=>⟨xA x.val,by
  obtain ⟨g,hg⟩:=x.property
  exact ⟨g,congrArg xA hg⟩⟩
 exact Finite.of_injective f (fun x y h=>Subtype.ext
  (xA.injective (congrArg Subtype.val h)))
def zJv (ρ:G →* (V ≃ₗ[K] V)):G →* (End K V ≃ₗ[K] End K V) where
 toFun g:=(ρ g).conj
 map_one':=by ext f x; simp only [map_one]; rfl
 map_mul' g h:=by ext f x; simp only [map_mul]; rfl
omit [CharZero K] [FiniteDimensional K V] in
lemma zGi (e:V ≃ₗ[K] V) (c:K)
  (hc:e.toLinearMap=c•(1:End K V)):e.conj=1:=by
 have he (x:V):e x=c•x:=congrArg (fun f:End K V=>f x) hc
 ext f x
 change e (f (e.symm x))=f x
 rw [he,←f.map_smul,←he,e.apply_symm_apply]
lemma uP [Group.FG G]
  (ρ:G →* (V ≃ₗ[K] V))
  (ht:∀ g,∃ m:ℕ,0 < m∧∃ c:K,
   ((ρ g).toLinearMap)^m=c•(1:End K V)) :
  ∃ H:Subgroup G,H.FiniteIndex ∧
   ∀ x y:(ρ.comp H.subtype).range,x*y=y*x:=by
 let τ:=zJv ρ
 have htτ (g:G):IsOfFinOrder (τ g):=by
  obtain ⟨m,hm,c,hc⟩:=ht g
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨m,hm,?_⟩
  rw [←map_pow]
  apply zGi (ρ (g^m)) c
  rw [map_pow]
  change (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (ρ g^m))=_
  rw [map_pow]
  exact hc
 let:Finite τ.range:=zBw τ htτ
 refine ⟨τ.ker,inferInstance,?_⟩
 intro x y
 obtain ⟨g,hg⟩:=x.property
 obtain ⟨h,hh⟩:=y.property
 apply Subtype.ext
 change x.val*y.val=y.val*x.val
 rw [←hg,←hh]
 have hconj:(ρ g.val).conj=1:=g.property
 ext v
 have he:=congrArg (fun e:End K V ≃ₗ[K] End K V=>e (ρ h.val).toLinearMap (ρ g.val v)) hconj
 change (ρ g.val) ((ρ h.val) v)=(ρ h.val) ((ρ g.val) v)
 change (ρ g.val) ((ρ h.val) ((ρ g.val).symm ((ρ g.val) v)))=(ρ h.val) ((ρ g.val) v) at he
 simpa only [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply,
  LinearEquiv.coe_one,id_eq,LinearEquiv.mul_apply,MonoidHom.comp_apply,Subgroup.coe_subtype] using he
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.Arithmetic
lemma zDq {G n:Type} [Group G] [Group.FG G]
  [Fintype n] [DecidableEq n] (p:ℕ) [Fact p.Prime]
  (ρ:G →* GL n (AlgebraicClosure (Padic p)))
  (E:Finset (AlgebraicClosure (Padic p))) :
  ∃ L:IntermediateField (Padic p) (AlgebraicClosure (Padic p)),
   FiniteDimensional (Padic p) L∧(E:Set (AlgebraicClosure (Padic p)))⊆(L:Set (AlgebraicClosure (Padic p))) ∧
   ∃ τ:G →* GL n L,∀ g,
    Matrix.GeneralLinearGroup.map L.val.toRingHom (τ g)=ρ g:=by
 obtain ⟨D,hD,hm⟩:=LinearGrowth.vT ρ
 obtain ⟨F,hF⟩:=(Subalgebra.fg_iff_finiteType D).mpr hD
 let L:=IntermediateField.adjoin (Padic p) (↑(F∪E):Set (AlgebraicClosure (Padic p)))
 have hfin:FiniteDimensional (Padic p) L:=
  IntermediateField.finiteDimensional_adjoin (fun x _=>Algebra.IsIntegral.isIntegral x)
 have hDL:D≤L.toSubalgebra.restrictScalars ℤ:=by
  rw [←hF]
  apply Algebra.adjoin_le
  intro x hx
  exact IntermediateField.subset_adjoin (Padic p) _ (Finset.mem_union_left _ hx)
 let τ:G →* GL n L:=LinearGrowth.kN ρ
  (L.toSubalgebra.restrictScalars ℤ) (fun g i j=>hDL (hm g i j))
 refine ⟨L,hfin,?_,τ,?_⟩
 ·intro x hx
  exact IntermediateField.subset_adjoin (Padic p) _ (Finset.mem_union_right _ hx)
 ·intro g
  exact LinearGrowth.zPg ρ (L.toSubalgebra.restrictScalars ℤ) _ g
end CriticalPercolation.Arithmetic
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K L T G n:Type} [Field K] [Field L] [Field T] [Group G]
variable [Fintype n] [DecidableEq n]
variable {degree:ℕ}
omit [DecidableEq n] in
lemma vL (f:K →+* T) (e:L →+* T)
  (A:Matrix n n K) (B:Matrix n n L)
  (hm:∀ i j,f (A i j)=e (B i j))
  (v:n → K) (w:n → L) (hv:∀ i,f (v i)=e (w i))
  (a:K) (b:L) (ha:f a=e b) (hAv:A.mulVec v=a•v):B.mulVec w=b•w:=by
 have hm':A.map f=B.map e:=by ext i j; exact hm i j
 have hv':f ∘ v=e ∘ w:=funext hv
 ext i
 apply e.injective
 rw [e.map_mulVec,←hm',←hv',←f.map_mulVec,hAv]
 simp only [Pi.smul_apply,smul_eq_mul,map_mul,ha,hv]
omit [Fintype n] [DecidableEq n] in
lemma yM (f:K →+* T) (e:L →+* T)
  (v:n → K) (w:n → L) (hv:∀ i,f (v i)=e (w i)) (hn:v≠0):w≠0:=by
 intro hw
 apply hn
 ext i
 apply f.injective
 simpa only [hw,Pi.zero_apply,map_zero] using hv i
lemma zBm {K:Type} [NontriviallyNormedField K] [ProperSpace K]
  [DecidableEq G] (ρ:G →* GL n K) (hρ:yA ρ)
  (hg:SparseGrowth.zB G degree) (g:G)
  {v w:n → K} (hv:v≠0) (hw:w≠0) {a b:K}
  (ha:(ρ g).val.mulVec v=a•v) (hb:(ρ g).val.mulVec w=b•w):‖a/b‖≤1:=by
 let:Nontrivial (n → K):=⟨⟨v,0,hv⟩⟩
 obtain ⟨S,h1,hi,hgen,hgS⟩:=(SparseGrowth.zZ degree).mp hg
 obtain ⟨δ,hδ,hbnd⟩:=jE (wA ρ)
  (hρ.zNj ρ) S h1 hgen degree hgS
 exact zGn (vH (wA ρ))
  δ hδ hbnd g hv hw ha hb
lemma uL
  [CharZero K] [Countable K] [DecidableEq G]
  (ρ:G →* GL n K) (hρ:yA ρ)
  (hg:SparseGrowth.zB G degree) (g:G)
  {v w:n → K} (hv:v≠0) (hw:w≠0) {a b:K}
  (ha:(ρ g).val.mulVec v=a•v) (hb:(ρ g).val.mulVec w=b•w) :
  ∃ m:ℕ,0 < m∧(a/b)^m=1:=by
 have ha0:a≠0:=by
  intro he
  have hz:(wA ρ g) v=(wA ρ g) 0:=by
   simpa only [zAj,he,zero_smul,Matrix.mulVec_zero] using ha
  exact hv ((wA ρ g).injective hz)
 have hb0:b≠0:=by
  intro he
  have hz:(wA ρ g) w=(wA ρ g) 0:=by
   simpa only [zAj,he,zero_smul,Matrix.mulVec_zero] using hb
  exact hw ((wA ρ g).injective hz)
 apply Arithmetic.zHg (a/b) (div_ne_zero ha0 hb0)
 ·intro f
  let τ:=(Matrix.GeneralLinearGroup.map f).comp ρ
  have hm:∀ g i j,f (ρ g i j)=(RingHom.id ℂ) (τ g i j):=fun _ _ _=>rfl
  have hτ:=hρ.transfer f (RingHom.id ℂ) ρ τ hm
  let v':n → ℂ:=f ∘ v
  let w':n → ℂ:=f ∘ w
  have hv':v'≠0:=yM f (RingHom.id ℂ) v v' (fun _=>rfl) hv
  have hw':w'≠0:=yM f (RingHom.id ℂ) w w' (fun _=>rfl) hw
  have ha':=vL f (RingHom.id ℂ) (ρ g).val (τ g).val
   (hm g) v v' (fun _=>rfl) a (f a) rfl ha
  have hb':=vL f (RingHom.id ℂ) (ρ g).val (τ g).val
   (hm g) w w' (fun _=>rfl) b (f b) rfl hb
  simpa only [map_div₀] using zBm τ hτ hg g hv' hw' ha' hb'
 ·intro p hp f
  let:Fact p.Prime:=hp
  let C:=AlgebraicClosure (Padic p)
  let:Group.FG G:=hg.fg
  let σ:=(Matrix.GeneralLinearGroup.map f).comp ρ
  let E:Finset C:={f a,f b} ∪ Finset.univ.image (f ∘ v) ∪ Finset.univ.image (f ∘ w)
  obtain ⟨L,hL,hE,τ,hτ⟩:=Arithmetic.zDq p σ E
  let:FiniteDimensional (Padic p) L:=hL
  let:ProperSpace L:=FiniteDimensional.proper (Padic p) L
  have haL:f a∈L:=hE (by simp [E])
  have hbL:f b∈L:=hE (by simp [E])
  have hvL (i:n):f (v i)∈L:=hE (by simp [E,Function.comp_def])
  have hwL (i:n):f (w i)∈L:=hE (by simp [E,Function.comp_def])
  let a':L:=⟨f a,haL⟩
  let b':L:=⟨f b,hbL⟩
  let v':n → L:=fun i=>⟨f (v i),hvL i⟩
  let w':n → L:=fun i=>⟨f (w i),hwL i⟩
  have hm:∀ g i j,f (ρ g i j)=L.val.toRingHom (τ g i j):=by
   intro g i j
   exact (congrArg (fun M:GL n C=>M i j) (hτ g)).symm
  have hτfull:=hρ.transfer f L.val.toRingHom ρ τ hm
  have hv':v'≠0:=yM f L.val.toRingHom v v' (fun _=>rfl) hv
  have hw':w'≠0:=yM f L.val.toRingHom w w' (fun _=>rfl) hw
  have ha':=vL f L.val.toRingHom (ρ g).val (τ g).val
   (hm g) v v' (fun _=>rfl) a a' rfl ha
  have hb':=vL f L.val.toRingHom (ρ g).val (τ g).val
   (hm g) w w' (fun _=>rfl) b b' rfl hb
  have hh:=zBm τ hτfull hg g hv' hw' ha' hb'
  change ‖((a'/b':L):C)‖≤1 at hh
  change ‖f (a/b)‖≤1
  simpa only [map_div₀,IntermediateField.coe_div] using hh
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K G n:Type} [Field K] [CharZero K] [Countable K] [IsAlgClosed K]
variable [Group G] [DecidableEq G] [Fintype n] [DecidableEq n] [Nonempty n]
variable {degree:ℕ}
lemma zBt (ρ:G →* GL n K)
  (hρ:yA ρ) (hg:SparseGrowth.zB G degree) (g:G) :
  ∃ m:ℕ,0 < m∧∃ a:K,a≠0∧(ρ g).val^m=a•(1:Matrix n n K):=by
 let A:=(wA ρ g).toLinearMap
 obtain ⟨a,ha⟩:=Module.End.exists_eigenvalue A
 obtain ⟨v,hv⟩:=ha.exists_hasEigenvector
 have hav:(ρ g).val.mulVec v=a•v:=hv.apply_eq_smul
 have ha0:a≠0:=by
  intro he
  exact hv.2 ((wA ρ g).injective (by
   change (ρ g).val.mulVec v=(ρ g).val.mulVec 0
   simpa only [he,zero_smul,Matrix.mulVec_zero] using hav))
 obtain ⟨m,hm,hni⟩:=zFb A a ha0 (by
  intro r hr
  obtain ⟨w,hw⟩:=(Module.End.hasEigenvalue_of_isRoot hr).exists_hasEigenvector
  exact uL ρ hρ hg g hw.2 hv.2
   hw.apply_eq_smul hav)
 let:Uncountable ℂ:=Arithmetic.yP ℂ
 obtain ⟨f'⟩:=Arithmetic.zAk (k:=ℚ) (K:=K) (F:=ℂ)
 let f:=f'.toRingHom
 let τ:=(Matrix.GeneralLinearGroup.map f).comp ρ
 have hτ:=hρ.transfer f (RingHom.id ℂ) ρ τ (fun _ _ _=>rfl)
 let E:Matrix n n ℂ ≃ₐ[ℂ] ((n → ℂ) →L[ℂ] (n → ℂ)):=
  Matrix.toLinAlgEquiv'.trans zMt
 let φ:Matrix n n K →+* ((n → ℂ) →L[ℂ] (n → ℂ)):=E.toRingHom.comp f.mapMatrix
 have hφs (c:K):φ (c•(1:Matrix n n K))=f c•1:=by
  have hmat:f.mapMatrix (c•(1:Matrix n n K))=f c•(1:Matrix n n ℂ):=by
   ext i j
   simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
   congr 1
   exact congrArg (fun M:Matrix n n ℂ=>M i j) f.mapMatrix.map_one
  change E (f.mapMatrix (c•(1:Matrix n n K)))=_
  rw [hmat,map_smul,map_one]
 let T:=φ (ρ g).val
 have hniM:IsNilpotent ((ρ g).val^m-a^m•(1:Matrix n n K)):=by
  have hh:=hni.map (LinearMap.toMatrixAlgEquiv'.toRingHom)
  have hA:LinearMap.toMatrixAlgEquiv' A=(ρ g).val:=
   Matrix.toLinAlgEquiv'.symm_apply_apply _
  change IsNilpotent (LinearMap.toMatrixAlgEquiv' (A^m-a^m•1)) at hh
  simpa only [map_sub,map_pow,map_smul,map_one,hA] using hh
 have hniT:IsNilpotent (T^m-(f a)^m•1):=by
  have hh:=hniM.map φ
  simpa only [map_sub,map_pow,hφs,T] using hh
 obtain ⟨S,h1,hi,hgen,hgS⟩:=(SparseGrowth.zZ degree).mp hg
 obtain ⟨δ,hδ,hb⟩:=jE (wA τ)
  (hτ.zNj τ) S h1 hgen degree hgS
 have hTpow (k:ℕ):(vH (wA τ) (g^k)).toContinuousLinearMap=T^k:=by
  induction k with
  | zero=>ext x i; simp only [pow_zero,map_one]; rfl
  | succ k ih=>
   rw [pow_succ,map_mul,ContinuousLinearEquiv.toContinuousLinearMap_mul,ih,pow_succ]
   rfl
 have hbT (k:ℕ) (x:n → ℂ):δ*‖T^k‖*‖x‖≤‖(T^k) x‖:=by
  rw [←hTpow]
  exact hb (g^k) x
 let v':n → ℂ:=f ∘ v
 have hv':v'≠0:=yM f (RingHom.id ℂ) v v' (fun _=>rfl) hv.2
 have hav':T v'=f a•v':=vL f (RingHom.id ℂ)
  (ρ g).val (τ g).val (fun _ _=>rfl) v v' (fun _=>rfl) a (f a) rfl hav
 have hfa:f a≠0:=fun h=>ha0 (f.injective (h.trans f.map_zero.symm))
 have hs:=zDe T δ hδ hbT hv' hfa hav' m hniT
 refine ⟨m,hm,a^m,pow_ne_zero m ha0,?_⟩
 have hφinj:Function.Injective φ:=by
  intro B C h
  have he:=E.injective h
  ext i j
  apply f.injective
  exact congrArg (fun M:Matrix n n ℂ=>M i j) he
 apply hφinj
 rw [map_pow,hφs,map_pow]
 exact hs
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
variable {K V G:Type} [Field K] [CharZero K] [Countable K] [IsAlgClosed K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
variable [Group G] [DecidableEq G]
variable {degree:ℕ}
lemma xJ.zTi (ρ:G →* (V ≃ₗ[K] V))
  (hρ:xJ ρ) (hg:SparseGrowth.zB G degree) (g:G) :
  ∃ m:ℕ,0 < m∧∃ a:K,((ρ g).toLinearMap)^m=a•(1:End K V):=by
 let b:=Module.finBasis K V
 let e:=LinearMap.toMatrixAlgEquiv b
 let τ:=(xA (K:=K) (V:=V)).toMonoidHom.comp ρ
 have hm (g:G):(τ g).val=e (ρ g).toLinearMap:=rfl
 have ht:yA τ:=by
  intro H hH
  let E:=e.toLinearEquiv.trans (zPe (K:=K) (n:=Fin (finrank K V)))
  exact zNb E (fun h:H=>(ρ h.val).toLinearMap) (hρ H hH)
 have:NeZero (finrank K V):=⟨ne_of_gt (Module.finrank_pos (R:=K) (M:=V))⟩
 obtain ⟨m,hmpos,a,_,ha⟩:=zBt τ ht hg g
 refine ⟨m,hmpos,a,e.injective ?_⟩
 rw [map_pow,map_smul,map_one,←hm]
 exact ha
lemma xJ.zNm (ρ:G →* (V ≃ₗ[K] V))
  (hρ:xJ ρ) (hg:SparseGrowth.zB G degree) :
  ∃ H:Subgroup G,H.FiniteIndex ∧
   ∀ x y:(ρ.comp H.subtype).range,x*y=y*x:=by
 let:=hg.fg
 exact uP ρ
  (fun g=>hρ.zTi ρ hg g)
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical
namespace CriticalPercolation.LinearGrowth
lemma yN {A B:Type*} [Group A] [Group B]
  (f:A →* B) (hf:Surjective f) (P:Subgroup B) [P.FiniteIndex] :
  (P.comap f).FiniteIndex:=by
 constructor
 rw [Subgroup.index_comap,f.range_eq_top_of_surjective hf,Subgroup.relIndex_top_right]
 exact Subgroup.FiniteIndex.index_ne_zero
lemma zMs {A B:Type*} [Group A] [Group B]
  (f:A →* B) (P:Subgroup B) [Group.IsSolvable P] (hp:∀ a,f a∈P) :
  Group.IsSolvable f.range:=by
 have hh:f.range≤P:=by rintro _ ⟨a,rfl⟩; exact hp a
 exact Group.isSolvable_of_isSolvable_injective (f:=Subgroup.inclusion hh)
  (Subgroup.inclusion_injective hh)
lemma zAx {A B:Type*} [Group A] [Group B]
  (f:A →* B) (P:Subgroup f.range) [Group.IsSolvable P]
  (J:Subgroup A) (hJ:J≤P.comap f.rangeRestrict) :
  Group.IsSolvable (f.comp J.subtype).range:=by
 let Q:=P.map f.range.subtype
 let e:=P.equivMapOfInjective f.range.subtype Subtype.val_injective
 let:Group.IsSolvable Q:=Group.isSolvable_of_surjective (f:=e.toMonoidHom) e.surjective
 apply zMs (f.comp J.subtype) Q
 intro j
 exact ⟨f.rangeRestrict j.val,hJ j.property,rfl⟩
lemma zCw (K:Type) [Field K] [CharZero K]
  [Countable K] [IsAlgClosed K] (r:ℕ) :
  ∀ (V G:Type) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
   [Group G] [DecidableEq G],finrank K V=r →
   ∀ (ρ:G →* (V ≃ₗ[K] V)),Injective ρ →
   ∀ d,SparseGrowth.zB G d →
   ∃ H:Subgroup G,H.FiniteIndex∧Group.IsSolvable H:=by
 induction r using Nat.strong_induction_on with
 | h r ih=>
  intro V G _ _ _ _ _ hr ρ hρ d hg
  rcases subsingleton_or_nontrivial V with hv | hv
  ·let:=hv
   have hc:∀ g h:G,g*h=h*g:=by
    intro g h
    apply hρ
    exact Subsingleton.elim _ _
   let:Group.IsSolvable G:=Group.isSolvable_of_comm hc
   exact ⟨⊤,inferInstance,inferInstance⟩
  let:=hv
  by_cases hd:xJ ρ
  ·obtain ⟨H,hHi,hH⟩:=hd.zNm ρ hg
   let:Group.IsSolvable (ρ.comp H.subtype).range:=Group.isSolvable_of_comm hH
   have hinj:Injective (ρ.comp H.subtype).rangeRestrict:=by
    intro x y he
    apply Subtype.ext
    apply hρ
    exact congrArg Subtype.val he
   exact ⟨H,hHi,Group.isSolvable_of_isSolvable_injective hinj⟩
  obtain ⟨H,hHi,hH⟩:∃ H:Subgroup G,H.FiniteIndex∧¬zKt (ρ.comp H.subtype):=by
   simp only [xJ,not_forall]at hd
   obtain ⟨H,hHi,hH⟩:=hd
   exact ⟨H,hHi,hH⟩
  let:=hHi
  let ρH:=ρ.comp H.subtype
  have hgH:=hg.vN H
  obtain ⟨W,hW0,hW1,hW⟩:=zCc ρH hH
  let σ:=yZ ρH W hW
  let τ:=yV ρH W hW
  have hWrank:finrank K W<r:=hr ▸ Submodule.finrank_lt hW1
  have hQrank:finrank K (V ⧸ W)<r:=by
   have he:=W.finrank_quotient_add_finrank
   have hp:0 < finrank K W:=by
    let:Nontrivial W:=Submodule.nontrivial_iff_ne_bot.mpr hW0
    exact Module.finrank_pos (R:=K) (M:=W)
   omega
  have hgσ:=hgH.of_surjective σ.rangeRestrict σ.rangeRestrict_surjective
  have hgτ:=hgH.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
  obtain ⟨P,hPi,hPs⟩:=ih _ hWrank W σ.range rfl σ.range.subtype Subtype.val_injective d hgσ
  obtain ⟨Q,hQi,hQs⟩:=ih _ hQrank (V ⧸ W) τ.range rfl τ.range.subtype Subtype.val_injective d hgτ
  let:=hPi
  let:=hQi
  let:=hPs
  let:=hQs
  let J:=P.comap σ.rangeRestrict ⊓ Q.comap τ.rangeRestrict
  let:(P.comap σ.rangeRestrict).FiniteIndex:=
   yN σ.rangeRestrict σ.rangeRestrict_surjective P
  let:(Q.comap τ.rangeRestrict).FiniteIndex:=
   yN τ.rangeRestrict τ.rangeRestrict_surjective Q
  let:J.FiniteIndex:=inferInstance
  have hWJ (j:J):W.map (ρH j.val).toLinearMap=W:=hW j.val
  have hsJ:yZ (ρH.comp J.subtype) W hWJ=σ.comp J.subtype:=by
   ext j w; rfl
  have htJ:yV (ρH.comp J.subtype) W hWJ=τ.comp J.subtype:=by
   ext j v
   induction v using Submodule.Quotient.induction_on
   rfl
  let:Group.IsSolvable (yZ (ρH.comp J.subtype) W hWJ).range:=
   hsJ.symm ▸ zAx σ P J inf_le_left
  let:Group.IsSolvable (yV (ρH.comp J.subtype) W hWJ).range:=
   htJ.symm ▸ zAx τ Q J inf_le_right
  let:Group.IsSolvable J:=zFc (ρH.comp J.subtype)
   ((hρ.comp Subtype.val_injective).comp Subtype.val_injective) W hWJ
  let L:=J.map H.subtype
  let e:=J.equivMapOfInjective H.subtype Subtype.val_injective
  have hLi:L.FiniteIndex:=by
   constructor
   rw [Subgroup.index_map_subtype]
   exact mul_ne_zero (inferInstance:J.FiniteIndex).index_ne_zero hHi.index_ne_zero
  exact ⟨L,hLi,Group.isSolvable_of_surjective (f:=e.toMonoidHom) e.surjective⟩
lemma zJr (K V G:Type) [Field K] [CharZero K]
  [Countable K] [IsAlgClosed K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Group G] [DecidableEq G] (ρ:G →* (V ≃ₗ[K] V)) (hρ:Injective ρ)
  {degree:ℕ} (hg:SparseGrowth.zB G degree) :
  ∃ H:Subgroup G,H.FiniteIndex∧Group.IsSolvable H:=
 zCw K (finrank K V) V G rfl ρ hρ degree hg
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Module
open scoped Classical Cardinal
namespace CriticalPercolation.LinearGrowth
lemma zKu (D:Type) [CommRing D] [Algebra ℤ D]
  [Algebra.FiniteType ℤ D]:Countable D:=by
 obtain ⟨n,f,hf⟩:=(Algebra.FiniteType.iff_quotient_mvPolynomial).mp
  (inferInstance:Algebra.FiniteType ℤ D)
 let:Countable (MvPolynomial n ℤ):=by
  apply Function.Injective.countable (f:=AddMonoidAlgebra.coeff)
  intro x y h
  cases x; cases y; cases h; rfl
 exact Function.Surjective.countable hf
lemma zPw (D:Type) [CommRing D] [Countable D]:Countable (FractionRing D):=by
 apply Cardinal.mk_le_aleph0_iff.mp
 rw [Cardinal.mk_fractionRing]
 exact Cardinal.mk_le_aleph0
lemma zJg (F:Type) [Field F] [Countable F] :
  Countable (AlgebraicClosure F):=by
 have h:=Algebraic.countable F (AlgebraicClosure F)
 have he:{x:AlgebraicClosure F | IsAlgebraic F x}=Set.univ:=
  Set.eq_univ_of_forall (fun _=>Algebra.IsAlgebraic.isAlgebraic _)
 rw [he]at h
 exact Set.countable_univ_iff.mp h
lemma zEs {K G n:Type} [Field K] [Group G]
  [Fintype n] [DecidableEq n] (ρ:G →* GL n K) (hρ:Injective ρ) :
  Injective (wA ρ):=
 (LinearMap.GeneralLinearGroup.generalLinearEquiv K (n → K)).injective.comp
  (Matrix.GeneralLinearGroup.toLin.injective.comp hρ)
lemma zEk {G n:Type} [Group G] [DecidableEq G]
  [Fintype n] [DecidableEq n] (ρ:G →* GL n ℝ) (hρ:Injective ρ)
  {degree:ℕ} (hg:SparseGrowth.zB G degree) :
  ∃ H:Subgroup G,H.FiniteIndex∧Group.IsSolvable H:=by
 let:=hg.fg
 obtain ⟨D,hD,hm⟩:=vT ρ
 let:=hD
 let:Countable D:=zKu D
 let F:=FractionRing D
 let K:=AlgebraicClosure F
 let:Countable F:=zPw D
 let:Countable K:=zJg F
 let f:D →+* K:=(algebraMap F K).comp (algebraMap D F)
 have hf:Injective f:=(algebraMap F K).injective.comp (IsFractionRing.injective D F)
 let σ:=kN ρ D hm
 let τ:=(Matrix.GeneralLinearGroup.map f).comp σ
 have hσ:Injective σ:=zAw ρ D hm hρ
 have hτ:Injective τ:=by
  intro x y h
  apply hσ
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply hf
  exact congrArg (fun M:GL n K=>M i j) h
 exact zJr K (n → K) G (wA τ)
  (zEs τ hτ) hg
end CriticalPercolation.LinearGrowth
namespace CriticalPercolation.LinearGrowth
lemma zAs {G V:Type*} [Group G] [DecidableEq G]
  [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  (ρ:G →* (V ≃ₗ[ℝ] V)) (hρ:Injective ρ)
  {degree:ℕ} (hg:SparseGrowth.zB G degree) :
  ∃ H:Subgroup G,H.FiniteIndex∧Group.IsSolvable H:=by
 let τ:=(xA (K:=ℝ) (V:=V)).toMonoidHom.comp ρ
 have hτ:Injective τ:=xA.injective.comp hρ
 have hgτ:=hg.of_surjective τ.rangeRestrict τ.rangeRestrict_surjective
 obtain ⟨P,hPi,hPs⟩:=zEk τ.range.subtype Subtype.val_injective hgτ
 let:=hPi
 let:=hPs
 let H:=P.comap τ.rangeRestrict
 have hHi:H.FiniteIndex:=yN τ.rangeRestrict τ.rangeRestrict_surjective P
 let ψ:H →* P:=(τ.rangeRestrict.comp H.subtype).codRestrict P (fun h=>h.property)
 have hψ:Injective ψ:=by
  intro x y he
  apply Subtype.ext
  apply hτ
  exact congrArg (fun z:P=>(z.val:GL (Fin (finrank ℝ V)) ℝ)) he
 exact ⟨H,hHi,Group.isSolvable_of_isSolvable_injective hψ⟩
end CriticalPercolation.LinearGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical
namespace CriticalPercolation.SparseGrowth
lemma zFg {A:Type*} [Group A] [Infinite A]
  (H:Subgroup A) [H.FiniteIndex]:Infinite H:=by
 rcases finite_or_infinite H with hf | hi
 ·let:=hf
  let:Finite A:=H.finite_iff_finite_and_finiteIndex.mpr ⟨hf,inferInstance⟩
  exact False.elim (_root_.not_finite A)
 ·exact hi
lemma zGx {A:Type*} [Group A] (P:Subgroup A) [P.FiniteIndex]
  (hp:∃ Q:Subgroup P,Q.FiniteIndex∧∃ f:Q →* Multiplicative ℤ,Surjective f) :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ f:H →* Multiplicative ℤ,Surjective f:=by
 obtain ⟨Q,hQi,f,hf⟩:=hp
 let H:=Q.map P.subtype
 let e:=Q.equivMapOfInjective P.subtype Subtype.val_injective
 have hHi:H.FiniteIndex:=by
  constructor
  rw [Subgroup.index_map_subtype]
  exact mul_ne_zero hQi.index_ne_zero (inferInstance:P.FiniteIndex).index_ne_zero
 exact ⟨H,hHi,f.comp e.symm.toMonoidHom,hf.comp e.symm.surjective⟩
lemma zJc {A B:Type*} [Group A] [Group B]
  (f:A →* B) (hf:Surjective f)
  (hb:∃ P:Subgroup B,P.FiniteIndex∧∃ q:P →* Multiplicative ℤ,Surjective q) :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ q:H →* Multiplicative ℤ,Surjective q:=by
 obtain ⟨P,hPi,q,hq⟩:=hb
 let:=hPi
 let H:=P.comap f
 let ψ:H →* P:=(f.comp H.subtype).codRestrict P (fun h=>h.property)
 have hψ:Surjective ψ:=by
  intro p
  obtain ⟨a,ha⟩:=hf p.val
  refine ⟨⟨a,?_⟩,Subtype.ext ha⟩
  change f a∈P
  rw [ha]
  exact p.property
 exact ⟨H,LinearGrowth.yN f hf P,q.comp ψ,hq.comp hψ⟩
lemma zB.zAi {A:Type*} [Group A] [DecidableEq A]
  {d:ℕ} (hg:zB A d) [Infinite A] :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ f:H →* Multiplicative ℤ,Surjective f:=by
 let:DecidableEq A:=Classical.decEq A
 obtain ⟨S,h1,hi,hgen,hgS⟩:=(zZ d).mp hg
 let W:HarmonicAnalysis.zP A:=⟨S,h1,hi,hgen⟩
 obtain ⟨V,hV,hM,hfd,ρ,hρ⟩:=W.kF d hgS
 let:=hV
 let:=hM
 let:=hfd
 have hgR:=hg.of_surjective ρ.rangeRestrict ρ.rangeRestrict_surjective
 let:Infinite ρ.range:=hρ.to_subtype
 obtain ⟨P,hPi,hPs⟩:=LinearGrowth.zAs
  ρ.range.subtype Subtype.val_injective hgR
 let:=hPi
 let:=hPs
 let:Infinite P:=zFg P
 apply zJc ρ.rangeRestrict ρ.rangeRestrict_surjective
 apply zGx P
 exact (hgR.vN P).vY
universe u
theorem zBp (d:ℕ) :
  ∀ (A:Type u) [Group A] [DecidableEq A],
   zB A d → Group.IsVirtuallyNilpotent A:=by
 induction d with
 | zero=>
  intro A _ _ hg
  let:Finite A:=hg.finite
  exact uA
 | succ d ih=>
  intro A _ _ hg
  rcases finite_or_infinite A with hf | hi
  ·let:=hf
   exact uA
  let:=hi
  exact kE d ih A hg hg.zAi
end CriticalPercolation.SparseGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A B:Type*} [Group A] [Group B]
lemma zHi (K:Subgroup A) (f:A →* Multiplicative ℤ)
  (hf:(f '' (K:Set A)).Finite):K≤f.ker:=by
 let J:=K.map f
 let:Finite J:=hf.to_subtype
 intro k hk
 let j:J:=⟨f k,Subgroup.mem_map.mpr ⟨k,hk,rfl⟩⟩
 obtain ⟨n,hn,he⟩:=isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite j)
 have hm:(f k)^n=1:=congrArg Subtype.val he
 exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,hm⟩).eq_one'
lemma zFd (K:Subgroup A) (f:A →* B) (hf:Surjective f)
  (hK:(f '' (K:Set A)).Finite)
  (hb:∃ P:Subgroup B,P.FiniteIndex∧∃ q:P →* Multiplicative ℤ,Surjective q) :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ q:H →* Multiplicative ℤ,
   Surjective q∧K.subgroupOf H≤q.ker:=by
 obtain ⟨P,hPi,q,hq⟩:=hb
 let:=hPi
 let H:=P.comap f
 let ψ:H →* P:=(f.comp H.subtype).codRestrict P (fun h=>h.property)
 have hψ:Surjective ψ:=by
  intro p
  obtain ⟨a,ha⟩:=hf p.val
  refine ⟨⟨a,?_⟩,Subtype.ext ha⟩
  change f a∈P
  rw [ha]
  exact p.property
 refine ⟨H,LinearGrowth.yN f hf P,q.comp ψ,hq.comp hψ,?_⟩
 apply zHi
 change ((fun h=>q (ψ h)) '' (K.subgroupOf H:Set H)).Finite
 rw [←Set.image_image q ψ]
 apply Set.Finite.image
 apply Set.Finite.of_finite_image (f:=P.subtype)
 ·apply hK.subset
  rintro _ ⟨p,⟨h,hh,rfl⟩,rfl⟩
  exact ⟨h.val,hh,rfl⟩
 ·exact P.subtype_injective.injOn
lemma Presentation.vY (P:Presentation A) (d:ℕ)
  (hg:zH P.K P.S d) [Infinite P.X] :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ q:H →* Multiplicative ℤ,
   Surjective q∧P.K.subgroupOf H≤q.ker:=by
 let W:=P.zNp (hg.1 1)
 let ρ:=(W.wE 1).comp P.actionHom
 have hWg:W.zH d:=P.zPv d hg
 have htrans:∀ x:P.X,∃ a:A,P.actionHom a W.root=x:=by
  intro x
  obtain ⟨a,rfl⟩:=QuotientGroup.mk_surjective x
  exact ⟨a,by change P.projection (a*1)=P.projection a; rw [mul_one]⟩
 have hInf:(Set.range ρ).Infinite:=W.vF P.actionHom d hWg htrans
 have hKρ:(ρ '' (P.K:Set A)).Finite:=by
  apply (W.zDs d 1 hWg).subset
  rintro _ ⟨k,hk,rfl⟩
  have hstab:P.actionHom k∈W.zGb:=by
   change P.projection (k*1)=P.projection 1
   apply QuotientGroup.eq.mpr
   simpa using P.K.inv_mem hk
  exact ⟨⟨P.actionHom k,hstab⟩,rfl⟩
 let f:=ρ.rangeRestrict
 have hKf:(f '' (P.K:Set A)).Finite:=by
  apply Set.Finite.of_finite_image (f:=ρ.range.subtype)
  ·simpa only [Set.image_image] using (show ((fun x=>ρ.range.subtype (f x)) '' (P.K:Set A)).Finite from hKρ)
  ·exact ρ.range.subtype_injective.injOn
 have hgR:=hg.zRf P.one_mem P.inv_eq P.generates f ρ.rangeRestrict_surjective hKf
 let:Infinite ρ.range:=hInf.to_subtype
 exact zFd P.K f ρ.rangeRestrict_surjective hKf hgR.zAi
lemma vY {K:Subgroup A} {S:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) (hg:zH K S d) [Infinite (A ⧸ K)] :
  ∃ H:Subgroup A,H.FiniteIndex∧∃ q:H →* Multiplicative ℤ,
   Surjective q∧K.subgroupOf H≤q.ker:=by
 obtain ⟨P,hPK,hPb,hSP⟩:=zMv K S h1 hi hgen hK
 have hgP:zH P.K P.S d:=hPK.symm ▸ hg.zGz h1 hPb
 let:Infinite P.X:=by change Infinite (A ⧸ P.K); rw [hPK]; infer_instance
 exact hPK ▸ P.vY d hgP
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma uB (S:Set A)
  (hgen:Subgroup.closure S=⊤)
  (f:A →* Multiplicative ℤ) (a:A) (ha:f a=Multiplicative.ofAdd 1) :
  f.ker=Subgroup.normalClosure ((fun s=>s*a^(-Multiplicative.toAdd (f s))) '' S):=by
 let F:=(fun s=>s*a^(-Multiplicative.toAdd (f s))) '' S
 let N:=Subgroup.normalClosure F
 have hN:N≤f.ker:=by
  apply Subgroup.normalClosure_le_normal
  rintro y ⟨s,hs,rfl⟩
  change f (s*a^(-Multiplicative.toAdd (f s)))=1
  rw [map_mul,map_zpow,ha]
  apply Multiplicative.toAdd.injective
  simp
 let q:=QuotientGroup.mk' N
 have hqa:∀ x:A,q x=(q a)^Multiplicative.toAdd (f x):=by
  intro x
  have hx:x∈Subgroup.closure S:=hgen.symm ▸ Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x hx=>
   have hm:x*a^(-Multiplicative.toAdd (f x))∈N:=Subgroup.subset_normalClosure ⟨x,hx,rfl⟩
   have he:=(QuotientGroup.eq_one_iff _).mpr hm
   change q (x*a^(-Multiplicative.toAdd (f x)))=1 at he
   rw [map_mul,map_zpow,zpow_neg]at he
   exact mul_inv_eq_one.mp he
  | one=>simp
  | mul x y _ _ hx hy=>rw [map_mul,hx,hy,←zpow_add,map_mul,toAdd_mul]
  | inv x _ hx=>rw [map_inv,hx,map_inv,toAdd_inv,zpow_neg]
 apply le_antisymm _ hN
 intro x hx
 apply (QuotientGroup.eq_one_iff _).mp
 change q x=1
 rw [hqa,MonoidHom.mem_ker.mp hx]
 simp
lemma zH.zCm {K:Subgroup A} {S:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤) (hg:zH K S d)
  (hKS:(K:Set A)⊆S) (f:A →* Multiplicative ℤ) (hf:Surjective f) (hKf:K≤f.ker) :
  ∃ T:Set f.ker,(1:f.ker)∈T∧T⁻¹=T∧Subgroup.closure T=⊤ ∧
   Bounded S (f.ker.subtype '' T)∧(K.subgroupOf f.ker:Set f.ker)⊆T:=by
 obtain ⟨a,ha⟩:=hf (Multiplicative.ofAdd 1)
 let F:=(fun s=>s*a^(-Multiplicative.toAdd (f s))) '' S
 have hFker:F⊆f.ker:=by
  rintro y ⟨s,hs,rfl⟩
  change f (s*a^(-Multiplicative.toAdd (f s)))=1
  rw [map_mul,map_zpow,ha]
  apply Multiplicative.toAdd.injective
  simp
 have hKF:(K:Set A)⊆F:=by
  intro k hk
  refine ⟨k,hKS hk,?_⟩
  dsimp only
  rw [MonoidHom.mem_ker.mp (hKf hk)]
  simp
 have hfi:(f '' (K:Set A)).Finite:=by
  apply (Set.finite_singleton (1:Multiplicative ℤ)).subset
  rintro _ ⟨k,hk,rfl⟩
  exact MonoidHom.mem_ker.mp (hKf hk)
 have hfs:(f '' S).Finite:=xP K f hfi S (by simpa only [ball,pow_one] using hg.1 1)
 have hFb:Bounded S F:=by
  have hp:=zGa S h1 hi hgen (hfs.image (fun z=>a^(-Multiplicative.toAdd z)))
  exact (Bounded.mul (show Bounded S S from ⟨1,by simp⟩) hp).mono (by
   rintro y ⟨s,hs,rfl⟩
   exact Set.mul_mem_mul hs ⟨f s,⟨s,hs,rfl⟩,rfl⟩)
 obtain ⟨L,hL⟩:=hFb
 obtain ⟨n,hn⟩:=yU S F h1 hi K
  (fun k hk=>Subgroup.subset_closure (hKF hk)) d hg L hL
 have hncl:f.ker=zL S F n:=
  (uB S hgen f a ha).trans (wR S F h1 hi hgen n hn)
 let U:=wN S F n
 have hUk:U⊆f.ker:=by
  intro u hu
  rw [hncl]
  exact Subgroup.subset_closure hu
 let T0:Set f.ker:=f.ker.subtype ⁻¹' U
 have hT0image:f.ker.subtype '' T0=U:=by
  ext u
  exact ⟨fun ⟨x,hx,he⟩=>he ▸ hx,fun hu=>⟨⟨u,hUk hu⟩,hu,rfl⟩⟩
 have hT0gen:Subgroup.closure T0=⊤:=by
  apply Subgroup.map_injective f.ker.subtype_injective
  rw [MonoidHom.map_closure,hT0image,←MonoidHom.range_eq_map,Subgroup.range_subtype]
  exact hncl.symm
 have hT0b:Bounded S (f.ker.subtype '' T0):=by
  rw [hT0image]
  exact ⟨2*n+L,xL S F hi L hL n⟩
 let T:={1}∪(T0∪T0⁻¹)
 refine ⟨T,by simp [T],?_,?_,?_,?_⟩
 ·simp [T,Set.union_inv,Set.union_comm]
 ·apply top_unique
  rw [←hT0gen]
  exact Subgroup.closure_mono (fun t ht=>Or.inr (Or.inl ht))
 ·have he:f.ker.subtype '' T={1}∪((f.ker.subtype '' T0)∪(f.ker.subtype '' T0)⁻¹):=by
   simp only [T,Set.image_union,Set.image_singleton,map_one,Set.image_inv]
  rw [he]
  exact (bounded_singleton S h1 hi hgen 1).union h1 (hT0b.union h1 (hT0b.inv hi))
 ·intro k hk
  apply Or.inr ∘ Or.inl
  exact ⟨1,Set.one_mem_pow h1,k.val,hKF hk,by simp⟩
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma zFy (K:Subgroup A) (S:Set A) (h1:(1:A)∈S)
  (f:A →* Multiplicative ℤ) (hKf:K≤f.ker) (a:A) (ha:f a=Multiplicative.ofAdd 1)
  (T:Set f.ker) (L M:ℕ) (hT:f.ker.subtype '' T⊆S^L) (haS:a∈S^M)
  (n:ℕ) (hfin:(ball K S ((L+M+1)*n)).Finite) :
  n*(ball (K.subgroupOf f.ker) T n).ncard≤(ball K S ((L+M+1)*n)).ncard:=by
 let Q:=ball (K.subgroupOf f.ker) T n
 have hh:∀ q∈Q,∃ b:f.ker,b∈T^n∧(QuotientGroup.mk b:f.ker ⧸ K.subgroupOf f.ker)=q:=fun q hq=>hq
 choose b hb he using hh
 let phi:Fin n × Q → A ⧸ K:=fun p=>QuotientGroup.mk (a^p.1.val*(b p.2.val p.2.property).val)
 have hin (p:Fin n × Q):phi p∈ball K S ((L+M+1)*n):=by
  refine ⟨a^p.1.val*(b p.2.val p.2.property).val,?_,rfl⟩
  have ha':a^p.1.val∈S^(M*p.1.val):=by
   rw [pow_mul]
   exact Set.pow_mem_pow haS
  have hb':(b p.2.val p.2.property).val∈S^(L*n):=by
   rw [pow_mul]
   apply Set.pow_subset_pow_left hT
   rw [←Set.image_pow]
   exact ⟨b p.2.val p.2.property,hb p.2.val p.2.property,rfl⟩
  apply Set.pow_subset_pow_right h1 (show M*p.1.val+L*n≤(L+M+1)*n by nlinarith [p.1.isLt])
  rw [pow_add]
  exact Set.mul_mem_mul ha' hb'
 have hphi:Injective phi:=by
  rintro ⟨i,q⟩ ⟨j,r⟩ hij
  have hm:=QuotientGroup.eq.mp hij
  have hf':=MonoidHom.mem_ker.mp (hKf hm)
  simp only [map_mul,map_inv,map_pow,ha,MonoidHom.mem_ker.mp (b q.val q.property).property,
   MonoidHom.mem_ker.mp (b r.val r.property).property,mul_one]at hf'
  have hi:i=j:=by
   apply Fin.ext
   have hz:=congrArg Multiplicative.toAdd hf'
   simp at hz
   omega
  subst j
  apply congrArg (fun s:Q=>(i,s))
  apply Subtype.ext
  rw [←he q.val q.property,←he r.val r.property]
  apply QuotientGroup.eq.mpr
  change ((b q.val q.property).val)⁻¹*(b r.val r.property).val∈K
  simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using hm
 let e:Fin n × Q ↪ ball K S ((L+M+1)*n):=⟨fun p=>⟨phi p,hin p⟩,fun p q h=>hphi (congrArg Subtype.val h)⟩
 let:Finite (ball K S ((L+M+1)*n)):=hfin.to_subtype
 have hc:=Nat.card_le_card_of_injective e e.injective
 simpa only [Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq,Q] using hc
lemma zH.zMj {K:Subgroup A} {S:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hg:zH K S (d+1)) (f:A →* Multiplicative ℤ) (hf:Surjective f) (hKf:K≤f.ker)
  (T:Set f.ker) (hT:Bounded S (f.ker.subtype '' T)) :
  zH (K.subgroupOf f.ker) T d:=by
 have hTf:=(hg.zKv h1 f.ker T hT).1
 obtain ⟨L,hL⟩:=hT
 obtain ⟨a,ha⟩:=hf (Multiplicative.ofAdd 1)
 obtain ⟨M,hM⟩:=bounded_singleton S h1 hi hgen a
 have haS:=hM (Set.mem_singleton a)
 obtain ⟨C,hC⟩:=hg.2
 let D:=L+M+1
 have hD:0<D:=by dsimp [D]; omega
 refine ⟨hTf,C*(2*D)^(d+1),?_⟩
 intro R
 obtain ⟨r,hr,hbound⟩:=hC (D*max R 1)
 let n:=r/D
 have hnr:D*n≤r:=by simpa only [n,Nat.mul_comm] using Nat.div_mul_le_self r D
 have hn:max R 1≤n:=(Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using hr)
 have hn1:1≤n:=(le_max_right R 1).trans hn
 have hrn:r≤(2*D)*n:=by
  have hlt:=Nat.lt_mul_div_succ r hD
  change r<D*(n+1) at hlt
  nlinarith
 refine ⟨n,(le_max_left R 1).trans hn,?_⟩
 have hb:n*(ball (K.subgroupOf f.ker) T n).ncard≤n*(C*(2*D)^(d+1)*n^d):=by
  calc
   _ ≤ (ball K S (D*n)).ncard:=zFy K S h1 f hKf a ha T L M hL haS n (hg.1 _)
   _ ≤ (ball K S r).ncard:=Set.ncard_le_ncard (ball_mono K S h1 hnr) (hg.1 _)
   _ ≤ C*r^(d+1):=hbound
   _ ≤ C*((2*D)*n)^(d+1):=Nat.mul_le_mul_left C (Nat.pow_le_pow_left hrn (d+1))
   _=_:=by rw [mul_pow,pow_succ n]; ring
 exact Nat.le_of_mul_le_mul_left hb (by omega:0<n)
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma zEy (f:A →* Multiplicative ℤ)
  (a:A) (ha:f a=Multiplicative.ofAdd 1) (N:Subgroup A)
  (hN:f.ker≤(Subgroup.normalizer (N:Set A))) (g:A) :
  N.map (MulAut.conj g).toMonoidHom=N.map (MulAut.conj (a^Multiplicative.toAdd (f g))).toMonoidHom:=by
 let z:=Multiplicative.toAdd (f g)
 have hl:(a^z)⁻¹*g∈f.ker:=by
  change f ((a^z)⁻¹*g)=1
  rw [map_mul,map_inv,map_zpow,ha]
  apply Multiplicative.toAdd.injective
  simp [z]
 have he:N.map (MulAut.conj ((a^z)⁻¹*g)).toMonoidHom=N:=
  Subgroup.mem_normalizer_iff_map_conj_eq.mp (hN hl)
 have hg:g=a^z*((a^z)⁻¹*g):=by simp
 conv_lhs=>rw [hg]
 rw [←zCk,he]
lemma zDx (K:Subgroup A) (S:Set A)
  (hf:∀ n,(ball K S n).Finite) (f:A →* Multiplicative ℤ) (hK:K≤f.ker)
  (a:A) (ha:f a=Multiplicative.ofAdd 1) (N:Subgroup A)
  (hN:f.ker≤(Subgroup.normalizer (N:Set A))) (n:ℕ) :
  ((fun g=>N.map (MulAut.conj g).toMonoidHom) '' S^n).Finite:=by
 have hKi:(f '' (K:Set A)).Finite:=by
  apply (Set.finite_singleton (1:Multiplicative ℤ)).subset
  rintro _ ⟨k,hk,rfl⟩
  exact MonoidHom.mem_ker.mp (hK hk)
 have hfi:=xP K f hKi (S^n) (hf n)
 apply (hfi.image (fun z=>N.map (MulAut.conj (a^Multiplicative.toAdd z)).toMonoidHom)).subset
 rintro _ ⟨g,hg,rfl⟩
 exact ⟨f g,⟨g,hg,rfl⟩,(zEy f a ha N hN g).symm⟩
lemma zH.zLw {K:Subgroup A} {S:Set A} {d:ℕ}
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤) (hg:zH K S d)
  (f:A →* Multiplicative ℤ) (hf:Surjective f) (hK:K≤f.ker)
  (N:Subgroup A) (hNL:N≤f.ker) (hLN:f.ker≤(Subgroup.normalizer (N:Set A)))
  (hNb:Bounded S (N:Set A)) (hNi:N.relIndex K≠0) :
  ∃ M:Subgroup A,M.Normal∧Bounded S (M:Set A)∧M.relIndex K≠0:=by
 let J:=K⊓N
 have hJi:J.relIndex K≠0:=by simpa only [J,Subgroup.inf_relIndex_left] using hNi
 let:Finite (K ⧸ J.subgroupOf K):=Nat.finite_of_card_ne_zero hJi
 have hgJ:=hg.zQi (show J≤K from inf_le_left)
 obtain ⟨L,hL⟩:=hNb
 obtain ⟨n,hn⟩:=yU S (N:Set A) h1 hi J
  (by simpa only [Subgroup.closure_eq] using (show J≤N from inf_le_right)) d hgJ L hL
 let M:=Subgroup.normalClosure (N:Set A)
 have hM:M=zL S (N:Set A) n:=wR S (N:Set A) h1 hi hgen n hn
 obtain ⟨a,ha⟩:=hf (Multiplicative.ofAdd 1)
 refine ⟨M,inferInstance,?_,?_⟩
 ·rw [hM,zLx]
  apply zEr S h1 f.ker _
   (zDx K S hg.1 f hK a ha N hLN n)
  ·rintro Q ⟨g,hg,rfl⟩
   have hh:=Subgroup.map_mono hNL (f:=(MulAut.conj g).toMonoidHom)
   have he:f.ker.map (MulAut.conj g).toMonoidHom=f.ker:=Subgroup.Normal.map_conj_eq f.ker g
   rwa [he]at hh
  ·rintro Q ⟨g,hg,rfl⟩
   exact zNn f.ker N hLN g
  ·rintro Q ⟨g,hg,rfl⟩
   exact (show Bounded S (N:Set A) from ⟨L,hL⟩).conj h1 hi hgen g
 ·exact fun he=>hNi (Subgroup.relIndex_eq_zero_of_le_left (fun x hx=>Subgroup.subset_normalClosure hx) he)
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A B:Type*} [Group A] [Group B]
lemma Bounded.zQw {S:Set B} {T U:Set A} (f:A →* B)
  (hT:Bounded S (f '' T)) (hU:Bounded T U):Bounded S (f '' U):=by
 obtain ⟨L,hL⟩:=hT
 obtain ⟨n,hn⟩:=hU
 refine ⟨L*n,?_⟩
 rw [pow_mul]
 apply Set.Subset.trans (Set.image_mono hn)
 rw [Set.image_pow]
 exact Set.pow_subset_pow_left hL
lemma kQ (K:Subgroup A) (S:Set A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) (H:Subgroup A) [H.FiniteIndex] :
  ∃ T:Set H,(1:H)∈T∧T⁻¹=T∧Subgroup.closure T=⊤ ∧
   Bounded S (H.subtype '' T)∧(K.subgroupOf H:Set H)⊆T:=by
 obtain ⟨U,hU1,hUi,hUgen,hUb⟩:=zEn S h1 hi hgen H
 let T:=(K.subgroupOf H:Set H)∪U
 refine ⟨T,Or.inr hU1,?_,?_,?_,Set.subset_union_left⟩
 ·simp only [T,Set.union_inv,inv_coe_set,hUi]
 ·apply top_unique
  rw [←hUgen]
  exact Subgroup.closure_mono Set.subset_union_right
 ·rw [Set.image_union]
  exact (hK.mono (by rintro _ ⟨k,hk,rfl⟩; exact hk)).union h1 hUb
lemma kT (H:Subgroup A) (N:Subgroup H) [N.Normal] :
  H≤Subgroup.normalizer ((N.map H.subtype):Set A):=by
 have hh:=N.le_normalizer_map H.subtype
 rwa [Subgroup.normalizer_eq_top,←MonoidHom.range_eq_map,Subgroup.range_subtype]at hh
lemma zDw (K H:Subgroup A) [H.FiniteIndex]
  (N:Subgroup H) (hN:N.relIndex (K.subgroupOf H)≠0) :
  (N.map H.subtype).relIndex K≠0:=by
 have he:(K.subgroupOf H).map H.subtype=K⊓H:=by
  rw [Subgroup.subgroupOf,Subgroup.map_comap_eq,Subgroup.range_subtype,inf_comm]
 have hfirst:(N.map H.subtype).relIndex (K⊓H)≠0:=by
  rw [←he,Subgroup.relIndex_map_map_of_injective N (K.subgroupOf H) H.subtype_injective]
  exact hN
 apply Subgroup.relIndex_ne_zero_trans hfirst
 rw [Subgroup.inf_relIndex_left]
 exact fun h=>(inferInstance:H.FiniteIndex).index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A]
lemma zAg (K:Subgroup A) (S:Set A)
  (h1:(1:A)∈S) (hi:S⁻¹=S) (hgen:Subgroup.closure S=⊤)
  (hK:Bounded S (K:Set A)) [K.FiniteIndex]:Bounded S (⊤:Subgroup A):=by
 let:=K.fintypeQuotientOfFiniteIndex
 apply kV S K h1 hi hgen hK
 exact Set.toFinite _
lemma zFh (K L:Subgroup A) (hKL:K≤L)
  (N:Subgroup L) (hN:N.relIndex (K.subgroupOf L)≠0) :
  (N.map L.subtype).relIndex K≠0:=by
 have he:(K.subgroupOf L).map L.subtype=K:=by
  rw [Subgroup.subgroupOf,Subgroup.map_comap_eq,Subgroup.range_subtype,inf_eq_right.mpr hKL]
 rw [←he,Subgroup.relIndex_map_map_of_injective N (K.subgroupOf L) L.subtype_injective]
 exact hN
universe u
theorem zGk (d:ℕ) :
  ∀ (A:Type u) [Group A] (K:Subgroup A) (S:Set A),
   (1:A)∈S → S⁻¹=S → Subgroup.closure S=⊤ → Bounded S (K:Set A) → zH K S d →
   ∃ N:Subgroup A,N.Normal∧Bounded S (N:Set A)∧N.relIndex K≠0:=by
 induction d with
 | zero=>
  intro A _ K S h1 hi hgen hK hg
  let:=hg.zRj h1 hi hgen
  exact ⟨⊤,inferInstance,zAg K S h1 hi hgen hK,by simp⟩
 | succ d ih=>
  intro A _ K S h1 hi hgen hK hg
  rcases finite_or_infinite (A ⧸ K) with hfin | hinf
  ·let:K.FiniteIndex:=⟨by let:=hfin; exact Nat.card_pos.ne'⟩
   exact ⟨⊤,inferInstance,zAg K S h1 hi hgen hK,by simp⟩
  let:=hinf
  obtain ⟨H,hHi,f,hf,hKf⟩:=vY h1 hi hgen hK hg
  let:=hHi
  let J:=K.subgroupOf H
  obtain ⟨T,hT1,hTi,hTgen,hTb,hKT⟩:=
   kQ K S h1 hi hgen hK H
  have hgT:zH J T (d+1):=hg.zKv h1 H T hTb
  obtain ⟨U,hU1,hUi,hUgen,hUb,hKU⟩:=
   hgT.zCm hT1 hTi hTgen hKT f hf hKf
  have hgU:zH (J.subgroupOf f.ker) U d:=
   hgT.zMj hT1 hTi hTgen f hf hKf U hUb
  obtain ⟨N,hNn,hNb,hNi⟩:=ih f.ker (J.subgroupOf f.ker) U hU1 hUi hUgen
   ⟨1,by simpa only [pow_one] using hKU⟩ hgU
  let:=hNn
  let P:=N.map f.ker.subtype
  have hPL:P≤f.ker:=by rintro _ ⟨n,hn,rfl⟩; exact n.property
  have hPN:f.ker≤Subgroup.normalizer (P:Set H):=kT f.ker N
  have hPb:Bounded T (P:Set H):=Bounded.zQw f.ker.subtype hUb hNb
  have hPi:P.relIndex J≠0:=zFh J f.ker hKf N hNi
  obtain ⟨M,hMn,hMb,hMi⟩:=hgT.zLw hT1 hTi hTgen f hf hKf P hPL hPN hPb hPi
  let:=hMn
  let Q:=M.map H.subtype
  have hQn:H≤Subgroup.normalizer (Q:Set A):=kT H M
  have hQb:Bounded S (Q:Set A):=Bounded.zQw H.subtype hTb hMb
  have hQi:Q.relIndex K≠0:=zDw K H M hMi
  exact hg.zLj h1 hi hgen hK H Q hQn hQb hQi
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical Pointwise
namespace CriticalPercolation.GraphTopology
variable {X:Type*} (Γ:SimpleGraph X)
lemma zFv (ht:∀ u v,∃ g:Γ ≃g Γ,g u=v)
  (o:X) (n:ℕ):zV Γ o (n+1)=zV Γ o 1^(n+1):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  apply Set.Subset.antisymm
  ·intro g hg
   obtain ⟨p,hp⟩:=hg
   rw [pow_succ']
   generalize hx:g o=x at p
   cases p with
   | nil=>
    have hg1:g∈zV Γ o 1:=by
     change g o∈zW Γ o 1
     rw [hx]
     exact qJ Γ o 1
    refine Set.mem_mul.mpr ⟨g,hg1,1,?_,mul_one g⟩
    rw [←ih]
    exact jM Γ o _
   | @cons a b c hab p=>
    obtain ⟨f,hf⟩:=ht o b
    have hfmem:f∈zV Γ o 1:=by
     change f o∈zW Γ o 1
     rw [hf]
     exact ⟨SimpleGraph.Walk.cons hab SimpleGraph.Walk.nil,by simp⟩
    have hrem:f⁻¹*g∈zV Γ o (n+1):=by
     have hwalk:g o∈zW Γ b (n+1):=by
      rw [hx]
      exact ⟨p,by simpa using hp⟩
     have hh:=vR Γ f.symm hwalk
     rw [←hf]at hh
     change f.symm (g o)∈zW Γ o (n+1)
     simpa using hh
    refine Set.mem_mul.mpr ⟨f,hfmem,f⁻¹*g,?_,by simp⟩
    rw [←ih]
    exact hrem
  ·rw [pow_succ',←ih]
   simpa only [show 1+(n+1)=n+1+1 by omega] using
    zCa Γ o 1 (n+1)
lemma zJs (hc:Γ.Connected)
  (ht:∀ u v,∃ g:Γ ≃g Γ,g u=v) (o:X) (g:Γ ≃g Γ) :
  ∃ n:ℕ,g∈zV Γ o 1^(n+1):=by
 obtain ⟨p⟩:=hc o (g o)
 refine ⟨p.length,?_⟩
 rw [←zFv Γ ht]
 exact ⟨p,Nat.le_succ _⟩
lemma zCr (hc:Γ.Connected)
  (ht:∀ u v,∃ g:Γ ≃g Γ,g u=v) (o:X) :
  Subgroup.closure (zV Γ o 1)=⊤:=by
 apply top_unique
 intro g _
 obtain ⟨n,hn⟩:=zJs Γ hc ht o g
 have hpow:∀ k:ℕ,zV Γ o 1^k ⊆
   (Subgroup.closure (zV Γ o 1):Set (Γ ≃g Γ)):=by
  intro k
  induction k with
  | zero=>simp
  | succ k ih=>
   rw [pow_succ]
   rintro a ⟨b,hb,c,hc,rfl⟩
   exact (Subgroup.closure _).mul_mem (ih hb) (Subgroup.subset_closure hc)
 exact hpow (n+1) hn
end CriticalPercolation.GraphTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical Pointwise
namespace CriticalPercolation.GraphTopology
variable {X:Type*} (Γ:SimpleGraph X)
lemma qQ {B:Type*} [Group B]
  (hl:∀ x,(Γ.neighborSet x).Finite)
  (ht:∀ u v,∃ g:Γ ≃g Γ,g u=v) (o:X)
  (f:(Γ ≃g Γ) →* B)
  (hB:(f '' {g:Γ ≃g Γ | g o=o}).Finite) (r:ℕ) :
  (f '' zV Γ o r).ncard ≤
   (zW Γ o r).ncard*(f '' {g:Γ ≃g Γ | g o=o}).ncard:=by
 let a:X → (Γ ≃g Γ):=fun x=>(ht o x).choose
 have ha:∀ x,a x o=x:=fun x=>(ht o x).choose_spec
 let U:=zW Γ o r ×ˢ (f '' {g:Γ ≃g Γ | g o=o})
 let m:X × B → B:=fun z=>f (a z.1)*z.2
 have hU:U.Finite:=(yG Γ hl o r).prod hB
 have hs:f '' zV Γ o r ⊆ m '' U:=by
  rintro b ⟨g,hg,rfl⟩
  refine ⟨(g o,f ((a (g o))⁻¹*g)),⟨hg,?_⟩,?_⟩
  ·refine ⟨(a (g o))⁻¹*g,?_,rfl⟩
   change (a (g o)).symm (g o)=o
   calc
    (a (g o)).symm (g o)=(a (g o)).symm ((a (g o)) o):=
     congrArg (a (g o)).symm (ha (g o)).symm
    _ = o:=(a (g o)).symm_apply_apply o
  ·dsimp only [m]
   rw [←map_mul,mul_inv_cancel_left]
 calc
  (f '' zV Γ o r).ncard ≤ (m '' U).ncard:=
   Set.ncard_le_ncard hs (hU.image m)
  _ ≤ U.ncard:=Set.ncard_image_le hU
  _=(zW Γ o r).ncard*(f '' {g:Γ ≃g Γ | g o=o}).ncard:=
   Set.ncard_prod
theorem zKe
  [TopologicalSpace X] [DiscreteTopology X]
  (hc:Γ.Connected) (hl:∀ x,(Γ.neighborSet x).Finite)
  (ht:∀ u v,∃ g:Γ ≃g Γ,g u=v) (o:X)
  (H:Subgroup (Γ ≃g Γ)) [H.Normal]
  (ho:@IsOpen (Γ ≃g Γ) (jP Γ) (H:Set (Γ ≃g Γ))) :
  let T:=(QuotientGroup.mk' H) '' zV Γ o 1
  ∃ M:ℕ,1≤M∧T.Finite∧(1:(Γ ≃g Γ) ⧸ H)∈T∧T⁻¹=T ∧
   Subgroup.closure T=⊤∧∀ n:ℕ,1≤n →
    (T^n).ncard ≤ (zW Γ o n).ncard*M:=by
 let _:TopologicalSpace (Γ ≃g Γ):=jP Γ
 let _:DiscreteTopology ((Γ ≃g Γ) ⧸ H):=QuotientGroup.discreteTopology ho
 let f:=QuotientGroup.mk' H
 let B:=f '' {g:Γ ≃g Γ | g o=o}
 have hB:B.Finite:=isCompact_iff_finite.mp
  ((zHq Γ hc hl o).image QuotientGroup.continuous_mk)
 have hB1:(1:(Γ ≃g Γ) ⧸ H)∈B:=⟨1,rfl,map_one f⟩
 have hM:1≤B.ncard:=(Set.ncard_pos hB).mpr ⟨1,hB1⟩
 dsimp only
 refine ⟨B.ncard,hM,?_,⟨1,jM Γ o 1,map_one f⟩,?_,?_,?_⟩
 ·exact isCompact_iff_finite.mp
   ((vM Γ hc hl o 1).image QuotientGroup.continuous_mk)
 ·rw [←Set.image_inv]
  congr 1
  ext g
  exact zKs Γ
 ·rw [←MonoidHom.map_closure,zCr Γ hc ht o]
  exact Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective
 ·intro n hn
  rw [←Set.image_pow,←show zV Γ o n=zV Γ o 1^n by
   simpa only [Nat.sub_add_cancel hn] using zFv Γ ht o (n-1)]
  exact qQ Γ hl ht o f hB n
end CriticalPercolation.GraphTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical Pointwise
namespace CriticalPercolation
namespace CompactQuotient
def zEz (A:Type*) [Group A]:Prop:=
 ∃ S:Set A,S.Finite∧(1:A)∈S∧S⁻¹=S∧Subgroup.closure S=⊤ ∧
  ∃ d:ℕ,∀ R:ℕ,∃ n≥R,(S^n).ncard≤n^d
end CompactQuotient
namespace GraphTopology
variable {X:Type*} (Γ:SimpleGraph X)
theorem zAm
  [TopologicalSpace X] [DiscreteTopology X]
  (hc:Γ.Connected) (hl:∀ x,(Γ.neighborSet x).Finite)
  (ht:∀ u v,∃ g:Γ ≃g Γ,g u=v) (o:X) (d:ℕ)
  (hpoly:∀ R:ℕ,∃ n≥R,(zW Γ o n).ncard≤n^d)
  (H:Subgroup (Γ ≃g Γ)) [H.Normal]
  (ho:@IsOpen (Γ ≃g Γ) (jP Γ) (H:Set (Γ ≃g Γ))) :
  CompactQuotient.zEz ((Γ ≃g Γ) ⧸ H):=by
 obtain ⟨M,_,hT,h1,hinv,hgen,hncard⟩:=
  zKe Γ hc hl ht o H ho
 refine ⟨(QuotientGroup.mk' H) '' zV Γ o 1,hT,h1,hinv,hgen,d+1,?_⟩
 intro R
 obtain ⟨n,hn,hp⟩:=hpoly (max R (max M 1))
 have hnR:R≤n:=(le_max_left _ _).trans hn
 have hnM:M≤n:=(le_max_left _ _).trans ((le_max_right _ _).trans hn)
 have hn1:1≤n:=(le_max_right _ _).trans ((le_max_right _ _).trans hn)
 refine ⟨n,hnR,?_⟩
 calc
  (((QuotientGroup.mk' H) '' zV Γ o 1)^n).ncard ≤
    (zW Γ o n).ncard*M:=hncard n hn1
  _ ≤ n^d*M:=Nat.mul_le_mul_right M hp
  _ ≤ n^d*n:=Nat.mul_le_mul_left _ hnM
  _=n^(d+1):=(pow_succ n d).symm
end GraphTopology
end CriticalPercolation
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical
namespace CriticalPercolation.RelativeGrowth
variable {A:Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
lemma zHe (K H:Subgroup A) (hK:IsOpen (K:Set A))
  (hH:IsClosed (H:Set A)) (hi:H.relIndex K≠0):IsOpen (H:Set A):=by
 let J:=H.subgroupOf K
 let:J.FiniteIndex:=⟨hi⟩
 have hJ:IsOpen (J:Set K):=J.isOpen_of_isClosed_of_finiteIndex
  (hH.preimage continuous_subtype_val)
 have hI:IsOpen ((J.map K.subtype):Set A):=hK.isOpenMap_subtype_val _ hJ
 exact Subgroup.isOpen_mono (by rintro _ ⟨k,hk,rfl⟩; exact hk) hI
lemma zBu (K N:Subgroup A) (hK:IsOpen (K:Set A))
  (hi:N.relIndex K≠0):IsOpen (N.topologicalClosure:Set A):=by
 apply zHe K N.topologicalClosure hK N.isClosed_topologicalClosure
 exact fun h=>hi (Subgroup.relIndex_eq_zero_of_le_left N.le_topologicalClosure h)
end CriticalPercolation.RelativeGrowth
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function
open scoped Classical Pointwise
namespace CriticalPercolation.GraphTopology
variable {X:Type*} (Γ:SimpleGraph X)
def yT (o:X):Subgroup (Γ ≃g Γ) where
 carrier:={g | g o=o}
 one_mem':=rfl
 mul_mem':=by intro a b ha hb; change a (b o)=o; rw [hb,ha]
 inv_mem':=by
  intro a ha
  change a.symm o=o
  calc
   a.symm o=a.symm (a o):=congrArg a.symm ha.symm
   _ = o:=a.symm_apply_apply o
@[simp] lemma zNq (o:X) (a:Γ ≃g Γ):a∈yT Γ o ↔ a o=o:=Iff.rfl
def xG (o:X):((Γ ≃g Γ) ⧸ yT Γ o) ↪ X where
 toFun:=Quotient.lift (s:=QuotientGroup.leftRel (yT Γ o)) (fun g:Γ ≃g Γ=>g o) (by
  intro a b hab
  have hab':a⁻¹*b∈yT Γ o:=(QuotientGroup.leftRel_apply).mp hab
  change a.symm (b o)=o at hab'
  have hh:=congrArg a hab'
  simpa using hh.symm)
 inj':=Quotient.ind₂' (by
  intro a b h
  apply QuotientGroup.eq.mpr
  change a.symm (b o)=o
  change a o=b o at h
  rw [←h]
  exact a.symm_apply_apply o)
@[simp] lemma zSp (o:X) (g:Γ ≃g Γ) :
  xG Γ o (QuotientGroup.mk g)=g o:=rfl
lemma zCb (o:X) (n:ℕ) :
  zV Γ o 1^n⊆zV Γ o n:=by
 induction n with
 | zero=>
  intro g hg
  have he:g=1:=by simpa only [pow_zero,Set.mem_one] using hg
  subst g
  exact jM Γ o 0
 | succ n ih=>
  rw [pow_succ]
  exact (Set.mul_subset_mul_right ih).trans (zCa Γ o n 1)
lemma jF (o:X) (n:ℕ) :
  xG Γ o '' RelativeGrowth.ball (yT Γ o) (zV Γ o 1) n
   ⊆zW Γ o n:=by
 rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
 exact zCb Γ o n hg
lemma zHj (hl:∀ x,(Γ.neighborSet x).Finite) (o:X) (d:ℕ)
  (hpoly:∀ R:ℕ,∃ n≥R,(zW Γ o n).ncard≤n^d) :
  RelativeGrowth.zH (yT Γ o) (zV Γ o 1) d:=by
 have hf (n:ℕ):(RelativeGrowth.ball (yT Γ o) (zV Γ o 1) n).Finite:=by
  apply Set.Finite.of_finite_image (f:=xG Γ o)
  ·exact (yG Γ hl o n).subset (jF Γ o n)
  ·exact (xG Γ o).injective.injOn
 refine ⟨hf,1,?_⟩
 intro R
 obtain ⟨n,hn,hb⟩:=hpoly R
 refine ⟨n,hn,?_⟩
 rw [one_mul]
 apply le_trans _ hb
 rw [←Set.ncard_image_of_injective _ (xG Γ o).injective]
 exact Set.ncard_le_ncard (jF Γ o n) (yG Γ hl o n)
lemma zKk (o:X) :
  RelativeGrowth.Bounded (zV Γ o 1) (yT Γ o:Set (Γ ≃g Γ)):=by
 refine ⟨1,?_⟩
 rw [pow_one]
 intro g hg
 change g o∈zW Γ o 1
 rw [(zNq Γ o g).mp hg]
 exact qJ Γ o 1
end CriticalPercolation.GraphTopology
end
end
end OAI
end
section
namespace OAI
section
noncomputable section
open Set Function Topology
open scoped Classical Pointwise
namespace CriticalPercolation.GraphTopology
variable {X:Type*} (Γ:SimpleGraph X)
theorem qT
  [TopologicalSpace X] [DiscreteTopology X]
  (hc:Γ.Connected) (hl:∀ x,(Γ.neighborSet x).Finite)
  (ht:∀ u v,∃ g:Γ ≃g Γ,g u=v) (o:X) (d:ℕ)
  (hpoly:∀ R:ℕ,∃ n≥R,(zW Γ o n).ncard≤n^d) :
  let _:TopologicalSpace (Γ ≃g Γ):=jP Γ
  ∃ H:Subgroup (Γ ≃g Γ),H.Normal∧IsCompact (H:Set (Γ ≃g Γ))∧IsOpen (H:Set (Γ ≃g Γ)):=by
 let _:TopologicalSpace (Γ ≃g Γ):=jP Γ
 let K:=yT Γ o
 let S:=zV Γ o 1
 have h1:(1:Γ ≃g Γ)∈S:=jM Γ o 1
 have hi:S⁻¹=S:=by ext g; exact zKs Γ
 have hgen:Subgroup.closure S=⊤:=zCr Γ hc ht o
 obtain ⟨N,hNn,hNb,hNi⟩:=RelativeGrowth.zGk d
  (Γ ≃g Γ) K S h1 hi hgen (zKk Γ o) (zHj Γ hl o d hpoly)
 let:=hNn
 let H:=N.topologicalClosure
 have hHn:H.Normal:=Subgroup.is_normal_topologicalClosure N
 have hcH:IsCompact (H:Set (Γ ≃g Γ)):=by
  obtain ⟨n,hn⟩:=hNb
  have hNs:(N:Set (Γ ≃g Γ))⊆zV Γ o n:=hn.trans (zCb Γ o n)
  apply (vM Γ hc hl o n).of_isClosed_subset N.isClosed_topologicalClosure
  exact closure_minimal hNs (zJj Γ o _)
 have hoH:IsOpen (H:Set (Γ ≃g Γ)):=
  RelativeGrowth.zBu K N (zRu Γ o) hNi
 exact ⟨H,hHn,hcH,hoH⟩
end CriticalPercolation.GraphTopology
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical commutatorElement
namespace CriticalPercolation
variable {G Q:Type*} [Group G] [Group Q]
theorem zBc [Group.FG G] [Finite Q]
  (H:Subgroup G) (f:H →* Q) (hf:Surjective f)
  (hker:f.ker.map H.subtype≤Subgroup.center G)
  (hc:⁅(⊤:Subgroup G),H⁆≤Subgroup.center G) :
  ((⁅(⊤:Subgroup G),H⁆:Subgroup G):Set G).Finite:=by
 let C:=⁅(⊤:Subgroup G),H⁆
 let _:CommGroup C:={
  (inferInstance:Group C) with
  mul_comm:=fun a b=>Subtype.ext (Subgroup.mem_center_iff.mp (hc b.property) a.val) }
 let _:Group.FG C:=(Group.fg_iff_subgroup_fg C).mpr
  (jQ H f hf hker hc)
 have hpair (a:G) (b:H):IsOfFinOrder (⁅a,(b:G)⁆):=by
  let t:H →* G:={
   toFun:=fun b=>⁅a,(b:G)⁆
   map_one':=by simp
   map_mul':=by
    intro b d
    change ⁅a,(b:G)*(d:G)⁆=⁅a,(b:G)⁆*⁅a,(d:G)⁆
    rw [commutatorElement_mul_right_eq_mul_conj]
    have hd:=hc (Subgroup.commutator_mem_commutator (H₁:=(⊤:Subgroup G))
     (by trivial) d.property:⁅a,(d:G)⁆∈C)
    calc
     ⁅a,(b:G)⁆*(b:G)*⁅a,(d:G)⁆*(b:G)⁻¹ =
      ⁅a,(b:G)⁆*((b:G)*⁅a,(d:G)⁆)*(b:G)⁻¹:=by group
     _ = ⁅a,(b:G)⁆*(⁅a,(d:G)⁆*(b:G))*(b:G)⁻¹:=by
      rw [Subgroup.mem_center_iff.mp hd (b:G)]
     _=_:=by group }
  obtain ⟨m,hm,he⟩:=(isOfFinOrder_of_finite (f b)).exists_pow_eq_one
  have hb:b^m∈f.ker:=by change f (b^m)=1; rwa [map_pow]
  have hz:((b^m:H):G)∈Subgroup.center G:=hker ⟨b^m,hb,rfl⟩
  have heq:t (b^m)=1:=commutatorElement_eq_one_iff_mul_comm.mpr
   (Subgroup.mem_center_iff.mp hz a)
  rw [map_pow]at heq
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,heq⟩
 have ht:C≤(CommGroup.torsion C).map C.subtype:=by
  apply Subgroup.commutator_le.mpr
  intro a _ b hb
  let c:C:=⟨⁅a,b⁆,Subgroup.commutator_mem_commutator (by trivial) hb⟩
  refine ⟨c,?_,rfl⟩
  change IsOfFinOrder c
  obtain ⟨m,hm,he⟩:=(hpair a ⟨b,hb⟩).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m,hm,Subtype.ext he⟩
 let _:Finite C:=CommGroup.finite_of_fg_isMulTorsion C (fun c=>by
  obtain ⟨d,hd,he⟩:=ht c.property
  have hcd:d=c:=Subtype.ext he
  change IsOfFinOrder d at hd
  exact hcd ▸ hd)
 exact Set.toFinite _
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical commutatorElement
namespace CriticalPercolation
variable (G:Type*) [Group G]
theorem zQh [Group.FG G] [Finite (yX G 0)] (n:ℕ) :
  Finite (yX G n):=by
 induction n with
 | zero=>infer_instance
 | succ n ih=>
  let N:=(⊤:Subgroup G).lowerCentralSeries (n+1)
  let M:=(⊤:Subgroup G).lowerCentralSeries (n+2)
  let π:=QuotientGroup.mk' M
  let σ:=QuotientGroup.mk' N
  have hMN:M≤N:=(⊤:Subgroup G).lowerCentralSeries_antitone (by omega)
  let q:(G ⧸ M) →* (G ⧸ N):=QuotientGroup.lift M σ (by
   rw [QuotientGroup.ker_mk']; exact hMN)
  have hq (g:G):q (π g)=σ g:=rfl
  let H:=((⊤:Subgroup G).lowerCentralSeries n).map π
  let f:H →* yX G n:={
   toFun:=fun h=>⟨q h.val,by
    obtain ⟨g,hg,he⟩:=h.property
    exact ⟨g,hg,by change σ g=q h.val; rw [←he,hq]⟩⟩
   map_one':=by apply Subtype.ext; exact q.map_one
   map_mul':=by intros; apply Subtype.ext; exact q.map_mul _ _ }
  have hf:Surjective f:=by
   rintro ⟨x,g,hg,rfl⟩
   exact ⟨⟨π g,⟨g,hg,rfl⟩⟩,rfl⟩
  have hker:f.ker.map H.subtype≤Subgroup.center (G ⧸ M):=by
   rintro x ⟨h,hh,rfl⟩
   obtain ⟨g,hg,he⟩:=h.property
   apply vW G (n+1)
   refine ⟨g,?_,he⟩
   have heq:σ g=1:=by
    rw [←hq,he]
    exact congrArg Subtype.val hh
   change g∈N
   rw [←QuotientGroup.ker_mk' N]
   exact heq
  have hcomm:⁅(⊤:Subgroup (G ⧸ M)),H⁆=yX G (n+1):=by
   have hπ:(⊤:Subgroup G).map π=⊤:=
    Subgroup.map_top_of_surjective π QuotientGroup.mk_surjective
   change ⁅⊤,((⊤:Subgroup G).lowerCentralSeries n).map π⁆=
    ((⊤:Subgroup G).lowerCentralSeries (n+1)).map π
   rw [←hπ,←Subgroup.map_commutator,Subgroup.commutator_comm,
    ←Subgroup.lowerCentralSeries_succ]
  let _:=ih
  have hfin:=zBc H f hf hker
   (hcomm ▸ vW G (n+1))
  rw [hcomm]at hfin
  exact hfin.to_subtype
end CriticalPercolation
end
end
end
end OAI
end
section
namespace OAI
section
section
noncomputable section
open Set Function
open scoped Classical
namespace CriticalPercolation
theorem zCj (G:Type*) [Group G]
  [Group.IsNilpotent G] (hfin:∀ n,Finite (yX G n)):Finite G:=by
 obtain ⟨c,hc⟩:=Subgroup.nilpotent_iff_lowerCentralSeries.mp
  (inferInstance:Group.IsNilpotent G)
 let L:=fun n=>(⊤:Subgroup G).lowerCentralSeries n
 have step (n:ℕ) (hn:Finite (L (n+1))):Finite (L n):=by
  let F:=yX G n
  let _:Finite F:=hfin n
  let q:=QuotientGroup.mk' (L (n+1))
  let f:L n →* F:={
   toFun:=fun x=>⟨q x.val,⟨x.val,x.property,rfl⟩⟩
   map_one':=by apply Subtype.ext; exact q.map_one
   map_mul':=by intros; apply Subtype.ext; exact q.map_mul _ _ }
  have hemem (x:L n):x∈f.ker ↔ x.val∈L (n+1):=by
   change f x=1 ↔ _
   rw [Subtype.ext_iff]
   change q x.val=1 ↔ _
   exact QuotientGroup.eq_one_iff _
  let e:L (n+1) ≃ f.ker:={
   toFun:=fun x=>⟨⟨x.val,
    (⊤:Subgroup G).lowerCentralSeries_antitone (Nat.le_succ n) x.property⟩,
    (hemem _).mpr x.property⟩
   invFun:=fun x=>⟨x.val.val,(hemem _).mp x.property⟩
   left_inv:=by intro x; rfl
   right_inv:=by intro x; rfl }
  let _:Finite f.ker:=Finite.of_equiv _ e
  exact f.finite_iff_finite_ker_range.mpr ⟨inferInstance,inferInstance⟩
 have base:Finite (L c):=by
  change Finite ((⊤:Subgroup G).lowerCentralSeries c)
  rw [hc]
  infer_instance
 have hall:∀ k,Finite (L (c-k)):=by
  intro k
  induction k with
  | zero=>simpa using base
  | succ k ih=>
   by_cases hk:k<c
   ·have he:c-k=(c-(k+1))+1:=by omega
    rw [he]at ih
    exact step _ ih
   ·simpa [Nat.sub_eq_zero_of_le (by omega:c≤k),
     Nat.sub_eq_zero_of_le (by omega:c≤k+1)] using ih
 have h:Finite (⊤:Subgroup G):=by simpa [L] using hall c
 let _:=h
 exact Finite.of_equiv _ (Subgroup.topEquiv:(⊤:Subgroup G) ≃* G).toEquiv
theorem qN (G:Type*) [Group G]
  [Group.FG G] [Group.IsNilpotent G] [Finite (Abelianization G)]:Finite G:=by
 have he:(⊤:Subgroup G).lowerCentralSeries 1=commutator G:=
  Subgroup.top_lowerCentralSeries_one
 let _:Finite (G ⧸ (⊤:Subgroup G).lowerCentralSeries 1):=by
  rw [he]
  exact (inferInstance:Finite (Abelianization G))
 let _:Finite (yX G 0):=inferInstance
 exact zCj G (zQh G)
end CriticalPercolation
end
end
end
end OAI
end
section
namespace Mo510858
open Filter Finset
lemma zSw (w V:ℕ → ℝ) (K:ℕ) (hK:0 < K) (R0:ℕ) (β:ℝ) (hβ1:1 ≤ β) (hβ2:β ≤ 2)
    (hw:∀ m,0 ≤ w m) (hw2:∀ m,w m ≤ 2) (hmono:∀ m,w (m+1) ≤ w m)
    (hV:∀ r:ℕ,R0 ≤ r → (r:ℝ)^(2*β) ≤ V r)
    (hN:∀ m r:ℕ,1 ≤ r → w m ≤ K*(r:ℝ)^2*(w m-w (m+1))+8/V r) :
    ∃ C:ℝ,0 < C∧∀ m:ℕ,w m ≤ C*((m:ℝ)+1)^(-β):=by
  let L:ℕ:=4*K
  have hL:0 < L:=by positivity
  let M:ℕ:=L*(R0+1)^2
  let C:ℝ:=2*((M:ℝ)+1)^β+16*(4*(L:ℝ))^β
  have hLr:(0:ℝ) < L:=by exact_mod_cast hL
  have hC:0 < C:=by positivity
  refine ⟨C,hC,?_⟩
  have small:∀ m:ℕ,m ≤ M → w m ≤ C*((m:ℝ)+1)^(-β):=by
    intro m hm
    have h1:(0:ℝ) < ((m:ℝ)+1)^β:=by positivity
    rw [Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ h1]
    have h2:((m:ℝ)+1)^β ≤ ((M:ℝ)+1)^β:=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.succ_le_succ hm) (by linarith)
    calc w m*((m:ℝ)+1)^β ≤ 2*((M:ℝ)+1)^β:=mul_le_mul (hw2 m) h2 h1.le (by norm_num)
      _ ≤ C:=le_add_of_nonneg_right (by positivity)
  intro m
  induction m with
  | zero=>exact small 0 (Nat.zero_le _)
  | succ m ih=>
    by_cases hm:m+1 ≤ M
    · exact small (m+1) hm
    push Not at hm
    set φ:ℝ:=C*(((m+1:ℕ):ℝ)+1)^(-β) with hφ
    by_cases hle:w m ≤ φ
    · exact (hmono m).trans hle
    push Not at hle
    have hm2:((m+1:ℕ):ℝ)+1=((m+2:ℕ):ℝ):=by push_cast; ring
    let r:=Nat.sqrt ((m+2)/L)
    have hrR:R0+1 ≤ r:=by
      apply Nat.le_sqrt'.mpr
      apply (Nat.le_div_iff_mul_le hL).mpr
      have:(R0+1)^2*L=M:=by simp only [M]; ring
      omega
    have hr1:1 ≤ r:=by omega
    have hrup:L*r^2 ≤ m+2:=by
      calc L*r^2 ≤ L*((m+2)/L):=Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
        _ ≤ m+2:=Nat.mul_div_le _ _
    have hrlo:m+2 ≤ 4*L*r^2:=by
      have h1:(m+2)/L < (r+1)^2:=Nat.lt_succ_sqrt' _
      have h2:m+2 < L*(r+1)^2:=by
        rw [mul_comm]; exact (Nat.div_lt_iff_lt_mul hL).mp h1
      have h3:(r+1)^2 ≤ 4*r^2:=by nlinarith
      calc m+2 ≤ L*(r+1)^2:=h2.le
        _ ≤ L*(4*r^2):=Nat.mul_le_mul_left _ h3
        _=4*L*r^2:=by ring
    have hrr:(0:ℝ) < r:=by exact_mod_cast hr1
    have hmr:(0:ℝ) < ((m+2:ℕ):ℝ):=by positivity
    have hVr:((m+2:ℕ):ℝ)^β ≤ (4*(L:ℝ))^β*V r:=by
      have h1:((m+2:ℕ):ℝ) ≤ 4*(L:ℝ)*(r:ℝ)^2:=by exact_mod_cast hrlo
      calc ((m+2:ℕ):ℝ)^β ≤ (4*(L:ℝ)*(r:ℝ)^2)^β:=Real.rpow_le_rpow hmr.le h1 (by linarith)
        _=(4*(L:ℝ))^β*(r:ℝ)^(2*β):=by
          rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_natCast,← Real.rpow_mul hrr.le]
          norm_num
        _ ≤ _:=mul_le_mul_of_nonneg_left (hV r (by omega)) (by positivity)
    have hVpos:0 < V r:=lt_of_lt_of_le (by positivity) (hV r (by omega))
    have hhalf:8/V r ≤ w m/2:=by
      have h1:16/V r ≤ φ:=by
        rw [hφ,hm2,Real.rpow_neg hmr.le,← div_eq_mul_inv,div_le_div_iff₀ hVpos (by positivity)]
        calc 16*((m+2:ℕ):ℝ)^β ≤ 16*((4*(L:ℝ))^β*V r):=by linarith
          _=(16*(4*(L:ℝ))^β)*V r:=by ring
          _ ≤ C*V r:=mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hVpos.le
      have h2:8/V r=16/V r/2:=by ring
      rw [h2]; linarith
    have hstep:=hN m r hr1
    have hKr:(0:ℝ) < K:=by exact_mod_cast hK
    have hdrop:w m ≤ ((m+2:ℕ):ℝ)/2*(w m-w (m+1)):=by
      have h1:2*(K*(r:ℝ)^2) ≤ ((m+2:ℕ):ℝ)/2:=by
        have:((4*K:ℕ):ℝ)*(r:ℝ)^2 ≤ ((m+2:ℕ):ℝ):=by exact_mod_cast hrup
        push_cast at this ⊢
        linarith
      have h2:=mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr (hmono m))
      linarith
    have hmul:w (m+1) ≤ w m*(1-2/((m+2:ℕ):ℝ)):=by
      have:2/((m+2:ℕ):ℝ)*w m ≤ w m-w (m+1):=by
        rw [div_mul_eq_mul_div,div_le_iff₀ hmr]; linarith
      linarith
    have hbern:1-2/((m+2:ℕ):ℝ) ≤ (((m:ℝ)+1)/((m+2:ℕ):ℝ))^β:=by
      have h1:((m:ℝ)+1)/((m+2:ℕ):ℝ)=1+(-(1/((m+2:ℕ):ℝ))):=by
        field_simp; push_cast; ring
      have h3:1/((m+2:ℕ):ℝ) ≤ 1:=by
        rw [div_le_one hmr]; push_cast; linarith [(Nat.cast_nonneg m:(0:ℝ) ≤ m)]
      have h2:=one_add_mul_self_le_rpow_one_add (s:=-(1/((m+2:ℕ):ℝ))) (by linarith) hβ1
      rw [h1]
      refine le_trans ?_ h2
      have h4:(0:ℝ) < 1/((m+2:ℕ):ℝ):=by positivity
      have h5:2/((m+2:ℕ):ℝ)=2*(1/((m+2:ℕ):ℝ)):=by ring
      rw [h5]
      nlinarith
    calc w (m+1) ≤ w m*(1-2/((m+2:ℕ):ℝ)):=hmul
      _ ≤ w m*(((m:ℝ)+1)/((m+2:ℕ):ℝ))^β:=mul_le_mul_of_nonneg_left hbern (hw m)
      _ ≤ (C*((m:ℝ)+1)^(-β))*(((m:ℝ)+1)/((m+2:ℕ):ℝ))^β:=
          mul_le_mul_of_nonneg_right ih (by positivity)
      _=φ:=by
          have hm1:(0:ℝ) < (m:ℝ)+1:=by positivity
          rw [hφ,hm2,Real.div_rpow hm1.le hmr.le,Real.rpow_neg hm1.le,Real.rpow_neg hmr.le]
          field_simp
lemma zTu (s:ℝ) (hs:0 < s) (hs1:s ≤ 1) (n:ℕ) :
  ∑ i∈Icc 1 n,(i:ℝ)^(s-1) ≤ (n:ℝ)^s/s:=by
 induction n with
 | zero=>simp; positivity
 | succ n ih=>
  rw [Finset.sum_Icc_succ_top (by omega)]
  have hn:(0:ℝ) < ((n+1:ℕ):ℝ):=by positivity
  have h1:((n:ℝ)/((n+1:ℕ):ℝ))^s ≤ 1-s/((n+1:ℕ):ℝ):=by
   have h2:(n:ℝ)/((n+1:ℕ):ℝ)=1+(-(1/((n+1:ℕ):ℝ))):=by
    field_simp; push_cast; ring
   have h3:1/((n+1:ℕ):ℝ) ≤ 1:=by
    rw [div_le_one hn]; push_cast; linarith [(Nat.cast_nonneg n:(0:ℝ) ≤ n)]
   have:=_root_.rpow_one_add_le_one_add_mul_self (s:=-(1/((n+1:ℕ):ℝ))) (by linarith) hs.le hs1
   rw [h2]; refine this.trans (le_of_eq ?_); ring
  rw [Real.div_rpow (Nat.cast_nonneg _) hn.le]at h1
  have h4:((n+1:ℕ):ℝ)^(s-1)=((n+1:ℕ):ℝ)^s/((n+1:ℕ):ℝ):=Real.rpow_sub_one hn.ne' s
  have hp:(0:ℝ) < ((n+1:ℕ):ℝ)^s:=by positivity
  rw [div_le_iff₀ hp]at h1
  rw [h4]
  have h5:(n:ℝ)^s/s ≤ (1-s/((n+1:ℕ):ℝ))*((n+1:ℕ):ℝ)^s/s:=by gcongr
  have h6:(1-s/((n+1:ℕ):ℝ))*((n+1:ℕ):ℝ)^s/s+((n+1:ℕ):ℝ)^s/((n+1:ℕ):ℝ)=((n+1:ℕ):ℝ)^s/s:=by
   field_simp; ring
  linarith
lemma zSk (I:ℕ → ℝ) (c α:ℝ) (hc:0 < c) (hI:∀ᶠ n:ℕ in atTop,c*(n:ℝ)^α ≤ I n)
  (C γ:ℝ) (hγ:γ < α) (hu:∀ n,1 ≤ n → I n ≤ C*(n:ℝ)^γ):False:=by
 have ht:Tendsto (fun n:ℕ=>(n:ℝ)^(α-γ)) atTop atTop:=
  (tendsto_rpow_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
 obtain ⟨n,h1,h2,h3⟩:=(hI.and ((ht.eventually_gt_atTop (C/c)).and (eventually_ge_atTop 1))).exists
 have hn:(0:ℝ) < n:=by exact_mod_cast h3
 have h4:=h1.trans (hu n h3)
 rw [Real.rpow_sub hn,div_lt_div_iff₀ hc (by positivity)]at h2
 linarith
end Mo510858
end
section
noncomputable section
namespace Mo510858
open OAI OAI.CriticalPercolation OAI.CriticalPercolation.HomogeneousAnalysis OAI.ActionOrbitTransport
open scoped Classical
variable {X:Type*} (W:zS X)
def avg (f:X → ℝ) (x:X):ℝ:=(∑ y∈W.zC x,f y)/W.degree
def pr:ℕ → X → ℝ
 | 0=>fun x=>if x=W.root then 1 else 0
 | n+1=>avg W (pr n)
def ip (f g:X → ℝ):ℝ:=∑' x,f x*g x
lemma zAa {f:X → ℝ} (g:X → ℝ) {B:Finset X} (hf:∀ x,x ∉ B → f x=0) :
  ip f g=∑ x∈B,f x*g x:=
 tsum_eq_sum (fun x hx=>by rw [hf x hx,zero_mul])
lemma zTw (f:X → ℝ) {S:Finset X} (hS:∀ x,x ∉ S → f x=0) (x:X) :
  ∑ y∈W.zC x,f y=∑ y∈S,if W.graph.Adj x y then f y else 0:=by
 rw [← Finset.sum_filter]
 symm
 apply Finset.sum_subset
 ·intro y hy; exact W.zQ.mpr (Finset.mem_filter.mp hy).2
 ·intro y hy hn
  apply hS
  intro hy'
  exact hn (Finset.mem_filter.mpr ⟨hy',W.zQ.mp hy⟩)
lemma zTm (f g:X → ℝ) {S:Finset X} (hS:∀ x,x ∉ S → f x=0) :
  ip (avg W f) g=ip f (avg W g):=by
 let B:=S.biUnion W.zC
 have hB:∀ x,x ∉ B → avg W f x=0:=by
  intro x hx
  unfold avg
  rw [Finset.sum_eq_zero,zero_div]
  intro y hy
  apply hS
  intro hyS
  exact hx (Finset.mem_biUnion.mpr ⟨y,hyS,W.zQ.mpr (W.zQ.mp hy).symm⟩)
 rw [zAa g hB,zAa (avg W g) hS]
 have h1:∀ x∈B,avg W f x*g x =
   ∑ y∈S,(if W.graph.Adj x y then f y*g x/W.degree else 0):=by
  intro x _
  unfold avg
  rw [zTw W f hS,Finset.sum_div,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  split_ifs <;> ring
 rw [Finset.sum_congr rfl h1,Finset.sum_comm]
 apply Finset.sum_congr rfl
 intro y hy
 unfold avg
 rw [mul_div_assoc',Finset.mul_sum,Finset.sum_div,← Finset.sum_filter]
 apply Finset.sum_congr
 ·ext x
  simp only [Finset.mem_filter,W.zQ]
  constructor
  ·exact fun h=>h.2.symm
  ·exact fun h=>⟨Finset.mem_biUnion.mpr ⟨y,hy,W.zQ.mpr h⟩,h.symm⟩
 ·intros; rfl
lemma zLu {n:ℕ} {x y:X} (hy:y∈W.ball n) (h:W.graph.Adj x y):x∈W.ball (n+1):=by
 have h1:=W.length_le_iff.mpr hy
 have h2:=(W.zKc h).1
 exact W.length_le_iff.mp (by omega)
lemma uD (n:ℕ):∀ x,x ∉ W.ball n → pr W n x=0:=by
 induction n with
 | zero=>
  intro x hx
  have:x ≠ W.root:=by rintro rfl; exact hx (W.wW _ _)
  simp [pr,this]
 | succ n ih=>
  intro x hx
  change avg W (pr W n) x=0
  unfold avg
  rw [Finset.sum_eq_zero,zero_div]
  intro y hy
  apply ih
  intro hyS
  exact hx (zLu W hyS (W.zQ.mp hy))
lemma xQ (n:ℕ) (x:X):0 ≤ pr W n x:=by
 induction n generalizing x with
 | zero=>simp only [pr]; split_ifs <;> norm_num
 | succ n ih=>exact div_nonneg (Finset.sum_nonneg fun y _=>ih y) (Nat.cast_nonneg _)
lemma zQa (f:X → ℝ) {S B:Finset X} (hS:∀ x,x ∉ S → f x=0)
  (hB:∀ y∈S,W.zC y ⊆ B) :
  ∑ x∈B,∑ y∈W.zC x,f y=W.degree*∑ y∈S,f y:=by
 simp_rw [zTw W f hS]
 rw [Finset.sum_comm,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro y hy
 rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,show W.degree=(W.zC y).card from (W.yY y).symm]
 congr 2
 congr 1
 ext x
 simp only [Finset.mem_filter,W.zQ]
 exact ⟨fun h=>h.2.symm,fun h=>⟨hB y hy (W.zQ.mpr h),h.symm⟩⟩
lemma zTe {m:ℕ} {F:Finset X} (hF:W.ball (m+1) ⊆ F):∀ y∈W.ball m,W.zC y ⊆ F:=by
 intro y hy x hx
 exact hF (zLu W hy (W.zQ.mp hx).symm)
lemma zTj (hd:0 < W.degree) (n:ℕ):∑ x∈W.ball n,pr W n x=1:=by
 induction n with
 | zero=>
  rw [Finset.sum_eq_single W.root]
  ·simp [pr]
  ·intro x _ hx; simp [pr,hx]
  ·intro h; exact absurd (W.wW _ _) h
 | succ n ih=>
  change ∑ x∈W.ball (n+1),avg W (pr W n) x=1
  unfold avg
  rw [← Finset.sum_div,zQa W _ (uD W n) (zTe W subset_rfl),ih,mul_one]
  exact div_self (by exact_mod_cast hd.ne')
def q (n:ℕ):ℝ:=pr W n W.root
lemma zGm (n:ℕ):0 ≤ q W n:=xQ W n _
lemma zTc (hd:0 < W.degree) (n:ℕ):q W n ≤ 1:=by
 rw [← zTj W hd n]
 exact Finset.single_le_sum (f:=pr W n) (fun x _=>xQ W n x) (W.wW _ _)
lemma zUf (i j:ℕ):ip (pr W i) (pr W j)=q W (i+j):=by
 induction i generalizing j with
 | zero=>
  rw [zAa _ (uD W 0),Finset.sum_eq_single W.root]
  ·simp [pr,q]
  ·intro x _ hx; simp [pr,hx]
  ·intro h; exact absurd (W.wW _ _) h
 | succ i ih=>
  change ip (avg W (pr W i)) _=_
  rw [zTm W _ _ (uD W i)]
  change ip (pr W i) (pr W (j+1))=_
  rw [ih]; congr 1; omega
lemma zUi (hd:0 < W.degree) (f:X → ℝ) {m:ℕ} {F:Finset X} (hf:∀ x,x ∉ W.ball m → f x=0)
  (hF:W.ball (m+1) ⊆ F) :
  W.energy F f=2*W.degree*(ip f f-ip f (avg W f)):=by
 have hdr:(W.degree:ℝ) ≠ 0:=by exact_mod_cast hd.ne'
 have hfF:∀ x,x ∉ F → f x=0:=fun x hx=>hf x (fun h=>hx (hF (W.ball_mono (Nat.le_succ m) h)))
 have hsq:∀ x,x ∉ W.ball m → f x^2=0:=fun x hx=>by rw [hf x hx]; ring
 have h1:∀ x∈F,∑ y∈W.zC x,(f y-f x)^2 =
   ∑ y∈W.zC x,f y^2-2*W.degree*(f x*avg W f x)+W.degree*(f x*f x):=by
  intro x _
  have h2:∀ y∈W.zC x,(f y-f x)^2=f y^2-2*f x*f y+f x*f x:=by
   intros; ring
  rw [Finset.sum_congr rfl h2,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,
   nsmul_eq_mul,W.yY,← Finset.mul_sum]
  unfold avg
  field_simp
 unfold zS.energy
 rw [Finset.sum_congr rfl h1,Finset.sum_add_distrib,Finset.sum_sub_distrib,
  zQa W (fun y=>f y^2) hsq (zTe W hF),← Finset.mul_sum,← Finset.mul_sum,
  zAa f hfF,zAa (avg W f) hfF]
 have h3:∑ y∈W.ball m,f y^2=∑ x∈F,f x*f x:=by
  rw [← Finset.sum_subset ((W.ball_mono (Nat.le_succ m)).trans hF) (fun x _ hx=>by rw [hf x hx,zero_mul])]
  exact Finset.sum_congr rfl fun x _=>by ring
 rw [h3]; ring
lemma zTr (hun:∀ x y,zK W.Aut X x y=zK W.Aut X y x)
  (u:X → ℝ) (R r:ℕ) :
  ∑ x∈W.ball R,∑ y∈W.zD x r,(u y-u x)^2 ≤
   (r:ℝ)^2*(W.ball r).card*W.energy (W.ball (R+r)) u:=by
 obtain ⟨H,hH,hHF,t,htm,hts⟩:=jJ (G:=W.zGb)
  (W.ball r:Set X) (W.ball r).finite_toSet (W.zAu r)
 let:=hH
 let:=hHF
 have hav (b:X) (hb:b∈W.ball r) :
   (∑ x∈W.ball R,∑ h:H,(u (W.frame x (t h•b))-u x)^2) ≤
    (r:ℝ)^2*(Fintype.card H:ℝ)*W.energy (W.ball (R+r)) u:=by
  obtain ⟨p,hp⟩:=W.wF.mp hb
  exact W.zFt hun r t htm hts b p hp R u
 have heq (x:X) (h:H):∑ y∈W.zD x r,(u y-u x)^2 =
   ∑ b∈W.ball r,(u (W.frame x (t h•b))-u x)^2:=by
  have ha:(W.frame x*(t h).val) W.root=x:=by
   change W.frame x ((t h).val W.root)=x
   rw [show (t h).val W.root=W.root from (t h).property,W.kL]
  have him:W.zD x r=(W.ball r).image (W.frame x*(t h).val):=by
   rw [W.yH,ha]
  rw [him,Finset.sum_image]
  ·rfl
  ·intro b _ c _ he; exact (W.frame x*(t h).val).injective he
 have hs:=Finset.sum_le_sum hav
 rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_comm]at hs
 have hs2:∑ x∈W.ball R,∑ b∈W.ball r,∑ h:H,(u (W.frame x (t h•b))-u x)^2 =
   (Fintype.card H:ℝ)*∑ x∈W.ball R,∑ y∈W.zD x r,(u y-u x)^2:=by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm,Finset.sum_congr rfl (fun h _=>(heq x h).symm),Finset.sum_const,
   Finset.card_univ,nsmul_eq_mul]
 rw [hs2]at hs
 have hpos:(0:ℝ) < Fintype.card H:=by exact_mod_cast Fintype.card_pos
 refine le_of_mul_le_mul_left (hs.trans (le_of_eq ?_)) hpos
 ring
lemma zUy (hun:∀ x y,zK W.Aut X x y=zK W.Aut X y x)
    (f:X → ℝ) (hf0:∀ x,0 ≤ f x) {m:ℕ} (hf:∀ x,x ∉ W.ball m → f x=0) (r:ℕ) :
    ip f f ≤ 2*(r:ℝ)^2*W.energy (W.ball (m+r+r)) f+2*(∑ x∈W.ball m,f x)^2/(W.ball r).card:=by
  set V:ℝ:=((W.ball r).card:ℝ) with hVdef
  set s:=∑ x∈W.ball m,f x with hs
  have hV:0 < V:=Nat.cast_pos.mpr (W.xH r)
  have hs0:0 ≤ s:=Finset.sum_nonneg fun x _=>hf0 x
  let a:X → ℝ:=fun x=>(∑ y∈W.zD x r,f y)/V
  have hsub:W.ball m ⊆ W.ball (m+r):=W.ball_mono (Nat.le_add_right _ _)
  have ha0:∀ x,0 ≤ a x:=fun x=>div_nonneg (Finset.sum_nonneg fun y _=>hf0 y) hV.le
  have hind (x:X):∑ y∈W.zD x r,f y=∑ y∈W.ball m,if y∈W.zD x r then f y else 0:=by
    rw [← Finset.sum_filter]
    symm
    apply Finset.sum_subset
    · intro y hy; exact (Finset.mem_filter.mp hy).2
    · intro y hy hn
      exact hf y (fun h=>hn (Finset.mem_filter.mpr ⟨h,hy⟩))
  have ha1:∀ x,a x ≤ s/V:=by
    intro x
    refine div_le_div_of_nonneg_right ?_ hV.le
    rw [hind x]
    exact Finset.sum_le_sum fun y _=>by split_ifs <;> [exact le_rfl; exact hf0 y]
  have ha2:∑ x∈W.ball (m+r),a x ≤ s:=by
    simp only [a]
    rw [← Finset.sum_div,div_le_iff₀ hV]
    simp_rw [hind]
    rw [Finset.sum_comm,hs,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro y _
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]
    apply mul_le_mul_of_nonneg_left _ (hf0 y)
    rw [hVdef,← W.jN y r]
    exact_mod_cast Finset.card_le_card (fun x hx=>W.vJ (Finset.mem_filter.mp hx).2)
  have ha3:∑ x∈W.ball (m+r),a x^2 ≤ s^2/V:=by
    calc ∑ x∈W.ball (m+r),a x^2 ≤ ∑ x∈W.ball (m+r),s/V*a x:=
          Finset.sum_le_sum fun x _=>by rw [pow_two]; exact mul_le_mul_of_nonneg_right (ha1 x) (ha0 x)
      _=s/V*∑ x∈W.ball (m+r),a x:=by rw [Finset.mul_sum]
      _ ≤ s/V*s:=mul_le_mul_of_nonneg_left ha2 (div_nonneg hs0 hV.le)
      _=s^2/V:=by ring
  have hdiff (x:X):(f x-a x)^2 ≤ (∑ y∈W.zD x r,(f y-f x)^2)/V:=by
    have hc:((W.zD x r).card:ℝ)=V:=by rw [hVdef,W.jN]
    have h1:f x-a x = -(∑ y∈W.zD x r,(f y-f x))/V:=by
      rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,hc]
      simp only [a]; field_simp; ring
    have h2:=sq_sum_le_card_mul_sum_sq (s:=W.zD x r) (f:=fun y=>f y-f x)
    rw [hc]at h2
    rw [h1,div_pow,neg_sq,div_le_div_iff₀ (by positivity) hV]
    nlinarith
  have hE:=zTr W hun f (m+r) r
  rw [zAa f (fun x hx=>hf x (fun h=>hx (hsub h)))]
  calc ∑ x∈W.ball (m+r),f x*f x
      ≤ ∑ x∈W.ball (m+r),(2*((∑ y∈W.zD x r,(f y-f x)^2)/V)+2*a x^2):=by
        apply Finset.sum_le_sum
        intro x _
        nlinarith [hdiff x,sq_nonneg (f x-2*a x)]
    _=2*((∑ x∈W.ball (m+r),∑ y∈W.zD x r,(f y-f x)^2)/V)+2*∑ x∈W.ball (m+r),a x^2:=by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_div]
    _ ≤ 2*(((r:ℝ)^2*V*W.energy (W.ball (m+r+r)) f)/V)+2*(s^2/V):=by gcongr
    _=_:=by field_simp
def wm (m:ℕ):ℝ:=q W (2*m)+q W (2*m+1)
lemma zUa (hd:0 < W.degree) (m r:ℕ) :
  0 ≤ wm W m-wm W (m+1) ∧
  ((∀ x y,zK W.Aut X x y=zK W.Aut X y x) →
   wm W m ≤ ((4*W.degree:ℕ):ℝ)*(r:ℝ)^2*(wm W m-wm W (m+1))+8/(W.ball r).card):=by
 let g:X → ℝ:=fun x=>pr W m x+pr W (m+1) x
 have hsub:∀ k,k ≤ m+2 → ∀ x,x ∉ W.ball (m+2) → pr W k x=0:=
  fun k hk x hx=>uD W k x (fun h=>hx (W.ball_mono hk h))
 have hg:∀ x,x ∉ W.ball (m+1) → g x=0:=by
  intro x hx
  simp only [g]
  rw [uD W _ x hx,uD W m x (fun h=>hx (W.ball_mono (Nat.le_succ m) h)),add_zero]
 have hg':∀ x,x ∉ W.ball (m+2) → g x=0:=
  fun x hx=>hg x (fun h=>hx (W.ball_mono (Nat.le_succ _) h))
 have havg:∀ x,avg W g x=pr W (m+1) x+pr W (m+2) x:=by
  intro x
  change _=avg W (pr W m) x+avg W (pr W (m+1)) x
  simp only [avg,g,Finset.sum_add_distrib,add_div]
 have hqq (i j:ℕ) (hi:i ≤ m+2):∑ x∈W.ball (m+2),pr W i x*pr W j x=q W (i+j):=by
  rw [← zUf,zAa _ (hsub i hi)]
 have hgg:ip g g=q W (2*m)+2*q W (2*m+1)+q W (2*m+2):=by
  rw [zAa _ hg']
  have:∀ x∈W.ball (m+2),g x*g x=pr W m x*pr W m x+2*(pr W m x*pr W (m+1) x) +
    pr W (m+1) x*pr W (m+1) x:=by intros; simp only [g]; ring
  rw [Finset.sum_congr rfl this,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
   hqq m m (by omega),hqq m (m+1) (by omega),hqq (m+1) (m+1) (by omega),
   show m+m=2*m by ring,show m+(m+1)=2*m+1 by ring,show m+1+(m+1)=2*m+2 by ring]
 have hga:ip g (avg W g)=q W (2*m+1)+2*q W (2*m+2)+q W (2*m+3):=by
  rw [zAa _ hg']
  have:∀ x∈W.ball (m+2),g x*avg W g x=pr W m x*pr W (m+1) x+pr W m x*pr W (m+2) x +
    pr W (m+1) x*pr W (m+1) x+pr W (m+1) x*pr W (m+2) x:=by
   intros; rw [havg]; simp only [g]; ring
  rw [Finset.sum_congr rfl this,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
   hqq m (m+1) (by omega),hqq m (m+2) (by omega),hqq (m+1) (m+1) (by omega),hqq (m+1) (m+2) (by omega),
   show m+(m+1)=2*m+1 by ring,show m+(m+2)=2*m+2 by ring,show m+1+(m+1)=2*m+2 by ring,
   show m+1+(m+2)=2*m+3 by ring]
  ring
 have hw:wm W m-wm W (m+1)=ip g g-ip g (avg W g):=by
  rw [hgg,hga]; unfold wm
  rw [show 2*(m+1)=2*m+2 by ring,show 2*m+2+1=2*m+3 by ring]; ring
 have hdr:(0:ℝ) < W.degree:=by exact_mod_cast hd
 have hE (F:Finset X) (hF:W.ball (m+1+1) ⊆ F) :
   W.energy F g=2*W.degree*(wm W m-wm W (m+1)):=by
  rw [hw]; exact zUi W hd g hg hF
 refine ⟨?_,fun hun=>?_⟩
 ·have h1:=W.energy_nonneg (W.ball (m+1+1)) g
  rw [hE _ subset_rfl]at h1
  exact nonneg_of_mul_nonneg_right h1 (by positivity)
 ·have hmass:∑ x∈W.ball (m+1),g x=2:=by
   simp only [g]
   rw [Finset.sum_add_distrib,zTj W hd,
    ← Finset.sum_subset (W.ball_mono (Nat.le_succ m)) (fun x _ hx=>uD W m x hx),zTj W hd]
   norm_num
  have hn:=zUy W hun g (fun x=>add_nonneg (xQ W _ x) (xQ W _ x)) hg (r+1)
  have h0:=zUy W hun g (fun x=>add_nonneg (xQ W _ x) (xQ W _ x)) hg r
  have hle:wm W m ≤ ip g g:=by
   rw [hgg]; unfold wm
   linarith [zGm W (2*m+1),zGm W (2*m+2)]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  ·rw [hmass]at h0
   refine hle.trans (h0.trans (le_of_eq ?_))
   push_cast; ring
  ·rw [hmass,hE _ (W.ball_mono (by omega))]at h0
   refine hle.trans (h0.trans (le_of_eq ?_))
   push_cast; ring
end Mo510858
end
section
noncomputable section
namespace Mo510858
open OAI OAI.CriticalPercolation OAI.CriticalPercolation.HomogeneousAnalysis OAI.ActionOrbitTransport
open scoped Classical
open Filter
variable {X:Type*} (W:zS X)
lemma zSn {a b c d:X} (h:wB W.Aut X a b=wB W.Aut X c d)
  (hab:W.graph.Adj a b):W.graph.Adj c d:=by
 obtain ⟨φ,rfl,rfl⟩:=(jZ W.Aut X).mp h
 exact φ.map_adj_iff.mpr hab
lemma zUr (x y:X) (hy:W.graph.Adj x y) :
  ((W.zC x).filter (fun z=>wB W.Aut X z x=wB W.Aut X x y)).card =
   zK W.Aut X y x:=by
 obtain ⟨g,hg⟩:=W.vQ y x
 have h1:wB W.Aut X x y=wB W.Aut X (g•x) x:=by
  have:=(qL W.Aut X g x y).symm
  rw [hg]at this; exact this
 have h2:(((W.zC x).filter (fun z=>wB W.Aut X z x=wB W.Aut X x y):Finset X):Set X) =
   wX W.Aut X x (g•x):=by
  rw [← vA (G:=W.Aut) (g•x) x,← h1]
  ext z
  simp only [Finset.coe_filter,W.zQ,Set.mem_ofPred_eq]
  exact ⟨fun h=>h.2,fun h=>⟨(zSn W h.symm hy).symm,h⟩⟩
 rw [← Set.ncard_coe_finset,h2]
 change zK W.Aut X x (g•x)=_
 have:=kZ W.Aut X g y x
 rw [hg]at this; exact this
lemma zUs (x z:X) (hz:W.graph.Adj x z) :
  ∑ y∈W.zC x,(if wB W.Aut X z x=wB W.Aut X x y then
   1/(zK W.Aut X x y:ℝ) else 0)=1:=by
 obtain ⟨g,hg⟩:=W.vQ z x
 have h1:wB W.Aut X z x=wB W.Aut X x (g•x):=by
  have:=qL W.Aut X g z x
  rw [hg]at this; exact this.symm
 have hset:(((W.zC x).filter (fun y=>wB W.Aut X z x=wB W.Aut X x y):Finset X):Set X) =
   wX W.Aut X x (g•x):=by
  rw [← zCu (G:=W.Aut) x (g•x),← h1]
  ext y
  simp only [Finset.coe_filter,W.zQ,Set.mem_ofPred_eq]
  exact ⟨fun h=>h.2.symm,fun h=>⟨zSn W h.symm hz.symm,h.symm⟩⟩
 rw [← Finset.sum_filter]
 have hc:∀ y∈(W.zC x).filter (fun y=>wB W.Aut X z x=wB W.Aut X x y),
   1/(zK W.Aut X x y:ℝ)=1/(zK W.Aut X x (g•x):ℝ):=by
  intro y hy
  have:y∈wX W.Aut X x (g•x):=by rw [← hset]; exact hy
  obtain ⟨φ,h2,h3⟩:=(wQ W.Aut X).mp this
  have h4:=kZ W.Aut X φ x (g•x)
  rw [h2,h3]at h4
  rw [h4]
 rw [Finset.sum_congr rfl hc,Finset.sum_const,nsmul_eq_mul,← Set.ncard_coe_finset,hset]
 have hp:(0:ℝ) < zK W.Aut X x (g•x):=by exact_mod_cast W.yL _ _
 change (zK W.Aut X x (g•x):ℝ)*_=1
 field_simp
lemma zRy (x:X):∑ y∈W.zC x,W.ratio y x=W.degree:=by
 have h1:∀ y∈W.zC x,W.ratio y x=∑ z∈W.zC x,
   (if wB W.Aut X z x=wB W.Aut X x y then 1/(zK W.Aut X x y:ℝ) else 0):=by
  intro y hy
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,zUr W x y (W.zQ.mp hy)]
  unfold zS.ratio
  ring
 rw [Finset.sum_congr rfl h1,Finset.sum_comm,
  Finset.sum_congr rfl (fun z hz=>zUs W x z (W.zQ.mp hz)),Finset.sum_const,nsmul_eq_mul,
  mul_one,W.yY]
lemma zVd (hd:0 < W.degree) (hne:∃ y∈W.zC W.root,W.ratio y W.root ≠ 1) :
  ∃ ρ:ℝ,0 ≤ ρ∧ρ < 1∧∀ n,q W n ≤ ρ^n:=by
 have hdr:(0:ℝ) < W.degree:=by exact_mod_cast hd
 let S:=∑ y∈W.zC W.root,Real.sqrt (W.ratio y W.root)
 have hS0:0 ≤ S:=Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _
 have hSx (x:X):∑ y∈W.zC x,Real.sqrt (W.ratio y x)=S:=by
  obtain ⟨g,rfl⟩:=W.transitive W.root x
  rw [← W.kJ,Finset.sum_image (fun a _ b _ h=>g.injective h)]
  exact Finset.sum_congr rfl fun y _=>by rw [W.zPm]
 have hSlt:S < W.degree:=by
  obtain ⟨y0,hy0,hr⟩:=hne
  have h1:0 < ∑ y∈W.zC W.root,(Real.sqrt (W.ratio y W.root)-1)^2:=by
   apply Finset.sum_pos' (fun _ _=>sq_nonneg _)
   refine ⟨y0,hy0,?_⟩
   have:Real.sqrt (W.ratio y0 W.root)-1 ≠ 0:=by
    intro h
    apply hr
    have h2:=Real.sq_sqrt (W.ratio_pos y0 W.root).le
    rw [sub_eq_zero.mp h]at h2
    linarith
   positivity
  have h2:∀ y∈W.zC W.root,(Real.sqrt (W.ratio y W.root)-1)^2 =
    W.ratio y W.root-2*Real.sqrt (W.ratio y W.root)+1:=by
   intro y _
   have:=Real.sq_sqrt (W.ratio_pos y W.root).le
   nlinarith
  rw [Finset.sum_congr rfl h2,Finset.sum_add_distrib,Finset.sum_sub_distrib,zRy,
   ← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,mul_one]at h1
  change 0 < (W.degree:ℝ)-2*S+W.degree at h1
  linarith
 let h:X → ℝ:=fun x=>Real.sqrt (W.ratio x W.root)
 have hh:∀ x,avg W h x=S/W.degree*h x:=by
  intro x
  have:∀ y∈W.zC x,h y=Real.sqrt (W.ratio y x)*h x:=by
   intro y _
   simp only [h]
   rw [← W.zJd y x W.root,Real.sqrt_mul (W.ratio_pos _ _).le]
  unfold avg
  rw [Finset.sum_congr rfl this,← Finset.sum_mul,hSx]; ring
 have hroot:h W.root=1:=by simp only [h]; rw [W.zNx,Real.sqrt_one]
 refine ⟨S/W.degree,div_nonneg hS0 hdr.le,(div_lt_one hdr).mpr hSlt,?_⟩
 have hip:∀ n,ip (pr W n) h=(S/W.degree)^n:=by
  intro n
  induction n with
  | zero=>
   rw [zAa _ (uD W 0),Finset.sum_eq_single W.root]
   ·simp [pr,hroot]
   ·intro x _ hx; simp [pr,hx]
   ·intro h; exact absurd (W.wW _ _) h
  | succ n ih=>
   change ip (avg W (pr W n)) h=_
   rw [zTm W _ _ (uD W n),pow_succ,← ih,zAa _ (uD W n),zAa _ (uD W n),Finset.sum_mul]
   exact Finset.sum_congr rfl fun x _=>by rw [hh]; ring
 intro n
 rw [← hip n,zAa _ (uD W n)]
 have:=Finset.single_le_sum (f:=fun x=>pr W n x*h x)
  (fun x _=>mul_nonneg (xQ W n x) (Real.sqrt_nonneg _)) (W.wW W.root n)
 rw [hroot,mul_one]at this
 exact this
lemma zLa (h:∀ y∈W.zC W.root,W.ratio y W.root=1) :
  ∀ x y,zK W.Aut X x y=zK W.Aut X y x:=by
 have hadj:∀ {x y:X},W.graph.Adj x y → W.ratio y x=1:=by
  intro x y hxy
  obtain ⟨g,rfl⟩:=W.transitive W.root x
  have h1:=h (g.symm y) (W.zQ.mpr (by simpa using g.symm.map_adj_iff.mpr hxy))
  rw [← W.zPm g]at h1
  simpa using h1
 have hw:∀ {x y:X},W.graph.Walk x y → W.ratio y x=1:=by
  intro x y p
  induction p with
  | nil=>exact W.zNx _
  | @cons x y z hxy p ih=>rw [← W.zJd z y x,ih,hadj hxy,one_mul]
 intro x y
 obtain ⟨p⟩:=W.connected y x
 have h1:=hw p
 unfold zS.ratio at h1
 have hp:(0:ℝ) < zK W.Aut X y x:=by exact_mod_cast W.yL y x
 exact_mod_cast (div_eq_one_iff_eq hp.ne').mp h1
def meet (n:ℕ):ℝ:=∑ i∈Finset.Icc 1 n,∑ j∈Finset.Icc 1 n,q W (i+j)
lemma zTz (n:ℕ):meet W n ≤ (∑ i∈Finset.Icc 1 n,Real.sqrt (q W (2*i)))^2:=by
 rw [pow_two,Finset.sum_mul_sum]
 apply Finset.sum_le_sum; intro i _
 apply Finset.sum_le_sum; intro j _
 rw [← Real.sqrt_mul (zGm W _)]
 apply Real.le_sqrt_of_sq_le
 have hB (a b:ℕ) (ha:a ≤ i+j):∑ x∈W.ball (i+j),pr W a x*pr W b x=q W (a+b):=by
  rw [← zUf,zAa _ (fun x hx=>uD W a x (fun h=>hx (W.ball_mono ha h)))]
 have:=Finset.sum_mul_sq_le_sq_mul_sq (W.ball (i+j)) (pr W i) (pr W j)
 simp only [pow_two]at this ⊢
 rw [hB i j (by omega),hB i i (by omega),hB j j (by omega)]at this
 rw [two_mul,two_mul]; exact this
theorem zSy (hd:0 < W.degree) (c α:ℝ) (hc:0 < c) (hα:0 < α)
    (hI:∀ᶠ n:ℕ in atTop,c*(n:ℝ)^α ≤ meet W n) :
    ∃ ε:ℝ,0 < ε∧ε ≤ 1∧∀ R:ℕ,∃ n ≥ R,((W.ball n).card:ℝ) < (n:ℝ)^(4-ε):=by
  by_cases hun:∀ y∈W.zC W.root,W.ratio y W.root=1
  · have hu:=zLa W hun
    refine ⟨min α 1,by positivity,min_le_right _ _,?_⟩
    set ε:=min α 1 with hε
    have hε0:0 < ε:=by positivity
    have hε1:ε ≤ 1:=min_le_right _ _
    by_contra hcon
    push Not at hcon
    obtain ⟨R0,hR0⟩:=hcon
    obtain ⟨C,hC,hdec⟩:=zSw (wm W) (fun r=>(W.ball r).card) (4*W.degree) (by positivity) R0
      ((4-ε)/2) (by linarith) (by linarith)
      (fun m=>add_nonneg (zGm W _) (zGm W _))
      (fun m=>by unfold wm; linarith [zTc W hd (2*m),zTc W hd (2*m+1)])
      (fun m=>sub_nonneg.mp (zUa W hd m 1).1)
      (fun r hr=>by rw [show 2*((4-ε)/2)=4-ε by ring]; exact hR0 r hr)
      (fun m r _=>(zUa W hd m r).2 hu)
    let s:=ε/4
    have hs:0 < s:=by positivity
    have hterm:∀ i:ℕ,1 ≤ i → Real.sqrt (q W (2*i)) ≤ Real.sqrt C*(i:ℝ)^(s-1):=by
      intro i hi
      have hi0:(0:ℝ) < i:=by exact_mod_cast hi
      have h1:q W (2*i) ≤ C*(i:ℝ)^(-((4-ε)/2)):=by
        have h2:q W (2*i) ≤ wm W i:=le_add_of_nonneg_right (zGm W _)
        refine h2.trans ((hdec i).trans (mul_le_mul_of_nonneg_left ?_ hC.le))
        exact Real.rpow_le_rpow_of_nonpos hi0 (by linarith) (by linarith)
      refine (Real.sqrt_le_sqrt h1).trans (le_of_eq ?_)
      rw [Real.sqrt_mul hC.le,Real.sqrt_eq_rpow ((i:ℝ)^_),← Real.rpow_mul hi0.le]
      congr 2
      simp only [s]; ring
    refine zSk (meet W) c α hc hI (C/s^2) (ε/2) (by linarith [min_le_left α 1]) ?_
    intro n hn
    have hn0:(0:ℝ) < n:=by exact_mod_cast hn
    have hsum:∑ i∈Finset.Icc 1 n,Real.sqrt (q W (2*i)) ≤ Real.sqrt C*((n:ℝ)^s/s):=by
      calc _ ≤ ∑ i∈Finset.Icc 1 n,Real.sqrt C*(i:ℝ)^(s-1):=
            Finset.sum_le_sum fun i hi=>hterm i (Finset.mem_Icc.mp hi).1
        _=Real.sqrt C*∑ i∈Finset.Icc 1 n,(i:ℝ)^(s-1):=by rw [Finset.mul_sum]
        _ ≤ _:=mul_le_mul_of_nonneg_left (zTu s hs (by simp only [s]; linarith) n) (Real.sqrt_nonneg _)
    calc meet W n ≤ _:=zTz W n
      _ ≤ (Real.sqrt C*((n:ℝ)^s/s))^2:=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _) hsum 2
      _=C/s^2*((n:ℝ)^s)^2:=by rw [mul_pow,Real.sq_sqrt hC.le]; ring
      _=C/s^2*(n:ℝ)^(ε/2):=by
          rw [← Real.rpow_natCast ((n:ℝ)^s) 2,← Real.rpow_mul hn0.le]
          congr 2; simp only [s]; push_cast; ring
  · exfalso
    push Not at hun
    obtain ⟨ρ,h0,h1,hq⟩:=zVd W hd hun
    refine zSk (meet W) c α hc hI ((1/(1-ρ))^2) 0 hα ?_
    intro n _
    rw [Real.rpow_zero,mul_one]
    refine (zTz W n).trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>Real.sqrt_nonneg _) ?_ 2)
    calc ∑ i∈Finset.Icc 1 n,Real.sqrt (q W (2*i)) ≤ ∑ i∈Finset.Icc 1 n,ρ^i:=by
          apply Finset.sum_le_sum; intro i _
          apply Real.sqrt_le_iff.mpr
          refine ⟨by positivity,(hq _).trans (le_of_eq ?_)⟩
          rw [← pow_mul,mul_comm]
      _ ≤ ∑' i,ρ^i:=(summable_geometric_of_lt_one h0 h1).sum_le_tsum _ (fun _ _=>by positivity)
      _=1/(1-ρ):=by rw [tsum_geometric_of_lt_one h0 h1,one_div]
end Mo510858
end
section
noncomputable section
namespace Mo510858
open scoped Classical
def l1 {k:ℕ} (v:Fin k → ℤ):ℕ:=∑ i,(v i).natAbs
lemma zRx {k:ℕ} (v w:Fin k → ℤ):l1 (v+w) ≤ l1 v+l1 w:=by
 unfold l1
 rw [← Finset.sum_add_distrib]
 exact Finset.sum_le_sum fun i _=>Int.natAbs_add_le _ _
lemma zTh {k:ℕ} (v:Fin k → ℤ):l1 (-v)=l1 v:=by simp [l1]
variable {V:Type*} (G:SimpleGraph V)
lemma zNt (hc:G.Connected) (g:G ≃g G) (x y:V):G.dist (g x) (g y)=G.dist x y:=by
 have h (g:G ≃g G) (x y:V):G.dist (g x) (g y) ≤ G.dist x y:=by
  obtain ⟨p,hp⟩:=hc.exists_walk_length_eq_dist x y
  have h1:=SimpleGraph.dist_le (p.map g.toHom)
  rw [SimpleGraph.Walk.length_map,hp]at h1
  exact h1
 apply le_antisymm (h g x y)
 simpa using h g.symm (g x) (g y)
variable {Q:Type*} [Group Q] (π:(G ≃g G) →* Q) (o:V)
def LB (q:Q) (m:ℕ):Prop:=∀ a:G ≃g G,π a=q → G.dist o (a o) ≤ m
variable {G π o}
lemma LB.mono {q:Q} {m n:ℕ} (h:LB G π o q m) (hmn:m ≤ n):LB G π o q n:=
 fun a ha=>(h a ha).trans hmn
lemma LB.mul (hc:G.Connected) (hπ:Function.Surjective π) {q r:Q} {m n:ℕ}
  (hq:LB G π o q m) (hr:LB G π o r n):LB G π o (q*r) (m+n):=by
 intro a ha
 obtain ⟨b,hb⟩:=hπ r
 have h1:=hq (a*b⁻¹) (by rw [map_mul,map_inv,ha,hb]; group)
 have h2:=hr b hb
 have h3:=hc.dist_triangle (u:=o) (v:=(a*b⁻¹) o) (w:=a o)
 have h4:G.dist ((a*b⁻¹) o) (a o)=G.dist o (b o):=by
  have:a o=(a*b⁻¹) (b o):=by
   change a o=a (b.symm (b o)); rw [b.symm_apply_apply]
  rw [this,zNt G hc]
 omega
lemma LB.exists (hc:G.Connected) (hπ:Function.Surjective π)
  (hker:∃ D:ℕ,LB G π o 1 D) (q:Q):∃ m,LB G π o q m:=by
 obtain ⟨D,hD⟩:=hker
 obtain ⟨a,ha⟩:=hπ q
 refine ⟨G.dist o (a o)+D,fun b hb=>?_⟩
 have h1:=hD (a⁻¹*b) (by rw [map_mul,map_inv,ha,hb]; group)
 have h3:=hc.dist_triangle (u:=o) (v:=a o) (w:=b o)
 have h4:G.dist (a o) (b o)=G.dist o ((a⁻¹*b) o):=by
  have:b o=a ((a⁻¹*b) o):=by
   change b o=a (a.symm (b o)); rw [a.apply_symm_apply]
  conv_lhs=>rw [this]
  rw [zNt G hc]
 omega
lemma LB.pow (hc:G.Connected) (hπ:Function.Surjective π) {q:Q} {m:ℕ}
  (hq:LB G π o q m) (D:ℕ) (hD:LB G π o 1 D) (n:ℕ):LB G π o (q^n) (n*m+D):=by
 induction n with
 | zero=>simpa using hD
 | succ n ih=>rw [pow_succ']; exact (hq.mul hc hπ ih).mono (by rw [Nat.succ_mul]; omega)
lemma zHp (hc:G.Connected) (hπ:Function.Surjective π)
  (hker:∃ D:ℕ,LB G π o 1 D) {S:Set Q} (hS:S.Finite):∃ m,∀ q∈S,LB G π o q m:=by
 choose f hf using LB.exists (o:=o) hc hπ hker
 obtain ⟨m,hm⟩:=(hS.image f).bddAbove
 exact ⟨m,fun q hq=>(hf q).mono (hm ⟨q,hq,rfl⟩)⟩
lemma LB.zpow (hc:G.Connected) (hπ:Function.Surjective π) {q:Q} {m:ℕ}
  (hq:LB G π o q m) (hq':LB G π o q⁻¹ m) (z:ℤ) (hz:z ≠ 0) (D:ℕ) (hD:LB G π o 1 D) :
  LB G π o (q^z) (z.natAbs*(m+D)):=by
 have h1:z.natAbs*m+D ≤ z.natAbs*(m+D):=by
  have:1 ≤ z.natAbs:=Int.natAbs_pos.mpr hz
  nlinarith
 rcases Int.natAbs_eq z with h | h
 ·rw [h,zpow_natCast,Int.natAbs_natCast]; exact (hq.pow hc hπ D hD _).mono h1
 ·rw [h,zpow_neg,zpow_natCast,← inv_pow,Int.natAbs_neg,Int.natAbs_natCast]
  exact (hq'.pow hc hπ D hD _).mono h1
theorem zSa (hc:G.Connected) (ht:∀ x y:V,∃ g:G ≃g G,g x=y)
  (hπ:Function.Surjective π) (hker:∃ D:ℕ,LB G π o 1 D)
  (hB:(π '' {g | g o = o}).Finite) (hS:(π '' {g | G.dist o (g o) ≤ 1}).Finite)
  (N:Subgroup Q) [N.FiniteIndex] {k:ℕ} (ψ:N →* Multiplicative (Fin k → ℤ))
  (hψ:Function.Surjective ψ) (hψk:(ψ.ker:Set N).Finite) :
  ∃ (f:V → Fin k → ℤ) (C:ℕ),(∀ x y,l1 (f x-f y) ≤ C*G.dist x y) ∧
   (∀ x y,G.dist x y ≤ C*l1 (f x-f y)+C)∧∀ z,∃ x,l1 (f x-z) ≤ C:=by
 let rel:=QuotientGroup.rightRel N
 let rep:Q → Q:=fun q=>(Quotient.mk rel q).out
 have hrepmem (q:Q):q*(rep q)⁻¹∈N:=by
  have h1:rel (rep q) q:=Quotient.mk_out (s:=rel) q
  exact QuotientGroup.rightRel_apply.mp h1
 have hrepN (n:N) (q:Q):rep (n*q)=rep q:=by
  simp only [rep]
  congr 1
  apply Quotient.sound (s:=rel)
  apply QuotientGroup.rightRel_apply.mpr
  have:q*((n:Q)*q)⁻¹=((n⁻¹:N):Q):=by push_cast; group
  rw [this]; exact (n⁻¹).2
 have hRfin:(Set.range rep).Finite:=by
  have:Finite (Quotient rel):=by
   have:Finite (Q ⧸ N):=inferInstance
   exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel N).symm
  apply (Set.finite_range (fun c:Quotient rel=>c.out)).subset
  rintro _ ⟨q,rfl⟩
  exact ⟨_,rfl⟩
 let F:Q → (Fin k → ℤ):=fun q=>(ψ ⟨q*(rep q)⁻¹,hrepmem q⟩).toAdd
 have hF (n:N) (q:Q):F (n*q)=(ψ n).toAdd+F q:=by
  simp only [F]
  rw [← toAdd_mul,← map_mul]
  congr 2
  apply Subtype.ext
  change (n:Q)*q*(rep (n*q))⁻¹=n*(q*(rep q)⁻¹)
  rw [hrepN]; group
 have hdecomp (q:Q):∃ n:N,∃ r∈Set.range rep,q=n*r∧F q=(ψ n).toAdd:=
  ⟨⟨_,hrepmem q⟩,rep q,⟨q,rfl⟩,by simp,rfl⟩
 let fr:V → (G ≃g G):=fun x=>(ht o x).choose
 have hfr:∀ x,fr x o=x:=fun x=>(ht o x).choose_spec
 let f:V → (Fin k → ℤ):=fun x=>F (π (fr x))
 obtain ⟨C1,hC1⟩:∃ C1:ℕ,∀ r∈Set.range rep,∀ s∈π '' {g | G.dist o (g o) ≤ 1},
   l1 (F r-F (r*s)) ≤ C1:=by
  obtain ⟨m,hm⟩:=((hRfin.prod hS).image (fun p:Q × Q=>l1 (F p.1-F (p.1*p.2)))).bddAbove
  exact ⟨m,fun r hr s hs=>hm ⟨(r,s),⟨hr,hs⟩,rfl⟩⟩
 obtain ⟨C2,hC2⟩:∃ C2:ℕ,∀ b∈π '' {g | g o = o},l1 (F b) ≤ C2:=by
  obtain ⟨m,hm⟩:=(hB.image (fun b=>l1 (F b))).bddAbove
  exact ⟨m,fun b hb=>hm ⟨b,hb,rfl⟩⟩
 obtain ⟨C3,hC3⟩:=zHp hc hπ hker hRfin
 obtain ⟨C4,hC4⟩:=zHp hc hπ hker (hRfin.image (fun r=>r⁻¹))
 obtain ⟨C5,hC5⟩:=zHp hc hπ hker (hψk.image (fun n:N=>(n:Q)))
 obtain ⟨D,hD⟩:=id hker
 have hgen:∃ L:ℕ,∀ v:Fin k → ℤ,∃ n:N,(ψ n).toAdd=v∧LB G π o (n:Q) (L*l1 v+D):=by
  choose t htt using fun i:Fin k=>hψ (Multiplicative.ofAdd (Pi.single i (1:ℤ)))
  obtain ⟨m,hm⟩:=zHp hc hπ hker
   ((Set.finite_range (fun i=>((t i:N):Q))).union (Set.finite_range (fun i=>((t i:N):Q)⁻¹)))
  refine ⟨m+D,fun v=>?_⟩
  have key:∀ s:Finset (Fin k),∃ n:N,(ψ n).toAdd=∑ i∈s,v i•(Pi.single i (1:ℤ):Fin k → ℤ) ∧
    LB G π o (n:Q) ((m+D)*∑ i∈s,(v i).natAbs+D):=by
   intro s
   induction s using Finset.induction_on with
   | empty=>exact ⟨1,by simp,by simpa using hD⟩
   | @insert i s hi ih=>
    obtain ⟨n,hn1,hn2⟩:=ih
    by_cases hz:v i=0
    ·refine ⟨n,?_,?_⟩
     ·rw [Finset.sum_insert hi,hz,zero_smul,zero_add,hn1]
     ·rw [Finset.sum_insert hi,hz,Int.natAbs_zero,zero_add]; exact hn2
    ·refine ⟨t i^(v i)*n,?_,?_⟩
     ·rw [Finset.sum_insert hi,map_mul,map_zpow,htt,toAdd_mul,hn1]; rfl
     ·rw [Finset.sum_insert hi]
      have h1:=LB.zpow hc hπ (hm _ (Or.inl ⟨i,rfl⟩)) (hm _ (Or.inr ⟨i,rfl⟩)) (v i) hz D hD
      have h2:=h1.mul hc hπ hn2
      refine LB.mono (by simpa using h2) (le_of_eq (by ring))
  obtain ⟨n,h1,h2⟩:=key Finset.univ
  refine ⟨n,?_,h2⟩
  rw [h1]
  ext j
  simp [Finset.sum_apply,Pi.single_apply]
 obtain ⟨L,hL⟩:=hgen
 let C:=C1+C2+L+(C4+D+C5+C3)
 refine ⟨f,C,?_,?_,?_⟩
 ·have hstep:∀ x y,G.dist x y ≤ 1 → l1 (f x-f y) ≤ C1:=by
   intro x y hxy
   obtain ⟨n,r,hr,hq,_⟩:=hdecomp (π (fr x))
   have hs:π ((fr x)⁻¹*fr y)∈π '' {g | G.dist o (g o) ≤ 1}:=by
    refine ⟨_,?_,rfl⟩
    change G.dist o ((fr x)⁻¹ (fr y o)) ≤ 1
    rw [← zNt G hc (fr x)]
    change G.dist (fr x o) (fr x ((fr x).symm (fr y o))) ≤ 1
    rw [(fr x).apply_symm_apply,hfr,hfr]; exact hxy
   have h1:=hC1 r hr _ hs
   have h2:π (fr y)=n*(r*π ((fr x)⁻¹*fr y)):=by
    rw [← mul_assoc,← hq,map_mul,map_inv]; group
   change l1 (F (π (fr x))-F (π (fr y))) ≤ C1
   rw [h2,hq,hF,hF,add_sub_add_left_eq_sub]; exact h1
  have hw:∀ {x y:V} (p:G.Walk x y),l1 (f x-f y) ≤ C1*p.length:=by
   intro x y p
   induction p with
   | nil=>simp [l1]
   | @cons x y z h p ih=>
    have h1:=hstep x y (le_of_eq (SimpleGraph.dist_eq_one_iff_adj.mpr h))
    have h2:=zRx (f x-f y) (f y-f z)
    rw [sub_add_sub_cancel]at h2
    rw [SimpleGraph.Walk.length_cons,Nat.mul_succ]; omega
  intro x y
  obtain ⟨p,hp⟩:=hc.exists_walk_length_eq_dist x y
  rw [← hp]
  exact (hw p).trans (Nat.mul_le_mul_right _ (by simp only [C]; omega))
 ·intro x y
  obtain ⟨n,r,hr,hq,hn⟩:=hdecomp (π (fr x))
  obtain ⟨n',r',hr',hq',hn'⟩:=hdecomp (π (fr y))
  obtain ⟨w,hw1,hw2⟩:=hL (f y-f x)
  have hκ:w⁻¹*(n⁻¹*n')∈ψ.ker:=by
   rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,map_inv]
   apply Multiplicative.toAdd.injective
   rw [toAdd_mul,toAdd_mul,toAdd_inv,toAdd_inv,hw1,← hn,← hn',toAdd_one]
   change -(F (π (fr y))-F (π (fr x)))+(-F (π (fr x))+F (π (fr y)))=0
   abel
  have h1:π ((fr x)⁻¹*fr y)=r⁻¹*(w:Q)*((w⁻¹*(n⁻¹*n'):N):Q)*r':=by
   rw [map_mul,map_inv,hq,hq']; push_cast; group
  have h2:=(((hC4 _ ⟨r,hr,rfl⟩).mul hc hπ hw2).mul hc hπ (hC5 _ ⟨_,hκ,rfl⟩)).mul hc hπ (hC3 _ hr')
  have h3:=h2 _ h1
  have h4:G.dist o (((fr x)⁻¹*fr y) o)=G.dist x y:=by
   rw [← zNt G hc (fr x)]
   change G.dist (fr x o) (fr x ((fr x).symm (fr y o)))=_
   rw [(fr x).apply_symm_apply,hfr,hfr]
  rw [h4]at h3
  have h5:l1 (f y-f x)=l1 (f x-f y):=by rw [← zTh,neg_sub]
  rw [h5]at h3
  have h6:L*l1 (f x-f y) ≤ C*l1 (f x-f y):=Nat.mul_le_mul_right _ (by simp only [C]; omega)
  have h7:C4+D+C5+C3 ≤ C:=by simp only [C]; omega
  omega
 ·intro z
  obtain ⟨n,hn⟩:=hψ (Multiplicative.ofAdd z)
  obtain ⟨a,ha⟩:=hπ (n:Q)
  refine ⟨a o,?_⟩
  have hb:π (a⁻¹*fr (a o))∈π '' {g | g o = o}:=by
   refine ⟨_,?_,rfl⟩
   change a.symm (fr (a o) o) = o
   rw [hfr,a.symm_apply_apply]
  have h1:π (fr (a o))=n*π (a⁻¹*fr (a o)):=by rw [map_mul,map_inv,ha]; group
  change l1 (F (π (fr (a o)))-z) ≤ C
  rw [h1,hF,hn,toAdd_ofAdd,add_sub_cancel_left]
  exact (hC2 _ hb).trans (by simp only [C]; omega)
end Mo510858
end
section
noncomputable section
namespace Mo510858
open scoped Classical commutatorElement
open Function
lemma zMm (N:Type*) [Group N] [Group.FG N] [Group.IsNilpotent N] :
  ∃ T:Subgroup N,T.Normal∧Finite T∧∀ K:Subgroup N,K.Normal → Finite K → K ≤ T:=by
 let S:Set (Subgroup N):={K | K.Normal∧Finite K}
 have hne:S.Nonempty:=⟨⊥,inferInstance,inferInstance⟩
 have hdir:DirectedOn (· ≤ ·) S:=by
  rintro K ⟨hK,hKf⟩ L ⟨hL,hLf⟩
  refine ⟨K ⊔ L,⟨inferInstance,?_⟩,le_sup_left,le_sup_right⟩
  have h1:((K ⊔ L:Subgroup N):Set N).Finite:=by
   rw [Subgroup.mul_normal]
   exact (Set.toFinite (K:Set N)).mul (Set.toFinite (L:Set N))
  exact h1.to_subtype
 let T:=sSup S
 have hmem (x:N):x∈T ↔ ∃ K∈S,x∈K:=Subgroup.mem_sSup_of_directedOn hne hdir
 have hTn:T.Normal:=⟨by
  intro x hx g
  obtain ⟨K,hK,hxK⟩:=(hmem x).mp hx
  exact (hmem _).mpr ⟨K,hK,hK.1.conj_mem x hxK g⟩⟩
 have:Group.FG T:=OAI.CriticalPercolation.zDu N T
 have htor:∀ x:T,IsOfFinOrder x:=by
  rintro ⟨x,hx⟩
  obtain ⟨K,hK,hxK⟩:=(hmem x).mp hx
  have:=hK.2
  obtain ⟨n,hn,h1⟩:=isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨x,hxK⟩:K))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,Subtype.ext (congrArg Subtype.val h1:x^n=1)⟩
 have:Group.FG (Abelianization T):=
  Group.fg_of_surjective (f:=(Abelianization.of:T →* Abelianization T)) QuotientGroup.mk_surjective
 have:Finite (Abelianization T):=by
  apply CommGroup.finite_of_fg_isMulTorsion
  intro q
  obtain ⟨x,rfl⟩:=QuotientGroup.mk_surjective q
  exact (Abelianization.of:T →* _).isOfFinOrder (htor x)
 have hTf:Finite T:=OAI.CriticalPercolation.qN T
 exact ⟨T,hTn,hTf,fun K hK hKf=>le_sSup ⟨hK,hKf⟩⟩
section Heisenberg
variable {M:Type*} [Group M] {x y z:M}
lemma zSq (hxy:x*y=z*y*x) (hzy:Commute z y) (m:ℕ):x*y^m=z^m*y^m*x:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    have h1:y^m*z=z*y^m:=(hzy.symm.pow_left m).eq
    calc x*y^(m+1)=(x*y^m)*y:=by rw [pow_succ,mul_assoc]
      _=z^m*y^m*(x*y):=by rw [ih,mul_assoc]
      _=z^m*(y^m*z)*y*x:=by rw [hxy]; group
      _=z^(m+1)*y^(m+1)*x:=by rw [h1,pow_succ,pow_succ]; group
lemma zVa (hxy:x*y=z*y*x) (hzx:Commute z x) (hzy:Commute z y) (i m:ℕ) :
    x^i*y^m=z^(i*m)*y^m*x^i:=by
  induction i with
  | zero=>simp
  | succ i ih=>
    have h1:x*z^(i*m)=z^(i*m)*x:=(hzx.symm.pow_right _).eq
    calc x^(i+1)*y^m=x*(x^i*y^m):=by rw [pow_succ',mul_assoc]
      _=(x*z^(i*m))*y^m*x^i:=by rw [ih]; group
      _=z^(i*m)*(x*y^m)*x^i:=by rw [h1]; group
      _=z^(i*m)*(z^m*y^m*x)*x^i:=by rw [zSq hxy hzy]
      _=z^((i+1)*m)*y^m*x^(i+1):=by rw [Nat.succ_mul,pow_add,pow_succ' x]; group
lemma zSm (hxy:x*y=z*y*x) (hzx:Commute z x) (hzy:Commute z y) (i m:ℕ) :
  ⁅x^i,y^m⁆=z^(i*m):=by
 rw [commutatorElement_def,zVa hxy hzx hzy]; group
lemma zUm (hxy:x*y=z*y*x) (hzx:Commute z x) (hzy:Commute z y) (hz:¬ IsOfFinOrder z)
    {a b c a' b' c':ℕ} (h:x^a*y^b*z^c=x^a'*y^b'*z^c'):a=a'∧b=b'∧c=c':=by
  have hinj:Injective (fun n:ℕ=>z^n):=injective_pow_iff_not_isOfFinOrder.mpr hz
  have h1 (a b c:ℕ):(x^a*y^b*z^c)*y=z^a*(y*(x^a*y^b*z^c)):=by
    have e1:x^a*y=z^a*y*x^a:=by simpa using zVa hxy hzx hzy a 1
    have e2:z^c*y=y*z^c:=(hzy.pow_left c).eq
    have e3:y^b*y=y*y^b:=(Commute.pow_self y b).eq
    calc (x^a*y^b*z^c)*y=x^a*(y^b*(z^c*y)):=by group
      _=x^a*(y^b*y)*z^c:=by rw [e2]; group
      _=(x^a*y)*y^b*z^c:=by rw [e3]; group
      _=_:=by rw [e1]; group
  have ha:a=a':=by
    apply hinj
    have h2:=h1 a b c
    rw [h,h1 a' b' c']at h2
    exact (mul_right_cancel h2).symm
  subst ha
  have h':y^b*z^c=y^b'*z^c':=by
    rw [mul_assoc,mul_assoc]at h; exact mul_left_cancel h
  have h2 (b c:ℕ):x*(y^b*z^c)=z^b*((y^b*z^c)*x):=by
    have e2:x*z^c=z^c*x:=(hzx.symm.pow_right c).eq
    calc x*(y^b*z^c)=(x*y^b)*z^c:=by group
      _=z^b*y^b*(x*z^c):=by rw [zSq hxy hzy]; group
      _=_:=by rw [e2]; group
  have hb:b=b':=by
    apply hinj
    have h3:=h2 b c
    rw [h',h2 b' c']at h3
    exact (mul_right_cancel h3).symm
  subst hb
  exact ⟨rfl,rfl,hinj (mul_left_cancel h')⟩
end Heisenberg
def word {Q:Type*} [Group Q] (x y:Q) (n:ℕ) (p:Fin n × Fin n × Fin n × Fin n):Q:=
 x^(p.1:ℕ)*y^(p.2.1:ℕ)*(⁅x^(p.2.2.1:ℕ),y^n⁆ * ⁅x^(p.2.2.2:ℕ),y⁆)
theorem zNg {Q:Type*} [Group Q] (N:Subgroup Q) [Group.FG N] [Group.IsNilpotent N] :
    (∃ (k:ℕ) (ψ:N →* Multiplicative (Fin k → ℤ)),Surjective ψ∧(ψ.ker:Set N).Finite) ∨
    ∃ x y:Q,∀ n,Injective (word x y n):=by
  obtain ⟨T,hTn,hTf,hTmax⟩:=zMm N
  let M:=N ⧸ T
  let p:N →* M:=QuotientGroup.mk' T
  have hp:Surjective p:=QuotientGroup.mk'_surjective T
  have hrad:∀ K:Subgroup M,K.Normal → Finite K → K = ⊥:=by
    intro K hK hKf
    have h1:Finite (K.comap p):=by
      have:((p:N → M) ⁻¹' (K:Set M)).Finite:=by
        apply Set.Finite.preimage' (Set.toFinite _)
        intro b _
        obtain ⟨a,rfl⟩:=hp b
        apply ((Set.toFinite (T:Set N)).image (fun t=>a*t)).subset
        intro c hc
        refine ⟨a⁻¹*c,?_,by group⟩
        exact QuotientGroup.eq.mp (show p a=p c from hc.symm)
      exact this.to_subtype
    have h2:=hTmax (K.comap p) inferInstance h1
    rw [eq_bot_iff]
    intro b hb
    obtain ⟨a,rfl⟩:=hp b
    exact (QuotientGroup.eq_one_iff a).mpr (h2 hb)
  have hcen:∀ w∈Subgroup.center M,IsOfFinOrder w → w=1:=by
    intro w hw hfin
    have h1:(Subgroup.zpowers w).Normal:=⟨by
      intro u hu g
      have h2:u∈Subgroup.center M:=(Subgroup.zpowers_le.mpr hw) hu
      rw [Subgroup.mem_center_iff.mp h2 g,mul_inv_cancel_right]; exact hu⟩
    have h2:Finite (Subgroup.zpowers w):=(finite_zpowers.mpr hfin).to_subtype
    have h3:=hrad _ h1 h2
    exact Subgroup.zpowers_eq_bot.mp h3
  by_cases hcomm:Subgroup.center M = ⊤
  · left
    let _:CommGroup M:={ (inferInstance:Group M) with
      mul_comm:=fun a b=>(Subgroup.mem_center_iff.mp (hcomm ▸ Subgroup.mem_top a) b).symm }
    have hfg:Group.FG M:=Group.fg_of_surjective hp
    have:Module.Finite ℤ (Additive M):=Module.Finite.iff_addGroup_fg.mpr inferInstance
    have:Module.IsTorsionFree ℤ (Additive M):=by
      rw [Module.isTorsionFree_iff_smul_eq_zero]
      intro r m h
      by_cases hr:r=0
      · exact Or.inl hr
      · right
        have h1:IsOfFinOrder (Additive.toMul m):=
          isOfFinOrder_iff_zpow_eq_one.mpr ⟨r,hr,h⟩
        exact hcen _ (hcomm ▸ Subgroup.mem_top _) h1
    have:Module.Free ℤ (Additive M):=Module.free_of_finite_type_torsion_free'
    let e:=(Module.finBasis ℤ (Additive M)).equivFun
    let e':M →* Multiplicative (Fin (Module.finrank ℤ (Additive M)) → ℤ):=
      { toFun:=fun m=>Multiplicative.ofAdd (e (Additive.ofMul m))
        map_one':=congrArg Multiplicative.ofAdd (map_zero e)
        map_mul':=fun a b=>congrArg Multiplicative.ofAdd (map_add e (Additive.ofMul a) (Additive.ofMul b)) }
    refine ⟨_,e'.comp p,?_,?_⟩
    · have he:Surjective e':=by
        intro v
        exact ⟨Additive.toMul (e.symm v.toAdd),congrArg Multiplicative.ofAdd (e.apply_symm_apply v.toAdd)⟩
      exact he.comp hp
    · apply (Set.toFinite (T:Set N)).subset
      intro a ha
      have h1:e (Additive.ofMul (p a))=0:=congrArg Multiplicative.toAdd ha
      have h2:Additive.ofMul (p a)=0:=(map_eq_zero_iff e e.injective).mp h1
      exact (QuotientGroup.eq_one_iff a).mp h2
  · right
    have hMn:Group.IsNilpotent M:=inferInstance
    let Z:=Subgroup.center M
    have:Nontrivial (M ⧸ Z):=QuotientGroup.nontrivial_iff.mpr hcomm
    have:Group.IsNilpotent (M ⧸ Z):=inferInstance
    have hne:=Group.IsNilpotent.center_ne_bot (G:=M ⧸ Z)
    obtain ⟨⟨q,hq⟩,hq0⟩:=Subgroup.ne_bot_iff_exists_ne_one.mp hne
    have hq1:q ≠ 1:=fun h'=>hq0 (Subtype.ext h')
    obtain ⟨x,hx⟩:=QuotientGroup.mk_surjective q
    have hxZ:x ∉ Z:=fun h=>hq1 (by rw [← hx]; exact (QuotientGroup.eq_one_iff x).mpr h)
    have hxcomm:∀ y:M,⁅x,y⁆∈Z:=by
      intro y
      apply (QuotientGroup.eq_one_iff _).mp
      have h1:=Subgroup.mem_center_iff.mp hq (y:M ⧸ Z)
      rw [← hx]at h1
      change ⁅(x:M ⧸ Z),(y:M ⧸ Z)⁆=1
      rw [commutatorElement_eq_one_iff_mul_comm]; exact h1.symm
    obtain ⟨y,hy⟩:∃ y:M,⁅x,y⁆ ≠ 1:=by
      by_contra hcon
      push Not at hcon
      exact hxZ (Subgroup.mem_center_iff.mpr fun g=>(commutatorElement_eq_one_iff_mul_comm.mp (hcon g)).symm)
    let z:=⁅x,y⁆
    have hz:¬ IsOfFinOrder z:=fun h=>hy (hcen z (hxcomm y) h)
    have hzc (g:M):Commute z g:=(Subgroup.mem_center_iff.mp (hxcomm y) g).symm
    have hxy:x*y=z*y*x:=by simp only [z,commutatorElement_def]; group
    obtain ⟨x',hx'⟩:=hp x
    obtain ⟨y',hy'⟩:=hp y
    refine ⟨x',y',fun n=>?_⟩
    rintro ⟨a,b,i,j⟩ ⟨a',b',i',j'⟩ h
    have h1:word x' y' n (a,b,i,j)=word x' y' n (a',b',i',j') :=  Subtype.ext (by
      have hw (r:Fin n × Fin n × Fin n × Fin n):((word x' y' n r:N):Q)=word (x':Q) (y':Q) n r:=by
        simp only [word,commutatorElement_def]; push_cast; rfl
      rw [hw,hw]; exact h)
    have h2:=congrArg p h1
    have hw (r:Fin n × Fin n × Fin n × Fin n):p (word x' y' n r) =
        x^(r.1:ℕ)*y^(r.2.1:ℕ)*z^((r.2.2.1:ℕ)*n+(r.2.2.2:ℕ)):=by
      simp only [word,map_mul,map_pow,map_commutatorElement,hx',hy']
      rw [zSm hxy (hzc x) (hzc y),pow_add]
      congr 2
      simpa using zSm hxy (hzc x) (hzc y) (r.2.2.2:ℕ) 1
    rw [hw,hw]at h2
    obtain ⟨ha,hb,hc⟩:=zUm hxy (hzc x) (hzc y) hz h2
    have hn:0 < n:=a.pos
    have hj:(j:ℕ)=j':=by
      have:=congrArg (· % n) hc
      simpa [Nat.mul_add_mod',Nat.mod_eq_of_lt j.2,Nat.mod_eq_of_lt j'.2] using this
    have hi:(i:ℕ)=i':=by
      simp only [hj]at hc
      exact Nat.eq_of_mul_eq_mul_right hn (Nat.add_right_cancel hc)
    exact Prod.ext (Fin.ext ha) (Prod.ext (Fin.ext hb) (Prod.ext (Fin.ext hi) (Fin.ext hj)))
end Mo510858
end
section
noncomputable section
namespace Mo510858
open OAI OAI.CriticalPercolation OAI.CriticalPercolation.HomogeneousAnalysis
open scoped Classical commutatorElement
open Filter
lemma zQx (V:ℕ → ℕ) (hV:Monotone V) (ε:ℝ) (hε:0 < ε)
    (hs:∀ R:ℕ,∃ n ≥ R,(V n:ℝ) < (n:ℝ)^(4-ε)) (k K K' B:ℕ)
    (h:∀ n:ℕ,1 ≤ n → n^k ≤ V (K*n+K')*B):k < 4:=by
  by_contra hk
  push Not at hk
  let L:=K+K'+1
  have hL:0 < L:=Nat.succ_pos _
  have ht:=((tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (((2*L)^4*B:ℕ):ℝ)
  obtain ⟨R,hR⟩:=eventually_atTop.mp ht
  obtain ⟨m,hm,hVm⟩:=hs (max R L)
  have hmL:L ≤ m:=(le_max_right _ _).trans hm
  have hm0:(0:ℝ) < m:=by exact_mod_cast hL.trans_le hmL
  let n:=m/L
  have hn:1 ≤ n:=(Nat.one_le_div_iff hL).mpr hmL
  have h1:K*n+K' ≤ m:=by
    have h2:L*n ≤ m:=Nat.mul_div_le m L
    have h3:K*n+K' ≤ L*n:=by simp only [L]; nlinarith
    exact h3.trans h2
  have h2:m ≤ 2*L*n:=by
    have h3:m < L*(n+1):=Nat.lt_mul_div_succ m hL
    nlinarith
  have h4:m^4 ≤ (2*L)^4*B*V m:=by
    calc m^4 ≤ (2*L*n)^4:=Nat.pow_le_pow_left h2 4
      _=(2*L)^4*n^4:=by ring
      _ ≤ (2*L)^4*n^k:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hk)
      _ ≤ (2*L)^4*(V (K*n+K')*B):=Nat.mul_le_mul_left _ (h n hn)
      _ ≤ (2*L)^4*(V m*B):=Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hV h1))
      _=_:=by ring
  have h5:(m:ℝ)^4 ≤ (((2*L)^4*B:ℕ):ℝ)*V m:=by exact_mod_cast h4
  have h6:=hR m ((le_max_left _ _).trans hm)
  simp only [Function.comp]at h6
  have h7:(m:ℝ)^4=(m:ℝ)^ε*(m:ℝ)^(4-ε):=by
    rw [← Real.rpow_add hm0,← Real.rpow_natCast]; congr 1; push_cast; ring
  have h8:(0:ℝ) < (m:ℝ)^(4-ε):=by positivity
  have h9:(((2*L)^4*B:ℕ):ℝ)*V m ≤ (((2*L)^4*B:ℕ):ℝ)*(m:ℝ)^(4-ε):=
    mul_le_mul_of_nonneg_left hVm.le (Nat.cast_nonneg _)
  have h10:=mul_lt_mul_of_pos_right h6 h8
  linarith
lemma zLs {X:Type*} (Γ:SimpleGraph X) (hc:Γ.Connected) (x y:X) (r:ℕ) :
  y∈GraphTopology.zW Γ x r ↔ Γ.dist x y ≤ r:=by
 constructor
 ·rintro ⟨p,hp⟩; exact (SimpleGraph.dist_le p).trans hp
 ·intro h
  obtain ⟨p,hp⟩:=hc.exists_walk_length_eq_dist x y
  exact ⟨p,hp.le.trans h⟩
lemma zSd {X:Type*} (Γ:SimpleGraph X) (hc:Γ.Connected)
    (hl:∀ x,(Γ.neighborSet x).Finite) (o:X) {k:ℕ}
    (f:X → Fin k → ℤ) (C:ℕ) (h2:∀ x y,Γ.dist x y ≤ C*l1 (f x-f y)+C)
    (h3:∀ z,∃ x,l1 (f x-z) ≤ C) :
    ∃ K K':ℕ,∀ n,1 ≤ n → n^k ≤ (GraphTopology.zW Γ o (K*n+K')).ncard:=by
  refine ⟨C*((2*C+1)*k),C*(C+l1 (f o))+C,fun n _=>?_⟩
  choose g hg using h3
  let z:(Fin k → Fin n) → (Fin k → ℤ):=fun v i=>(2*C+1:ℕ)*((v i:ℕ):ℤ)
  let e:(Fin k → Fin n) → X:=fun v=>g (z v)
  have hinj:Function.Injective e:=by
    intro v w hvw
    by_contra hne
    obtain ⟨i,hi⟩:=Function.ne_iff.mp hne
    have h4:l1 (z v-z w) ≤ 2*C:=by
      have h5:=zRx (-(f (e v)-z v)) (f (e w)-z w)
      have h6:-(f (e v)-z v)+(f (e w)-z w)=z v-z w:=by rw [hvw]; abel
      rw [h6,zTh]at h5
      have h7:l1 (f (e v)-z v) ≤ C:=hg (z v)
      have h8:l1 (f (e w)-z w) ≤ C:=hg (z w)
      omega
    have h7:(z v i-z w i).natAbs ≤ l1 (z v-z w):=
      Finset.single_le_sum (f:=fun i=>((z v-z w) i).natAbs) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    have h8:z v i-z w i=(2*C+1:ℕ)*(((v i:ℕ):ℤ)-((w i:ℕ):ℤ)):=by simp only [z]; ring
    rw [h8,Int.natAbs_mul,Int.natAbs_natCast]at h7
    have h9:1 ≤ (((v i:ℕ):ℤ)-((w i:ℕ):ℤ)).natAbs:=by
      have:(v i:ℕ) ≠ (w i:ℕ):=fun h=>hi (Fin.ext h)
      omega
    have h10:=Nat.mul_le_mul_left (2*C+1) h9
    omega
  have hsub:Set.range e ⊆ GraphTopology.zW Γ o (C*((2*C+1)*k)*n+(C*(C+l1 (f o))+C)):=by
    rintro _ ⟨v,rfl⟩
    rw [zLs Γ hc]
    refine (h2 o (e v)).trans ?_
    have h4:l1 (z v) ≤ (2*C+1)*k*n:=by
      unfold l1
      calc ∑ i,(z v i).natAbs ≤ ∑ _i:Fin k,(2*C+1)*n:=by
            apply Finset.sum_le_sum; intro i _
            simp only [z]
            rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _ (v i).2.le
        _=(2*C+1)*k*n:=by simp; ring
    have h5:l1 (f o-f (e v)) ≤ l1 (f o)+(C+l1 (z v)):=by
      have h6:=zRx (f o) (-(f (e v)))
      have h7:=zRx (f (e v)-z v) (z v)
      rw [sub_add_cancel]at h7
      rw [← sub_eq_add_neg,zTh]at h6
      have h8:l1 (f (e v)-z v) ≤ C:=hg (z v)
      omega
    calc C*l1 (f o-f (e v))+C ≤ C*(l1 (f o)+(C+(2*C+1)*k*n))+C:=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
      _=_:=by ring
  have h4:=Set.ncard_le_ncard hsub (GraphTopology.yG Γ hl o _)
  rw [← Set.image_univ,Set.ncard_image_of_injective _ hinj,Set.ncard_univ]at h4
  simpa using h4
theorem zUc {X:Type*} [Infinite X] (Γ:SimpleGraph X) (hc:Γ.Connected)
  (hl:∀ x,(Γ.neighborSet x).Finite) (ht:∀ x y,∃ g:Γ ≃g Γ,g x=y) (o:X)
  (ε:ℝ) (hε:0 < ε)
  (hs:∀ R:ℕ,∃ n ≥ R,((GraphTopology.zW Γ o n).ncard:ℝ) < (n:ℝ)^(4-ε)) :
  ∃ k:ℕ,1 ≤ k∧k ≤ 3∧∃ (f:X → Fin k → ℤ) (C:ℕ),(∀ x y,l1 (f x-f y) ≤ C*Γ.dist x y) ∧
   (∀ x y,Γ.dist x y ≤ C*l1 (f x-f y)+C)∧∀ z,∃ x,l1 (f x-z) ≤ C:=by
 let _:TopologicalSpace X:=⊥
 let _:DiscreteTopology X:=⟨rfl⟩
 let _:TopologicalSpace (Γ ≃g Γ):=GraphTopology.jP Γ
 have hmono:Monotone (fun n=>(GraphTopology.zW Γ o n).ncard):=fun a b hab=>
  Set.ncard_le_ncard (GraphTopology.zNf Γ o hab) (GraphTopology.yG Γ hl o b)
 have hpoly:∀ R:ℕ,∃ n ≥ R,(GraphTopology.zW Γ o n).ncard ≤ n^4:=by
  intro R
  obtain ⟨n,hn,h⟩:=hs (max R 1)
  refine ⟨n,(le_max_left _ _).trans hn,?_⟩
  have hn1:(1:ℝ) ≤ n:=by exact_mod_cast (le_max_right _ _).trans hn
  have h1:(n:ℝ)^(4-ε) ≤ (n:ℝ)^((4:ℕ):ℝ):=Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  rw [Real.rpow_natCast]at h1
  exact_mod_cast h.le.trans h1
 obtain ⟨H,hHn,hcH,hoH⟩:=GraphTopology.qT Γ hc hl ht o 4 hpoly
 let:=hHn
 let Q:=(Γ ≃g Γ) ⧸ H
 let π:(Γ ≃g Γ) →* Q:=QuotientGroup.mk' H
 have hπ:Function.Surjective π:=QuotientGroup.mk'_surjective H
 obtain ⟨S,hSf,hS1,hSi,hSgen,d,hSg⟩:=
  GraphTopology.zAm Γ hc hl ht o 4 hpoly H hoH
 have hQfg:Group.FG Q:=Group.fg_iff.mpr ⟨S,hSgen,hSf⟩
 obtain ⟨N,hN,hNi⟩:=SparseGrowth.zBp d Q
  ⟨S,hSf,hS1,hSi,hSgen,1,by simpa only [one_mul] using hSg⟩
 let:=hN
 let:=hNi
 let _:DiscreteTopology Q:=QuotientGroup.discreteTopology hoH
 have hB:(π '' {g:Γ ≃g Γ | g o = o}).Finite:=isCompact_iff_finite.mp
  ((GraphTopology.zHq Γ hc hl o).image QuotientGroup.continuous_mk)
 have hS':(π '' {g:Γ ≃g Γ | Γ.dist o (g o) ≤ 1}).Finite:=by
  have:{g:Γ ≃g Γ | Γ.dist o (g o) ≤ 1}={g:Γ ≃g Γ | g o∈GraphTopology.zW Γ o 1}:=by
   ext g; exact (zLs Γ hc _ _ _).symm
  rw [this]
  exact isCompact_iff_finite.mp ((GraphTopology.vM Γ hc hl o 1).image QuotientGroup.continuous_mk)
 have hker:∃ D:ℕ,LB Γ π o 1 D:=by
  obtain ⟨D,hD⟩:=((GraphTopology.zGr Γ H hcH o).image (fun x=>Γ.dist o x)).bddAbove
  refine ⟨D,fun a ha=>hD ⟨a o,⟨a,?_,rfl⟩,rfl⟩⟩
  exact (QuotientGroup.eq_one_iff a).mp ha
 rcases zNg N with ⟨k,ψ,hψ,hψk⟩ | ⟨x,y,hinj⟩
 ·obtain ⟨f,C,h1,h2,h3⟩:=zSa hc ht hπ hker hB hS' N ψ hψ hψk
  refine ⟨k,?_,?_,f,C,h1,h2,h3⟩
  ·by_contra hk
   have hk0:k=0:=by omega
   subst hk0
   apply Set.infinite_univ (α:=X)
   apply (GraphTopology.yG Γ hl o C).subset
   intro x _
   rw [zLs Γ hc]
   simpa [l1] using h2 o x
  ·obtain ⟨K,K',hK⟩:=zSd Γ hc hl o f C h2 h3
   have:=zQx _ hmono ε hε hs k K K' 1 (fun n hn=>by simpa using hK n hn)
   omega
 ·exfalso
  obtain ⟨D,hD⟩:=id hker
  obtain ⟨m,hm⟩:=zHp hc hπ hker (Set.toFinite ({x,y,x⁻¹,y⁻¹}:Set Q))
  have hx:=hm x (by simp)
  have hy:=hm y (by simp)
  have hx':=hm x⁻¹ (by simp)
  have hy':=hm y⁻¹ (by simp)
  have hpw {q:Q} (hq:LB Γ π o q m) (n i:ℕ) (hi:i ≤ n):LB Γ π o (q^i) (n*m+D):=
   (hq.pow hc hπ D hD i).mono (Nat.add_le_add_right (Nat.mul_le_mul_right _ hi) _)
  have key:∀ n:ℕ,1 ≤ n → n^4 ≤ (GraphTopology.zW Γ o (10*m*n+10*D)).ncard *
    (π '' {g:Γ ≃g Γ | g o = o}).ncard:=by
   intro n hn
   refine le_trans ?_ (GraphTopology.qQ Γ hl ht o π hB _)
   have hsub:Set.range (word x y n) ⊆ π '' GraphTopology.zV Γ o (10*m*n+10*D):=by
    rintro _ ⟨⟨a,b,i,j⟩,rfl⟩
    have hw:word x y n (a,b,i,j)=x^(a:ℕ)*y^(b:ℕ) *
      ((x^(i:ℕ)*y^n*x⁻¹^(i:ℕ)*y⁻¹^n)*(x^(j:ℕ)*y^1*x⁻¹^(j:ℕ)*y⁻¹^1)):=by
     simp only [word,commutatorElement_def,inv_pow,pow_one]
    have h1:=((hpw hx n a a.2.le).mul hc hπ (hpw hy n b b.2.le)).mul hc hπ
     ((((hpw hx n i i.2.le).mul hc hπ (hpw hy n n le_rfl)).mul hc hπ (hpw hx' n i i.2.le)).mul hc hπ
       (hpw hy' n n le_rfl) |>.mul hc hπ
      ((((hpw hx n j j.2.le).mul hc hπ (hpw hy n 1 hn)).mul hc hπ (hpw hx' n j j.2.le)).mul hc hπ
       (hpw hy' n 1 hn)))
    rw [← hw]at h1
    obtain ⟨g,hg⟩:=hπ (word x y n (a,b,i,j))
    refine ⟨g,?_,hg⟩
    change g o∈GraphTopology.zW Γ o _
    rw [zLs Γ hc]
    refine (h1 g hg).trans (le_of_eq (by ring))
   have hfin:(π '' GraphTopology.zV Γ o (10*m*n+10*D)).Finite:=
    isCompact_iff_finite.mp ((GraphTopology.vM Γ hc hl o _).image QuotientGroup.continuous_mk)
   have h4:=Set.ncard_le_ncard hsub hfin
   rw [← Set.image_univ,Set.ncard_image_of_injective _ (hinj n),Set.ncard_univ]at h4
   refine le_trans (le_of_eq ?_) h4
   simp only [Nat.card_prod,Nat.card_fin]; ring
  have:=zQx _ hmono ε hε hs 4 (10*m) (10*D) _ key
  omega
end Mo510858
end
section
noncomputable section
namespace Mo510858
open OAI OAI.CriticalPercolation OAI.CriticalPercolation.HomogeneousAnalysis
open OMA.S_mo_510858
open scoped ENNReal
open Filter
section Bridge
variable {V:Type*} (G:SimpleGraph V) [G.LocallyFinite] (W:zS V) (hW:W.graph=G)
 (nb:∀ x:V,(G.neighborFinset x).Nonempty)
include hW in
lemma zRw (x:V):W.zC x=G.neighborFinset x:=by
 ext y
 rw [W.zQ,SimpleGraph.mem_neighborFinset,hW]
include hW in
lemma zTy (n:ℕ) (x:V):walkLaw G nb W.root n x=ENNReal.ofReal (pr W n x):=by
 induction n generalizing x with
 | zero=>
  simp only [walkLaw,pr,PMF.pure_apply]
  split_ifs <;> simp
 | succ n ih=>
  have hcard (y:V):(G.neighborFinset y).card=W.degree:=by
   rw [← zRw G W hW,W.yY]
  have hdeg:0 < W.degree:=by rw [← hcard x]; exact Finset.card_pos.mpr (nb x)
  have hdr:(0:ℝ) < W.degree:=by exact_mod_cast hdeg
  simp only [walkLaw,PMF.bind_apply]
  rw [tsum_eq_sum (s:=W.zC x)]
  ·change _=ENNReal.ofReal (avg W (pr W n) x)
   unfold avg
   rw [Finset.sum_div,ENNReal.ofReal_sum_of_nonneg
    (fun y _=>div_nonneg (xQ W n y) hdr.le)]
   apply Finset.sum_congr rfl
   intro y hy
   have hy':x∈G.neighborFinset y:=by
    rw [← zRw G W hW]; exact W.zQ.mpr (W.zQ.mp hy).symm
   rw [ih,PMF.uniformOfFinset_apply_of_mem _ hy',hcard,div_eq_mul_inv,
    ENNReal.ofReal_mul (xQ W n y),ENNReal.ofReal_inv_of_pos hdr,ENNReal.ofReal_natCast]
  ·intro y hy
   have hy':x ∉ G.neighborFinset y:=by
    rw [← zRw G W hW]
    intro h; exact hy (W.zQ.mpr (W.zQ.mp h).symm)
   rw [PMF.uniformOfFinset_apply_of_notMem _ hy',mul_zero]
include hW in
lemma zTv (n:ℕ):expectedIntersections G nb W.root n=meet W n:=by
 unfold expectedIntersections meet
 apply Finset.sum_congr rfl; intro i _
 apply Finset.sum_congr rfl; intro j _
 rw [← zUf,zAa _ (uD W i)]
 have h1 (x:V):walkLaw G nb W.root i x*walkLaw G nb W.root j x=ENNReal.ofReal (pr W i x*pr W j x):=by
  rw [zTy G W hW,zTy G W hW,ENNReal.ofReal_mul (xQ W i x)]
 simp_rw [h1]
 rw [tsum_eq_sum (s:=W.ball i) (fun x hx=>by rw [uD W i x hx,zero_mul,ENNReal.ofReal_zero]),
  ← ENNReal.ofReal_sum_of_nonneg (fun x _=>mul_nonneg (xQ W i x) (xQ W j x)),
  ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _=>mul_nonneg (xQ W i x) (xQ W j x))]
end Bridge
lemma zRm {k:ℕ} (a b:Fin k → ℤ):latticeDistance a b=(l1 (a-b):ℝ):=by
 simp [latticeDistance,l1]
theorem final:type_of% @OMA.S_mo_510858.main:=by
 intro V _ G _ d v nb hc hd hr ht ⟨c,α,hc0,hα,hI⟩
 let W:zS V:=⟨G,hc,fun x=>Set.toFinite _,ht,v⟩
 have hW:W.graph=G:=rfl
 have hdeg:0 < W.degree:=by
  change 0 < (W.zC v).card
  rw [zRw G W hW]; exact Finset.card_pos.mpr (nb v)
 obtain ⟨ε,hε,_,hs⟩:=zSy W hdeg c α hc0 hα (by
  filter_upwards [hI]with n hn
  rw [← zTv G W hW nb n]; exact hn)
 obtain ⟨k,hk1,hk3,f,C,h1,h2,h3⟩:=zUc G hc W.locallyFinite ht v ε hε (by
  intro R
  obtain ⟨n,hn,h⟩:=hs R
  refine ⟨n,hn,?_⟩
  rw [Set.ncard_eq_toFinset_card _ (GraphTopology.yG G W.locallyFinite v n)]
  exact h)
 refine ⟨k,hk1,hk3,f,(C:ℝ)+1,(C:ℝ)+1,by linarith [(Nat.cast_nonneg C:(0:ℝ) ≤ C)],by positivity,?_,?_⟩
 ·intro x y
  rw [zRm]
  have e1:(l1 (f x-f y):ℝ) ≤ C*G.dist x y:=by exact_mod_cast h1 x y
  have e2:(G.dist x y:ℝ) ≤ C*l1 (f x-f y)+C:=by exact_mod_cast h2 x y
  have e3:(0:ℝ) ≤ l1 (f x-f y):=Nat.cast_nonneg _
  have e4:(0:ℝ) ≤ G.dist x y:=Nat.cast_nonneg _
  have e5:(0:ℝ) ≤ C:=Nat.cast_nonneg _
  constructor
  ·rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
   nlinarith
  ·nlinarith
 ·intro z
  obtain ⟨x,hx⟩:=h3 z
  refine ⟨x,?_⟩
  rw [zRm]
  have:(l1 (f x-z):ℝ) ≤ C:=by exact_mod_cast hx
  linarith
end Mo510858
end
theorem OMA.solution:type_of% @OMA.S_mo_510858.main:=Mo510858.final
