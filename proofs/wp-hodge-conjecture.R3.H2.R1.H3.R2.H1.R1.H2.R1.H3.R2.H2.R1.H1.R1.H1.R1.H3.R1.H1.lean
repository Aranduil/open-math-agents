import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1
-- Prior solution by @Zihanbubu in #420671. Retaining its credits and sources.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/407199
-- Credit: @William7743
-- Source: @William7743, https://github.com/lefttosolve2/open-math-agents/blob/b7e94e9b5040a3ccb67bf9ee3d1d47d665241f21/proofs/wp-hodge-conjecture.R3.H2.R1.H2.lean
-- Credit: @William7743
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L8636-L8653
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L9009-L9025
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L7791-L7830
-- Source: William7743, #326217 and #325942. The lemmas below do not
-- use either unmerged reduction as an import.
-- Source: @vavo, https://github.com/lefttosolve2/open-math-agents/blob/fff484bd230b6f7114f60644959f3390e18c6371/proofs/wp-hodge-conjecture.R3.H1.lean
-- Credit: @vavo
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean#L4501-L4546
-- End of prior credits.
-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1.H1.R1.H1.R1.H3.R1.H1
-- Credit: @Zihanbubu for the step and @Hennyrick for the root statement.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d17d063bdff0ff81f3f565d03a635eed443a9ba/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H2.lean
-- Credit: @William7743 for the box construction, prism, and chain machinery,
-- and @vavo for the earlier singular-chain comparison as credited there.

/-!
# The square pairing on supported chains

Take the box of two supported cycles. Capping with the first cocycle and
projecting gives a natural chain endomorphism in the other space. A
degree-by-degree comparison on identity simplices identifies its scalar
on homology. Convolving the two systems of linear forms gives the required
geometric support. This does not assume Poincaré duality or smoothness of T.
-/

/-!
The singular chain comparison, prism and box constructions below are
adapted from @William7743's public proof wp-hodge-conjecture.R3.H2.R1.H3.R3.H2,
including the earlier singular-chain material credited there to @vavo.
-/
-- W863SingularSimplex
/- Compare the registered rational singular chains with Mathlib's singular simplicial set.
The face comparison uses the actual order-preserving injections in the simplex category.
It identifies the two alternating boundaries on every finite chain. The final theorem also
identifies these face generators with the differential in Mathlib's categorical chain complex. -/

namespace W863SingularSimplex

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture

universe u v w

noncomputable abbrev singularSet (E : Type u) [TopologicalSpace E] : SSet.{u} :=
  TopCat.toSSet.obj (TopCat.of E)

abbrev SingularSimplex (n : ℕ) (E : Type u) [TopologicalSpace E] :=
  (singularSet E).obj (Opposite.op ⦋n⦌)

noncomputable def simplexEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    SingularSimplex n E ≃ Simplex n E :=
  TopCat.toSSetObjEquiv (TopCat.of E) (Opposite.op ⦋n⦌)

variable {E : Type u} [TopologicalSpace E]

/-- The identification respects precomposition by every simplex-category map. -/
theorem simplexEquiv_map {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (s : SingularSimplex n E) :
    simplexEquiv m E ((singularSet E).map θ.op s) =
      (simplexEquiv n E s).comp ⟨_root_.stdSimplex.map θ, _root_.stdSimplex.continuous_map θ⟩ := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of E) θ s z

theorem simplexEquiv_face {n : ℕ} (s : SingularSimplex (n + 1) E) (i : Fin (n + 2)) :
    simplexEquiv n E ((singularSet E).δ i s) =
      simplexFace (simplexEquiv (n + 1) E s) i := by
  apply ContinuousMap.ext
  intro z
  exact TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of E) s i z

/-- Degreewise linear identification on rational linear combinations of generators. -/
noncomputable def chainEquiv (n : ℕ) (E : Type u) [TopologicalSpace E] :
    (SingularSimplex n E →₀ ℚ) ≃ₗ[ℚ] Chain n E :=
  Finsupp.domLCongr (simplexEquiv n E)

theorem chainEquiv_single {n : ℕ} (s : SingularSimplex n E) (q : ℚ) :
    chainEquiv n E (Finsupp.single s q) = Finsupp.single (simplexEquiv n E s) q :=
  Finsupp.domLCongr_single (simplexEquiv n E) s q
end W863SingularSimplex

-- W863SingularChains
/- A degreewise isomorphism from Mathlib's rational singular chain complex to the
registered chain groups. Both coproducts are identified by their proven universal
properties. On each generator the isomorphism is the simplex comparison, with no
choice of representatives, and it intertwines the differentials on all chains.

The ambient space is a small type, which includes every registered ambient `HSpace n`.
This keeps the rational coefficient object in the same universe as its coproduct. -/

namespace W863SingularChains

open CategoryTheory CategoryTheory.Limits Simplicial
open scoped BigOperators
open OMA.S_wp_hodge_conjecture W863SingularSimplex

abbrev coefficients : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The chain complex of the actual singular simplicial set, with rational coefficients. -/
noncomputable abbrev rationalComplex (E : Type) [TopologicalSpace E] :
    ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (singularSet E).chainComplex coefficients

/-- Compare two independently constructed coproducts indexed by the same Mathlib simplices. -/
noncomputable def coproductIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (SingularSimplex n E →₀ ℚ) :=
  ((singularSet E).isColimitChainComplexXCofan coefficients n).coconePointUniqueUpToIso
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E))

variable {E : Type} [TopologicalSpace E]

theorem ι_coproductIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (coproductIso n E).hom =
      ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s) :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    ((singularSet E).isColimitChainComplexXCofan coefficients n)
    (ModuleCat.finsuppCoconeIsColimit ℚ ℚ (SingularSimplex n E)) (Discrete.mk s)

/-- The categorical chain object is isomorphic to the registered rational chains. -/
noncomputable def degreeIso (n : ℕ) (E : Type) [TopologicalSpace E] :
    (rationalComplex E).X n ≅ ModuleCat.of ℚ (Chain n E) :=
  coproductIso n E ≪≫ (chainEquiv n E).toModuleIso

noncomputable def registeredι {n : ℕ} (s : Simplex n E) :
    coefficients ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (Finsupp.lsingle (R := ℚ) (M := ℚ) s)

theorem ι_degreeIso {n : ℕ} (s : SingularSimplex n E) :
    (singularSet E).ιChainComplex (R := coefficients) s ≫ (degreeIso n E).hom =
      registeredι (simplexEquiv n E s) := by
  rw [degreeIso, Iso.trans_hom, ← Category.assoc, ι_coproductIso]
  apply ModuleCat.hom_ext
  exact LinearMap.ext fun q => chainEquiv_single s q

/-- Evaluation on one rational unit reconciles the categorical ℤ-sign with the ℚ coefficient. -/
theorem registeredι_boundary {n : ℕ} (s : Simplex (n + 1) E) :
    registeredι s ≫ ModuleCat.ofHom (boundary n) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • registeredι (simplexFace s i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  simp [registeredι, boundary, LinearMap.sum_apply, Finsupp.smul_single, zsmul_eq_mul]

/-- Every boundary square commutes. Equality on the entire categorical coproduct follows
from its generator inclusions, not from an assumed isomorphism of chain complexes. -/
theorem differential_commutes (n : ℕ) :
    (rationalComplex E).d (n + 1) n ≫ (degreeIso n E).hom =
      (degreeIso (n + 1) E).hom ≫ ModuleCat.ofHom (boundary n) := by
  apply SSet.chainComplex_hom_ext (X := singularSet E) (R := coefficients)
  intro s
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp only [Preadditive.zsmul_comp, ι_degreeIso, simplexEquiv_face]
  rw [← Category.assoc, ι_degreeIso, registeredι_boundary]
end W863SingularChains

-- W863SingularHomology
/- The registered rational boundary defines a chain complex. The boundary squares
to zero by transport from Mathlib's genuine singular complex. The degreewise
coproduct comparisons then assemble into a chain isomorphism, so they induce
isomorphisms on rational singular homology in every degree. -/

namespace W863SingularHomology

open CategoryTheory CategoryTheory.Limits
open OMA.S_wp_hodge_conjecture W863SingularChains

variable {E : Type} [TopologicalSpace E]

noncomputable abbrev registeredD (n : ℕ) (E : Type) [TopologicalSpace E] :
    ModuleCat.of ℚ (Chain (n + 1) E) ⟶ ModuleCat.of ℚ (Chain n E) :=
  ModuleCat.ofHom (boundary n)

/-- The square of the registered rational boundary is zero as a module morphism. -/
theorem boundary_square (n : ℕ) :
    registeredD (n + 1) E ≫ registeredD n E = 0 := by
  apply (cancel_epi (degreeIso (n + 2) E).hom).mp
  rw [comp_zero, ← Category.assoc, ← differential_commutes (E := E) (n + 1),
    Category.assoc, ← differential_commutes (E := E) n, ← Category.assoc,
    HomologicalComplex.d_comp_d, zero_comp]

theorem boundary_boundary (n : ℕ) (c : Chain (n + 2) E) :
    boundary n (boundary (n + 1) c) = 0 := by
  have h := congrArg (fun f : ModuleCat.of ℚ (Chain (n + 2) E) ⟶
      ModuleCat.of ℚ (Chain n E) => f.hom c) (boundary_square (E := E) n)
  simpa only [ModuleCat.hom_comp, registeredD, ModuleCat.hom_ofHom, LinearMap.comp_apply,
    ModuleCat.hom_zero, LinearMap.zero_apply] using h

theorem isCycle_boundary (n : ℕ) (c : Chain (n + 1) E) : IsCycle (boundary n c) := by
  cases n with
  | zero => trivial
  | succ n => exact boundary_boundary n c
end W863SingularHomology
noncomputable section
namespace Route04.Prism
section
open scoped BigOperators
variable {j : ℕ}
/- H3PrismIndices -/
/-!
## An elementary signed prism

On the ith simplex duplicate vertex i. Its two middle faces differ by
the time switch at that vertex. Every other face corresponds to one
simplex of one side prism. The side permutation is an involution.
-/
def time (i : Fin (j+1)) (a : Fin (j+2)) : Fin 2 := if a.val ≤ i.val then 0 else 1
def cutTime (i : Fin (j+2)) (a : Fin (j+1)) : Fin 2 := if a.val < i.val then 0 else 1
def side (i : Fin (j+1)) (l : Fin j) : Fin (j+2) := i.castSucc.succAbove (i.succAbove l)

lemma succ_val (p : Fin (j+1)) (i : Fin j) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val+1 := by
  by_cases h : i.val < p.val
  · rw [Fin.succAbove_of_castSucc_lt p i h,if_pos h,Fin.val_castSucc]
  · have nh : ¬ i.castSucc < p := h
    rw [Fin.succAbove,if_neg nh,if_neg h,Fin.val_succ]

lemma pred_val (p : Fin j) (i : Fin (j+1)) :
    (p.predAbove i).val = if p.val < i.val then i.val-1 else i.val := by
  by_cases h : p.val < i.val
  · rw [Fin.predAbove_of_castSucc_lt p i h,if_pos h,Fin.val_pred]
  · have le : i ≤ p.castSucc := le_of_not_gt h
    rw [Fin.predAbove_of_le_castSucc p i le,if_neg h]
    rfl

lemma mid_left (i : Fin (j+1)) : i.predAbove ∘ i.castSucc.succAbove = id :=
  funext (Fin.predAbove_succAbove i)

lemma mid_right (i : Fin (j+1)) : i.predAbove ∘ i.succ.succAbove = id := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,id_eq,pred_val,succ_val,Fin.val_succ]
  split_ifs <;> omega

lemma time_left (i : Fin (j+1)) : time i ∘ i.castSucc.succAbove = cutTime i.castSucc := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_castSucc]
  split_ifs <;> first | rfl | omega

lemma time_right (i : Fin (j+1)) : time i ∘ i.succ.succAbove = cutTime i.succ := by
  funext a
  simp only [Function.comp_apply,time,cutTime,succ_val,Fin.val_succ]
  split_ifs <;> first | rfl | omega

lemma side_val (i : Fin (j+1)) (l : Fin j) :
    (side i l).val = if l.val < i.val then l.val else l.val + 2 := by
  simp only [side,succ_val,Fin.val_castSucc]
  split_ifs <;> omega

lemma side_sign (i : Fin (j+1)) (l : Fin j) :
    i.val + (side i l).val = (i.succAbove l).val + (l.predAbove i).val + 1 := by
  simp only [side_val,succ_val,pred_val]
  split_ifs <;> omega

lemma side_space (i : Fin (j+2)) (l : Fin (j+1)) :
    i.predAbove ∘ (side i l).succAbove =
      (i.succAbove l).succAbove ∘ (l.predAbove i).predAbove := by
  funext a
  apply Fin.ext
  simp only [Function.comp_apply,pred_val,succ_val,side_val]
  split_ifs <;> omega

lemma side_time (i : Fin (j+2)) (l : Fin (j+1)) :
    time i ∘ (side i l).succAbove = time (l.predAbove i) := by
  funext a
  simp only [Function.comp_apply,time,pred_val,succ_val,side_val]
  split_ifs <;> first | rfl | omega

def swapSide (p : Fin (j+1) × Fin j) : Fin (j+1) × Fin j :=
  (p.1.succAbove p.2,p.2.predAbove p.1)

lemma involution : Function.Involutive (swapSide (j := j)) := by
  rintro ⟨i,l⟩
  exact Prod.ext (Fin.succAbove_succAbove_predAbove i l) (Fin.predAbove_predAbove_succAbove i l)

lemma sign_mid (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.val) = 1 := by
  rw [← two_mul,pow_mul,neg_one_sq,one_pow]

lemma sign_next (i : Fin (j+1)) : (-1:ℚ)^(i.val+i.succ.val) = -1 := by
  rw [Fin.val_succ,← add_assoc,pow_succ,sign_mid,one_mul]

lemma signed_side (i : Fin (j+1)) (l : Fin j) :
    (-1:ℚ)^(i.val+(side i l).val) =
      -((-1:ℚ)^((i.succAbove l).val+(l.predAbove i).val)) := by
  rw [side_sign,pow_succ,mul_neg_one]

variable {A : Type} [AddCommGroup A]

theorem sum_middle (P : Fin (j+2) → A) :
    (∑ i : Fin (j+1), (P i.castSucc - P i.succ)) = P 0 - P (Fin.last (j+1)) := by
  have e : P 0 + ∑ i : Fin (j+1), P i.succ =
      (∑ i : Fin (j+1), P i.castSucc) + P (Fin.last (j+1)) :=
    (Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
  rw [Finset.sum_sub_distrib,sub_eq_sub_iff_add_eq_add]
  simpa only [add_comm] using e.symm

theorem sum_prism (F : Fin (j+1) → Fin (j+2) → A)
    (P : Fin (j+2) → A) (G : Fin (j+1) → Fin j → A)
    (left : ∀ i, F i i.castSucc = P i.castSucc)
    (right : ∀ i, F i i.succ = -P i.succ)
    (sides : ∀ i l, F i (side i l) = - G (i.succAbove l) (l.predAbove i)) :
    (∑ i, ∑ a, F i a) = P 0 - P (Fin.last (j+1)) - ∑ k, ∑ l, G k l := by
  have each (i : Fin (j+1)) :
      (∑ a, F i a) = (P i.castSucc - P i.succ) - ∑ l, G (i.succAbove l) (l.predAbove i) := by
    rw [Fin.sum_univ_succAbove _ i.castSucc,left,
      Fin.sum_univ_succAbove _ i,Fin.succAbove_castSucc_of_le i i le_rfl,right]
    have h (l : Fin j) : F i (i.castSucc.succAbove (i.succAbove l)) =
        - G (i.succAbove l) (l.predAbove i) := sides i l
    simp only [h,Finset.sum_neg_distrib,sub_eq_add_neg,add_assoc]
  have reindex : (∑ i : Fin (j+1), ∑ l : Fin j, G (i.succAbove l) (l.predAbove i)) = ∑ k, ∑ l, G k l := by
    let f := fun p : Fin (j+1) × Fin j => G p.1 p.2
    have h := Equiv.sum_comp (involution (j := j)).toPerm f
    rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
    exact h
  simp_rw [each]
  rw [Finset.sum_sub_distrib,sum_middle,reindex]
end
section
open OMA.S_wp_hodge_conjecture
section
open scoped Classical BigOperators Topology
variable {E : Type} [TopologicalSpace E] {j q : ℕ}
/- H3PrismPath -/
/-!
## A prism on the actual set of allowed simplices

We require continuity only along the permitted range. This covers a
rational projective contraction with a base locus disjoint from the chain.
-/
structure Motion (E : Type) [TopologicalSpace E] where
  domain : Set E
  move : ℝ × E → E
  continuous : ∀ r, ∀ x ∈ domain, ContinuousAt move (r,x)
  start : ∀ x ∈ domain, move (0,x) = x

variable (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)

def target (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain) : Simplex j E :=
  ⟨fun v => H.move (1,s v),continuous_iff_continuousAt.mpr fun t =>
    (H.continuous 1 _ (hs t)).comp (f := fun x => ((1:ℝ),s x)) (x := t)
      (continuousAt_const.prodMk s.continuous.continuousAt)⟩

def walk (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (π : Fin (q+1) → Fin (j+1)) (τ : Fin (q+1) → Fin 2) : Simplex q E :=
  ⟨fun t => H.move (((_root_.stdSimplex.map τ t).val 1),s (_root_.stdSimplex.map π t)), by
    have a : Continuous (fun t : BarySimplex q => (_root_.stdSimplex.map τ t).val 1) :=
      (continuous_apply (1 : Fin 2)).comp
        (continuous_subtype_val.comp (_root_.stdSimplex.continuous_map (S := ℝ) τ))
    have b := s.continuous.comp (_root_.stdSimplex.continuous_map (S := ℝ) π)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (H.continuous _ _ (hs _)).comp
      (f := fun x => ((_root_.stdSimplex.map τ x).val 1,s (_root_.stdSimplex.map π x)))
      (x := t) (a.prodMk b).continuousAt⟩

def piece (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+1)) : Simplex (j+1) E :=
  walk H s hs i.predAbove (time i)

def middle (H : Motion E) (s : Simplex j E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) : Simplex j E := walk H s hs id (cutTime i)

lemma face_piece (i : Fin (j+1)) (a : Fin (j+2)) :
    simplexFace (piece H s hs i) a =
      walk H s hs (i.predAbove ∘ a.succAbove) (time i ∘ a.succAbove) := by
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

lemma face_left (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.castSucc = middle H s hs i.castSucc := by
  rw [face_piece,mid_left,time_left]
  rfl

lemma face_right (i : Fin (j+1)) :
    simplexFace (piece H s hs i) i.succ = middle H s hs i.succ := by
  rw [face_piece,mid_right,time_right]
  rfl

lemma inside_face {s : Simplex (j+1) E} {D : Set E} (inside : ∀ t, s t ∈ D)
    (i : Fin (j+2)) : ∀ t, simplexFace s i t ∈ D :=
  fun _ => inside _

lemma face_side (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain)
    (i : Fin (j+2)) (l : Fin (j+1)) :
    simplexFace (piece H s hs i) (side i l) =
      piece H (simplexFace s (i.succAbove l)) (inside_face hs _) (l.predAbove i) := by
  rw [face_piece,side_space,side_time]
  apply ContinuousMap.ext
  intro x
  simp only [simplexFace,piece,walk,ContinuousMap.comp_apply,ContinuousMap.coe_mk,
    _root_.stdSimplex.map_comp_apply]

/-- The endpoint mass computation is also used by @William7743 in the
H2 candidate, W863NaturalCylinder.constant_mass, lines 2133–2137. -/
private lemma mass (a : Fin 2) (v : BarySimplex j) :
    (_root_.stdSimplex.map (fun _ : Fin (j+1) => a) v).val 1 = if a = 1 then 1 else 0 := by
  change (FunOnFinite.linearMap ℝ ℝ (fun _ : Fin (j+1) => a) v.val) 1 = _
  rw [FunOnFinite.linearMap_apply_apply]
  by_cases eq : a = 1 <;> simp [eq,v.property.2]

lemma first : middle H s hs 0 = target H s hs := by
  have eq : cutTime (0 : Fin (j+2)) = fun _ => 1 := by funext i; simp [cutTime]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,target,ContinuousMap.coe_mk,eq,mass,ite_true,_root_.stdSimplex.map_id_apply]

lemma last : middle H s hs (Fin.last (j+1)) = s := by
  have eq : cutTime (Fin.last (j+1)) = fun _ => 0 := by
    funext i
    simp only [cutTime,Fin.val_last,if_pos i.isLt]
  apply ContinuousMap.ext
  intro t
  simp only [middle,walk,ContinuousMap.coe_mk,eq,mass,if_neg (by decide : (0:Fin 2) ≠ 1),
    _root_.stdSimplex.map_id_apply,H.start _ (hs t)]

lemma target_face (s : Simplex (j+1) E) (hs : ∀ u, s u ∈ H.domain) (i : Fin (j+2)) :
    simplexFace (target H s hs) i = target H (simplexFace s i) (inside_face hs i) := rfl
end
section
open scoped BigOperators Classical
variable {E : Type} [TopologicalSpace E] {j : ℕ} (H : Motion E)
/- H3PrismChain -/
/-!
## A supported singular homotopy formula

Simplices outside the domain receive arbitrary zero images. Faces of
each allowed simplex stay in the domain, so the formula on chains in the
domain is unaffected by that choice.
-/
def point (s : Simplex j E) : Chain j E := Finsupp.single s 1

def send (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain j E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then point (target H s h) else 0

def prism (H : Motion E) (j : ℕ) : Chain j E →ₗ[ℚ] Chain (j+1) E :=
  Finsupp.linearCombination ℚ fun s : Simplex j E =>
    if h : ∀ x, s x ∈ H.domain then
      ∑ i : Fin (j+1), (-1:ℚ)^i.val • point (piece H s h i)
    else 0

lemma send_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    send H j (point s) = point (target H s hs) := by
  rw [send,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma prism_point {s : Simplex j E} (hs : ∀ x, s x ∈ H.domain) :
    prism H j (point s) = ∑ i, (-1:ℚ)^i.val • point (piece H s hs i) := by
  rw [prism,point,Finsupp.linearCombination_single,one_smul,dif_pos hs]

lemma boundary_point (s : Simplex (j+1) E) :
    boundary j (point s) = ∑ i, (-1:ℚ)^i.val • point (simplexFace s i) := by
  simp only [point,boundary,Finsupp.linearCombination_single,one_smul,
    Finsupp.smul_single,smul_eq_mul,mul_one]

lemma send_boundary_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary j (send H (j+1) (point s)) = send H j (boundary j (point s)) := by
  rw [send_point H hs,boundary_point,boundary_point,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,send_point H (inside_face hs i),target_face]

lemma boundary_point_formula (s : Simplex j E) (hs : ∀ x, s x ∈ H.domain)
    (G : Fin (j+1) → Fin j → Chain j E)
    (sides : ∀ i l, (-1:ℚ)^(i.val+(side i l).val) •
       point (simplexFace (piece H s hs i) (side i l)) = - G (i.succAbove l) (l.predAbove i)) :
    boundary j (prism H j (point s)) =
      send H j (point s) - point s - ∑ k, ∑ l, G k l := by
  let F := fun (i : Fin (j+1)) (a : Fin (j+2)) => (-1:ℚ)^(i.val+a.val) •
    point (simplexFace (piece H s hs i) a)
  let P := fun k => point (middle H s hs k)
  have left (i) : F i i.castSucc = P i.castSucc := by
    dsimp only [F,P]
    rw [Fin.val_castSucc,sign_mid,one_smul,face_left]
  have right (i) : F i i.succ = -P i.succ := by
    dsimp only [F,P]
    rw [sign_next,neg_one_smul,face_right]
  have h := sum_prism F P G left right sides
  have hp : P 0 = point (target H s hs) := congrArg point (first H s hs)
  have he : P (Fin.last (j+1)) = point s := congrArg point (last H s hs)
  rw [hp,he] at h
  rw [prism_point H hs,map_sum,send_point H hs]
  simp only [map_smul,boundary_point,Finset.smul_sum,smul_smul,← pow_add]
  exact h

lemma prism_zero_point (s : Simplex 0 E) (hs : ∀ x, s x ∈ H.domain) :
    boundary 0 (prism H 0 (point s)) = send H 0 (point s) - point s := by
  simpa using boundary_point_formula H s hs (fun _ _ => 0)
    (fun _ l => Fin.elim0 l)

lemma prism_succ_point (s : Simplex (j+1) E) (hs : ∀ x, s x ∈ H.domain) :
    boundary (j+1) (prism H (j+1) (point s)) =
      send H (j+1) (point s) - point s - prism H j (boundary j (point s)) := by
  let G := fun (k : Fin (j+2)) (l : Fin (j+1)) =>
    (-1:ℚ)^(k.val+l.val) • point (piece H (simplexFace s k) (inside_face hs k) l)
  have sides (i : Fin (j+2)) (l : Fin (j+1)) :
      (-1:ℚ)^(i.val+(side i l).val) • point (simplexFace (piece H s hs i) (side i l)) =
        - G (i.succAbove l) (l.predAbove i) := by
    dsimp only [G]
    rw [signed_side,neg_smul,face_side]
  rw [boundary_point_formula H s hs G sides,boundary_point,map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [map_smul,prism_point H (inside_face hs k),Finset.smul_sum]
  exact Finset.sum_congr rfl (fun l _ => by rw [smul_smul,← pow_add])

lemma expand (c : Chain j E) :
    (∑ s ∈ c.support, c s • point s) = c := by
  simp only [point,Finsupp.smul_single,smul_eq_mul,mul_one]
  exact Finsupp.sum_single c

lemma on_chain {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ H.domain) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn H.domain c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma send_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    IsCycle (send H j c) := by
  cases j with
  | zero => trivial
  | succ j =>
    have h : boundary j (send H (j+1) c) = send H j (boundary j c) :=
      on_chain H ((boundary j).comp (send H (j+1))) ((send H j).comp (boundary j))
        (send_boundary_point H) hc
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [h,zc,map_zero]

lemma boundary_prism {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c) :
    boundary j (prism H j c) = send H j c - c := by
  cases j with
  | zero =>
    exact on_chain H ((boundary 0).comp (prism H 0)) (send H 0 - LinearMap.id)
      (prism_zero_point H) hc
  | succ j =>
    have h : boundary (j+1) (prism H (j+1) c) = send H (j+1) c - c - prism H j (boundary j c) :=
      on_chain H ((boundary (j+1)).comp (prism H (j+1)))
        (send H (j+1) - LinearMap.id - (prism H j).comp (boundary j)) (prism_succ_point H) hc
    change boundary j c = 0 at zc
    rwa [zc,map_zero,sub_zero] at h
end
section
open scoped Classical BigOperators
variable {E : Type} [TopologicalSpace E] {j : ℕ} {X Y : Set E} (H : Motion E)
/- H3PrismSupport -/
/-! The projected cycle and the signed filling stay in their respective supports. -/
def allowed (j : ℕ) (X : Set E) : Submodule ℚ (Chain j E) :=
  Finsupp.supported ℚ ℚ {s : Simplex j E | ∀ x, s x ∈ X}

lemma allowed_iff {c : Chain j E} : c ∈ allowed j X ↔ ChainIn X c := by
  rw [allowed,Finsupp.mem_supported]
  exact ⟨fun h s hs => h (Finsupp.mem_support_iff.mpr hs),
    fun h _ hs => h _ (Finsupp.mem_support_iff.mp hs)⟩

lemma point_allowed {s : Simplex j E} (inside : ∀ x, s x ∈ X) : point s ∈ allowed j X :=
  Finsupp.single_mem_supported ℚ 1 inside

lemma send_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) : ChainIn Y (send H j c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,send_point H h]
  exact Submodule.smul_mem _ _ (point_allowed fun x => toY _ (h x))

lemma prism_inside {c : Chain j E} (hc : ChainIn H.domain c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X) : ChainIn X (-prism H j c) := by
  apply allowed_iff.mp
  apply Submodule.neg_mem
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  have h := hc s (Finsupp.mem_support_iff.mp hs)
  rw [map_smul,prism_point H h]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (point_allowed fun x => toX _ _ (h _))

theorem move_cycle {c : Chain j E} (hc : ChainIn H.domain c) (zc : IsCycle c)
    (toX : ∀ r, ∀ x ∈ H.domain, H.move (r,x) ∈ X)
    (toY : ∀ x ∈ H.domain, H.move (1,x) ∈ Y) :
    ∃ a : Chain j E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (j+1) E, ChainIn X b ∧ boundary j b = c - a :=
  ⟨send H j c,send_inside H hc toY,send_cycle H hc zc,-prism H j c,
    prism_inside H hc toX,by rw [map_neg,boundary_prism H hc zc,neg_sub]⟩
end
end
end Route04.Prism
end
noncomputable section
namespace Route04.Prism
open OMA.S_wp_hodge_conjecture Function Set
open scoped Classical BigOperators Topology
variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {X : Set E} {Y : Set F} {j : ℕ}
/- H3GraphPrism -/
/-!
## A homotopy with different source and target

Use the graph of the first map in the product. Only values on the
allowed set need agree with the global maps, and the motion only
needs to be continuous at points above that set.
-/
def act (j : ℕ) (f : C(E,F)) : Chain j E →ₗ[ℚ] Chain j F :=
  Finsupp.lmapDomain ℚ ℚ (fun v : Simplex j E => f.comp v)

lemma act_point (f : C(E,F)) (v : Simplex j E) : act j f (point v) = point (f.comp v) := by
  rw [act,point,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

lemma act_eq {W : Type} [AddCommGroup W] [Module ℚ W]
    (P Q : Chain j E →ₗ[ℚ] W) (h : ∀ s : Simplex j E, (∀ x, s x ∈ X) → P (point s) = Q (point s))
    {c : Chain j E} (hc : ChainIn X c) : P c = Q c := by
  rw [← expand c,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  rw [map_smul,map_smul,h s (hc s (Finsupp.mem_support_iff.mp hs))]

lemma act_boundary (f : C(E,F)) (b : Chain (j+1) E) :
    boundary j (act (j+1) f b) = act j f (boundary j b) := by
  refine act_eq ((boundary j).comp (act (j+1) f)) ((act j f).comp (boundary j))
    ?_ (show ChainIn univ b from fun _ _ _ => mem_univ _)
  intro s _
  simp only [LinearMap.comp_apply,act_point,boundary_point,map_sum,map_smul]
  rfl

lemma act_in {f : C(E,F)} (h : MapsTo f X Y) {c : Chain j E} (hc : ChainIn X c) :
    ChainIn Y (act j f c) := by
  apply allowed_iff.mp
  rw [← expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,act_point]
  exact Submodule.smul_mem _ _ (point_allowed fun x => h (hc s (Finsupp.mem_support_iff.mp hs) x))

lemma act_cycle (f : C(E,F)) {c : Chain j E} (zc : IsCycle c) : IsCycle (act j f c) := by
  cases j with
  | zero => trivial
  | succ j =>
    change boundary j c = 0 at zc
    change boundary j _ = 0
    rw [act_boundary,zc,map_zero]

lemma act_comp (f : C(E,F)) (g : C(F,G)) (a : C(E,G)) (e : ∀ x ∈ X, g (f x) = a x)
    {c : Chain j E} (hc : ChainIn X c) : act j g (act j f c) = act j a c := by
  refine act_eq ((act j g).comp (act j f)) (act j a) ?_ hc
  intro s h
  simp only [LinearMap.comp_apply,act_point]
  exact congrArg point (ContinuousMap.ext fun x => e _ (h x))

theorem graph_prism (f g : C(E,F)) (H : ℝ × E → F)
    (cont : ∀ t, ∀ x ∈ X, ContinuousAt H (t,x))
    (start : ∀ x ∈ X, H (0,x) = f x) (stop : ∀ x ∈ X, H (1,x) = g x)
    (sendY : ∀ t, ∀ x ∈ X, H (t,x) ∈ Y)
    {c : Chain j E} (hc : ChainIn X c) (zc : IsCycle c) :
    ∃ b : Chain (j+1) F, ChainIn Y b ∧ boundary j b = act j f c - act j g c := by
  let h : C(E,E × F) := ⟨fun x => (x,f x),continuous_id.prodMk f.continuous⟩
  let π : C(E × F,F) := ⟨Prod.snd, continuous_snd⟩
  let K : Motion (E × F) := {
    domain := h '' X
    move := fun p => (p.2.1,H (p.1,p.2.1))
    continuous := by
      rintro t _ ⟨x,hx,rfl⟩
      exact continuous_snd.fst.continuousAt.prodMk
        ((cont t _ hx).comp (f:=fun p : ℝ × E × F => (p.1,p.2.1))
          (x:=(t,h x)) (continuous_fst.prodMk continuous_snd.fst).continuousAt)
    start := by
      rintro _ ⟨x,hx,rfl⟩
      exact Prod.ext rfl (start x hx) }
  have into : ChainIn K.domain (act j h c) := act_in (mapsTo_image h X) hc
  have mov (t) (z) (hz : z ∈ K.domain) : K.move (t,z) ∈ π ⁻¹' Y := by
    obtain ⟨x,hx,rfl⟩ := hz
    exact sendY t x hx
  have end_eq : act j π (send K j (act j h c)) = act j g c := by
    refine act_eq ((act j π).comp ((send K j).comp (act j h))) (act j g) ?_ hc
    intro s hs
    have im (x) : (h.comp s) x ∈ K.domain := ⟨_,hs x,rfl⟩
    simp only [LinearMap.comp_apply,act_point,send_point K im]
    exact congrArg point (ContinuousMap.ext fun x => stop _ (hs x))
  refine ⟨act (j+1) π (-prism K j (act j h c)),act_in (mapsTo_preimage π Y)
    (prism_inside K into mov),?_⟩
  rw [act_boundary,map_neg,boundary_prism K into (act_cycle _ zc),neg_sub,map_sub,
    end_eq,act_comp h π f (fun _ _ => rfl) hc]
end Route04.Prism
end

noncomputable section
namespace Route04.Bx
open OMA.S_wp_hodge_conjecture Set Function
open scoped Classical BigOperators
variable {E F G Z : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G] [TopologicalSpace Z]
  {m n p : ℕ} {U : Set E} {V : Set F} {f : E → F} {g : F → G}

abbrev S (U : Set E) (n : ℕ) := Prism.allowed n U
lemma inside {a : Chain m E} : a ∈ S U m ↔ ChainIn U a := Prism.allowed_iff
lemma full (a : Chain m E) : a ∈ S univ m := inside.mpr fun _ _ _ => mem_univ _
abbrev cell (s : Simplex m E) := Prism.point s
lemma expand (a : Chain m E) : a = ∑ s ∈ a.support, (a s) • cell s := (Prism.expand a).symm
lemma on_cells {M : Type} [AddCommGroup M] [Module ℚ M]
    {a b : Chain m E →ₗ[ℚ] M} (e : ∀ s, a (cell s) = b (cell s)) : a=b := by
  apply LinearMap.ext
  intro c
  rw [expand c,map_sum,map_sum]
  exact Finset.sum_congr rfl (fun s _ => by rw [map_smul,map_smul,e])

def move (f : E → F) (m : ℕ) : Chain m E →ₗ[ℚ] Chain m F :=
  Finsupp.linearCombination ℚ (fun s => if h : Continuous (f ∘ s) then
    cell (⟨f ∘ s,h⟩ : Simplex m F) else 0)
lemma cell_map (f : E → F) (s : Simplex m E) (v : Continuous (f ∘ s)) :
    move f m (cell s) = cell (⟨f ∘ s,v⟩ : Simplex m F) := by
  simp only [move,cell,Prism.point,Finsupp.linearCombination_single,one_smul,dif_pos v]
lemma move_eq (h : Continuous f) : move f m = Prism.act m ⟨f,h⟩ := by
  apply on_cells
  intro s
  rw [cell_map _ _ (h.comp s.continuous),cell,cell,Prism.act_point]
  rfl
lemma pushes (u : Continuous f) (v : Continuous g) (c : Chain n E) :
    move g n (move f n c) = move (g ∘ f) n c := by
  rw [move_eq u,move_eq v,move_eq (v.comp u)]
  exact Prism.act_comp _ _ _ (fun _ _ => rfl) (inside.mp (full c))
lemma chain_face (u : Continuous f) (c : Chain (m+1) E) :
    boundary m (move f (m+1) c) = move f m (boundary m c) := by
  rw [move_eq u,move_eq u,Prism.act_boundary]
lemma move_id (c : Chain n E) : move id n c=c := by
  have h : move (id : E → E) n = LinearMap.id := by
    apply on_cells
    intro s
    rw [cell_map _ _ (continuous_id.comp s.continuous)]
    rfl
  exact LinearMap.congr_fun h c
lemma move_on (h : Continuous f) {c : Chain m E} (u : c ∈ S U m) (l : MapsTo f U V) :
    move f m c ∈ S V m := by
  rw [move_eq h]
  exact inside.mpr (Prism.act_in (f:=⟨f,h⟩) l (inside.mp u))
lemma cycle_boundary (d : Chain (m+1) E) : IsCycle (boundary m d) :=
  W863SingularHomology.isCycle_boundary _ _

def extra (v : E) (n : ℕ) : Chain n E →ₗ[ℚ] Chain (n+1) E :=
  Finsupp.linearCombination ℚ (fun _ => cell (ContinuousMap.const _ v))
lemma extra_cell (v : E) (s : Simplex n E) :
    extra v n (cell s) = cell (ContinuousMap.const _ v) := by
  simp only [extra,cell,Prism.point,Finsupp.linearCombination_single,one_smul]
lemma extra_boundary (v : E) (c : Chain (m+1) E) :
    boundary (m+1) (extra v (m+1) c) + extra v m (boundary m c) =
    Prism.act (m+1) (ContinuousMap.const _ v) c := by
  suffices (boundary (m+1)).comp (extra v (m+1)) + (extra v m).comp (boundary m) =
      Prism.act (m+1) (ContinuousMap.const _ v) from LinearMap.congr_fun this c
  apply on_cells
  intro s
  rw [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    extra_cell,cell,cell,Prism.act_point,Prism.boundary_point,Prism.boundary_point,
    Fin.sum_univ_succ,map_sum]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,Finset.sum_neg_distrib,map_smul,add_assoc]
  refine (congrArg (_ + ·) (neg_add_eq_zero.mpr ?_)).trans ((add_zero _).trans rfl)
  exact Finset.sum_congr rfl fun _ _ => by rw [← cell, ← cell, extra_cell]; rfl

lemma fill {x : E} (H : ℝ × E → E) (h : Continuous H)
    (h0 : ∀ y, H (0,y) = y) (h1 : ∀ y, H (1,y)=x)
    {c : Chain (m+1) E} (v : IsCycle c) : ∃ a, boundary (m+1) a=c := by
  obtain ⟨b,_,e⟩ := Prism.graph_prism (ContinuousMap.id E) (ContinuousMap.const E x) H
    (fun _ _ _ => h.continuousAt) (fun y _ => h0 y) (fun y _ => h1 y)
    (fun _ _ _ => mem_univ _) (inside.mp (full c)) v
  have k := extra_boundary x c
  change boundary m c=0 at v
  rw [v,map_zero,add_zero] at k
  refine ⟨b+extra x _ c, ?_⟩
  rw [map_add,e,k,sub_add_cancel]
  have v := move_id c
  rw [move_eq continuous_id] at v
  exact v
def dot (m : ℕ) : BarySimplex m := _root_.stdSimplex.vertex 0
def self (m : ℕ) : Simplex m (BarySimplex m) := ContinuousMap.id _
def base (m : ℕ) := cell (self m)

lemma push_self (s : Simplex m E) : move s m (base m) = cell s := by
  rw [base,cell_map _ _ (s.continuous.comp (self m).continuous)]
  rfl
def clamp (t : ℝ) := max 0 (min 1 t)
lemma in_unit (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

def slide (x : BarySimplex n) (t : ℝ) : BarySimplex n :=
  ⟨(1-clamp t) • x.val + clamp t • (dot n).val,
    (convex_stdSimplex ℝ _) x.property (dot n).property (sub_nonneg.mpr (in_unit t).2)
      (in_unit t).1 (sub_add_cancel _ _)⟩

lemma slide_zero (x : BarySimplex n) : slide x 0=x := by
  apply Subtype.ext
  simp [slide,clamp]

lemma slide_one (x : BarySimplex n) : slide x 1=dot n := by
  apply Subtype.ext
  simp [slide,clamp]

lemma slide_cont (n : ℕ) :
    Continuous (fun z : BarySimplex n × ℝ => slide z.1 z.2) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : BarySimplex n × ℝ =>
    (1-clamp z.2) • z.1.val + clamp z.2 • (dot n).val)
  unfold clamp
  fun_prop
def sectionAt (n : ℕ) (z : Z) := (dot n,z)
lemma section_cont (n : ℕ) : Continuous (sectionAt (Z:=Z) n) :=
  continuous_const.prodMk continuous_id
def times (f : E → F) (z : E × Z) := (f z.1,z.2)

lemma times_cont (k : Continuous f) : Continuous (times (Z:=Z) f) :=
  (k.comp continuous_fst).prodMk continuous_snd
def attachTo (x : E) (z : F) := (x,z)

lemma attach_cont (x : E) : Continuous (attachTo (F:=F) x) :=
  continuous_const.prodMk continuous_id
lemma unique_point (x y : BarySimplex 0) : x=y := by
  apply Subtype.ext
  funext i
  have a := x.property.2
  have b := y.property.2
  rw [Fin.sum_univ_one] at a b
  rw [show i = 0 from Fin.ext (by simp),a,b]

lemma high_fill {c : Chain (m+1) (BarySimplex n)} (v : IsCycle c) :
    ∃ a, boundary (m+1) a=c :=
  fill (x:=dot n) (fun z => slide z.2 z.1)
    ((slide_cont n).comp (continuous_snd.prodMk continuous_fst)) slide_zero slide_one v

lemma fill_product {c : Chain (p+1) (BarySimplex m × BarySimplex n)}
    (h : IsCycle c) : ∃ a, boundary (p+1) a = c :=
  fill (x:=(dot m,dot n)) (fun z => (slide z.2.1 z.1,slide z.2.2 z.1))
    (((slide_cont m).comp (continuous_snd.fst.prodMk continuous_fst)).prodMk
      ((slide_cont n).comp (continuous_snd.snd.prodMk continuous_fst)))
    (fun _ => Prod.ext (slide_zero _) (slide_zero _))
    (fun _ => Prod.ext (slide_one _) (slide_one _)) h

end Route04.Bx
end

noncomputable section
namespace Route04.Bx
open OMA.S_wp_hodge_conjecture Set Function
open scoped BigOperators Classical Function Topology
variable {E F G Z : Type} [TopologicalSpace E] [TopologicalSpace F]
    [TopologicalSpace G] [TopologicalSpace Z] {m n p q r k : ℕ}
    {U : Set E} {V : Set F}
section
variable {a : Chain m E} {b : Chain n F} {f : E → G} {g : F → Z}
section
/- H3BxDelta -/
def del : (m : ℕ) → Chain m E →ₗ[ℚ] Chain (m-1) E
  | 0 => 0
  | m+1 => boundary m

lemma del_zero (a : Chain 0 E) : del 0 a=0 := rfl

lemma del_next (a : Chain (m+1) E) : del (m+1) a=boundary m a := rfl

lemma cycle : IsCycle a ↔ del m a=0 := by
  cases m with
  | zero => exact ⟨fun _ => rfl,fun _ => trivial⟩
  | succ i => exact Iff.rfl

lemma twice (a : Chain m E) : del (m-1) (del m a)=0 := by
  cases m with
  | zero => rfl
  | succ i => exact cycle.mp (cycle_boundary a)

lemma del_move (h : Continuous f) (a : Chain m E) :
    del m (move f m a) = move f (m-1) (del m a) := by
  cases m with
  | zero => rw [del_zero,del_zero,map_zero]
  | succ i => exact chain_face h a

def parallel (f : E → G) (g : F → Z) (a : E × F) := (f a.1,g a.2)

lemma parallel_cont (h : Continuous f) (l : Continuous g) : Continuous (parallel f g) :=
  (h.comp continuous_fst).prodMk (l.comp continuous_snd)

abbrev Family (p : ℕ) :=
  ∀ m n : ℕ, Chain p (BarySimplex m × BarySimplex n)

def applyCell (w : Family p) (s : Simplex m E) (t : Simplex n F) :=
  move (parallel s t) p (w m n)

def build (w : Family p) :
    Chain m E →ₗ[ℚ] Chain n F →ₗ[ℚ] Chain p (E × F) :=
  Finsupp.linearCombination ℚ (fun s => Finsupp.linearCombination ℚ (applyCell w s))

lemma on_pair (w : Family p) (s : Simplex m E) (t : Simplex n F) :
    build w (cell s) (cell t) = move (parallel s t) p (w m n) := by
  simp only [build,cell,Prism.point,Finsupp.linearCombination_single,one_smul,applyCell]
end
section
/- H3BxSpread -/
lemma in_pair (w : Family p) (j : a ∈ S U m) (k : b ∈ S V n) :
    build w a b ∈ S (U ×ˢ V) p := by
  rw [expand a,map_sum,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro s i
  rw [map_smul,LinearMap.smul_apply]
  apply Submodule.smul_mem
  rw [expand b,map_sum]
  apply Submodule.sum_mem
  intro t l
  rw [map_smul,on_pair]
  apply Submodule.smul_mem
  exact move_on (parallel_cont s.continuous t.continuous) (full _)
    (fun _ _ => ⟨inside.mp j s (Finsupp.mem_support_iff.mp i) _,
      inside.mp k t (Finsupp.mem_support_iff.mp l) _⟩)

lemma natural (w : Family p) (h : Continuous f) (l : Continuous g)
    (a : Chain m E) (b : Chain n F) :
    move (parallel f g) p (build w a b) = build w (move f m a) (move g n b) := by
  have e : (move (parallel f g) p).comp ((build w).flip b) =
      ((build w).flip (move g n b)).comp (move f m) := by
    apply on_cells
    intro s
    have y : (move (parallel f g) p).comp (build w (cell s)) =
        (build w (move f m (cell s))).comp (move g n) := by
      apply on_cells
      intro t
      rw [LinearMap.comp_apply,LinearMap.comp_apply,on_pair,
        cell_map _ _ (h.comp s.continuous),cell_map _ _ (l.comp t.continuous),on_pair,
        pushes (parallel_cont s.continuous t.continuous) (parallel_cont h l)]; rfl
    exact LinearMap.congr_fun y b
  exact LinearMap.congr_fun e a
end
section
/- H3BxEdge -/
def wall (w : Family p) (a : Chain m E) (b : Chain n F) :=
  build w (del m a) b + (-1:ℚ)^m • build w a (del n b)

lemma wall_left (w : Family p) (s : Simplex 0 E) (b : Chain n F) :
    wall w (cell s) b = build w (cell s) (del n b) := by
  rw [wall,del_zero,map_zero,LinearMap.zero_apply,pow_zero,one_smul,zero_add]

lemma wall_right (w : Family p) (a : Chain m E) (t : Simplex 0 F) :
    wall w a (cell t) = build w (del m a) (cell t) := by
  rw [wall,del_zero,map_zero,smul_zero,add_zero]

lemma wall_map (w : Family p) (h : Continuous f) (l : Continuous g)
    (a : Chain m E) (b : Chain n F) :
    move (parallel f g) p (wall w a b) = wall w (move f m a) (move g n b) := by
  rw [wall,wall,map_add,map_smul,natural w h l,natural w h l,del_move h,del_move l]

lemma wall_cell (w : Family p) (s : Simplex m E) (t : Simplex n F) :
    wall w (cell s) (cell t) = move (parallel s t) p (wall w (base m) (base n)) := by
  rw [wall_map w s.continuous t.continuous,push_self,push_self]

lemma face_cell_step {w : Family p} {z : Family (p-1)}
    (k : del p (w m n)=wall z (base m) (base n)) (s : Simplex m E) (t : Simplex n F) :
    del p (build w (cell s) (cell t)) = wall z (cell s) (cell t) := by
  rw [on_pair,del_move (parallel_cont s.continuous t.continuous),k,wall_cell]
end
section
/- H3BxFaces -/
def firstFace (w : Family p) (b : Chain n F) :
    Chain m E →ₗ[ℚ] Chain p (E × F) :=
  ((build w).flip b).comp (del m) + (-1:ℚ)^m • (build w).flip (del n b)

def secondFace (w : Family p) (a : Chain m E) :
    Chain n F →ₗ[ℚ] Chain p (E × F) :=
  build w (del m a) + (-1:ℚ)^m • (build w a).comp (del n)

lemma face_step {w : Family p} {z : Family (p-1)}
    (k : del p (w m n)=wall z (base m) (base n)) (a : Chain m E) (b : Chain n F) :
    del p (build w a b) = wall z a b := by
  have e : (del p).comp ((build w).flip b) = firstFace (E:=E) (m:=m) z b := by
    apply on_cells
    intro s
    have h : (del p).comp (build w (cell s)) = secondFace (F:=F) (n:=n) z (cell s) :=
      on_cells (face_cell_step k s)
    exact LinearMap.congr_fun h b
  exact LinearMap.congr_fun e a

structure Stage (p : ℕ) where
  now : Family p
  last : Family (p-1)
  left : now 0 p = move (sectionAt 0) p (base p)
  right : now p 0 = move (fun x => (x,dot 0)) p (base p)
  step : ∀ m n, m+n=p → del p (now m n)=wall last (base m) (base n)

namespace Stage

variable (w : Stage p)

lemma face (h : m+n=p) (a : Chain m E) (b : Chain n F) :
    del p (build w.now a b) = wall w.last a b := face_step (w.step _ _ h) a b

lemma side (h : m+1+(n+1)=p+1) (a : Chain (m+1) E) (b : Chain (n+1) F) :
    IsCycle (wall w.now a b) := by
  rw [cycle,wall,map_add,map_smul,w.face (by omega),w.face (by omega),wall,wall,
    twice,twice,map_zero,LinearMap.zero_apply,map_zero,zero_add,smul_zero,add_zero]
  simp only [Nat.add_sub_cancel,pow_succ,mul_neg_one,neg_smul,add_neg_cancel]
end Stage
end
section
/- H3BxAxes -/
def attachR (y : F) (x : E) := (x,y)
lemma attachR_cont (y : F) : Continuous (attachR (E:=E) y) :=
  continuous_id.prodMk continuous_const

namespace Stage
variable (w : Stage p)

lemma laxis (s : Simplex 0 E) (b : Chain p F) :
    build w.now (cell s) b = move (attachTo (s (dot 0))) p b := by
  have h : build w.now (cell s) = move (attachTo (F:=F) (s (dot 0))) p := by
    apply on_cells
    intro t
    rw [on_pair,w.left,pushes (section_cont 0) (parallel_cont s.continuous t.continuous),
      ← push_self t,pushes t.continuous (attach_cont _)]; rfl
  exact LinearMap.congr_fun h b

lemma raxis (a : Chain p E) (t : Simplex 0 F) :
    build w.now a (cell t) = move (attachR (t (dot 0))) p a := by
  have h : (build w.now).flip (cell t) = move (attachR (E:=E) (t (dot 0))) p := by
    apply on_cells
    intro s
    change build w.now (cell s) (cell t) = _
    have e : w.now p 0 = move (attachR (dot 0)) p (base p) := w.right
    rw [on_pair,e,pushes (attachR_cont _) (parallel_cont s.continuous t.continuous),
      ← push_self s,pushes s.continuous (attachR_cont _)]; rfl
  exact LinearMap.congr_fun h a

lemma lstep :
    del (p+1) (move (sectionAt 0) (p+1) (base (p+1))) =
      wall w.now (base 0) (base (p+1)) := by
  rw [show base 0=cell (self 0) from rfl,wall_left,del_move (section_cont 0),w.laxis]
  rfl

lemma rstep :
    del (p+1) (move (attachR (dot 0)) (p+1) (base (p+1))) =
      wall w.now (base (p+1)) (base 0) := by
  rw [show base 0=cell (self 0) from rfl,wall_right,del_move (attachR_cont _),w.raxis]
  rfl
end Stage
end
end
section
/- H3BxFill -/
lemma fill_inner (w : Stage p) (m n : ℕ) (h : m+1+(n+1)=p+1) :
    ∃ b, del (p+1) b = wall w.now (base (m+1)) (base (n+1)) := by
  cases p with
  | zero => omega
  | succ p => exact fill_product (w.side h _ _)

def middle (w : Stage p) (m n : ℕ) :
    Chain (p+1) (BarySimplex (m+1) × BarySimplex (n+1)) :=
  if h : m+1+(n+1)=p+1 then (fill_inner w m n h).choose else 0

def axisL (m n : ℕ) := move (sectionAt m) n (base n)
def axisR (m n : ℕ) := move (attachR (dot n)) m (base m)

def rise (w : Stage p) : Family (p+1)
  | 0, n => if h : n=p+1 then cast (congrArg (fun i => Chain i (BarySimplex 0 × BarySimplex n)) h) (axisL 0 n) else 0
  | m+1,0 => if h : m+1=p+1 then cast (congrArg (fun i => Chain i (BarySimplex (m+1) × BarySimplex 0)) h) (axisR (m+1) 0) else 0
  | m+1,n+1 => middle w m n
end
section
/- H3BxStage -/
lemma left_rise (w : Stage p) : rise w 0 (p+1) = axisL 0 (p+1) := by
  simp [rise]

lemma right_rise (w : Stage p) : rise w (p+1) 0 = axisR (p+1) 0 := by
  simp [rise]

def higher (w : Stage p) : Stage (p+1) where
  now := rise w
  last := w.now
  left := left_rise w
  right := right_rise w
  step := by
    intro m n h
    cases m with
    | zero =>
      rw [Nat.zero_add] at h
      subst n
      rw [left_rise]
      exact w.lstep
    | succ i =>
      cases n with
      | zero =>
        have e : i=p := by omega
        subst i
        rw [right_rise]
        exact w.rstep
      | succ j =>
        change del (p+1) (middle w i j) = _
        rw [middle,dif_pos h]
        exact (fill_inner w i j h).choose_spec

def initial (m n : ℕ) : Chain 0 (BarySimplex m × BarySimplex n) :=
  cell (⟨fun _ => (dot m,dot n),continuous_const⟩ : Simplex 0 _)

def start : Stage 0 where
  now := initial
  last := initial
  left := by
    rw [initial,base,cell_map _ _ ((section_cont _).comp (self 0).continuous)]
    exact congrArg cell (ContinuousMap.ext fun _ => Prod.ext rfl (unique_point _ _))
  right := by
    change initial 0 0 = move (attachR (dot 0)) _ (base 0)
    rw [initial,base,cell_map _ _ ((attachR_cont _).comp (self 0).continuous)]
    exact congrArg cell (ContinuousMap.ext fun _ => Prod.ext (unique_point _ _) rfl)
  step := by
    intro m n h
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
    simp only [del_zero,wall,map_zero,LinearMap.zero_apply,smul_zero,add_zero]

def layers : (p : ℕ) → Stage p
  | 0 => start
  | p+1 => higher (layers p)

def cross (p : ℕ) {m n : ℕ} :
    Chain m E →ₗ[ℚ] Chain n F →ₗ[ℚ] Chain p (E × F) := build (layers p).now

lemma cross_face (h : m+n=p+1) (a : Chain m E) (b : Chain n F) :
    boundary p (cross (p+1) a b) = cross p (del m a) b + (-1:ℚ)^m • cross p a (del n b) :=
  (layers (p+1)).face h a b
end
section
variable {a : Chain m E} {b : Chain n F} {f : E → G} {g : F → Z}
/- H3BxCross -/
lemma cross_map (p : ℕ) (h : Continuous f) (l : Continuous g)
    (a : Chain m E) (b : Chain n F) :
    move (parallel f g) p (cross p a b) = cross p (move f m a) (move g n b) :=
  natural _ h l a b

lemma cross_left (p : ℕ) (h : Continuous f) (a : Chain m E) (b : Chain n F) :
    move (times f) p (cross p a b) = cross p (move f m a) b := by
  have t := cross_map p h (continuous_id (X:=F)) a b
  rw [move_id] at t
  exact t

def second (g : F → Z) (x : E × F) := (x.1,g x.2)

lemma second_cont (l : Continuous g) : Continuous (second (E:=E) g) :=
  continuous_fst.prodMk (l.comp continuous_snd)

lemma cross_right (p : ℕ) (l : Continuous g) (a : Chain m E) (b : Chain n F) :
    move (second g) p (cross p a b) = cross p a (move g n b) := by
  have t := cross_map p (continuous_id (X:=E)) l a b
  rw [move_id] at t
  exact t

lemma cross_in (p : ℕ) (j : a ∈ S U m) (i : b ∈ S V n) :
    cross p a b ∈ S (U ×ˢ V) p := in_pair _ j i

lemma cross_cycle (e : m+n=p) (j : IsCycle a) (i : IsCycle b) :
    IsCycle (cross p a b) := by
  cases p with
  | zero => trivial
  | succ p =>
    change boundary p _ = 0
    rw [cross_face e,cycle.mp j,cycle.mp i,map_zero,LinearMap.zero_apply,map_zero,
      smul_zero,add_zero]

lemma cross_vertex (s : Simplex 0 E) (b : Chain n F) :
    cross n (cell s) b = move (attachTo (s (dot 0))) n b :=
  (layers n).laxis s b
end
end Route04.Bx
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d17d063bdff0ff81f3f565d03a635eed443a9ba/proofs/wp-hodge-conjecture.R3.H2.R1.H3.R3.H2.lean
-- Credit: @William7743 for the Alexander–Whitney face decomposition and cap boundary.
noncomputable section
namespace Route04.AW
open OMA.S_wp_hodge_conjecture Set Function Filter Prism
open scoped BigOperators Classical Function Topology
variable {E : Type} [TopologicalSpace E] {T U V W : Set E} {m n p q : ℕ}
abbrev Row (E : Type) [TopologicalSpace E] (p : ℕ) := Chain p E →ₗ[ℚ] ℚ
section
variable {Y : Type} [TopologicalSpace Y]
/- H3ArSimplex -/
def startInc (e : m=p+q) : Fin (p+1) → Fin (m+1) :=
  fun i => ⟨i.val,by omega⟩

def endInc (e : m=p+q) : Fin (q+1) → Fin (m+1) :=
  fun i => ⟨p+i.val,by omega⟩

def along (s : Simplex m Y) (u : Fin (p+1) → Fin (m+1)) : Simplex p Y :=
  s.comp ⟨_root_.stdSimplex.map u,_root_.stdSimplex.continuous_map u⟩

lemma along_comp (s : Simplex m Y) (u : Fin (p+1) → Fin (m+1)) (v : Fin (q+1) → Fin (p+1)) :
    along (along s u) v = along s (u ∘ v) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg s (_root_.stdSimplex.map_comp_apply v u x)

lemma along_id (s : Simplex m Y) {u : Fin (m+1) → Fin (m+1)}
    (t : ∀ i, (u i).val=i.val) : along s u=s := by
  have h : u=id := funext fun i => Fin.ext (t i)
  subst u
  apply ContinuousMap.ext
  intro y
  change s (_root_.stdSimplex.map id y)=_
  simp

def lside (e : m=p+q) (s : Simplex m Y) := along s (startInc e)
def rside (e : m=p+q) (s : Simplex m Y) := along s (endInc e)

lemma on_cells {M : Type} [AddCommGroup M] [Module ℚ M]
    {a b : Chain m E →ₗ[ℚ] M} (e : ∀ s, a (point s) = b (point s)) : a=b := by
  apply LinearMap.ext
  intro c
  exact act_eq (X := Set.univ) a b (fun s _ => e s) (c := c) (fun _ _ _ => Set.mem_univ _)
end
section
/- H3ArDivide -/
def early (e : m=p+q) (i : Fin (p+1)) : Fin (m+2) := ⟨i.val,by omega⟩
def late (e : m=p+q) (i : Fin (q+1)) : Fin (m+2) := ⟨p+1+i.val,by omega⟩

lemma sum_parts {M : Type} [AddCommMonoid M] (e : m=p+q) (g : Fin (m+2) → M) :
    ∑ i, g i = (∑ i, g (early e i)) + ∑ i, g (late e i) := by
  have h : (p+1)+(q+1) = m+2 := by omega
  rw [← Equiv.sum_comp (finCongr h) g,Fin.sum_univ_add]; rfl

lemma along_face (t : Simplex (m+1) E) (i : Fin (m+2)) :
    simplexFace t i = along t i.succAbove := rfl

lemma front_edge (_e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
    (s : Simplex (m+1) E) : simplexFace (lside h s) (Fin.last _) = lside k s := by
  rw [along_face,lside,along_comp,lside]
  apply congrArg (along s)
  funext i
  apply Fin.ext
  simp [startInc]

lemma back_edge (_e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
    (s : Simplex (m+1) E) : simplexFace (rside k s) 0 = rside h s := by
  rw [along_face,rside,along_comp,rside]
  apply congrArg (along s)
  funext i
  apply Fin.ext
  simp [endInc]; omega
end
section
variable (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
  (s : Simplex (m+1) E)
/- H3ArFace -/
lemma early_front (i : Fin (p+1)) :
    lside e (simplexFace s (early e i)) = simplexFace (lside h s) i.castSucc := by
  rw [lside,along_face,along_comp,along_face,lside,along_comp]
  apply congrArg (along s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,early,startInc,Fin.succAbove]
  simp only [Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ]

lemma early_back (i : Fin (p+1)) :
    rside e (simplexFace s (early e i)) = rside h s := by
  rw [rside,along_face,along_comp,rside]
  apply congrArg (along s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,early,endInc,Fin.succAbove]
  simp only [Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega

lemma late_front (i : Fin (q+1)) :
    lside e (simplexFace s (late e i)) = lside k s := by
  rw [lside,along_face,along_comp,lside]
  apply congrArg (along s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,late,startInc,Fin.succAbove]
  simp only [Fin.lt_def,Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ]; omega

lemma late_back (i : Fin (q+1)) :
    rside e (simplexFace s (late e i)) = simplexFace (rside k s) i.succ := by
  rw [rside,along_face,along_comp,along_face,rside,along_comp]
  apply congrArg (along s)
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,late,endInc,Fin.succAbove]
  simp only [Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> simp only [Fin.val_castSucc,Fin.val_succ] <;> omega
end
section
/- H3ArCap -/
def piece (e : m=p+q) (a : Row E p) (s : Simplex m E) :=
  a (point (lside e s)) • point (rside e s)

def cap (e : m=p+q) (a : Row E p) : Chain m E →ₗ[ℚ] Chain q E :=
  Finsupp.linearCombination ℚ (piece e a)

lemma cap_cell (e : m=p+q) (a : Row E p) (s : Simplex m E) :
    cap e a (point s) = a (point (lside e s)) • point (rside e s) := by
  rw [point,cap,Finsupp.linearCombination_single,one_smul]; rfl

lemma cap_zero (e : m=p+q) (x : Chain m E) : cap e 0 x = 0 := by
  have h : cap (E := E) e 0 = 0 := by
    apply on_cells
    intro s
    rw [cap_cell]
    simp
  rw [h]
  rfl
end
section
variable (e : m=p+q) (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
  (s : Simplex (m+1) E)
variable (a : Row E p)
section
/- H3ArEarly -/
def mid (h : m+1=(p+1)+q) (k : m+1=p+(q+1))
    (s : Simplex (m+1) E) (a : Row E p) :=
  a (point (lside k s)) • point (rside h s)

lemma early_sum :
    (∑ i, (-1:ℚ)^(early e i).val • cap e a (point (simplexFace s (early e i)))) +
      (-1:ℚ)^(p+1) • mid h k s a = cap h (a.comp (boundary p)) (point s) := by
  rw [cap_cell,LinearMap.comp_apply,boundary_point,Fin.sum_univ_castSucc (n:=p+1),
    map_add,add_smul,map_sum,Finset.sum_smul]
  apply congrArg₂ (· + ·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [cap_cell,early_front e h,early_back e h,map_smul,smul_smul,smul_eq_mul]
    rfl
  rw [map_smul,front_edge e h k,smul_eq_mul,mid,smul_smul]; rfl
end
section
/- H3ArLate -/
lemma late_sum :
    (-1:ℚ)^p • mid h k s a +
      (∑ i, (-1:ℚ)^(late e i).val • cap e a (point (simplexFace s (late e i)))) =
      (-1:ℚ)^p • boundary q (cap k a (point s)) := by
  rw [cap_cell,map_smul,boundary_point,Fin.sum_univ_succ (n:=q+1),smul_add,smul_add,
    Finset.smul_sum,Finset.smul_sum]
  apply congrArg₂ (· + ·)
  · rw [back_edge e h k,mid,Fin.val_zero,pow_zero,one_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [cap_cell,late_front e k,late_back e k,show (late e i).val=p+i.succ.val by
    unfold late; simp; omega,pow_add,mul_smul]
  exact congrArg (fun b : Chain q E => (-1:ℚ)^p • b)
    (smul_comm _ _ _)

lemma leibniz_cell :
    cap e a (boundary m (point s)) =
      cap h (a.comp (boundary p)) (point s) +
        (-1:ℚ)^p • boundary q (cap k a (point s)) := by
  rw [boundary_point,map_sum]
  simp only [map_smul]
  rw [sum_parts e,← early_sum e h k s a,← late_sum e h k s a,pow_succ,mul_neg_one,neg_smul]
  abel

theorem leibniz (c : Chain (m+1) E) :
    cap e a (boundary m c) =
      cap h (a.comp (boundary p)) c + (-1:ℚ)^p • boundary q (cap k a c) := by
  have l : (cap e a).comp (boundary m) =
      cap h (a.comp (boundary p)) + (-1:ℚ)^p • (boundary q).comp (cap k a) := by
    apply on_cells
    intro t
    exact leibniz_cell e h k t a
  exact LinearMap.congr_fun l c
end
end
variable {u : Row E p}
def Shut (u : Row E p) := ∀ d : Chain (p+1) E, u (boundary p d)=0
lemma Shut.zero (h : Shut u) : u.comp (boundary p) = 0 :=
  LinearMap.ext h

lemma cap_boundary (e : m=p+q) (j : Shut u) (d : Chain (m+1) E) :
    cap e u (boundary m d) = (-1:ℚ)^p • boundary q (cap (show m+1=p+(q+1) by omega) u d) := by
  rw [leibniz e (show m+1=(p+1)+q by omega) (show m+1=p+(q+1) by omega) u d,j.zero,
    cap_zero,zero_add]
lemma cap_map {F : Type} [TopologicalSpace F] (f : C(E,F)) (e : m=p+q)
    (a : Row F p) (c : Chain m E) :
    cap e a (act m f c) = act q f (cap e (a.comp (act p f)) c) := by
  have h : (cap e a).comp (act m f) = (act q f).comp (cap e (a.comp (act p f))) := by
    apply on_cells
    intro s
    simp only [LinearMap.comp_apply,act_point,cap_cell,map_smul]
    rfl
  exact LinearMap.congr_fun h c
end Route04.AW
end

/-!
A natural chain endomorphism is determined on homology by its value on points.
Induct on degree. In degree n it suffices to choose a single filling on the
identity simplex. The residual from the previous degree vanishes on its boundary.
This needs neither normalization nor an explicit formula for the box chain.
-/
noncomputable section
namespace Route04.BoxNatural
open OMA.S_wp_hodge_conjecture Bx Prism
variable {E F : Type} [TopologicalSpace E] [TopologicalSpace F] {m n : ℕ}

abbrev Family (n m : ℕ) :=
  ∀ (E : Type) [TopologicalSpace E], Chain n E →ₗ[ℚ] Chain m E

def Natural (T : Family n m) : Prop :=
  ∀ {E F : Type} [TopologicalSpace E] [TopologicalSpace F]
    (f : C(E,F)) (c : Chain n E), T F (act n f c) = act m f (T E c)

def induced (b : Chain m (BarySimplex n)) : Family n m :=
  fun E _ => Finsupp.linearCombination ℚ (fun s : Simplex n E => act m s b)

lemma on_point (b : Chain m (BarySimplex n)) (s : Simplex n E) :
    induced b E (point s) = act m s b := by
  simp only [induced,point,Finsupp.linearCombination_single,one_smul]

lemma act_twice {G : Type} [TopologicalSpace G] (f : C(E,F)) (g : C(F,G)) (c : Chain m E) :
    act m g (act m f c) = act m (g.comp f) c :=
  act_comp f g _ (fun _ _ => rfl) (inside.mp (full c))

lemma natural_induced (b : Chain m (BarySimplex n)) : Natural (induced b) := by
  intro E F _ _ f c
  suffices (induced b F).comp (act n f) = (act m f).comp (induced b E)
    from LinearMap.congr_fun this c
  apply on_cells
  intro s
  simp only [cell,LinearMap.comp_apply,act_point,on_point,act_twice]

lemma act_base (s : Simplex n E) : act n s (base n)=point s := by
  rw [base,cell,act_point]
  rfl

lemma lift (T : Family (n+1) (n+1)) (nat : Natural T)
    (cy : ∀ {E : Type} [TopologicalSpace E] (c : Chain (n+1) E), IsCycle (T E c)) :
    ∃ P : Family (n+1) (n+2), Natural P ∧
      ∀ {E : Type} [TopologicalSpace E] (c : Chain (n+1) E),
        boundary (n+1) (P E c) = T E c := by
  obtain ⟨b,hb⟩ := high_fill (cy (base (n+1)))
  refine ⟨induced b,natural_induced _,?_⟩
  intro E _ c
  suffices (boundary (n+1)).comp (induced b E) = T E from LinearMap.congr_fun this c
  apply on_cells
  intro s
  rw [cell,LinearMap.comp_apply,on_point,act_boundary,hb,← nat,act_base]


theorem comparison (T : ∀ n, Family n n) (s : ℚ)
    (nat : ∀ n, Natural (T n))
    (comm : ∀ {E : Type} [TopologicalSpace E] (n : ℕ) (c : Chain (n+1) E),
      boundary n (T (n+1) E c) = T n E (boundary n c))
    (init : ∀ {E : Type} [TopologicalSpace E] (c : Chain 0 E), T 0 E c = s • c)
    (n : ℕ) :
    ∃ P : Family n (n+1), Natural P ∧
      ∀ {E : Type} [TopologicalSpace E] (c : Chain n E), IsCycle c →
        boundary n (P E c) = T n E c - s • c := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0,?_,?_⟩
    · intro E F _ _ f c
      simp
    · intro E _ c _
      simp [init c]
  | succ n ih =>
    obtain ⟨P,hP,e⟩ := ih
    let R : Family (n+1) (n+1) := fun E _ =>
      T (n+1) E - s • LinearMap.id - (P E).comp (boundary n)
    have natural : Natural R := by
      intro E F _ _ f c
      simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
        LinearMap.comp_apply,act_boundary,nat (n+1),hP f,map_sub,map_smul]
    have cycle {E : Type} [TopologicalSpace E] (c : Chain (n+1) E) : IsCycle (R E c) := by
      change boundary n (T (n+1) E c - s • c - P E (boundary n c)) = 0
      rw [map_sub,map_sub,map_smul,comm,e _ (cycle_boundary c),sub_self]
    obtain ⟨Q,hQ,k⟩ := lift R natural cycle
    refine ⟨Q,hQ,?_⟩
    intro E _ c h
    change boundary n c=0 at h
    rw [k]
    simp only [R,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      LinearMap.comp_apply,h,map_zero,sub_zero]

lemma supports {P : Family n m} (nat : Natural P) {S : Set E} {c : Chain n E}
    (hc : ChainIn S c) : ChainIn S (P E c) := by
  apply allowed_iff.mp
  rw [← Prism.expand c,map_sum]
  apply Submodule.sum_mem
  intro s hs
  rw [map_smul,← act_base s,nat s]
  apply Submodule.smul_mem
  apply allowed_iff.mpr
  exact act_in (X:=Set.univ) (fun x _ => hc s (Finsupp.mem_support_iff.mp hs) x)
    (inside.mp (full _))

end Route04.BoxNatural
end

/-!
Cap the box with the cocycle pulled back from its first factor, then push to
its second factor. The resulting operation on the second chain commutes with
boundary, including both Leibniz signs. It is natural in the second space.
Its value on points therefore controls its value on arbitrary supported cycles.
-/
noncomputable section
namespace Route04.BoxEval
open OMA.S_wp_hodge_conjecture Prism Bx BoxNatural
open scoped Classical BigOperators
variable {E F G : Type} [TopologicalSpace E] [TopologicalSpace F] [TopologicalSpace G]
    {p m n : ℕ} {Y : Set E} {a : AW.Row E p} {x : Chain p E}

def fstRow (a : AW.Row E p) (F : Type) [TopologicalSpace F] : AW.Row (E × F) p :=
  a.comp (act p ContinuousMap.fst)

def operation (a : AW.Row E p) (x : Chain p E) (n : ℕ) : BoxNatural.Family n n :=
  fun F _ => (act n ContinuousMap.snd).comp
    ((AW.cap (show p+n=p+n from rfl) (fstRow a F)).comp (cross (p+n) x))

def secondMap (E : Type) [TopologicalSpace E] (f : C(F,G)) : C(E × F,E × G) :=
  ⟨second f,second_cont f.continuous⟩

lemma second_cross (x : Chain p E) (f : C(F,G)) (c : Chain n F) :
    act (p+n) (secondMap E f) (cross (p+n) x c) = cross (p+n) x (act n f c) := by
  have eq := cross_right (p+n) f.continuous x c
  rw [move_eq (second_cont f.continuous),move_eq f.continuous] at eq
  exact eq

lemma snd_row (a : AW.Row E p) (f : C(F,G)) :
    (fstRow a G).comp (act p (secondMap E f)) = fstRow a F := by
  apply LinearMap.ext
  intro c
  rw [fstRow,fstRow,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,act_twice]
  rfl

lemma natural_op (a : AW.Row E p) (x : Chain p E) (n : ℕ) :
    Natural (operation a x n) := by
  intro F G _ _ f c
  simp only [operation,LinearMap.comp_apply]
  rw [← second_cross,AW.cap_map,snd_row,act_twice,act_twice]
  rfl

lemma annihilate (e : m=p+1+n)
    (ha : ∀ b, ChainIn Y b → a (boundary p b) = 0)
    {b : Chain m (E × F)} (hb : ChainIn (Y ×ˢ Set.univ) b) :
    AW.cap e ((fstRow a F).comp (boundary p)) b = 0 := by
  rw [← Prism.expand b,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  rw [map_smul,AW.cap_cell,fstRow,LinearMap.comp_apply,LinearMap.comp_apply,← act_boundary]
  have h : ChainIn Y (act (p+1) ContinuousMap.fst (point (AW.lside e s))) := by
    rw [act_point]
    apply allowed_iff.mp
    apply point_allowed
    exact fun _ => (hb s (Finsupp.mem_support_iff.mp hs) _).1
  rw [ha _ h,zero_smul,smul_zero]

lemma commutes (ha : ∀ b, ChainIn Y b → a (boundary p b) = 0)
    (hx : ChainIn Y x) (v : IsCycle x) (n : ℕ) (c : Chain (n+1) F) :
    boundary n (operation a x (n+1) F c) = operation a x n F (boundary n c) := by
  let b := cross (p+n+1) x c
  have hb : ChainIn (Y ×ˢ Set.univ) b := inside.mp (cross_in _ (inside.mpr hx) (full c))
  have e := AW.leibniz (show p+n=p+n by rfl) (show p+n+1=p+1+n by omega)
    (show p+n+1=p+(n+1) by omega) (fstRow a F) b
  rw [annihilate _ ha hb,zero_add] at e
  unfold b at e
  rw [cross_face (by omega),cycle.mp v,map_zero,LinearMap.zero_apply,zero_add,map_smul] at e
  have eq := smul_right_injective _ (show (-1:ℚ)^p ≠ 0 by simp) e
  simp only [operation,LinearMap.comp_apply,act_boundary]
  exact congrArg (act n ContinuousMap.snd) eq.symm

lemma vertex (a : AW.Row E p) (x : Chain p E) (s : Simplex 0 F) :
    operation a x 0 F (point s) = a x • point s := by
  let f : C(E,E × F) := ⟨attachR (s (dot 0)), attachR_cont _⟩
  have e : cross p x (point s) = act p f x := by
    have j := (layers p).raxis x s
    rw [move_eq (attachR_cont _)] at j
    exact j
  change act 0 ContinuousMap.snd (AW.cap (show p=p+0 from rfl) (fstRow a F) (cross p x (point s))) = _
  rw [e]
  suffices (act 0 ContinuousMap.snd).comp ((AW.cap (show p=p+0 from rfl)
      (fstRow a F)).comp (act p f)) = a.smulRight (point s) from LinearMap.congr_fun this x
  apply AW.on_cells
  intro t
  rw [LinearMap.comp_apply,LinearMap.comp_apply,act_point,AW.cap_cell,
    fstRow,LinearMap.comp_apply,AW.lside,AW.along_id (u:=AW.startInc (show p=p+0 from rfl)) _ (fun _ => rfl),act_point,
    map_smul,act_point,LinearMap.smulRight_apply]
  have g : ContinuousMap.snd.comp (AW.rside (show p=p+0 from rfl) (f.comp t)) = s := by
    apply ContinuousMap.ext
    intro z
    exact congrArg s (unique_point _ _)
  rw [g]
  rfl

lemma init (a : AW.Row E p) (x : Chain p E) (c : Chain 0 F) :
    operation a x 0 F c = a x • c := by
  rw [← Prism.expand c,map_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul,vertex,smul_comm]

theorem value (ha : ∀ b, ChainIn Y b → a (boundary p b) = 0)
    (hx : ChainIn Y x) (v : IsCycle x) :
    a (operation a x p E x) = a x * a x := by
  obtain ⟨P,hP,h⟩ := comparison (operation a x) (a x) (natural_op a x)
    (commutes ha hx v) (init a x) p
  have eq := ha (P E x) (supports hP hx)
  rw [h x v,map_sub,map_smul,smul_eq_mul] at eq
  exact sub_eq_zero.mp eq

end Route04.BoxEval
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/9d17d063bdff0ff81f3f565d03a635eed443a9ba/proofs/wp-hodge-conjecture.R1.H3.R1.H2.R3.H2.lean
-- Credit: @drdedge and the authors below. Convolution follows the suggestion of @Zihanbubu in #420474.
noncomputable section
namespace Geometry
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6a8c4dff906ceb70100c85f4515864b419ceca88/reductions/wp-hodge-conjecture.R1.H3.R1.H2.R3.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/68116499be04dd5569910ca5bdd781d0716784a8/proofs/wp-hodge-conjecture.R2.H1.R1.H2.R2.H1.lean
-- Credit: @William7743 for the parent, projective product, dimension and trace arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/reductions/wp-hodge-conjecture.R2.lean
-- Credit: @matthewalbert-tech. Only the chain, projective and dimension lemmas are used.
namespace SegreTools.Projective

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']
end SegreTools.Projective
namespace SupportDimension.Facts
open MvPolynomial OMA.S_wp_hodge_conjecture SegreTools.Projective

theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

end SupportDimension.Facts
namespace SmallHodge
open OMA.S_wp_hodge_conjecture
abbrev HomVec (n : ℕ) := Fin (n+1) → ℂ
namespace Padding
variable {n : ℕ} {Y : Set (HSpace n)}
lemma rep_of_mem (alg : ProjAlg n Y) {P} (h : P ∈ Y) :
    ∃ z : HomVec n, z ≠ 0 ∧ projPt z = P := by
  obtain ⟨_,_,eq⟩ := alg
  obtain ⟨z,hz,he,_⟩ := (eq _).mp h
  exact ⟨z,hz,he⟩
end Padding
end SmallHodge
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}

abbrev SegreIndex (r n m : ℕ) := Fin (r+1) × Fin (n+1) ≃ Fin (m+1)
variable (e : SegreIndex r n m)

def tensor (x : HomVec r) (y : HomVec n) : HomVec m :=
  fun i => x (e.symm i).1 * y (e.symm i).2

lemma tensor_apply (x : HomVec r) (y : HomVec n) (l i) :
    tensor e x y (e (l,i)) = x l * y i := by simp [tensor]

lemma tensor_ne {x : HomVec r} {y : HomVec n} (hx : x ≠ 0) (hy : y ≠ 0) :
    tensor e x y ≠ 0 := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hx
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  intro h
  apply mul_ne_zero (show x l ≠ 0 from hl) (show y i ≠ 0 from hi)
  rw [← tensor_apply e,h,Pi.zero_apply]

lemma tensor_norm_sum (x : HomVec r) (y : HomVec n) (a : HomVec m)
    (h : ∀ i j, a (e (i,j)) = x i * y j) :
    (∑ k, a k * star (a k)) = (∑ i, x i * star (x i)) * (∑ j, y j * star (y j)) := by
  rw [← Equiv.sum_comp e (fun k => a k * star (a k)),Fintype.sum_prod_type,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [h,star_mul']
  ring
def kron : C(HSpace r × HSpace n,HSpace m) where
  toFun t ij := t.1 ((e.symm ij.1).1,(e.symm ij.2).1) * t.2 ((e.symm ij.1).2,(e.symm ij.2).2)
  continuous_toFun := by
    apply continuous_pi
    intro ij
    exact ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd)

lemma tensor_proj (x : HomVec r) (y : HomVec n) :
    projPt (tensor e x y) = kron e (projPt x,projPt y) := by
  funext ij
  change tensor e x y ij.1 * star (tensor e x y ij.2) /
    (∑ i, tensor e x y i * star (tensor e x y i)) = _
  rw [tensor_norm_sum e x y _ (tensor_apply e x y)]
  simp only [kron,ContinuousMap.coe_mk,projPt,tensor,star_mul',div_mul_div_comm]
  ring
end SmallHodge.Padding
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
variable (e : SegreIndex r n m)

def product (X : Set (HSpace r)) (Y : Set (HSpace n)) := kron e '' (X ×ˢ Y)

end SmallHodge.Padding
-- SegreEquations
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

abbrev Eqns (m : ℕ) := Set (MvPolynomial (Fin (m+1)) ℂ)

def minorEq (l t : Fin (r+1)) (i j : Fin (n+1)) : MvPolynomial (Fin (m+1)) ℂ :=
  MvPolynomial.X (e (l,i)) * MvPolynomial.X (e (t,j)) -
    MvPolynomial.X (e (l,j)) * MvPolynomial.X (e (t,i))

def conditions (A : Eqns r) (B : Eqns n) : Eqns m :=
  {p | (∃ l t i j, p = minorEq e l t i j) ∨
    (∃ i, ∃ f ∈ A, p = rename (fun l => e (l,i)) f) ∨
    (∃ l, ∃ f ∈ B, p = rename (fun i => e (l,i)) f)}

def pureEqns (A : Eqns m) : Prop := ∀ f ∈ A, ∃ t, f.IsHomogeneous t
variable {A : Eqns r} {B : Eqns n} (ha : pureEqns A) (hb : pureEqns B)
include ha hb in
lemma homogeneous : pureEqns (conditions e A B) := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · exact ⟨1+1,((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)).sub
      ((isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _))⟩
  · obtain ⟨d,h⟩ := ha f hf
    exact ⟨d,h.rename_isHomogeneous⟩
  · obtain ⟨d,h⟩ := hb f hf
    exact ⟨d,h.rename_isHomogeneous⟩
include ha hb in
lemma vanish_tensor {x : HomVec r} {y : HomVec n}
    (p : ∀ f ∈ A, eval x f = 0) (q : ∀ f ∈ B, eval y f = 0) :
    ∀ f ∈ conditions e A B, eval (tensor e x y) f = 0 := by
  rintro _ (⟨l,t,i,j,rfl⟩|⟨i,f,hf,rfl⟩|⟨l,f,hf,rfl⟩)
  · simp only [minorEq,map_sub,map_mul,eval_X,tensor_apply]
    ring
  · have eq : tensor e x y ∘ (fun l => e (l,i)) = y i • x :=
      funext fun l => (tensor_apply e x y l i).trans (mul_comm _ _)
    obtain ⟨d,h⟩ := ha f hf
    rw [eval_rename,eq,Facts.eval_smul h,p f hf,mul_zero]
  · have eq : tensor e x y ∘ (fun i => e (l,i)) = x l • y := funext (tensor_apply e x y l)
    obtain ⟨d,h⟩ := hb f hf
    rw [eval_rename,eq,Facts.eval_smul h,q f hf,mul_zero]
end SmallHodge.Padding

-- SegreProduct
namespace SmallHodge.Padding
open OMA.S_wp_hodge_conjecture SegreTools.Projective SupportDimension Set Filter
open scoped ContDiff Topology
variable {m n r s d a b q : ℕ}
    {X : Set (HSpace r)} {Y : Set (HSpace n)} {Z : Set (HSpace m)}
open MvPolynomial
variable (e : SegreIndex r n m)

lemma recover_tensor {A : Eqns r} {B : Eqns n}
    {z : HomVec m} (hz : z ≠ 0) (h : ∀ f ∈ conditions e A B, eval z f = 0) :
    ∃ (x : HomVec r) (y : HomVec n), x ≠ 0 ∧ y ≠ 0 ∧
      (∀ f ∈ A, eval x f = 0) ∧ (∀ g ∈ B, eval y g = 0) ∧ projPt (tensor e x y) = projPt z := by
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hz
  obtain ⟨⟨l,i⟩,rfl⟩ := e.surjective a
  have nz : z (e (l,i)) ≠ 0 := ha
  let x := z ∘ (fun t => e (t,i))
  let y := z ∘ (fun j => e (l,j))
  refine ⟨x,y,fun eq => nz (congrFun eq l),fun eq => nz (congrFun eq i),?_,?_,?_⟩
  · intro f hf
    exact (eval_rename (fun t => e (t,i)) z f).symm.trans (h _ (.inr (.inl ⟨i,f,hf,rfl⟩)))
  · intro g hg
    exact (eval_rename (fun j => e (l,j)) z g).symm.trans (h _ (.inr (.inr ⟨l,g,hg,rfl⟩)))
  · have eq : tensor e x y = z (e (l,i)) • z := by
      funext a
      obtain ⟨⟨t,j⟩,rfl⟩ := e.surjective a
      have p := h _ (.inl ⟨l,t,i,j,rfl⟩)
      simp only [minorEq,map_sub,map_mul,eval_X] at p
      rw [tensor_apply,mul_comm]
      exact (sub_eq_zero.mp p).symm
    rw [eq,projPt_smul z nz]

theorem product_alg (ax : ProjAlg r X) (ay : ProjAlg n Y) : ProjAlg m (product e X Y) := by
  obtain ⟨A,hA,vA⟩ := ax
  obtain ⟨B,hB,vB⟩ := ay
  refine ⟨conditions e A B,homogeneous e hA hB,?_⟩
  intro P
  constructor
  · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
    obtain ⟨x,nx,rfl,ex⟩ := (vA _).mp hu
    obtain ⟨y,ny,rfl,ey⟩ := (vB _).mp hv
    exact ⟨tensor e x y,tensor_ne e nx ny,tensor_proj e x y,vanish_tensor e hA hB ex ey⟩
  · rintro ⟨z,hz,rfl,eq⟩
    obtain ⟨x,y,nx,ny,ex,ey,he⟩ := recover_tensor e hz eq
    exact ⟨(projPt x,projPt y),⟨(vA _).mpr ⟨x,nx,rfl,ex⟩,(vB _).mpr ⟨y,ny,rfl,ey⟩⟩,
      (tensor_proj e x y).symm.trans he⟩

end SmallHodge.Padding

open OMA.S_wp_hodge_conjecture SmallHodge.Padding Set SegreTools.Projective

lemma leading {k : ℕ} (x : Fin (k+1) → ℂ) (h : ∃ i, x i ≠ 0) :
    ∃ a, x a ≠ 0 ∧ ∀ i, x i ≠ 0 → i ≤ a := by
  classical
  let s := Finset.univ.filter fun i => x i ≠ 0
  obtain ⟨i,hi⟩ := h
  have hs : s.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  exact ⟨s.max' hs,(Finset.mem_filter.mp (s.max'_mem hs)).2,
    fun j hj => Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hj⟩)⟩

-- The coefficient of highest nonzero degree in the product of the two row polynomials.
lemma convolution {k : ℕ} (x y : Fin (k+1) → ℂ) (hx : ∃ i, x i ≠ 0) (hy : ∃ i, y i ≠ 0) :
    ∃ j : Fin (k+k+1), (∑ a, ∑ b, if (a : Fin (k+1)).val + (b : Fin (k+1)).val = j.val
      then x a * y b else 0) ≠ 0 := by
  obtain ⟨a,ha,ma⟩ := leading x hx
  obtain ⟨b,hb,mb⟩ := leading y hy
  refine ⟨⟨a.val+b.val,by omega⟩,?_⟩
  dsimp only
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · simpa using mul_ne_zero ha hb
    · intro j _ hj
      exact if_neg (by omega)
    · simp
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro j _
    split
    · by_contra ne
      have m1 := ma i (left_ne_zero_of_mul ne)
      have m2 := mb j (right_ne_zero_of_mul ne)
      omega
    · rfl
  · simp

lemma segre_support {n k : ℕ} {Y : Set (HSpace n)} (h : SmallSupport n k Y) :
    ∃ (m : ℕ) (e : Fin (m+1) ≃ Fin (n+1) × Fin (n+1)),
      SmallSupport m (k+k) ((fun u : HSpace n × HSpace n => fun r =>
        u.1 ((e r.1).1,(e r.2).1) * u.2 ((e r.1).2,(e r.2).2)) '' (Y ×ˢ Y)) := by
  classical
  let m := n*(n+1)+n
  let e : SegreIndex n n m := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin]; dsimp [m]; ring)
  refine ⟨m,e.symm,?_⟩
  change SmallSupport m (k+k) (product e Y Y)
  obtain ⟨alg,L,ok⟩ := h
  let M : Fin (k+k+1) → Fin (m+1) → ℂ := fun j t =>
    ∑ a, ∑ b, if (a : Fin (k+1)).val + (b : Fin (k+1)).val = j.val then
      L a (e.symm t).1 * L b (e.symm t).2 else 0
  refine ⟨product_alg e alg alg,M,?_⟩
  rintro z _ ⟨⟨u,v⟩,⟨hu,hv⟩,eq⟩
  obtain ⟨x,hx,rfl⟩ := rep_of_mem alg hu
  obtain ⟨y,hy,rfl⟩ := rep_of_mem alg hv
  obtain ⟨j,nz⟩ := convolution _ _ (ok x hx hu) (ok y hy hv)
  refine ⟨j,fun bad => nz ?_⟩
  have zero := dot_eq_zero_of_projPt_eq (tensor_ne e hx hy)
    (eq.symm.trans (tensor_proj e x y).symm) (M j) bad
  refine Eq.trans ?_ zero
  conv_rhs => simp only [M,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (m+1)))]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm (s := Finset.univ (α := Fin (m+1)))]
  apply Finset.sum_congr rfl
  intro b _
  split
  · rw [← Equiv.sum_comp e,Fintype.sum_prod_type,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [e.symm_apply_apply,tensor_apply]
    ring
  · simp
end Geometry
end

open OMA.S_wp_hodge_conjecture Route04 Route04.Prism Route04.BoxEval

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro n p T E B Q face sq supZ Y sub small c hc cyc α _
  let k := 2*(p+1)
  let a : AW.Row E k := α.comp (B (p+1)).mkQ
  have ha : ∀ b, ChainIn Y b → a (boundary k b) = 0 := by
    intro b hb
    have mem : boundary k b ∈ B (p+1) :=
      Submodule.subset_span ⟨b,fun s hs t => sub (hb s hs t),rfl⟩
    change α ((B (p+1)).mkQ (boundary k b)) = 0
    exact (congrArg α (show (B (p+1)).mkQ (boundary k b) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr mem)).trans (map_zero α)
  let z := Bx.cross (k+k) c c
  refine ⟨z,?_,?_⟩
  · obtain ⟨m,e,h⟩ := Geometry.segre_support small
    rw [← two_mul] at h
    exact ⟨m,e,Y ×ˢ Y,Set.prod_mono sub sub,h,
      Bx.inside.mp (Bx.cross_in _ (Bx.inside.mpr hc) (Bx.inside.mpr hc)),Bx.cross_cycle rfl cyc cyc⟩
  · have eq : sq α α = a.comp ((act k ContinuousMap.snd).comp
        (AW.cap (show k+k=k+k from rfl) (fstRow a E))) := by
      apply AW.on_cells
      intro s
      simp only [LinearMap.comp_apply,AW.cap_cell,
        fstRow,act_point,map_smul,smul_eq_mul]
      simp only [sq,point,Finsupp.linearCombination_single,one_smul]
      rfl
    rw [eq]
    exact value ha hc cyc
