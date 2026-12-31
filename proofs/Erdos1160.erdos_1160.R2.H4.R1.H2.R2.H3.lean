import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R2
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Tactic.Group
import Mathlib.Tactic.Zify
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Rank
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.GroupTheory.Sylow
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.GroupTheory.PGroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.GroupTheory.Solvable
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.End
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Complement
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.Order.Atoms
import Mathlib.GroupTheory.Transfer
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.IntervalCases


-- Proof of Erdos1160.erdos_1160.R2.H4.R1.H2.R2.H3
-- Credit: @wojcik-kacper

-- Source module FrattiniGenerators
namespace Erdos1160Certificate.FrattiniGenerators

open Subgroup

variable {G : Type*} [Group G] [Finite G]

/-- Any tuple whose image generates the Frattini quotient generates the group itself. -/
theorem lift_generating_tuple {ι : Type*} (x : ι → G)
    (h : Subgroup.closure (Set.range (fun i => QuotientGroup.mk' (frattini G) (x i))) = ⊤) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' (frattini G)
  have hh : (Subgroup.closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  apply frattini_nongenerating
  have he := congrArg (Subgroup.comap q) hh
  simpa [Subgroup.comap_map_eq, q] using he

private theorem conditions_at_maximal {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G)
    (M : Subgroup G) (hm : IsCoatom M) :
    (∀ g : G, g^p ∈ M) ∧ (∀ x y : G, (x*y)/(y*x) ∈ M) := by
  let : Group.IsNilpotent G := hG.isNilpotent
  let : M.Normal := NormalizerCondition.normal_of_coatom M
    (Group.normalizerCondition_of_isNilpotent (G:=G)) hm
  let q := QuotientGroup.mk' M
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective M
  let : Nontrivial (G ⧸ M) := not_subsingleton_iff_nontrivial.mp
    (fun h => hm.1 (QuotientGroup.subgroup_eq_top_of_subsingleton M h))
  let : IsSimpleGroup (G ⧸ M) := {
    eq_bot_or_eq_top_of_normal := by
      intro S _
      have hle : M ≤ S.comap q := QuotientGroup.le_comap_mk' M S
      by_cases h : S.comap q = M
      · left
        apply Subgroup.comap_injective hq
        simpa only [MonoidHom.comap_bot, QuotientGroup.ker_mk', q] using h
      · right
        apply Subgroup.comap_injective hq
        simpa only [Subgroup.comap_top] using (hm.ne_iff_eq_top hle).mp h }
  have hP := hG.to_quotient M
  let : Group.IsNilpotent (G ⧸ M) := hP.isNilpotent
  have hp : (Nat.card (G ⧸ M)).Prime := IsSimpleGroup.prime_card
  obtain ⟨k,hk⟩ := hP.exists_card_dvd_pow
  have hcard : Nat.card (G ⧸ M) = p :=
    (Nat.prime_dvd_prime_iff_eq hp Fact.out).mp (hp.dvd_of_dvd_pow hk)
  constructor
  · intro g
    apply (QuotientGroup.eq_one_iff _).mp
    rw [QuotientGroup.mk_pow, ← hcard, pow_card_eq_one']
  · intro x y
    apply QuotientGroup.eq_iff_div_mem.mp
    simp only [QuotientGroup.mk_mul]
    exact IsMulCommutative.is_comm.comm _ _

theorem elementary_quotient {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) :
    (∀ x : G ⧸ frattini G, x^p = 1) ∧
      (∀ x y : G ⧸ frattini G, x*y = y*x) := by
  have contain (z : G) (h : ∀ M : Subgroup G, IsCoatom M → z ∈ M) : z ∈ frattini G := by
    simpa only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq] using h
  constructor
  · intro x
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).1 g)
  · intro x y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk_surjective y
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact contain _ (fun M hm => (conditions_at_maximal hG M hm).2 a b)

end Erdos1160Certificate.FrattiniGenerators

-- Source module FrattiniLinear
namespace Erdos1160Certificate.FrattiniLinear

/-- Over the prime residue ring every additive map is already linear. -/
def addAutEquivLinear (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    (V ≃+ V) ≃ (V ≃ₗ[ZMod p] V) where
  toFun e := {e with map_smul' := ZMod.map_smul e}
  invFun e := e.toAddEquiv
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

private theorem vector_structure (p : ℕ) [Fact p.Prime] (V : Type*)
    [AddCommGroup V] [Finite V] [Module (ZMod p) V] :
    ∃ d : ℕ, Nonempty (V ≃+ (Fin d → ZMod p)) ∧ Nat.card V = p^d ∧
      Nat.card (V ≃+ V) = ∏ i : Fin d, (p^d-p^i.val) := by
  classical
  let d := Module.finrank (ZMod p) V
  let b := Module.finBasis (ZMod p) V
  let e := b.equivFun
  have cardV : Nat.card V = p^d := by
    rw [Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have gl : (V ≃+ V) ≃ Matrix.GeneralLinearGroup (Fin d) (ZMod p) :=
    (addAutEquivLinear p V).trans <|
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  refine ⟨d, ⟨e.toAddEquiv⟩, cardV, ?_⟩
  rw [Nat.card_congr gl]
  simpa only [ZMod.card] using Matrix.card_GL_field (𝔽:=ZMod p) d

/-- An elementary abelian group admits additive coordinates, and its full
automorphism count is the order of the general linear group. -/
theorem elementary_structure {p : ℕ} [Fact p.Prime] (Q : Type*) [Group Q] [Finite Q]
    (hpow : ∀ x : Q, x^p = 1) (hcomm : ∀ x y : Q, x*y = y*x) :
    ∃ d : ℕ, Nonempty (Q ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card Q = p^d ∧ Nat.card (MulAut Q) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  let : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hcomm }
  let : Module (ZMod p) (Additive Q) :=
    AddCommGroup.zmodModule (fun x => hpow x.toMul)
  obtain ⟨d, ⟨e⟩, hcard, haut⟩ := vector_structure p (Additive Q)
  refine ⟨d, ⟨(MulEquiv.toAdditiveLeft).symm e⟩, hcard, ?_⟩
  exact (Nat.card_congr (MulEquiv.toAdditive (G:=Q) (H:=Q))).trans haut

theorem frattini_structure {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup p G) :
    ∃ d : ℕ, Nonempty ((G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod p)) ∧
      Nat.card (G ⧸ frattini G) = p^d ∧ Nat.card (MulAut (G ⧸ frattini G)) =
        ∏ i : Fin d, (p ^ d - p ^ i.val) := by
  obtain ⟨hp,hcomm⟩ := FrattiniGenerators.elementary_quotient hG
  exact elementary_structure (G ⧸ frattini G) hp hcomm

end Erdos1160Certificate.FrattiniLinear

-- Source module RankLift
namespace Erdos1160Certificate.RankLift

open Subgroup

variable {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]

/-- Generating modulo any subgroup contained in the Frattini subgroup suffices. -/
theorem closure_top_of_quotient {ι : Type*} (hK : K ≤ frattini G) (x : ι → G)
    (h : closure (Set.range fun i => QuotientGroup.mk' K (x i)) = ⊤) :
    closure (Set.range x) = ⊤ := by
  let q := QuotientGroup.mk' K
  have hmap : (closure (Set.range x)).map q = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    exact h
  have hsup := congrArg (Subgroup.comap q) hmap
  have hfull : closure (Set.range x) ⊔ K = ⊤ := by
    simpa [q, Subgroup.comap_map_eq] using hsup
  apply frattini_nongenerating
  exact top_unique (hfull ▸ sup_le_sup_left hK _)

/-- Starting with a specified free presentation of the quotient, choose
lifts of those same generators. The free map is onto G, and projecting it
recovers the original presentation map as a homomorphism. -/
theorem lift_free_surjection {d : ℕ} (hK : K ≤ frattini G)
    (f : FreeGroup (Fin d) →* G ⧸ K) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      (QuotientGroup.mk' K).comp (FreeGroup.lift x) = f := by
  let q := QuotientGroup.mk' K
  choose x hx using fun i : Fin d => QuotientGroup.mk'_surjective K (f (FreeGroup.of i))
  have same : q.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa [q] using hx i
  refine ⟨x, ?_, same⟩
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
  apply closure_top_of_quotient K hK
  have hgf : (fun i => q (x i)) = (fun i => f (FreeGroup.of i)) := funext hx
  change closure (Set.range (fun i => q (x i))) = ⊤
  rw [hgf, ←FreeGroup.range_lift_eq_closure]
  have he : FreeGroup.lift (fun i => f (FreeGroup.of i)) = f := by
    apply FreeGroup.ext_hom
    simp
  rw [he]
  exact MonoidHom.range_eq_top.mpr hf

/-- The same conclusion for a prescribed quotient model Q and epimorphism π. -/
theorem lift_free_surjection_of_epi {Q : Type*} [Group Q] {d : ℕ} (π : G →* Q)
    (hπ : Function.Surjective π) (hK : π.ker ≤ frattini G)
    (f : FreeGroup (Fin d) →* Q) (hf : Function.Surjective f) :
    ∃ x : Fin d → G, Function.Surjective (FreeGroup.lift x) ∧
      π.comp (FreeGroup.lift x) = f := by
  choose x hx using fun i : Fin d => hπ (f (FreeGroup.of i))
  have same : π.comp (FreeGroup.lift x) = f := by
    apply FreeGroup.ext_hom
    intro i
    simpa using hx i
  refine ⟨x, MonoidHom.range_eq_top.mp ?_, same⟩
  apply frattini_nongenerating
  have hfull : (FreeGroup.lift x).range.map π = ⊤ := by
    rw [MonoidHom.map_range, same]
    exact MonoidHom.range_eq_top.mpr hf
  have he := congrArg (Subgroup.comap π) hfull
  have hr : (FreeGroup.lift x).range ⊔ π.ker = ⊤ := by
    simpa only [Subgroup.comap_map_eq, Subgroup.comap_top] using he
  exact top_unique (hr ▸ sup_le_sup_left hK _)

theorem rank_quotient_eq (hK : K ≤ frattini G) : Group.rank (G ⧸ K) = Group.rank G := by
  classical
  let q := QuotientGroup.mk' K
  apply le_antisymm (Group.rank_le_of_surjective q (QuotientGroup.mk'_surjective K))
  obtain ⟨S,hs,hgen⟩ := Group.rank_spec (G ⧸ K)
  choose x hx using fun a : S => QuotientGroup.mk'_surjective K a.val
  have image : Set.range (fun a : S => q (x a)) = S := by
    have ee : (fun a : S => q (x a)) = (fun a : S => a.val) := funext hx
    rw [ee]
    exact Subtype.range_coe
  have htop := closure_top_of_quotient K hK x (image ▸ hgen)
  let T := Finset.univ.image x
  have ht : (T : Set G) = Set.range x := by simp [T]
  have hle := Group.rank_le (S:=T) (ht ▸ htop)
  exact hle.trans (by simpa [T,hs] using Finset.card_image_le (s:=(Finset.univ : Finset S)) (f:=x))

end Erdos1160Certificate.RankLift

-- Source module FrattiniRankInvariance
namespace Erdos1160Certificate.RankLift
open Subgroup
variable {G : Type*} [Group G] (K : Subgroup G) [K.Normal]

theorem frattini_comap_of_le (hK : K ≤ frattini G) :
    (frattini (G ⧸ K)).comap (QuotientGroup.mk' K) = frattini G := by
  let q := QuotientGroup.mk' K
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective K
  apply le_antisymm _ (frattini_le_comap_frattini_of_surjective hq)
  intro g hg
  simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  intro M hm
  have hker : q.ker ≤ M := by
    rw [show q.ker = K from QuotientGroup.ker_mk' K]
    exact hK.trans (frattini_le_coatom hm)
  have restore := Subgroup.comap_map_eq_self hker
  have coat : IsCoatom (M.map q) := by
    constructor
    · intro h
      have he := congrArg (Subgroup.comap q) h
      rw [restore,Subgroup.comap_top] at he
      exact hm.1 he
    · intro L hL
      have lt : M < L.comap q := by
        rwa [←restore, Subgroup.comap_lt_comap_of_surjective hq]
      apply Subgroup.comap_injective hq
      rw [Subgroup.comap_top]
      exact hm.2 _ lt
  have hmem : g ∈ (M.map q).comap q := frattini_le_coatom coat hg
  rwa [restore] at hmem

theorem frattini_map_of_le (hK : K ≤ frattini G) :
    (frattini G).map (QuotientGroup.mk' K) = frattini (G ⧸ K) := by
  nth_rewrite 1 [←frattini_comap_of_le K hK]
  exact Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective K) _

/-- Quotienting by a normal subgroup inside Φ leaves the Frattini quotient
unchanged as a group, thus also its dimension over the prime field. -/
noncomputable def frattini_quotient_congr (hK : K ≤ frattini G) :
    ((G ⧸ K) ⧸ frattini (G ⧸ K)) ≃* (G ⧸ frattini G) :=
  (QuotientGroup.quotientMulEquivOfEq (frattini_map_of_le K hK).symm).trans
    (QuotientGroup.quotientQuotientEquivQuotient K (frattini G) hK)

end Erdos1160Certificate.RankLift

-- Source module OfficialCountBridge
namespace Erdos1160Certificate.OfficialCount

open CategoryTheory

-- These three lemmas are from the merged reduction Erdos1160.erdos_1160.R2
-- by @wojcik-kacper and establish finiteness without any external assumptions.
lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

lemma finite_groups_of_order (k : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]
  rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  have iso : G ≃* @FiniteGrp.of (Fin k) hex.choose _ :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = hex.choose.mul (e x) (e y)
        rw [hex.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact finiteGrp_iso_of_mulEquiv iso

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def classOf (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def classesOfOrder (n : ℕ) : Set IsoClass := classOf '' {G | Nat.card G = n}

def familyClasses {ι : Type*} (F : ι → FiniteGrp.{0}) : Set IsoClass :=
  Set.range fun i => classOf (F i)

theorem family_count_le {ι : Type*} (F : ι → FiniteGrp.{0}) (n : ℕ)
    (hcard : ∀ i, Nat.card (F i) = n) :
    (familyClasses F).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨i, rfl⟩
  exact ⟨F i, hcard i, rfl⟩

noncomputable def classEnumeration {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    (familyClasses F) ≃ Fin (familyClasses F).ncard := by
  letI : Finite (familyClasses F) := Set.finite_range _
  exact Finite.equivFinOfCardEq rfl

noncomputable def label {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    Fin (familyClasses F).ncard := classEnumeration F ⟨classOf (F i), i, rfl⟩

theorem label_eq_iff {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i j : ι) :
    label F i = label F j ↔ Nonempty (F i ≅ F j) := by
  constructor
  · intro h
    have hs := (classEnumeration F).injective h
    exact Quotient.exact (congrArg Subtype.val hs)
  · intro h
    apply (classEnumeration F).congr_arg
    apply Subtype.ext
    exact Quotient.sound h

noncomputable def representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : ι :=
  ((classEnumeration F).symm c).property.choose

@[simp] theorem label_representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : label F (representative F c) = c := by
  have h := ((classEnumeration F).symm c).property.choose_spec
  apply (classEnumeration F).symm.injective
  rw [label, Equiv.symm_apply_apply]
  apply Subtype.ext
  exact h

theorem representative_injective {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    Function.Injective (representative F) :=
  Function.LeftInverse.injective (label_representative F)

noncomputable def toRepresentative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    F i ≃* F (representative F (label F i)) :=
  (mulEquiv_of_finiteGrp_iso ((label_eq_iff F _ _).1 (label_representative F _).symm).some).some

end Erdos1160Certificate.OfficialCount

-- Source module RankStrata
namespace Erdos1160Certificate.RankStrata
open Subgroup CategoryTheory

variable {G : Type*} [Group G] [Finite G] {p a d : ℕ} [hp : Fact p.Prime]

/-- The Frattini quotient rank is recorded by its cardinality over the prime field. -/
def InStratum (p d : ℕ) (G : Type*) [Group G] : Prop := Nat.card (G ⧸ frattini G) = p^d

theorem quotient_rank_le (hG : Nat.card G = p^a) (hQ : InStratum p d G) : d ≤ a := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ] at h
  have le := Nat.le_mul_of_pos_right (p^d) (Nat.card_pos (α := frattini G))
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (h ▸ le)

theorem pos_rank (hG : Nat.card G = p^a) (ha : 0<a) (hQ : InStratum p d G) : 0<d := by
  by_contra! hd
  have d0 : d=0 := by omega
  subst d
  have h1 : Nat.card (G ⧸ frattini G) = 1 := by simpa [InStratum] using hQ
  have hin : Subsingleton (G ⧸ frattini G) := (Nat.card_eq_one_iff_unique.mp h1).1
  have htop := QuotientGroup.subgroup_eq_top_of_subsingleton (frattini G) hin
  have htriv : (⊥ : Subgroup G) = ⊤ := frattini_nongenerating (by simpa using htop)
  have hcard := congrArg (fun H : Subgroup G => Nat.card H) htriv
  simp only [Subgroup.card_bot,Subgroup.card_top,hG] at hcard
  have hgt : 1 < p^a := one_lt_pow₀ hp.out.one_lt ha.ne'
  omega

theorem exists_stratum (hG : Nat.card G = p^a) (ha : 0<a) :
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ a ∧ InStratum p d G := by
  obtain ⟨d,_,hQ,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  exact ⟨d,pos_rank hG ha hQ,quotient_rank_le hG hQ,hQ⟩

theorem full_rank_bot (hG : Nat.card G = p^a) (hQ : InStratum p a G) : frattini G = ⊥ := by
  have h := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^a at hQ
  rw [hG,hQ] at h
  apply Subgroup.card_eq_one.mp
  exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos hp.out.pos) (by simpa using h.symm)

theorem strict_rank_nontrivial (hG : Nat.card G = p^a) (hQ : InStratum p d G)
    (h : d<a) : frattini G ≠ ⊥ := by
  intro he
  have hprod := (frattini G).card_eq_card_quotient_mul_card_subgroup
  change Nat.card (G ⧸ frattini G) = p^d at hQ
  rw [hG,hQ,he,Subgroup.card_bot,mul_one] at hprod
  exact h.ne ((Nat.pow_right_inj hp.out.one_lt).1 hprod.symm)

theorem full_rank_model (hG : Nat.card G = p^a) (hQ : InStratum p a G) :
    Nonempty (G ≃* Multiplicative (Fin a → ZMod p)) := by
  obtain ⟨d,⟨e⟩,cq,_⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hG)
  have da := (Nat.pow_right_inj hp.out.one_lt).1 (cq.symm.trans hQ)
  subst d
  have bot := full_rank_bot hG hQ
  exact ⟨((QuotientGroup.quotientMulEquivOfEq bot).trans (QuotientGroup.quotientBot)).symm.trans e⟩

theorem rank_one_cyclic (hQ : InStratum p 1 G) : IsCyclic G := by
  let q := QuotientGroup.mk' (frattini G)
  have hcard : Nat.card (G ⧸ frattini G) = p := by simpa [InStratum] using hQ
  let : IsCyclic (G ⧸ frattini G) := isCyclic_of_prime_card hcard
  obtain ⟨z,hz⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic (G ⧸ frattini G))
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (frattini G) z
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨x, frattini_nongenerating ?_⟩
  have hmap : (Subgroup.zpowers x).map q = ⊤ := (q.map_zpowers x).trans hz
  have he := congrArg (Subgroup.comap q) hmap
  simpa only [Subgroup.comap_map_eq,q,QuotientGroup.ker_mk',Subgroup.comap_top] using he

theorem quotient_in_stratum (K : Subgroup G) [K.Normal] (hK : K ≤ frattini G)
    (hr : InStratum p d G) : InStratum p d (G ⧸ K) :=
  (Nat.card_congr (RankLift.frattini_quotient_congr K hK).toEquiv).trans hr

end Erdos1160Certificate.RankStrata

-- Source module CubePowers
namespace Erdos1160Certificate.Cube

variable {G : Type*} [Group G]

/-- Reordering two elements whose commutator is central. -/
theorem move_pow (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    y^n*x = c^n*(x*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      y^(n+1)*x = y*(y^n*x) := by rw [pow_succ',mul_assoc]
      _ = y*(c^n*(x*y^n)) := by rw [ih]
      _ = c^n*((y*x)*y^n) := by
        rw [← mul_assoc y (c^n) _, Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) y]
        simp only [mul_assoc]
      _ = c^(n+1)*(x*y^(n+1)) := by rw [h,pow_succ c,pow_succ' y]; simp only [mul_assoc]

theorem class_two_power (x y c : G) (h : y*x=c*(x*y)) (hc : c ∈ Subgroup.center G) (n : ℕ) :
    (x*y)^n = c^(n.choose 2) * (x^n*y^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have cen := Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hc n) (x^n)
    have calc1 : (x^n*y^n)*(x*y) = c^n * (x^(n+1)*y^(n+1)) := by
      calc
        _ = x^n*(y^n*x)*y := by simp only [mul_assoc]
        _ = x^n*(c^n*(x*y^n))*y := by rw [move_pow x y c h hc]
        _ = c^n*(x^(n+1)*y^(n+1)) := by rw [← mul_assoc (x^n) (c^n) _,cen]; simp only [pow_succ,mul_assoc]
    calc
      (x*y)^(n+1) = c^(n.choose 2) * ((x^n*y^n)*(x*y)) := by rw [pow_succ,ih,mul_assoc]
      _ = c^(n.choose 2 + n) * (x^(n+1)*y^(n+1)) := by rw [calc1,pow_add c (n.choose 2) n,mul_assoc]
      _ = _ := by rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm (n.choose 2) n]

theorem odd_dvd_choose_two {p : ℕ} (h : Odd p) : p ∣ p.choose 2 := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_div_assoc _ (dvd_mul_right _ _)]
  exact dvd_mul_right _ _

variable (K : Subgroup G) [K.Normal] {p : ℕ}

/-- If the quotient and its central kernel both have exponent p, and the
quotient is abelian, the p-th power is a homomorphism for odd p. -/
def powerMap (hp : Odd p) (central : K ≤ Subgroup.center G)
    (killed : ∀ c : K, c^p=1)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a) : G →* K where
  toFun x := ⟨x^p, (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K x p).trans (qpow (QuotientGroup.mk x)))⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := by
    apply Subtype.ext
    let c := y*x*(x*y)⁻¹
    have ck : c ∈ K := by
      apply (QuotientGroup.eq_one_iff (N:=K) _).mp
      change (QuotientGroup.mk' K) (y*x*(x*y)⁻¹) = 1
      simp only [map_mul,map_inv,comm ((QuotientGroup.mk' K) y) ((QuotientGroup.mk' K) x), mul_inv_cancel]
    have cyc : c^p=1 := congrArg Subtype.val (killed ⟨c,ck⟩)
    have r : y*x = c*(x*y) := by simp [c,mul_assoc]
    have cpow := orderOf_dvd_iff_pow_eq_one.mp ((orderOf_dvd_of_pow_eq_one cyc).trans (odd_dvd_choose_two hp))
    change (x*y)^p = x^p*y^p
    rw [class_two_power x y c r (central ck), cpow,one_mul]

end Erdos1160Certificate.Cube

-- Source module CubePair
namespace Erdos1160Certificate.Cube
open scoped commutatorElement
variable {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]

/-- The subgroup criterion for a generating pair. -/
def Generates (x y : G) : Prop := ∀ L : Subgroup G, x ∈ L → y ∈ L → L=⊤

theorem generates_swap {x y : G} (g : Generates x y) : Generates y x :=
  fun K hy hx => g K hx hy

/-- Shearing one generator by an arbitrary integer power of the other
preserves generation, without any normality assumption. -/
theorem generates_shear {x y : G} (g : Generates x y) (k : ℤ) :
    Generates x (x^k*y) := by
  intro L hx hy
  apply g L hx
  have h := L.mul_mem (L.inv_mem (L.zpow_mem hx k)) hy
  simpa using h

theorem pow_eq_on_prime_subgroup {K : Subgroup G} (ck : Nat.card K=p)
    {x y : G} (hx : x ∈ K) (hy : y ∈ K) (hn : x ≠ 1) :
    ∃ n : ℤ, x^n=y := by
  let a : K := ⟨x,hx⟩
  have ha : a ≠ 1 := fun e => hn (congrArg Subtype.val e)
  obtain ⟨n,h⟩ := Subgroup.mem_zpowers_iff.mp
    (mem_zpowers_of_prime_card (g':=(⟨y,hy⟩:K)) ck ha)
  exact ⟨n,congrArg Subtype.val h⟩

/-- If some generator has nonzero p-th power, one can shear the other
generator until its p-th power is trivial. -/
theorem normalized_powers (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qpow : ∀ z : G ⧸ K, z^p=1) (comm : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧ (x^p≠1 ∨ y^p≠1 → a^p≠1) := by
  let pw := powerMap K odd c (fun z => by rw [← ck]; exact pow_card_eq_one') qpow comm
  have shear (v w : G) (gv : Generates v w) (hv : v^p≠1) :
      ∃ u : G, Generates v u ∧ u^p=1 := by
    have hm1 : v^p ∈ K := (pw v).property
    have hm2 : (w^p)⁻¹ ∈ K := K.inv_mem (pw w).property
    obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck hm1 hm2 hv
    refine ⟨v^n*w, generates_shear gv n, ?_⟩
    have h := congrArg Subtype.val (pw.map_mul (v^n) w)
    rw [map_zpow] at h
    change (v^n*w)^p=(v^p)^n*w^p at h
    rw [h,hn,inv_mul_cancel]
  by_cases hx : x^p=1
  · by_cases hy : y^p=1
    · exact ⟨x,y,gen,hy,by simp [hx,hy]⟩
    · obtain ⟨b, hb, hk⟩ := shear y x (generates_swap gen) hy
      exact ⟨y,b,hb,hk,fun _ => hy⟩
  · obtain ⟨b,hb,hk⟩ := shear x y gen hx
    exact ⟨x,b,hb,hk,fun _ => hx⟩

theorem comm_zpow_right (a b : G) (h : ⁅a,b⁆ ∈ Subgroup.center G) (n : ℤ) :
    ⁅a,b^n⁆ = ⁅a,b⁆^n := by
  have hc : Commute ⁅a,b⁆ b := (Subgroup.mem_center_iff.mp h b).symm
  have hcon : MulAut.conj a b = ⁅a,b⁆ * b := by simp [MulAut.conj_apply,commutatorElement_def,mul_assoc]
  calc
    _ = MulAut.conj a (b^n) * (b^n)⁻¹ := rfl
    _ = (⁅a,b⁆^n*b^n)*(b^n)⁻¹ := by rw [map_zpow,hcon,hc.mul_zpow]
    _ = _ := by simp

theorem gen_zpow_second {a b : G} (gen : Generates a b) (hb : b^p=1) (n : ℤ)
    (hn : b^n ≠ 1) : Generates a (b^n) := by
  have bne : b≠1 := by intro e; simp [e] at hn
  have horder : orderOf b=p := ((Nat.dvd_prime (Fact.out : p.Prime)).mp
    (orderOf_dvd_of_pow_eq_one hb)).resolve_left (fun h => bne (orderOf_eq_one_iff.mp h))
  have card := (Nat.card_zpowers b).trans horder
  obtain ⟨k, hk⟩ := pow_eq_on_prime_subgroup card
    ((Subgroup.zpowers b).zpow_mem (Subgroup.mem_zpowers _) n) (Subgroup.mem_zpowers _) hn
  intro L ha hbn
  apply gen L ha
  exact hk ▸ L.zpow_mem hbn k

/-- The three possible nonzero defect patterns after changing a generating
pair and the generator of the central kernel. -/
theorem normal_forms (K : Subgroup G) [K.Normal] (ck : Nat.card K=p)
    (c : K ≤ Subgroup.center G) (odd : Odd p)
    (qp : ∀ z : G ⧸ K, z^p=1) (qc : ∀ a b : G ⧸ K, a*b=b*a)
    (x y : G) (gen : Generates x y)
    (nonzero : ∀ a b : G, Generates a b → a^p=1 → b^p=1 → ⁅a,b⁆ ≠ 1) :
    ∃ a b : G, Generates a b ∧ b^p=1 ∧
      ((a^p=1 ∧ ⁅a,b⁆≠1) ∨ (a^p≠1 ∧ (⁅a,b⁆=1 ∨ ⁅a,b⁆=a^p))) := by
  obtain ⟨a,b,g,hb,_⟩ := normalized_powers K ck c odd qp qc x y gen
  by_cases ha : a^p=1
  · exact ⟨a,b,g,hb,Or.inl ⟨ha,nonzero a b g ha hb⟩⟩
  by_cases hcomm : ⁅a,b⁆=1
  · exact ⟨a,b,g,hb,Or.inr ⟨ha,Or.inl hcomm⟩⟩
  have cmem : ⁅a,b⁆ ∈ K := by
    apply (QuotientGroup.eq_one_iff (N:=K) _).mp
    change QuotientGroup.mk' K ⁅a,b⁆ = 1
    rw [map_commutatorElement,commutatorElement_eq_one_iff_commute]
    exact qc _ _
  have ap : a^p ∈ K := (QuotientGroup.eq_one_iff (N:=K) _).mp
    ((QuotientGroup.mk_pow K a p).trans (qp _))
  obtain ⟨n, hn⟩ := pow_eq_on_prime_subgroup ck cmem ap hcomm
  have hc : ⁅a,b^n⁆=a^p := (comm_zpow_right a b (c cmem) n).trans hn
  have bne : b^n≠1 := by intro e; rw [e,commutatorElement_def] at hc; simp at hc; exact ha hc.symm
  refine ⟨a,b^n,gen_zpow_second g hb n bne,?_,Or.inr ⟨ha,Or.inr hc⟩⟩
  rw [← zpow_natCast, ← zpow_mul, mul_comm n, zpow_mul, zpow_natCast, hb, one_zpow]

end Erdos1160Certificate.Cube

-- Source module Presentations
namespace Erdos1160Certificate.Upper

def HasPresentation (G : Type) [Group G] (d R : ℕ) : Prop :=
  ∃ f : FreeGroup (Fin d) →* G, Function.Surjective f ∧
    ∃ rel : Fin R → FreeGroup (Fin d), Subgroup.normalClosure (Set.range rel)=f.ker

theorem presentation_equiv {G J : Type} [Group G] [Group J] {d R : ℕ}
    (e : G ≃* J) (h : HasPresentation G d R) : HasPresentation J d R := by
  obtain ⟨f,hf,rel,hrel⟩ := h
  refine ⟨e.toMonoidHom.comp f,e.surjective.comp hf,rel,?_⟩
  rw [hrel]
  ext x
  change f x=1 ↔ e (f x)=1
  simp

end Erdos1160Certificate.Upper

-- Source module CentralDefect
namespace Erdos1160Certificate.CentralDefect

/-- Two surjective evaluations of the same generators are isomorphic if their
central defects agree on normal generators of the common quotient relations. -/
theorem same_defects {F A B C : Type*} [Group F] [Group A] [Group B] [Group C]
    (f : F →* A) (g : F →* B) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (u : C →* A) (v : C →* B) (hu : Function.Injective u) (hv : Function.Injective v)
    (cu : ∀ c, u c ∈ Subgroup.center A) (cv : ∀ c, v c ∈ Subgroup.center B)
    (R : Set F) (ka : f.ker ≤ Subgroup.normalClosure R) (kb : g.ker ≤ Subgroup.normalClosure R)
    (agree : ∀ x ∈ R, ∃ c, u c=f x ∧ v c=g x) : Nonempty (A ≃* B) := by
  let diag := (u.prod v).range
  have center : diag ≤ Subgroup.center (A × B) := by
    rintro _ ⟨c,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro ab
    exact Prod.ext (Subgroup.mem_center_iff.mp (cu c) ab.1)
      (Subgroup.mem_center_iff.mp (cv c) ab.2)
  let _ : diag.Normal := ⟨fun n hn x => by
    rw [Subgroup.mem_center_iff.mp (center hn) x, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have le : Subgroup.normalClosure R ≤ diag.comap (f.prod g) := by
    apply Subgroup.normalClosure_le_normal
    intro x hx
    obtain ⟨c,ha,hb⟩ := agree x hx
    exact ⟨c,Prod.ext ha hb⟩
  have eq : f.ker=g.ker := by
    apply le_antisymm
    · intro x hx
      obtain ⟨c,he⟩ := le (ka hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hu ((ha.trans hx).trans (map_one u).symm)
      simpa [hone] using hb.symm
    · intro x hx
      obtain ⟨c,he⟩ := le (kb hx)
      have ha := congrArg Prod.fst he
      have hb := congrArg Prod.snd he
      change u c=f x at ha
      change v c=g x at hb
      have hone : c=1 := hv ((hb.trans hx).trans (map_one v).symm)
      simpa [hone] using ha.symm
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective f hf).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq eq).trans (QuotientGroup.quotientKerEquivOfSurjective g hg))⟩

end Erdos1160Certificate.CentralDefect

-- Source module CentralDefectCount
namespace Erdos1160Certificate.CentralDefect
open OfficialCount

structure Realization (F C : Type) [Group F] [Group C] (R : Set F) where
  grp : FiniteGrp.{0}
  eval : F →* grp
  eval_surj : Function.Surjective eval
  incl : C →* grp
  incl_inj : Function.Injective incl
  central : ∀ c, incl c ∈ Subgroup.center grp
  ker_le : eval.ker ≤ Subgroup.normalClosure R
  defects : R → C
  defect_spec : ∀ w, incl (defects w) = eval w.val

/-- At most |C|^|R| unmarked group types occur in a fixed central
presentation family. This counts isomorphism classes, not chosen generators. -/
theorem central_subset_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R]
    (S : Set IsoClass) (hs : S ⊆ Set.range (fun X : Realization F C R => classOf X.grp)) :
    S.ncard ≤
      (Nat.card C)^(Nat.card R) := by
  classical
  by_cases h : Nonempty (Realization F C R)
  · let decode (v : R → C) := if hv : ∃ X : Realization F C R, X.defects=v then
        classOf hv.choose.grp else classOf h.some.grp
    have sub : Set.range (fun X : Realization F C R => classOf X.grp) ⊆
        decode '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      have hv : ∃ X : Realization F C R, X.defects=A.defects := ⟨A,rfl⟩
      refine ⟨A.defects,Set.mem_univ _,?_⟩
      simp only [decode,dif_pos hv]
      apply Quotient.sound
      apply finiteGrp_iso_of_mulEquiv
      apply Classical.choice
      apply same_defects hv.choose.eval A.eval hv.choose.eval_surj A.eval_surj
        hv.choose.incl A.incl hv.choose.incl_inj A.incl_inj hv.choose.central A.central
        R hv.choose.ker_le A.ker_le
      intro w hw
      let s : R := ⟨w,hw⟩
      exact ⟨A.defects s, (congrArg hv.choose.incl (congrFun hv.choose_spec s).symm).trans (hv.choose.defect_spec s), A.defect_spec s⟩
    have hsize : (decode '' Set.univ).ncard ≤ (Set.univ : Set (R → C)).ncard := Set.ncard_image_le
    exact (Set.ncard_le_ncard (hs.trans sub) (Set.finite_univ.image _)).trans (by simpa only [Set.ncard_univ,Nat.card_fun] using hsize)
  · have hem : Set.range (fun X : Realization F C R => classOf X.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨X,_⟩ => (h ⟨X⟩).elim,fun hx => hx.elim⟩
    rw [hem] at hs
    simp [Set.eq_empty_iff_forall_notMem.mpr (fun _ hx => hs hx)]

theorem central_count (F C : Type) [Group F] [Group C] [Finite C]
    (R : Set F) [Finite R] :
    (Set.range (fun X : Realization F C R => classOf X.grp)).ncard ≤
      (Nat.card C)^(Nat.card R) :=
  central_subset_count F C R _ (fun _ hx => hx)

end Erdos1160Certificate.CentralDefect

-- Source module CentralKernelStep
namespace Erdos1160Certificate.CentralKernel

variable {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]

/-- Every nontrivial normal subgroup of a finite p-group meets its center
nontrivially: use the conjugation action on the normal subgroup. -/
theorem inf_center_ne_bot (hG : IsPGroup p G) (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    M ⊓ Subgroup.center G ≠ ⊥ := by
  have nt := M.nontrivial_iff_ne_bot.mpr hm
  obtain ⟨e, he, ce⟩ := (hG.to_subgroup M).nontrivial_iff_card.mp nt
  have hd : p ∣ Nat.card M := ce ▸ dvd_pow_self _ he.ne'
  let : MulAction G M := MulAction.compHom M (MulAut.conjNormal (H := M))
  have fix1 : (1 : M) ∈ MulAction.fixedPoints G M := by
    intro g
    change (MulAut.conjNormal g : MulAut M) 1 = 1
    exact map_one _
  obtain ⟨x,hx,hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point M hd fix1
  have cent : x.val ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have eq := congrArg Subtype.val (hx g)
    change g*x.val*g⁻¹=x.val at eq
    calc g*x.val = g*x.val*g⁻¹*g := by simp
         _ = x.val*g := congrArg (· * g) eq
  have xm : x.val ∈ M ⊓ Subgroup.center G := ⟨x.property,cent⟩
  intro eq
  rw [eq] at xm
  exact hne (Subtype.ext (Subgroup.mem_bot.mp xm).symm)

/-- The prime-order kernel can be chosen inside any specified nontrivial
normal subgroup (in particular inside a nontrivial Frattini subgroup). -/
theorem inside_normal {a : ℕ} (hg : Nat.card G = p^(a+1))
    (M : Subgroup G) [M.Normal] (hm : M ≠ ⊥) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ M ∧ K ≤ Subgroup.center G ∧
      Nat.card K=p ∧ Nat.card (G ⧸ K)=p^a := by
  let W := M ⊓ Subgroup.center G
  have pg : IsPGroup p G := IsPGroup.of_card hg
  obtain ⟨v, hv, cv⟩ := (pg.to_subgroup W).nontrivial_iff_card.mp
    (W.nontrivial_iff_ne_bot.mpr (inf_center_ne_bot pg M hm))
  obtain ⟨z,hz⟩ := exists_prime_orderOf_dvd_card' (G:=W) p (cv ▸ dvd_pow_self _ hv.ne')
  let K := Subgroup.zpowers z.val
  have hW : K ≤ W := Subgroup.zpowers_le.mpr z.property
  have central : K ≤ Subgroup.center G := le_trans hW inf_le_right
  let kn : K.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have ck : Nat.card K = p := (Nat.card_zpowers z.val).trans
    ((orderOf_injective W.subtype W.subtype_injective z).trans hz)
  refine ⟨K,kn, le_trans hW inf_le_left, central, ck, ?_⟩
  have eq := K.card_eq_card_quotient_mul_card_subgroup
  rw [ck, hg, pow_succ] at eq
  exact Nat.eq_of_mul_eq_mul_right (Fact.out : p.Prime).pos eq.symm

theorem prime_kernel {a : ℕ} (hg : Nat.card G = p^(a+1)) :
    ∃ K : Subgroup G, ∃ _ : K.Normal, K ≤ Subgroup.center G ∧ Nat.card K=p ∧
      Nat.card (G ⧸ K)=p^a := by
  have hnt : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hg]; exact Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt)
  obtain ⟨K, kn, _, hc, ck, cq⟩ := inside_normal hg (⊤ : Subgroup G) top_ne_bot
  exact ⟨K, kn, hc, ck, cq⟩

omit [Finite G] in
/-- In a lift generated by the chosen generator lifts, some defining
relation of the quotient evaluates to a generator of the prime kernel.
F may in particular be the free group on the chosen generators. -/
theorem generating_defect {F : Type*} [Group F] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (ck : Nat.card K = p) (relations : Set F)
    (presentation : Subgroup.normalClosure relations = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ w ∈ relations, ∃ hw : f w ∈ K, Subgroup.zpowers (⟨f w, hw⟩ : K) = ⊤ := by
  have mem (w : F) (hw : w ∈ relations) : f w ∈ K := by
    have h := Subgroup.subset_normalClosure hw
    rw [presentation] at h
    exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mp h
  have nonzero : ∃ w ∈ relations, f w ≠ 1 := by
    by_contra! every
    have le : Subgroup.normalClosure relations ≤ f.ker :=
      Subgroup.normalClosure_le_normal (fun w hw => every w hw)
    have bot : K = ⊥ := by
      apply (Subgroup.eq_bot_iff_forall K).mpr
      intro x hx
      obtain ⟨w,rfl⟩ := surj x
      apply le
      rw [presentation]
      exact (QuotientGroup.eq_one_iff (N:=K) (f w)).mpr hx
    have hp : p=1 := by simpa only [bot, Subgroup.card_bot] using ck.symm
    exact (Fact.out : p.Prime).ne_one hp
  obtain ⟨w, hw, hn⟩ := nonzero
  exact ⟨w, hw, mem w hw, zpowers_eq_top_of_prime_card ck (fun he => hn (congrArg Subtype.val he))⟩

end Erdos1160Certificate.CentralKernel

-- Source module CentralRelatorLift
namespace Erdos1160Certificate.CentralKernel
open scoped commutatorElement

variable {F G : Type*} [Group F] [Group G] {p : ℕ}

/-- If a central generator in the proposed presentation has the prescribed
prime order downstairs, it introduces no excess kernel. -/
theorem reduced_kernel (f : F →* G) (K : Subgroup G) [K.Normal]
    (old : Set F) (pres : Subgroup.normalClosure old = ((QuotientGroup.mk' K).comp f).ker)
    (N : Subgroup F) [N.Normal] (nf : N ≤ f.ker)
    (w : F) (ord : orderOf (f w) = p)
    (hc : QuotientGroup.mk' N w ∈ Subgroup.center (F ⧸ N))
    (hp : (QuotientGroup.mk' N w)^p = 1)
    (hr : ∀ v ∈ old, QuotientGroup.mk' N v ∈ Subgroup.zpowers (QuotientGroup.mk' N w)) :
    N = f.ker := by
  let q := QuotientGroup.mk' N
  let S := Subgroup.zpowers (q w)
  have central : S ≤ Subgroup.center _ := Subgroup.zpowers_le.mpr hc
  let sn : S.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_center_iff.mp (central hn) g, mul_assoc, mul_inv_cancel, mul_one]
    exact hn⟩
  have old_le : Subgroup.normalClosure old ≤ S.comap q :=
    Subgroup.normalClosure_le_normal (fun x h => hr x h)
  apply le_antisymm nf
  intro x hx
  have hf : f x = 1 := hx
  have hol : x ∈ Subgroup.normalClosure old := by
    rw [pres]
    change QuotientGroup.mk (f x) = 1
    simp [hf]
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp (old_le hol)
  let g := QuotientGroup.lift N f nf
  have defl (a : F) : g (q a) = f a := rfl
  have hd : (p : ℤ) ∣ i := by
    rw [← ord]
    apply orderOf_dvd_iff_zpow_eq_one.mpr
    simpa only [map_zpow, defl, hf] using congrArg g hi
  apply (QuotientGroup.eq_one_iff (N := N) x).mp
  change q x = 1
  rw [← hi]
  apply orderOf_dvd_iff_zpow_eq_one.mp
  exact (Int.natCast_dvd_natCast.mpr (orderOf_dvd_of_pow_eq_one hp)).trans hd

variable {d R : ℕ}

/-- Replace a list of R+1 relators by R adjusted relators, d centrality
relators and one order relator, without changing the generating alphabet. -/
def liftRelations (gen : Fin d → F) (rel : Fin (R+1) → F)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ) (p : ℕ) :
    ((Fin R ⊕ Fin d) ⊕ Unit) → F
  | .inl (.inl j) => rel (s.succAbove j) / (rel s)^(ex (s.succAbove j))
  | .inl (.inr i) => ⁅rel s, gen i⁆
  | .inr _ => (rel s)^p

theorem lift_relations_present (f : F →* G) (K : Subgroup G) [K.Normal]
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F) (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker)
    (s : Fin (R+1)) (ex : Fin (R+1) → ℤ)
    (hc : f (rel s) ∈ Subgroup.center G) (ord : orderOf (f (rel s)) = p)
    (ev : ∀ i, f (rel i) = f (rel s)^(ex i)) :
    Subgroup.normalClosure (Set.range (liftRelations gen rel s ex p)) = f.ker := by
  let rr := liftRelations gen rel s ex p
  let N := Subgroup.normalClosure (Set.range rr)
  let q := QuotientGroup.mk' N
  have nf : N ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j,rfl⟩
    change f (rr j) = 1
    rcases j with (j | i) | u
    · change f (_/_) = 1
      rw [map_div, map_zpow, div_eq_one]; exact ev _
    · change f ⁅rel s,gen i⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp hc (f (gen i))).symm
    · change f ((rel s)^p) = 1
      rw [map_pow, ← ord]; exact pow_orderOf_eq_one _
  have kills (i) : q (rr i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self i))
  have cent : q (rel s) ∈ Subgroup.center (F ⧸ N) := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective N y
    let C := Subgroup.centralizer ({q (rel s)} : Set (F ⧸ N))
    have hC : Subgroup.closure (Set.range gen) ≤ C.comap q := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ (rfl : _ = _)
      have h := kills (.inl (.inr i))
      change q ⁅rel s, gen i⁆ = 1 at h
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h
      exact h
    rw [hg] at hC
    exact (Subgroup.mem_centralizer_iff.mp (hC (Subgroup.mem_top a)) _ (Set.mem_singleton _)).symm
  apply reduced_kernel f K (Set.range rel) pres N nf (rel s) ord cent
  · simpa only [rr, liftRelations, map_pow] using kills (.inr ())
  · rintro _ ⟨i,rfl⟩
    by_cases h : i = s
    · subst i; exact Subgroup.mem_zpowers _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      have h := kills (.inl (.inl j))
      change q (rel _ / rel s ^ _) = 1 at h
      rw [map_div, map_zpow, div_eq_one] at h
      exact ⟨_, h.symm⟩

/-- A presentation of the quotient with R+1 relators on d generators
lifts to one with R+1+d relators on these same generators. All defect
exponents and the index of a nonzero defect are obtained internally. -/
theorem central_relator_count [Fact p.Prime] (f : F →* G) (surj : Function.Surjective f)
    (K : Subgroup G) [K.Normal] (central : K ≤ Subgroup.center G) (ck : Nat.card K = p)
    (gen : Fin d → F) (hg : Subgroup.closure (Set.range gen) = ⊤)
    (rel : Fin (R+1) → F)
    (pres : Subgroup.normalClosure (Set.range rel) = ((QuotientGroup.mk' K).comp f).ker) :
    ∃ newRel : Fin (R+1+d) → F, Subgroup.normalClosure (Set.range newRel) = f.ker := by
  classical
  obtain ⟨_, ⟨s,rfl⟩, hs, hz⟩ := generating_defect f surj K ck (Set.range rel) pres
  let z : K := ⟨f (rel s), hs⟩
  have ord : orderOf (f (rel s)) = p := calc
    _ = orderOf z := Subgroup.orderOf_coe z
    _ = Nat.card (Subgroup.zpowers z) := (Nat.card_zpowers z).symm
    _ = p := by rw [show Subgroup.zpowers z = ⊤ from hz, Subgroup.card_top, ck]
  have exp_exists (i : Fin (R+1)) : ∃ e : ℤ, f (rel i) = f (rel s)^e := by
    have rmem := Subgroup.subset_normalClosure (Set.mem_range_self (f:=rel) i)
    rw [pres] at rmem
    have mem : f (rel i) ∈ K := (QuotientGroup.eq_one_iff _).mp rmem
    have belong : (⟨f (rel i), mem⟩ : K) ∈ Subgroup.zpowers z := hz ▸ Subgroup.mem_top _
    obtain ⟨e,he⟩ := Subgroup.mem_zpowers_iff.mp belong
    exact ⟨e,(congrArg Subtype.val he).symm⟩
  choose ex hex using exp_exists
  let e : Fin (R+1+d) ≃ (Fin R ⊕ Fin d) ⊕ Unit := Fintype.equivOfCardEq (by simp; omega)
  refine ⟨liftRelations gen rel s ex p ∘ e, ?_⟩
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact lift_relations_present f K gen hg rel pres s ex (central hs) ord hex

end Erdos1160Certificate.CentralKernel

-- Source module PrimeFibers
namespace Erdos1160Certificate.Upper
open OfficialCount CentralDefect

/-- A fixed quotient type, with surjective maps allowing all identifications
of the quotient and the central prime kernel. -/
def centralFrattiniOver (Q : Type) [Group Q] (p : ℕ) : Set IsoClass :=
  classOf '' {X : FiniteGrp.{0} | ∃ π : X →* Q, Function.Surjective π ∧
    Nat.card π.ker=p ∧ π.ker ≤ Subgroup.center X ∧ π.ker ≤ frattini X}

theorem central_presented_fiber {Q : Type} [Group Q] {p d R : ℕ} (hp : p.Prime)
    (pres : HasPresentation Q d R) :
    (centralFrattiniOver Q p).ncard ≤ p^R := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨f,hf,rel,hrel⟩ := pres
  let C := Multiplicative (ZMod p)
  have hc : Nat.card C=p := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_multiplicative (ZMod p)).trans (ZMod.card _)
  let _ : Finite (Set.range rel) := (Set.finite_range rel).to_subtype
  have hsub : centralFrattiniOver Q p ⊆
      Set.range (fun A : Realization (FreeGroup (Fin d)) C (Set.range rel) => classOf A.grp) := by
    rintro _ ⟨X,⟨π,hπ,hpker,hcen,hfrat⟩,rfl⟩
    obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi π hπ hfrat f hf
    let F := FreeGroup.lift x
    let e : C ≃* π.ker := mulEquivOfPrimeCardEq hc hpker
    have hmem (w : Set.range rel) : F w.val ∈ π.ker := by
      change (π.comp F) w.val = 1
      rw [hcomm]
      change w.val ∈ f.ker
      rw [← hrel]
      exact Subgroup.subset_normalClosure w.property
    let A : Realization (FreeGroup (Fin d)) C (Set.range rel) :=
      { grp := X, eval := F, eval_surj := hx, incl := π.ker.subtype.comp e.toMonoidHom,
        incl_inj := Subtype.val_injective.comp e.injective,
        central := fun c => hcen (e c).property,
        ker_le := by
          rw [hrel,←hcomm]
          intro y hy
          change π (F y)=1
          rw [show F y=1 from hy,map_one]
        defects := fun w => e.symm ⟨_,hmem w⟩
        defect_spec := fun w => congrArg Subtype.val (e.apply_symm_apply ⟨_,hmem w⟩) }
    exact ⟨A,rfl⟩
  apply (central_subset_count (FreeGroup (Fin d)) C (Set.range rel) _ hsub).trans
  rw [hc]
  exact Nat.pow_le_pow_right hp.pos (by simpa using (Finite.card_range_le rel))

end Erdos1160Certificate.Upper

-- Source module CyclicCoordinates
namespace Erdos1160Certificate.CyclicCoordinates

variable {G : Type*} [Group G] {l : ℕ} [NeZero l]
variable (π : G →* Multiplicative (ZMod l)) (x : G)
variable (hx : π x = Multiplicative.ofAdd (1 : ZMod l))

omit [NeZero l] in
include hx in
theorem lift_power_image (i : ℕ) : π (x^i) = Multiplicative.ofAdd (i : ZMod l) := by
  rw [map_pow, hx, ← ofAdd_nsmul, nsmul_one]

def residue (g : G) : Fin l := ⟨(π g).toAdd.val, (π g).toAdd.val_lt⟩

include hx in
theorem image_residue (g : G) : π (x^(residue π g).val) = π g := by
  rw [lift_power_image π x hx]
  exact congrArg Multiplicative.ofAdd (ZMod.natCast_zmod_val (π g).toAdd)

include hx in
theorem residue_normal (h : π.ker) (i : Fin l) :
    residue π ((h : G) * x^i.val) = i := by
  apply Fin.ext
  change (π ((h : G) * x^i.val)).toAdd.val = i.val
  rw [map_mul, show π (h : G) = 1 from h.property, one_mul, lift_power_image π x hx]
  exact ZMod.val_natCast_of_lt i.isLt

def kernelPart (g : G) : π.ker :=
  ⟨g * (x^(residue π g).val)⁻¹, by
    change π (g * (x^(residue π g).val)⁻¹) = 1
    rw [map_mul, map_inv, image_residue π x hx, mul_inv_cancel]⟩

def coordinates : π.ker × Fin l ≃ G where
  toFun a := (a.1 : G) * x^a.2.val
  invFun g := (kernelPart π x hx g, residue π g)
  left_inv := by
    rintro ⟨h,i⟩
    apply Prod.ext
    · apply Subtype.ext
      change (h.val * x^i.val) * (x^(residue π (h.val * x^i.val)).val)⁻¹ = h.val
      rw [residue_normal π x hx]
      simp
    · exact residue_normal π x hx h i
  right_inv := by
    intro g
    change (g * (x^(residue π g).val)⁻¹) * x^(residue π g).val = g
    simp

@[simp] theorem coordinates_apply (h : π.ker) (i : Fin l) :
    coordinates π x hx (h,i) = (h : G) * x^i.val := rfl

/-- Surjectivity supplies the lifted generator required to construct the coordinates. -/
theorem exists_coordinates (hπ : Function.Surjective π) :
    ∃ x : G, ∃ e : π.ker × Fin l ≃ G, π x = Multiplicative.ofAdd (1 : ZMod l) ∧
        ∀ h i, e (h,i) = (h : G) * x^i.val := by
  obtain ⟨x,hx⟩ := hπ (Multiplicative.ofAdd 1)
  exact ⟨x, coordinates π x hx, hx, coordinates_apply π x hx⟩

end Erdos1160Certificate.CyclicCoordinates

-- Source module CyclicLift
namespace Erdos1160Certificate.CyclicLift

variable {H G : Type*} [Group H] [Group G]
variable (e : H →* G) (x : G) (act : H ≃* H)
variable (commute : ∀ h, x * e h = e (act h) * x)

include commute

theorem commute_pow (i : ℕ) (k : H) :
    x^i * e k = e (act^[i] k) * x^i := by
  induction i generalizing k with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, mul_assoc, commute, ← mul_assoc, ih, mul_assoc, Function.iterate_succ_apply]

/-- The carry when adding two quotient indices is determined by the power of the lift.
This formula needs neither a split extension nor commutativity of H. -/
theorem normal_product (l : ℕ) (z : H) (power : x^l = e z)
    (h k : H) (i j : ℕ) :
    (e h * x^i) * (e k * x^j) =
      e (h * act^[i] k * z^((i+j)/l)) * x^((i+j)%l) := by
  have carry : x^(i+j) = (e z)^((i+j)/l) * x^((i+j)%l) := by
    rw [← power, ← pow_mul, ←pow_add]
    exact congrArg (fun k : ℕ => x^k) (by simpa [Nat.add_comm] using (Nat.mod_add_div (i+j) l).symm : i+j=l*((i+j)/l)+(i+j)%l)
  calc
    _ = e h * (x^i * e k) * x^j := by simp only [mul_assoc]
    _ = e (h * act^[i] k) * x^(i+j) := by
      rw [commute_pow e x act commute, e.map_mul, pow_add]
      simp only [mul_assoc]
    _ = _ := by simp only [carry,e.map_mul,e.map_pow,mul_assoc]

/-- Once the coset normal forms are bijective, equal action and carry data
determine the group up to multiplicative equivalence. -/
def same_data_equiv {G' : Type*} [Group G'] {l : ℕ} (hl : 0<l)
    (z : H) (power : x^l=e z) (enc : H × Fin l ≃ G)
    (hen : ∀ h i, enc (h,i) = e h*x^i.val)
    (e' : H →* G') (y : G') (comm' : ∀ h, y*e' h=e' (act h)*y) (power' : y^l=e' z)
    (enc' : H × Fin l ≃ G') (hen' : ∀ h i, enc' (h,i) = e' h*y^i.val) : G ≃* G' where
  toEquiv := enc.symm.trans enc'
  map_mul' := by
    intro g₁ g₂
    obtain ⟨⟨h,i⟩,rfl⟩ := enc.surjective g₁
    obtain ⟨⟨k,j⟩,rfl⟩ := enc.surjective g₂
    let c := h * act^[i.val] k * z^((i.val+j.val)/l)
    let s : Fin l := ⟨(i.val+j.val)%l,Nat.mod_lt _ hl⟩
    have prod1 : enc (h,i)*enc (k,j)=enc (c,s) := by
      simpa only [hen,c,s] using normal_product e x act commute l z power h k i.val j.val
    have prod2 : enc' (h,i)*enc' (k,j)=enc' (c,s) := by
      simpa only [hen',c,s] using normal_product e' y act comm' l z power' h k i.val j.val
    change enc' (enc.symm (enc (h,i)*enc (k,j))) = enc' (enc.symm (enc (h,i))) * enc' (enc.symm (enc (k,j)))
    simpa only [prod1,Equiv.symm_apply_apply] using prod2.symm

end Erdos1160Certificate.CyclicLift

-- Source module LiftTwist
namespace Erdos1160Certificate.CyclicLift

variable {H G G' : Type*} [Group H] [Group G] [Group G']

/-- The fixed part of the center under a prescribed lift action. -/
def fixedCenter (act : H ≃* H) : Subgroup H where
  carrier := {c | c ∈ Subgroup.center H ∧ act c = c}
  one_mem' := ⟨(Subgroup.center H).one_mem, act.map_one⟩
  mul_mem' := fun ha hb => ⟨(Subgroup.center H).mul_mem ha.1 hb.1,
    by rw [act.map_mul, ha.2, hb.2]⟩
  inv_mem' := fun ha => ⟨(Subgroup.center H).inv_mem ha.1,
    by rw [act.map_inv, ha.2]⟩

/-- The power in the kernel is fixed by the lift action and induces its
iterated conjugation, independently of which ambient group realizes it. -/
theorem power_properties (e : H →* G) (inj : Function.Injective e)
    (x : G) (act : H ≃* H) (action : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (power : x^l = e z) :
    act z = z ∧ ∀ h, z * h = act^[l] h * z := by
  constructor
  · apply inj
    apply mul_right_cancel (b := x)
    calc
      e (act z) * x = x * e z := (action z).symm
      _ = e z * x := by rw [← power]; exact (Commute.refl x).pow_right l
  · intro h
    apply inj
    simpa only [map_mul, ← power] using commute_pow e x act action l h

/-- Carry terms for the same action differ by a fixed central element, even
when measured in different extensions with a common identified kernel H. -/
theorem power_ratio_fixedCenter (e : H →* G) (ei : Function.Injective e)
    (e' : H →* G') (ei' : Function.Injective e')
    (x : G) (y : G') (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x) (ay : ∀ h, y * e' h = e' (act h) * y)
    (l : ℕ) (z z' : H) (px : x^l = e z) (py : y^l = e' z') :
    z⁻¹ * z' ∈ fixedCenter act := by
  obtain ⟨hz, inner⟩ := power_properties e ei x act ax l z px
  obtain ⟨hz', inner'⟩ := power_properties e' ei' y act ay l z' py
  refine ⟨Subgroup.mem_center_iff.mpr ?_, by rw [map_mul, map_inv, hz, hz']⟩
  intro h
  have hmove : z * h * z⁻¹ = act^[l] h := by rw [inner]; simp
  calc
    h * (z⁻¹ * z') = z⁻¹ * (z * h * z⁻¹) * z' := by simp [mul_assoc]
    _ = z⁻¹ * (act^[l] h * z') := by rw [hmove, mul_assoc]
    _ = (z⁻¹ * z') * h := by rw [← inner']; simp only [mul_assoc]

/-- Twisting a lift by a fixed central kernel element preserves its action
and multiplies its carry by the l-th power of that element. -/
theorem twist_preserves_action_power (e : H →* G) (x : G) (act : H ≃* H)
    (ax : ∀ h, x * e h = e (act h) * x)
    (l : ℕ) (z : H) (px : x^l = e z) (c : H) (hc : c ∈ fixedCenter act) :
    (∀ h, (e c * x) * e h = e (act h) * (e c * x)) ∧
    (e c * x)^l = e (c^l * z) := by
  have central : ∀ h, h*c=c*h := Subgroup.mem_center_iff.mp hc.1
  have fixed : act c = c := hc.2
  have commute : Commute (e c) x := by
    change e c * x = x * e c
    simpa only [fixed] using (ax c).symm
  constructor
  · intro h
    calc
      (e c * x) * e h = e c * (e (act h) * x) := by rw [mul_assoc, ax]
      _ = e (c * act h) * x := by rw [map_mul, mul_assoc]
      _ = e (act h) * (e c * x) := by rw [← central, map_mul, mul_assoc]
  · rw [commute.mul_pow, px, map_mul, map_pow]

end Erdos1160Certificate.CyclicLift

-- Source module PowerChoices
namespace Erdos1160Certificate.Upper

/-- For a finite abelian group C, possible power corrections modulo pth powers
are bounded by the p-part of any nonzero multiple of |C|. -/
theorem power_classes_le {C : Type*} [CommGroup C] [Finite C]
    (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) (hCn : Nat.card C ∣ n) :
    Nat.card (C ⧸ (powMonoidHom (α := C) p).range) ≤ p^(n.factorization p) := by
  let N := (powMonoidHom (α := C) p).range
  have hall : IsPGroup p (C ⧸ N) := by
    apply isPGroup_iff_pow_pow_eq_one.mpr
    intro z
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective z
    refine ⟨1, ?_⟩
    rw [pow_one]
    change ((QuotientGroup.mk' N) x)^p = 1
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := hall.exists_card_eq
  have hd : p^a ∣ n := ha ▸ N.card_quotient_dvd_card.trans hCn
  change Nat.card (C ⧸ N) ≤ _
  rw [ha]
  exact Nat.pow_le_pow_right hp.pos ((hp.pow_dvd_iff_le_factorization hn).mp hd)

end Erdos1160Certificate.Upper

-- Source module CarryClassification
namespace Erdos1160Certificate.Upper
open CyclicLift CyclicCoordinates
variable {H : Type} [Group H] {l : ℕ} [NeZero l]

/-- A cyclic extension, with its kernel identified with H and its lift
normalized to act by the specified automorphism. -/
structure Marked (H : Type) [Group H] (l : ℕ) (α : H ≃* H) where
  grp : FiniteGrp.{0}
  proj : grp →* Multiplicative (ZMod l)
  ident : H ≃* proj.ker
  lift : grp
  generator : proj lift = Multiplicative.ofAdd 1
  action : ∀ h, lift * (ident h : grp) = (ident (α h) : grp) * lift
  carry : H
  power : lift^l = (ident carry : grp)

namespace Marked
variable {α : H ≃* H} (A B : Marked H l α)

def incl : H →* A.grp := A.proj.ker.subtype.comp A.ident.toMonoidHom

omit [NeZero l] in
theorem incl_injective : Function.Injective A.incl := Subtype.val_injective.comp A.ident.injective

def coords : H × Fin l ≃ A.grp :=
  (A.ident.toEquiv.prodCongr (Equiv.refl _)).trans (coordinates A.proj A.lift A.generator)

theorem coords_apply (h : H) (i : Fin l) : A.coords (h,i) = A.incl h * A.lift^i.val := rfl

def equivOfCarry (h : A.carry=B.carry) : A.grp ≃* B.grp :=
  same_data_equiv A.incl A.lift α A.action (NeZero.pos l) A.carry A.power A.coords A.coords_apply
    B.incl B.lift B.action (h.symm ▸ B.power) B.coords B.coords_apply

def twist (c : fixedCenter α) : Marked H l α where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl c * A.lift
  generator := by rw [map_mul]; change A.proj (A.ident c).val * _ = _; rw [(A.ident c).property,one_mul,A.generator]
  action := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).1
  carry := (c.val)^l * A.carry
  power := (twist_preserves_action_power A.incl A.lift α A.action l A.carry A.power c c.property).2

def ratio (R : Marked H l α) : fixedCenter α :=
  ⟨R.carry⁻¹*A.carry,power_ratio_fixedCenter R.incl R.incl_injective A.incl A.incl_injective
    R.lift A.lift α R.action A.action l R.carry A.carry R.power A.power⟩

instance fixedCenterComm (α : H ≃* H) : CommGroup (fixedCenter α) where
  __ := (inferInstance : Group (fixedCenter α))
  mul_comm x y := Subtype.ext (Subgroup.mem_center_iff.mp y.property.1 x.val)

abbrev CarryQuot (l : ℕ) (α : H ≃* H) := fixedCenter α ⧸ (powMonoidHom (α := fixedCenter α) l).range

def tag (R : Marked H l α) : CarryQuot l α := QuotientGroup.mk (A.ratio R)

theorem equiv_of_tag (R : Marked H l α) (h : A.tag R = B.tag R) : Nonempty (A.grp ≃* B.grp) := by
  have hmem : (A.ratio R)⁻¹ * (B.ratio R) ∈ (powMonoidHom (α := fixedCenter α) l).range :=
    by simpa only [div_eq_mul_inv,mul_comm] using QuotientGroup.eq_iff_div_mem.mp h.symm
  obtain ⟨c,hc⟩ := hmem
  have hv := congrArg Subtype.val hc
  change (c.val)^l = (R.carry⁻¹*A.carry)⁻¹*(R.carry⁻¹*B.carry) at hv
  have hz : (A.twist c).carry = B.carry := by
    change c.val^l * A.carry = _
    rw [(Subgroup.mem_center_iff.mp (Subgroup.pow_mem _ c.property.1 l) A.carry).symm,hv]
    group
  exact ⟨(A.twist c).equivOfCarry B hz⟩

/-- Bound the number of actual isomorphism classes admitting the fixed
action, allowing the ambient groups and chosen lifts to vary. -/
theorem fixed_action_count [Finite H] (hp : l.Prime) :
    (Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp)).ncard ≤
      l ^ (Nat.card H).factorization l := by
  classical
  by_cases ne : Nonempty (Marked H l α)
  · let R := ne.some
    let dec : CarryQuot l α → OfficialCount.IsoClass := fun t =>
      if hw : ∃ A : Marked H l α, A.tag R=t then OfficialCount.classOf hw.choose.grp
      else OfficialCount.classOf R.grp
    have sub : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) ⊆
        dec '' Set.univ := by
      rintro _ ⟨A,rfl⟩
      refine ⟨A.tag R,Set.mem_univ _,?_⟩
      have h : ∃ T : Marked H l α, T.tag R=A.tag R := ⟨A,rfl⟩
      simp only [dec,dif_pos h]
      apply Quotient.sound
      exact OfficialCount.finiteGrp_iso_of_mulEquiv
        ((h.choose).equiv_of_tag A R h.choose_spec).some
    have hu : (dec '' Set.univ).ncard ≤ (Set.univ : Set (CarryQuot l α)).ncard :=
      Set.ncard_image_le
    have bound := power_classes_le (C:=fixedCenter α) l (Nat.card H) hp
      Nat.card_pos.ne' (fixedCenter α).card_subgroup_dvd_card
    exact (Set.ncard_le_ncard sub ((Set.finite_univ).image dec)).trans
      (hu.trans (by simpa only [Set.ncard_univ] using bound))
  · have emp : Set.range (fun A : Marked H l α => OfficialCount.classOf A.grp) = ∅ := by
      ext x
      exact ⟨fun ⟨A,_⟩ => (ne ⟨A⟩).elim,fun h => h.elim⟩
    simp [emp]

end Marked
end Erdos1160Certificate.Upper

-- Source module LiftAction
namespace Erdos1160Certificate.LiftAction

variable {G : Type*} [Group G]

def inner (K : Type*) [Group K] : Subgroup (MulAut K) := (MulAut.conj : K →* MulAut K).range

instance inner_normal (K : Type*) [Group K] : (inner K).Normal where
  conj_mem a ha b := by
    obtain ⟨k, rfl⟩ := ha
    refine ⟨b k, ?_⟩
    ext y
    change (b k) * y * (b k)⁻¹ = b (k * (b.symm y) * k⁻¹)
    simp

variable (H : Subgroup G) [H.Normal]

def action (x : G) : MulAut H := MulAut.conjNormal x

theorem commute (x : G) (h : H) : x * h.val = ((action H x h : H) : G) * x := by
  simp [action, MulAut.conjNormal_apply, mul_assoc]

theorem action_pow_inner (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x ^ l = MulAut.conj (⟨x^l,hx⟩ : H) := by
  change MulAut.conjNormal x ^ l = _
  rw [← map_pow]
  exact MulAut.conjNormal_val (H := H) (h := ⟨x^l,hx⟩)

theorem lift_power_fixed (x : G) (l : ℕ) (hx : x^l ∈ H) :
    action H x (⟨x^l,hx⟩ : H) = ⟨x^l,hx⟩ := by
  apply Subtype.ext
  change x*x^l*x⁻¹=x^l
  rw [← pow_succ', pow_succ, mul_inv_cancel_right]

theorem mem_of_coset_pow (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l=1) : x^l ∈ H :=
  (QuotientGroup.eq_one_iff _).mp ((QuotientGroup.mk_pow H x l).trans hl)

/-- The conjugation map restricted to the kernel factors through the quotient
after projecting to the outer automorphisms. -/
def outerAction : G ⧸ H →* (MulAut H ⧸ inner H) :=
  QuotientGroup.lift H ((QuotientGroup.mk' (inner H)).comp MulAut.conjNormal) (by
    intro x hx
    change ((action H x : MulAut H) : MulAut H ⧸ inner H) = 1
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨⟨x,hx⟩, MulAut.conjNormal_val.symm⟩)

@[simp] theorem outerAction_mk (x : G) :
    outerAction H (x : G ⧸ H) = (action H x : MulAut H ⧸ inner H) := rfl

theorem outer_order_dvd (x : G) (l : ℕ) (hl : (x : G ⧸ H)^l = 1) :
    orderOf ((action H x : MulAut H) : MulAut H ⧸ inner H) ∣ l := by
  apply orderOf_dvd_of_pow_eq_one
  rw [← outerAction_mk, ← map_pow, hl, map_one]

/-- Choosing an actual automorphism representative of the same outer action
can always be realized by changing the lift inside its original coset. -/
theorem adjust_lift (x : G) (alpha : MulAut H)
    (ho : (alpha : MulAut H ⧸ inner H) = (action H x : MulAut H ⧸ inner H)) :
    ∃ y : G, (y : G ⧸ H) = (x : G ⧸ H) ∧ action H y = alpha := by
  obtain ⟨h, hinner⟩ := (QuotientGroup.eq_iff_div_mem.mp ho : alpha / action H x ∈ inner H)
  refine ⟨(h:G)*x, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr h.property, one_mul]
  · change MulAut.conjNormal ((h:G)*x) = alpha
    rw [map_mul, MulAut.conjNormal_val, hinner]
    exact div_mul_cancel _ _

end Erdos1160Certificate.LiftAction

-- Source module MarkedNormalize
namespace Erdos1160Certificate.Upper.Marked
open Erdos1160Certificate.CyclicCoordinates
open Erdos1160Certificate.LiftAction

variable {H : Type} [Group H] {l : ℕ} [NeZero l] {α β : MulAut H}

/-- Change the kernel identification from h ↦ e(h) to h ↦ e(t⁻¹h).
The lift is unchanged and the marked action is conjugated by t. -/
def reidentify (A : Marked H l α) (t : MulAut H) : Marked H l (t * α * t⁻¹) where
  grp := A.grp
  proj := A.proj
  ident := t.symm.trans A.ident
  lift := A.lift
  generator := A.generator
  action h := by
    change A.lift * (A.ident (t.symm h) : A.grp) =
      (A.ident (t.symm (t (α (t.symm h)))) : A.grp) * A.lift
    simpa only [MulEquiv.symm_apply_apply] using A.action (t.symm h)
  carry := t A.carry
  power := by
    change A.lift^l = (A.ident (t.symm (t A.carry)) : A.grp)
    simpa only [MulEquiv.symm_apply_apply] using A.power

omit [NeZero l] in
theorem shifted_generator (A : Marked H l α) (h : H) :
    A.proj (A.incl h * A.lift) = Multiplicative.ofAdd 1 := by
  rw [map_mul]
  change A.proj (A.ident h).val * _ = _
  rw [(A.ident h).property, one_mul, A.generator]

def shiftedPower (A : Marked H l α) (h : H) : A.proj.ker :=
  ⟨(A.incl h * A.lift)^l, by
    change A.proj ((A.incl h * A.lift)^l) = 1
    rw [lift_power_image _ _ (shifted_generator A h)]
    simp⟩

/-- Left-translate the lift by an arbitrary kernel element; the projection
still gives the quotient generator, so its l-th power lies in the kernel. -/
def shift (A : Marked H l α) (h : H) : Marked H l (MulAut.conj h * α) where
  grp := A.grp
  proj := A.proj
  ident := A.ident
  lift := A.incl h * A.lift
  generator := shifted_generator A h
  action k := by
    change (A.incl h * A.lift) * A.incl k = A.incl (h * α k * h⁻¹) * (A.incl h * A.lift)
    have ha : A.lift * A.incl k = A.incl (α k) * A.lift := A.action k
    rw [mul_assoc, ha]
    simp [map_mul, mul_assoc]
  carry := A.ident.symm (shiftedPower A h)
  power := by
    rw [MulEquiv.apply_symm_apply]
    rfl

omit [NeZero l] in
/-- Conjugate quotient classes can be brought to the same action by first
changing the identification of H and then changing the lift. -/
theorem normalize_outer (A : Marked H l α)
    (hc : IsConj (α : MulAut H ⧸ inner H) (β : MulAut H ⧸ inner H)) :
    ∃ B : Marked H l β, B.grp = A.grp := by
  obtain ⟨u, hu⟩ := isConj_iff.mp hc
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective u
  let γ := t * α * t⁻¹
  have hγ : (γ : MulAut H ⧸ inner H) = β := by
    change QuotientGroup.mk (t*α*t⁻¹) = QuotientGroup.mk β
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hu
  have eqin : β / γ ∈ inner H := QuotientGroup.eq_iff_div_mem.mp hγ.symm
  obtain ⟨h, eqh⟩ := eqin
  have eq : MulAut.conj h * γ = β := by rw [eqh, div_mul_cancel]
  subst β
  exact ⟨(A.reidentify t).shift h, rfl⟩

end Erdos1160Certificate.Upper.Marked

-- Source module MarkedFromQuotient
namespace Erdos1160Certificate.Upper

variable {H : Type} [Group H] {p : ℕ} [NeZero p] (G : FiniteGrp.{0})
    (π : G →* Multiplicative (ZMod p)) (ident : H ≃* π.ker)
    (x : G) (hx : π x = Multiplicative.ofAdd 1)

/-- Conjugation by the lift, expressed in the coordinates of the chosen kernel group. -/
def liftedAut : MulAut H := MulAut.congr ident.symm (LiftAction.action π.ker x)

omit [NeZero p] in
include hx in
theorem liftPowerInKernel : x ^ p ∈ π.ker := by
  change π (x ^ p) = 1
  rw [CyclicCoordinates.lift_power_image π x hx, ZMod.natCast_self]
  rfl

def markLift : Marked H p (liftedAut G π ident x) where
  grp := G
  proj := π
  ident := ident
  lift := x
  generator := hx
  action := by
    intro h
    have hc := LiftAction.commute π.ker x (ident h)
    simpa [liftedAut, MulAut.congr] using hc
  carry := ident.symm ⟨x^p, liftPowerInKernel G π x hx⟩
  power := by rw [MulEquiv.apply_symm_apply]

omit [NeZero p] in
include hx in
theorem lifted_outer_pow :
    ((liftedAut G π ident x : MulAut H) : MulAut H ⧸ LiftAction.inner H)^p = 1 := by
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  let z : π.ker := ⟨x^p,liftPowerInKernel G π x hx⟩
  refine ⟨ident.symm z, ?_⟩
  unfold liftedAut
  rw [← map_pow, LiftAction.action_pow_inner π.ker x p z.property]
  ext h
  simp [MulAut.congr, MulAut.conj_apply, z]

omit [NeZero p] in
include ident in
theorem exists_marked (surj : Function.Surjective π) :
    ∃ α : MulAut H, ∃ A : Marked H p α, A.grp = G ∧
      ((α : MulAut H ⧸ LiftAction.inner H)^p = 1) := by
  obtain ⟨y,hy⟩ := surj (Multiplicative.ofAdd 1)
  exact ⟨liftedAut G π ident y, markLift G π ident y hy, rfl,
    lifted_outer_pow G π ident y hy⟩

end Erdos1160Certificate.Upper

-- Source module OuterChoices
namespace Erdos1160Certificate.OuterChoices

open scoped Pointwise
open Subgroup

variable {K : Type*} [Group K] [Finite K] {p : ℕ} [Fact p.Prime]

/-- Every class of p-torsion elements meets a single, arbitrarily chosen Sylow subgroup. -/
theorem class_has_rep (P : Sylow p K) {x : K} (hx : x ^ p = 1) :
    ∃ y ∈ (P : Set K), ConjClasses.mk y = ConjClasses.mk x := by
  have hpc : IsPGroup p (zpowers x) := IsPGroup.of_card_dvd_pow (n:=1) (by
    simpa only [Nat.card_zpowers, pow_one] using orderOf_dvd_of_pow_eq_one hx)
  obtain ⟨Q,hQ⟩ := hpc.exists_le_sylow
  obtain ⟨a,ha⟩ := MulAction.exists_smul_eq K Q P
  refine ⟨MulAut.conj a x, ?_, ConjClasses.mk_eq_mk_iff_isConj.mpr ?_⟩
  · rw [← ha, Sylow.coe_smul]
    exact ⟨x,hQ (mem_zpowers x),rfl⟩
  · exact (isConj_iff.mpr ⟨a,rfl⟩).symm

/-- The number of types of outer actions of order dividing p is bounded
by the p-part of the group order. Here K may in particular be Out(H). -/
theorem class_count (K : Type*) [Group K] [Finite K] (p : ℕ) [Fact p.Prime] :
    (ConjClasses.mk '' {x : K | x^p=1}).ncard ≤ p^(Nat.card K).factorization p := by
  classical
  let P : Sylow p K := default
  have hsub : ConjClasses.mk '' {x : K | x ^ p = 1} ⊆ ConjClasses.mk '' (P : Set K) := by
    rintro c ⟨x,hx,rfl⟩
    exact class_has_rep P hx
  calc
    _ ≤ (ConjClasses.mk '' (P : Set K)).ncard :=
      Set.ncard_le_ncard hsub ((Set.toFinite (P : Set K)).image _)
    _ ≤ (P : Set K).ncard := Set.ncard_image_le
    _ = Nat.card P := Nat.card_coe_set_eq _ |>.symm
    _ = _ := P.card_eq_multiplicity

end Erdos1160Certificate.OuterChoices

-- Source module ExtensionUpper
namespace Erdos1160Certificate.Upper
open OfficialCount LiftAction

/-- Isomorphism classes of finite groups with the specified kernel type and cyclic quotient. -/
def extensionsOf (H : Type) [Group H] (p : ℕ) : Set IsoClass :=
  classOf '' { X : FiniteGrp.{0} | ∃ π : X →* Multiplicative (ZMod p),
    Function.Surjective π ∧ Nonempty (H ≃* π.ker) }

/-- A prime cyclic extension costs at most the p-part of Out(H) times
the p-part of H. The count is over actual FiniteGrp isomorphism classes. -/
theorem cyclic_extension_upper (H : Type) [Group H] [Finite H] (p : ℕ) (hp : p.Prime) :
    (extensionsOf H p).ncard ≤
      p ^ (Nat.card (MulAut H ⧸ inner H)).factorization p *
      p ^ (Nat.card H).factorization p := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero p := ⟨hp.ne_zero⟩
  let Out := MulAut H ⧸ inner H
  let S : Sylow p Out := default
  let rep (s : S) : MulAut H := (QuotientGroup.mk_surjective (s.val : Out)).choose
  have rep_spec (s : S) : (rep s : Out)=s.val := (QuotientGroup.mk_surjective (s.val : Out)).choose_spec
  let bucket (s : S) := Set.range (fun A : Marked H p (rep s) => classOf A.grp)
  have cover : extensionsOf H p ⊆ ⋃ s : S, bucket s := by
    rintro _ ⟨X,⟨π,hπ,⟨e⟩⟩,rfl⟩
    obtain ⟨α,A,hA,ha⟩ := exists_marked X π e hπ
    obtain ⟨y,hy,he⟩ := OuterChoices.class_has_rep S ha
    let s : S := ⟨y,hy⟩
    have hcon : IsConj (α : Out) ((rep s : MulAut H) : Out) := by
      rw [rep_spec]
      exact ConjClasses.mk_eq_mk_iff_isConj.mp he.symm
    obtain ⟨B,hB⟩ := A.normalize_outer hcon
    exact Set.mem_iUnion.mpr ⟨s,B,congrArg classOf (hB.trans hA)⟩
  have fin (s : S) : (bucket s).Finite := by
    apply (finite_groups_of_order (Nat.card H*p)).subset
    rintro _ ⟨A,rfl⟩
    refine ⟨A.grp,?_,rfl⟩
    simpa [Nat.card_prod] using (Nat.card_congr A.coords).symm
  let _ := Fintype.ofFinite S
  calc
    _ ≤ (⋃ s : S, bucket s).ncard := Set.ncard_le_ncard cover (Set.finite_iUnion fin)
    _ ≤ ∑ s : S, (bucket s).ncard := Set.ncard_iUnion_le_of_fintype bucket
    _ ≤ ∑ _s : S, p^(Nat.card H).factorization p :=
      Finset.sum_le_sum fun s _ => Marked.fixed_action_count (H:=H) (α:=rep s) hp
    _ = _ := by simp [← Nat.card_eq_fintype_card, S.card_eq_multiplicity, Out]

end Erdos1160Certificate.Upper

-- Source module SolvableRepresentatives
namespace Erdos1160Certificate.Upper
open OfficialCount

/-- The exact set counted on the left of the odd-order comparison. -/
def solvableClasses (h : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} | Nat.card G = h ∧ Group.IsSolvable G}

theorem finite_solvableClasses (h : ℕ) : (solvableClasses h).Finite := by
  apply (finite_groups_of_order h).subset
  rintro q ⟨G,⟨hc,_⟩,rfl⟩
  exact ⟨G,hc,rfl⟩

instance instFiniteSolvableClasses (h : ℕ) : Finite (solvableClasses h) :=
  (finite_solvableClasses h).to_subtype

/-- One actual finite group for each solvable isomorphism class of order h. -/
noncomputable def solvableRep {h : ℕ} (q : solvableClasses h) : FiniteGrp.{0} :=
  q.property.choose

theorem solvableRep_spec {h : ℕ} (q : solvableClasses h) :
    (Nat.card (solvableRep q) = h ∧ Group.IsSolvable (solvableRep q)) ∧
      classOf (solvableRep q) = q.val := q.property.choose_spec

theorem class_eq_iff {J L : FiniteGrp.{0}} :
    classOf J = classOf L ↔ Nonempty (J ≃* L) := by
  constructor
  · intro h
    obtain ⟨e⟩ := (Quotient.exact h : Nonempty (J ≅ L))
    exact mulEquiv_of_finiteGrp_iso e
  · rintro ⟨e⟩
    exact Quotient.sound (finiteGrp_iso_of_mulEquiv e)

theorem replace_kernel {P : Type} [Group P] (X J : FiniteGrp.{0}) (π : X →* P) :
    classOf J = classOf (FiniteGrp.of π.ker) ↔ Nonempty (J ≃* π.ker) :=
  class_eq_iff (J:=J) (L:=FiniteGrp.of π.ker)

theorem extensionsOf_congr {J L : FiniteGrp.{0}} (h : classOf J = classOf L) (p : ℕ) :
    extensionsOf J p = extensionsOf L p := by
  obtain ⟨e⟩ := class_eq_iff.mp h
  ext q
  constructor
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.symm.trans g⟩⟩,rfl⟩
  · rintro ⟨X, ⟨π, hp, ⟨g⟩⟩, rfl⟩
    exact ⟨X,⟨π,hp,⟨e.trans g⟩⟩,rfl⟩

theorem kernel_card_mul {p : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π) :
    Nat.card π.ker * p = Nat.card X := by
  have e : π.range ≃ Multiplicative (ZMod p) := Equiv.ofBijective (fun z => z.val)
    ⟨Subtype.val_injective, fun y => ⟨⟨y, hsurj y⟩, rfl⟩⟩
  have he : Nat.card π.range = p :=
    (Nat.card_congr e).trans (Nat.card_zmod p)
  simpa only [Subgroup.index_ker, he] using π.ker.card_mul_index

/-- Sends a group with a prime cyclic quotient to the correct finite union
bucket, without fixing an enumeration or presentation of the kernel. -/
theorem mem_extension_union {p h : ℕ} (X : FiniteGrp.{0})
    (π : X →* Multiplicative (ZMod p)) (hsurj : Function.Surjective π)
    (hcard : Nat.card π.ker = h) (hsol : Group.IsSolvable π.ker) :
    classOf X ∈ ⋃ q : solvableClasses h, extensionsOf (solvableRep q) p := by
  let Y := FiniteGrp.of π.ker
  let q : solvableClasses h := ⟨classOf Y, Y, ⟨hcard,hsol⟩, rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨q, X, ⟨π, hsurj, ?_⟩, rfl⟩
  exact (replace_kernel X (solvableRep q) π).mp (solvableRep_spec q).2

end Erdos1160Certificate.Upper

-- Source module RankCountStep
namespace Erdos1160Certificate.Upper
open OfficialCount

def rankClasses (p a d : ℕ) : Set IsoClass :=
  classOf '' {G : FiniteGrp.{0} |
    Nat.card G=p^a ∧ Nat.card (G ⧸ frattini G)=p^d}

theorem rankClasses_finite (p a d : ℕ) : (rankClasses p a d).Finite := by
  apply (finite_groups_of_order (p^a)).subset
  rintro _ ⟨X,⟨hc,_⟩,rfl⟩
  exact ⟨X,hc,rfl⟩

noncomputable def rankRep {p a d : ℕ} (c : rankClasses p a d) : FiniteGrp.{0} :=
  c.property.choose

theorem rankRep_spec {p a d : ℕ} (c : rankClasses p a d) :
    (Nat.card (rankRep c)=p^a ∧ Nat.card (rankRep c ⧸ frattini (rankRep c))=p^d) ∧
      classOf (rankRep c)=c.val := c.property.choose_spec

theorem centralFrattiniOver_finite (Q : FiniteGrp.{0}) (p : ℕ) :
    (centralFrattiniOver Q p).Finite := by
  apply (finite_groups_of_order (Nat.card Q*p)).subset
  rintro _ ⟨X,⟨π,hπ,hk,_,_⟩,rfl⟩
  have eq := π.ker.card_eq_card_quotient_mul_card_subgroup
  have hq := Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ).toEquiv
  exact ⟨X, (show Nat.card X = Nat.card Q * p from by rw [eq,hq,hk]), rfl⟩

theorem nontrivial_frattini_of_rank_lt {p a d : ℕ} (hp : p.Prime) (hd : d < a)
    (X : FiniteGrp.{0}) (hc : Nat.card X = p^a) (hq : Nat.card (X ⧸ frattini X) = p^d) :
    frattini X ≠ ⊥ := by
  intro h
  have e := (QuotientGroup.quotientMulEquivOfEq h).trans (QuotientGroup.quotientBot (G:=X))
  have eq := Nat.card_congr e.toEquiv
  rw [hc,hq] at eq
  exact hd.ne (Nat.pow_right_injective hp.two_le eq)

theorem rank_classes_cover {p a d : ℕ} (hp : p.Prime) (hd : d < a+1) :
    rankClasses p (a+1) d ⊆
      ⋃ q : rankClasses p a d, centralFrattiniOver (rankRep q) p := by
  let _ : Fact p.Prime := ⟨hp⟩
  rintro _ ⟨X,⟨hX,hF⟩,rfl⟩
  have hn := nontrivial_frattini_of_rank_lt hp hd X hX hF
  obtain ⟨K,hkn,hKF,hKC,ck,cq⟩ := CentralKernel.inside_normal hX (frattini X) hn
  let _ : K.Normal := hkn
  let Y := FiniteGrp.of (X ⧸ K)
  have hy : Nat.card (Y ⧸ frattini Y) = p^d :=
    (Nat.card_congr (RankLift.frattini_quotient_congr K hKF).toEquiv).trans hF
  let q : rankClasses p a d := ⟨classOf Y,Y,⟨cq,hy⟩,rfl⟩
  obtain ⟨e⟩ := class_eq_iff.mp ((rankRep_spec q).2 : classOf (rankRep q)=classOf Y)
  let π : X →* rankRep q := e.symm.toMonoidHom.comp (QuotientGroup.mk' K)
  have hker : π.ker = K := by
    ext x
    change e.symm ((QuotientGroup.mk' K) x) = 1 ↔ _
    exact (map_eq_one_iff e.symm e.symm.injective).trans (QuotientGroup.eq_one_iff x)
  apply Set.mem_iUnion.mpr
  exact ⟨q,X,⟨π,e.symm.surjective.comp (QuotientGroup.mk'_surjective K),
    hker ▸ ck,hker ▸ hKC,hker ▸ hKF⟩,rfl⟩

theorem rank_count_step {p a d R : ℕ} (hp : p.Prime) (hd : d < a+1)
    (pres : ∀ G : FiniteGrp.{0}, Nat.card G = p^a →
      Nat.card (G ⧸ frattini G)=p^d → HasPresentation G d R) :
    (rankClasses p (a+1) d).ncard ≤ (rankClasses p a d).ncard * p^R := by
  classical
  let _ : Finite (rankClasses p a d) := (rankClasses_finite p a d).to_subtype
  let _ := Fintype.ofFinite (rankClasses p a d)
  let fibers (q : rankClasses p a d) := centralFrattiniOver (rankRep q) p
  calc
    _ ≤ (⋃ q, fibers q).ncard := Set.ncard_le_ncard (rank_classes_cover hp hd)
      (Set.finite_iUnion (fun q => centralFrattiniOver_finite (rankRep q) p))
    _ ≤ ∑ q, (fibers q).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : rankClasses p a d, p^R := Finset.sum_le_sum fun q _ =>
      central_presented_fiber hp (pres (rankRep q) (rankRep_spec q).1.1 (rankRep_spec q).1.2)
    _ = _ := by simp [← Nat.card_eq_fintype_card]

end Erdos1160Certificate.Upper

-- Source module RankPartition
namespace Erdos1160Certificate.Upper
open OfficialCount RankStrata

theorem rank_one_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a 1).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  let : IsCyclic G := rank_one_cyclic rg
  let : IsCyclic H := rank_one_cyclic rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (mulEquivOfCyclicCardEq (cg.trans ch.symm)))

theorem rank_full_count {p : ℕ} [Fact p.Prime] (a : ℕ) :
    (rankClasses p a a).ncard ≤ 1 := by
  apply (Set.ncard_le_one (rankClasses_finite _ _ _)).2
  rintro _ ⟨G,⟨cg,rg⟩,rfl⟩ _ ⟨H,⟨ch,rh⟩,rfl⟩
  obtain ⟨e⟩ := full_rank_model (G:=G) cg rg
  obtain ⟨f⟩ := full_rank_model (G:=H) ch rh
  exact Quotient.sound (finiteGrp_iso_of_mulEquiv (e.trans f.symm))

theorem all_classes_le_rank_sum {p a : ℕ} [Fact p.Prime] (ha : 0<a) :
    (classesOfOrder (p^a)).ncard ≤ ∑ d ∈ Finset.Icc 1 a, (rankClasses p a d).ncard := by
  classical
  let D := Finset.Icc 1 a
  let F (d : D) := rankClasses p a d.val
  have hs : classesOfOrder (p^a) ⊆ ⋃ d, F d := by
    rintro _ ⟨G,cg,rfl⟩
    obtain ⟨d,h1,h2,hq⟩ := exists_stratum (G:=G) cg ha
    exact Set.mem_iUnion.mpr ⟨⟨d,Finset.mem_Icc.mpr ⟨h1,h2⟩⟩,G,⟨cg,hq⟩,rfl⟩
  calc
    _ ≤ (⋃ d, F d).ncard := Set.ncard_le_ncard hs (Set.finite_iUnion fun _ => rankClasses_finite _ _ _)
    _ ≤ ∑ d : D, (F d).ncard := Set.ncard_iUnion_le_of_fintype F
    _ = _ := Finset.sum_coe_sort D (fun d => (rankClasses p a d).ncard)

end Erdos1160Certificate.Upper

-- Source module FrattiniAutomorphisms
namespace Erdos1160Certificate.FrattiniAutomorphisms

variable {P Q : Type*} [Group P] [Group Q] {d : ℕ}

/-- The image of a generating tuple modulo the Frattini subgroup still
controls every choice of lifts. -/
theorem lifts_generate [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (x : Fin d → P) (hx : ∀ i, π (x i) = b i) :
    Subgroup.closure (Set.range x) = ⊤ := by
  let K := Subgroup.closure (Set.range x)
  have im : π '' Set.range x = Set.range b := by
    ext y
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩; exact ⟨i,(hx i).symm⟩
    · rintro ⟨i,rfl⟩; exact ⟨x i,⟨i,rfl⟩,hx i⟩
  have hmap : K.map π = ⊤ := by rw [← gb, ← im, ← MonoidHom.map_closure]
  have hker : K ⊔ π.ker = ⊤ := by rw [← Subgroup.comap_map_eq, hmap, Subgroup.comap_top]
  apply frattini_nongenerating
  exact top_unique (calc ⊤ = K ⊔ π.ker := hker.symm
                         _ ≤ K ⊔ frattini P := sup_le_sup_left hk K)

/-- Group of automorphisms acting trivially after projection. -/
def kernelAut (π : P →* Q) : Subgroup (MulAut P) where
  carrier := {a | ∀ x, π (a x) = π x}
  one_mem' _ := rfl
  mul_mem' ha hb x := (ha _).trans (hb x)
  inv_mem' {a} ha x := by simpa only [MulAut.inv_apply, MulEquiv.apply_symm_apply] using (ha (a.symm x)).symm

def Lifts (π : P →* Q) (b : Fin d → Q) := (i : Fin d) → {x : P // π x = b i}

instance (π : P →* Q) (b : Fin d → Q) : MulAction (kernelAut π) (Lifts π b) where
  smul a f i := ⟨a.val (f i).val, (a.property _).trans (f i).property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem trivial_stabilizer [Finite P] (π : P →* Q) (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤)
    (f : Lifts π b) : MulAction.stabilizer (kernelAut π) f = ⊥ := by
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro a ha
  have hfix := MulAction.mem_stabilizer_iff.mp ha
  let x : Fin d → P := fun i => (f i).val
  have heq : a.val.toMonoidHom = MonoidHom.id P := by
    apply MonoidHom.eq_of_eqOn_dense (lifts_generate π hk b gb x (fun i => (f i).property))
    rintro _ ⟨i,rfl⟩
    exact congrArg (fun g : Lifts π b => (g i).val) hfix
  apply Subtype.ext
  exact MulEquiv.ext fun z => DFunLike.congr_fun heq z

/-- A nonempty fiber is a translated copy of the kernel. -/
def fiberEquiv (π : P →* Q) (y : Q) (x : P) (h : π x = y) :
    {z : P // π z = y} ≃ π.ker where
  toFun z := ⟨z.val*x⁻¹, by change π (z.val*x⁻¹)=1; simp [z.property, h]⟩
  invFun k := ⟨k.val*x, by rw [map_mul, k.property, one_mul, h]⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)

theorem kernelAut_card_dvd [Finite P] (π : P →* Q) (surj : Function.Surjective π)
    (hk : π.ker ≤ frattini P)
    (b : Fin d → Q) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (kernelAut π) ∣ Nat.card π.ker ^ d := by
  classical
  have hfree := Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd (trivial_stabilizer π hk b gb))
  have htotal : Nat.card (Lifts π b) = Nat.card π.ker ^ d := by
    unfold Lifts
    calc
      _ = Nat.card (Fin d → π.ker) := Nat.card_congr (Equiv.piCongrRight fun i =>
        fiberEquiv π (b i) (surj (b i)).choose (surj (b i)).choose_spec)
      _ = _ := by simp only [Nat.card_fun, Nat.card_fin]
  rw [htotal, Nat.card_prod] at hfree
  exact Dvd.intro_left _ hfree.symm

/-- Natural action on the characteristic quotient. -/
def onQuot (K : Subgroup P) [K.Characteristic] : MulAut P →* MulAut (P ⧸ K) where
  toFun a := QuotientGroup.congr K K a (Subgroup.characteristic_iff_map_eq.mp inferInstance a)
  map_one' := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  map_mul' a b := by
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    rfl

theorem ker_onQuot (K : Subgroup P) [K.Characteristic] :
    (onQuot K).ker = kernelAut (QuotientGroup.mk' K) := by
  ext a
  constructor
  · intro ha x
    have he : onQuot K a = 1 := ha
    exact DFunLike.congr_fun he (QuotientGroup.mk x)
  · intro h
    change onQuot K a = 1
    ext x
    obtain ⟨u,rfl⟩ := QuotientGroup.mk_surjective x
    exact h u

/-- General Hall bound: the prime-to-kernel contribution can come only
from the quotient automorphisms. -/
theorem automorphism_card_dvd [Finite P] (K : Subgroup P) [K.Characteristic]
    (hk : K ≤ frattini P)
    (b : Fin d → P ⧸ K) (gb : Subgroup.closure (Set.range b) = ⊤) :
    Nat.card (MulAut P) ∣ (Nat.card K)^d * Nat.card (MulAut (P ⧸ K)) := by
  let θ := onQuot K
  have hker : Nat.card θ.ker ∣ (Nat.card K)^d := by
    change Nat.card (onQuot K).ker ∣ _
    rw [ker_onQuot]
    have h := kernelAut_card_dvd (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
      (by rwa [QuotientGroup.ker_mk']) b gb
    simpa only [QuotientGroup.ker_mk'] using h
  have hr := θ.range.card_subgroup_dvd_card
  have eq := θ.ker.card_mul_index
  rw [Subgroup.index_ker] at eq
  rw [← eq]
  exact Nat.mul_dvd_mul hker hr

end Erdos1160Certificate.FrattiniAutomorphisms

-- Source module GLValuation
namespace Erdos1160Certificate.Upper

open Finset

noncomputable def glOrder (q d : ℕ) := Nat.card (Matrix.GeneralLinearGroup (Fin d) (ZMod q))

theorem gl_order_product (q d : ℕ) [Fact q.Prime] :
    glOrder q d = ∏ i : Fin d, (q^d - q^i.val) := by
  simpa [glOrder, ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod q) d

theorem gl_order_zero (q : ℕ) [Fact q.Prime] : glOrder q 0 = 1 := by
  simp [gl_order_product]

theorem gl_order_next (q d : ℕ) [Fact q.Prime] :
    glOrder q (d+1) = (q^(d+1)-1) * (glOrder q d * q^d) := by
  rw [gl_order_product, Fin.prod_univ_succ, gl_order_product]
  simp only [Fin.val_zero, pow_zero, Fin.val_succ]
  congr 1
  simp_rw [pow_succ, ← Nat.sub_mul]
  simp [Finset.prod_mul_distrib]

theorem gl_valuation_next (q d p : ℕ) [hq : Fact q.Prime] :
    (glOrder q (d+1)).factorization p =
      (q^(d+1)-1).factorization p + (glOrder q d).factorization p + (q^d).factorization p := by
  have h1 : q^(d+1)-1 ≠ 0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq.out.one_lt (Nat.succ_ne_zero d))
  have h2 : glOrder q d ≠ 0 := by unfold glOrder; exact Nat.card_pos.ne'
  have h3 : q^d ≠ 0 := pow_ne_zero _ hq.out.ne_zero
  rw [gl_order_next, Nat.factorization_mul h1 (mul_ne_zero h2 h3), Nat.factorization_mul h2 h3]
  simp only [Finsupp.add_apply, Nat.add_assoc]

theorem gl_valuation_distinct (p q d : ℕ) [hq : Fact q.Prime] (hne : p ≠ q) :
    (glOrder q d).factorization p = ∑ i ∈ range d, (q^(i+1)-1).factorization p := by
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    rw [gl_valuation_next, Finset.sum_range_succ, ih, hq.out.factorization_pow]
    simp [hne.symm, Nat.add_comm]

theorem gl_valuation_same (q d : ℕ) [hq : Fact q.Prime] :
    (glOrder q d).factorization q = d*(d-1)/2 := by
  rw [← Finset.sum_range_id]
  induction d with
  | zero => simp [gl_order_zero]
  | succ d ih =>
    have hpow : q ∣ q^(d+1) := dvd_pow_self q (Nat.succ_ne_zero d)
    have hnot : ¬ q ∣ q^(d+1)-1 := by
      rw [Nat.dvd_sub_iff_right (Nat.one_le_pow _ _ hq.out.pos) hpow]
      exact hq.out.not_dvd_one
    rw [gl_valuation_next, Nat.factorization_eq_zero_of_not_dvd hnot,
      hq.out.factorization_pow, Finsupp.single_eq_same, zero_add, ih, Finset.sum_range_succ]

end Erdos1160Certificate.Upper

-- Source module AutValuation
namespace Erdos1160Certificate.Upper

/-- The order of this block upper triangular subgroup divides the order of the full matrix group.
The recurrence proof also works at dimension zero. -/
theorem gl_block_order_dvd (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d * q^(d*(a-d)) ∣ glOrder q a := by
  induction a, hda using Nat.le_induction with
  | base => simp
  | succ a hda ih =>
    have hadd : a+1-d = (a-d)+1 := by omega
    rw [hadd, Nat.mul_add, Nat.mul_one, pow_add, ← Nat.mul_assoc, gl_order_next]
    exact (Nat.mul_dvd_mul ih (Nat.pow_dvd_pow q hda)).trans (dvd_mul_left _ _)

theorem gl_order_dvd_of_le (q : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a) :
    glOrder q d ∣ glOrder q a :=
  (dvd_mul_right _ _).trans (gl_block_order_dvd q hda)

theorem gl_valuation_mono (q p : ℕ) [Fact q.Prime] :
    Monotone (fun d => (glOrder q d).factorization p) := by
  intro d a h
  exact (Nat.factorization_le_iff_dvd (show glOrder q d ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (gl_order_dvd_of_le q h) p

/-- The generator-lift divisibility suffices to bound the entire automorphism order by divisibility,
including its defining-prime part, by GL in the full logarithmic order dimension. -/
theorem aut_dvd_gl_full (P : Type*) [Group P] (q : ℕ) [Fact q.Prime] {d a : ℕ}
    (hda : d ≤ a) (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    Nat.card (MulAut P) ∣ glOrder q a := h.trans (gl_block_order_dvd q hda)

theorem aut_valuation_of_generator_lifts (P : Type*) [Group P] [Finite P]
    (q p : ℕ) [Fact q.Prime] {d a : ℕ} (hda : d ≤ a)
    (h : Nat.card (MulAut P) ∣ glOrder q d * q^(d*(a-d))) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have hle := (Nat.factorization_le_iff_dvd
    (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (aut_dvd_gl_full P q hda h) p
  split_ifs with he
  · subst p
    rwa [gl_valuation_same] at hle
  · rwa [gl_valuation_distinct _ _ _ he] at hle

end Erdos1160Certificate.Upper

-- Source module PGroupAutomorphism
namespace Erdos1160Certificate.Upper

def coordinateUnit (p d : ℕ) (i : Fin d) : Multiplicative (Fin d → ZMod p) :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem coordinateUnits_generate (p d : ℕ) [Fact p.Prime] :
    Subgroup.closure (Set.range (coordinateUnit p d)) = ⊤ := by
  classical
  apply top_unique
  intro x _
  have repr : x = ∏ i : Fin d, (coordinateUnit p d i)^(x.toAdd i).val := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_prod]
    funext j
    rw [Finset.sum_apply]
    simp only [toAdd_pow, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp [coordinateUnit]
    · intro i _ h
      simp [coordinateUnit, Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  rw [repr]
  apply Subgroup.prod_mem
  intro i _
  apply Subgroup.pow_mem
  apply Subgroup.subset_closure
  exact Set.mem_range_self i

theorem pgroup_aut_aux {p a d : ℕ} [Fact p.Prime] {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = p^a)
    (e : (P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p))
    (cq : Nat.card (P ⧸ frattini P) = p^d)
    (au : Nat.card (MulAut (P ⧸ frattini P)) = ∏ i : Fin d, (p^d-p^i.val)) :
    Nat.card (MulAut P) ∣ glOrder p a := by
  have pg : IsPGroup p P := IsPGroup.of_card hP
  obtain ⟨c, hc⟩ := (pg.to_subgroup (frattini P)).exists_card_eq
  have size := (frattini P).card_eq_card_quotient_mul_card_subgroup
  rw [hP,cq,hc,← pow_add] at size
  have hd : a=d+c := Nat.pow_right_injective (Fact.out : p.Prime).two_le size
  let f := e.symm.toMonoidHom
  let b := f ∘ coordinateUnit p d
  have gen : Subgroup.closure (Set.range b) = ⊤ := by
    change Subgroup.closure (Set.range (f ∘ coordinateUnit p d)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, coordinateUnits_generate, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr e.symm.surjective
  have hu := FrattiniAutomorphisms.automorphism_card_dvd (frattini P) le_rfl b gen
  rw [hc, au, ← gl_order_product, ← pow_mul, Nat.mul_comm c d, Nat.mul_comm] at hu
  apply aut_dvd_gl_full P p (d := d) (a := a) (by omega)
  simpa only [show a-d=c by omega] using hu

/-- The full automorphism group of a finite group of prime-power order
has order dividing that of the general linear group in the order exponent. -/
theorem pgroup_aut_card_dvd_gl {p a : ℕ} [Fact p.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = p^a) : Nat.card (MulAut P) ∣ glOrder p a := by
  obtain ⟨d, ⟨e⟩, cq, au⟩ := FrattiniLinear.frattini_structure (IsPGroup.of_card hP)
  exact pgroup_aut_aux hP e cq au

theorem pgroup_aut_valuation_le {q a : ℕ} [Fact q.Prime] (P : Type*) [Group P] [Finite P]
    (hP : Nat.card P = q^a) (p : ℕ) :
    (Nat.card (MulAut P)).factorization p ≤
      if p = q then a*(a-1)/2 else ∑ i ∈ Finset.range a, (q^(i+1)-1).factorization p := by
  have h := (Nat.factorization_le_iff_dvd (show Nat.card (MulAut P) ≠ 0 from Nat.card_pos.ne')
    (show glOrder q a ≠ 0 from Nat.card_pos.ne')).2 (pgroup_aut_card_dvd_gl P hP) p
  split_ifs with hp
  · subst p
    rwa [gl_valuation_same] at h
  · rwa [gl_valuation_distinct _ _ _ hp] at h

end Erdos1160Certificate.Upper

-- Source module TriangularSlots
namespace Erdos1160Certificate

abbrev TriSlot (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- Sorting unordered pairs counts each diagonal entry once. -/
theorem card_triSlot (d : ℕ) : Fintype.card (TriSlot d) = d*(d+1)/2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)), Sym2.card,
      Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Partition the triangular coefficients into basis slots and free slots. -/
noncomputable def triangularSlotEquiv (d r s : ℕ) (h : r+s=d*(d+1)/2) :
    (Fin r ⊕ Fin s) ≃ TriSlot d :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_fin, card_triSlot] using h)

end Erdos1160Certificate

-- Source module ElementaryPresentation
namespace Erdos1160Certificate.ElementaryPresentation

open scoped commutatorElement

abbrev Free (d : ℕ) := FreeGroup (Fin d)

def eval (p d : ℕ) : Free d →* Multiplicative (Fin d → ZMod p) :=
  FreeGroup.lift (Upper.coordinateUnit p d)

/-- Each diagonal slot contributes a p-th power; each strict upper slot
contributes a commutator. -/
def relation (p d : ℕ) (slot : TriSlot d) : Free d :=
  if slot.val.1 = slot.val.2 then (FreeGroup.of slot.val.1)^p
  else ⁅FreeGroup.of slot.val.1, FreeGroup.of slot.val.2⁆

abbrev relationsKernel (p d : ℕ) : Subgroup (Free d) :=
  Subgroup.normalClosure (Set.range (relation p d))

theorem eval_surjective (p d : ℕ) [Fact p.Prime] : Function.Surjective (eval p d) := by
  apply MonoidHom.range_eq_top.mp
  rw [eval, FreeGroup.range_lift_eq_closure, Upper.coordinateUnits_generate]

theorem killed (p d : ℕ) [Fact p.Prime] : relationsKernel p d ≤ (eval p d).ker := by
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨⟨⟨i,j⟩, hij⟩,rfl⟩
  change eval p d (if i=j then _ else _) = 1
  split
  · rw [map_pow, eval, FreeGroup.lift_apply_of]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    change p • (Pi.single i 1 : Fin d → ZMod p) = 0
    funext t
    simp [Pi.smul_apply, nsmul_eq_mul]
  · rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    exact Commute.all _ _

private def q (p d : ℕ) := QuotientGroup.mk' (relationsKernel p d)

private def g (p d : ℕ) (i : Fin d) := q p d (FreeGroup.of i)

private theorem qkill (p d : ℕ) (v : TriSlot d) : q p d (relation p d v) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure (Set.mem_range_self _))

private theorem g_pow (p d : ℕ) (i : Fin d) : (g p d i)^p=1 := by
  simpa only [g, relation, if_true, map_pow] using qkill p d ⟨(i,i), le_rfl⟩

private theorem g_lt (p d : ℕ) {i j : Fin d} (h : i < j) : Commute (g p d i) (g p d j) := by
  have e := qkill p d ⟨(i,j),h.le⟩
  change q p d (if i=j then _ else _) = 1 at e
  rw [if_neg (ne_of_lt h), map_commutatorElement] at e
  exact commutatorElement_eq_one_iff_commute.mp e

private theorem q_comm (p d : ℕ) : ∀ x y : Free d ⧸ relationsKernel p d, x*y=y*x := by
  have gen : Subgroup.closure (Set.range (g p d)) = ⊤ := by
    change Subgroup.closure (Set.range (q p d ∘ FreeGroup.of)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective _)
  have cm : IsMulCommutative (⊤ : Subgroup (Free d ⧸ relationsKernel p d)) := by
    rw [← gen]
    apply Subgroup.isMulCommutative_closure
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rcases lt_trichotomy i j with h | h | h
    · exact g_lt p d h
    · rw [h]
    · exact (g_lt p d h).symm
  intro x y
  exact congrArg (fun a : (⊤ : Subgroup (Free d ⧸ relationsKernel p d)) => a.val)
    (cm.is_comm.comm ⟨x, trivial⟩ ⟨y,trivial⟩)

private theorem pow_mod {A : Type*} [Group A] (x : A) (p : ℕ) (hp : x^p = 1) (n : ℕ) :
    x^(n%p) = x^n := by
  calc
    x^(n%p) = x^(n%p) * (x^p)^(n/p) := by rw [hp,one_pow,mul_one]
    _ = x^n := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

theorem kernel (p d : ℕ) [Fact p.Prime] : relationsKernel p d = (eval p d).ker := by
  classical
  let Q := Free d ⧸ relationsKernel p d
  let : CommGroup Q := { (inferInstance : Group (Free d ⧸ relationsKernel p d)) with mul_comm := q_comm p d }
  let back : Multiplicative (Fin d → ZMod p) →* Q := {
    toFun := fun x => ∏ i, (g p d i) ^ (x.toAdd i).val
    map_one' := by simp
    map_mul' := by
      intro x y
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      change (g p d i)^((x.toAdd i + y.toAdd i).val) = _
      rw [ZMod.val_add, pow_mod _ p (g_pow p d i), pow_add] }
  have eq : back.comp (eval p d) = q p d := by
    apply MonoidHom.eq_of_eqOn_dense (FreeGroup.closure_range_of (Fin d))
    rintro _ ⟨i,rfl⟩
    simp only [MonoidHom.comp_apply, eval, FreeGroup.lift_apply_of]
    change (∏ j, (g p d j) ^ ((Pi.single i 1 : Fin d → ZMod p) j).val) = g p d i
    rw [Finset.prod_eq_single i]
    · simp [ZMod.val_one'' (Fact.out : p.Prime).ne_one]
    · intro j _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  apply le_antisymm (killed p d)
  intro a ha
  apply (QuotientGroup.eq_one_iff (N:=relationsKernel p d) a).mp
  change q p d a = 1
  rw [← eq, MonoidHom.comp_apply, (show eval p d a = 1 from ha), map_one]

/-- A presentation on d generators with exactly d(d+1)/2 indexed relators. -/
theorem finite_relators (p d : ℕ) [Fact p.Prime] :
    ∃ rel : Fin (d*(d+1)/2) → Free d,
      Subgroup.normalClosure (Set.range rel) = (eval p d).ker := by
  classical
  let e : Fin (d*(d+1)/2) ≃ TriSlot d :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_triSlot])
  refine ⟨relation p d ∘ e, ?_⟩
  rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
  exact kernel p d

end Erdos1160Certificate.ElementaryPresentation

-- Source module RankedPresentations
namespace Erdos1160Certificate.Upper

theorem elementary_presentation (p d : ℕ) [Fact p.Prime] :
    HasPresentation (Multiplicative (Fin d → ZMod p)) d (d*(d+1)/2) :=
  ⟨ElementaryPresentation.eval p d,ElementaryPresentation.eval_surjective p d,
    ElementaryPresentation.finite_relators p d⟩

theorem lift_presentation {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (K : Subgroup G) [K.Normal] (hK : K ≤ frattini G) (central : K ≤ Subgroup.center G)
    (order : Nat.card K=p) {d R : ℕ} (positive : 0<R)
    (pres : HasPresentation (G ⧸ K) d R) : HasPresentation G d (R+d) := by
  obtain ⟨R,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  obtain ⟨f,hf,rel,hrel⟩ := pres
  obtain ⟨x,hx,hcomm⟩ := RankLift.lift_free_surjection_of_epi (QuotientGroup.mk' K)
    (QuotientGroup.mk'_surjective K) (by simpa using hK) f hf
  refine ⟨FreeGroup.lift x,hx,?_⟩
  apply CentralKernel.central_relator_count (FreeGroup.lift x) hx K central order
    FreeGroup.of (FreeGroup.closure_range_of (Fin d)) rel
  rw [hcomm]
  exact hrel

end Erdos1160Certificate.Upper

-- Source module RankArithmetic
namespace Erdos1160Certificate.Upper

open Finset

def rankStepExponent (d i : ℕ) := d*(d+1)/2 + d*(i-d)

def rankExponent (a d : ℕ) := a*d*(a-d)/2

theorem rankExponent_succ (a d : ℕ) (h : d ≤ a) :
    rankExponent (a+1) d = rankExponent a d + rankStepExponent d a := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
  have heven := Nat.div_mul_cancel (Nat.two_dvd_mul_add_one d)
  have hs : d+b+1-d = b+1 := by omega
  unfold rankExponent rankStepExponent
  rw [hs, Nat.add_sub_cancel_left]
  have heq : (d+b+1)*d*(b+1) = (d+b)*d*b + (d*(d+1)/2+d*b)*2 := by
    nlinarith only [heven]
  rw [heq,Nat.add_mul_div_right _ _ Nat.zero_lt_two]

/-- Induction with a fixed generator rank d; the central lift estimate is only needed
for the finitely many orders strictly below the final exponent a. -/
theorem ranked_count_bound (p d a : ℕ) (C : ℕ → ℕ) (hd : d ≤ a) (base : C d ≤ 1)
    (step : ∀ i, d ≤ i → i < a → C (i+1) ≤ C i * p^(rankStepExponent d i)) :
    C a ≤ p^rankExponent a d := by
  induction a, hd using Nat.le_induction with
  | base => simpa [rankExponent] using base
  | succ a h ih =>
    have old := ih (fun i hi hia => step i hi (by omega))
    rw [rankExponent_succ a d h, pow_add]
    exact (step a h (by omega)).trans (Nat.mul_le_mul_right _ old)

/-- Combine the unique rank-one and full-rank extremes with the interior rank estimates
to recover the explicit fixed-rank bound of Erdős 1160. -/
theorem rank_sum_bound (p a : ℕ) (C : ℕ → ℕ) (ha : 2 ≤ a)
    (one : C 1 ≤ 1) (full : C a ≤ 1)
    (inside : ∀ d, 2 ≤ d → d < a → C d ≤ p^(rankExponent a d)) :
    ∑ d ∈ Icc 1 a, C d ≤ 2 + ∑ d ∈ Ico 2 a, p^(a*d*(a-d)/2) := by
  have hs : Icc 1 a = insert 1 (insert a (Ico 2 a)) := by ext x; simp; omega
  rw [hs, sum_insert (by simp; omega), sum_insert (by simp)]
  have hle : ∑ d ∈ Ico 2 a, C d ≤ ∑ d ∈ Ico 2 a, p^(a*d*(a-d)/2) :=
    sum_le_sum fun d hd => inside d (mem_Ico.mp hd).1 (mem_Ico.mp hd).2
  omega

end Erdos1160Certificate.Upper

-- Source module RankedInduction
namespace Erdos1160Certificate.Upper
open RankStrata

/-- A group of order p^a with Frattini quotient of dimension d has a
presentation on the same d generators through the full central tower. -/
theorem stratum_presentation (p d : ℕ) [Fact p.Prime] (hd : 0<d) (a : ℕ)
    (X : Type) [Group X] [Finite X] (hX : Nat.card X = p^a) (hr : InStratum p d X) :
    HasPresentation X d (rankStepExponent d a) := by
  induction a generalizing X with
  | zero =>
    have := quotient_rank_le hX hr
    omega
  | succ b ih =>
    have hle := quotient_rank_le hX hr
    by_cases eq : d=b+1
    · subst d
      obtain ⟨e⟩ := full_rank_model hX hr
      simpa [rankStepExponent] using presentation_equiv e.symm (elementary_presentation p (b+1))
    · have hdle : d ≤ b := by omega
      have hnb := strict_rank_nontrivial hX hr (by omega)
      obtain ⟨K,kn,hfr,hcen,hcard,hq⟩ := CentralKernel.inside_normal hX (frattini X) hnb
      let _ : K.Normal := kn
      have prev := ih (X ⧸ K) hq (quotient_in_stratum K hfr hr)
      have atLeast : 2 ≤ d*(d+1) := calc
        2 = 1*2 := rfl
        _ ≤ d*(d+1) := Nat.mul_le_mul hd (by omega)
      have pos : 0<rankStepExponent d b := by unfold rankStepExponent; omega
      have step := lift_presentation K hfr hcen hcard pos prev
      have ar : rankStepExponent d (b+1)=rankStepExponent d b+d := by
        unfold rankStepExponent
        rw [show b+1-d=(b-d)+1 by omega]
        simp only [Nat.mul_add,Nat.mul_one,Nat.add_assoc]
      exact ar.symm ▸ step

end Erdos1160Certificate.Upper

-- Source module RankCountIterate
namespace Erdos1160Certificate.Upper
open OfficialCount

theorem rank_classes_bound {p d a : ℕ} [hp : Fact p.Prime] (hd : 0 < d) (ha : d ≤ a) :
    (rankClasses p a d).ncard ≤ p ^ rankExponent a d := by
  apply ranked_count_bound p d a (fun i => (rankClasses p i d).ncard) ha (rank_full_count d)
  intro i hdi _
  apply rank_count_step hp.out (by omega)
  intro G cg rg
  exact stratum_presentation p d hd i G cg rg

/-- The finite-group class count, without solvability restriction, at order
p^a, bounded by summing the central-extension estimates across Frattini ranks. -/
theorem fixed_rank_prime_power_upper {p a : ℕ} [Fact p.Prime] (ha : 2 ≤ a) :
    (classesOfOrder (p^a)).ncard ≤
      2 + ∑ d ∈ Finset.Ico 2 a, p^(a*d*(a-d)/2) := by
  apply (all_classes_le_rank_sum (p:=p) (a:=a) (by omega)).trans
  apply rank_sum_bound p a (fun d => (rankClasses p a d).ncard) ha
    (rank_one_count a) (rank_full_count a)
  intro d hd hda
  exact rank_classes_bound (by omega) hda.le

end Erdos1160Certificate.Upper

-- Source module SquareRecovery
namespace Erdos1160Certificate.SquareRecovery

/-- Vectors over F₂, represented by their coordinate functions. -/
abbrev Vec (n : Nat) := Fin n → Bool

def plus {n : Nat} (x y : Vec n) : Vec n := fun t => x t ^^ y t

def basis {d : Nat} (i : Fin d) : Vec d := fun u => decide (u = i)

def xorSum {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ xorSum f as

private theorem shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sum_plus {α : Type} (xs : List α) (f g : α → Bool) :
    xorSum (fun a => f a ^^ g a) xs = (xorSum f xs ^^ xorSum g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [xorSum, ih] using (shuffle (f x) (g x) (xorSum f xs) (xorSum g xs))

private theorem sum_if_eq {α : Type} [DecidableEq α] (xs : List α)
    (x : α) (f : α → Bool) (h : xs.Nodup) :
    xorSum (fun u => if u = x then f u else false) xs =
      if x ∈ xs then f x else false := by
  induction xs with
  | nil => simp [xorSum]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp only [xorSum, ih hs, if_neg ha, Bool.xor_false, List.mem_cons, true_or, if_true]
    · simp only [xorSum, ih hs, if_neg he, Bool.false_xor, List.mem_cons, Ne.symm he, false_or]

def gate (b v : Bool) : Bool := if b then v else false

def pairing {d r : Nat} (c : Fin d → Fin d → Vec r) (x y : Vec d) : Vec r :=
  fun s => xorSum (fun i => gate (x i)
    (xorSum (fun j => gate (y j) (if i ≤ j then c i j s else false))
      (List.finRange d))) (List.finRange d)

theorem pairing_basis {d r : Nat} (c : Fin d → Fin d → Vec r) (i j : Fin d) :
    pairing c (basis i) (basis j) = (fun s => if i ≤ j then c i j s else false) := by
  funext s
  simp only [pairing, gate, basis, decide_eq_true_eq]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp

private theorem gate_left (a b v : Bool) :
    gate (a ^^ b) v = (gate a v ^^ gate b v) := by
  cases a <;> cases b <;> cases v <;> decide

private theorem gate_right (a v w : Bool) :
    gate a (v ^^ w) = (gate a v ^^ gate a w) := by
  cases a <;> cases v <;> cases w <;> decide

theorem pairing_left {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c (plus x y) z = plus (pairing c x z) (pairing c y z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus]

theorem pairing_right {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c x (plus y z) = plus (pairing c x y) (pairing c x z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus, gate_right]

/-- The central coordinate of the square of any lift of x. -/
def squareMap {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) : Vec r :=
  pairing c x x

def mul {d r : Nat} (c : Fin d → Fin d → Vec r)
    (g h : Vec d × Vec r) : Vec d × Vec r :=
  (plus g.1 h.1, plus (plus g.2 h.2) (pairing c g.1 h.1))

theorem lift_square {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) (w : Vec r) :
    mul c (x,w) (x,w) = (fun _ => false, squareMap c x) := by
  apply Prod.ext
  · funext s; simp [mul, plus]
  · funext s; simp [mul, plus, squareMap]

theorem diagonal {d r : Nat} (c : Fin d → Fin d → Vec r) (i : Fin d) :
    squareMap c (basis i) = c i i := by
  funext s
  simp [squareMap, pairing_basis]

theorem offDiagonal {d r : Nat} (c : Fin d → Fin d → Vec r)
    (i j : Fin d) (h : i < j) :
    plus (plus (squareMap c (plus (basis i) (basis j))) (squareMap c (basis i)))
      (squareMap c (basis j)) = c i j := by
  funext s
  have hij : i ≤ j := Fin.le_of_lt h
  have hji : ¬j ≤ i := by omega
  simp only [squareMap, pairing_left, pairing_right, pairing_basis, plus,
    Fin.le_refl, hij, hji, if_true, if_false]
  cases c i i s <;> cases c i j s <;> cases c j j s <;> rfl

/-- Equality of square maps determines every used coefficient. -/
theorem coefficients_of_square {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : squareMap c = squareMap c') {i j : Fin d} (hij : i ≤ j) :
    c i j = c' i j := by
  by_cases he : i = j
  · subst j
    rw [← diagonal c i, ← diagonal c' i, h]
  · have lt : i < j := by omega
    rw [← offDiagonal c i j lt, ← offDiagonal c' i j lt, h]

end Erdos1160Certificate.SquareRecovery

-- Source module NormalizedOrbit
namespace Erdos1160Certificate.SquareRecovery

def zeroVec (r : Nat) : Vec r := fun _ => false

def Additive {r s : Nat} (B : Vec r → Vec s) : Prop :=
  ∀ x y, B (plus x y) = plus (B x) (B y)

theorem zero_of_additive {r s : Nat} {B : Vec r → Vec s} (h : Additive B) :
    B (zeroVec r) = zeroVec s := by
  have hx := h (zeroVec r) (zeroVec r)
  change B (zeroVec r) = _ at hx
  funext i
  simpa [plus, zeroVec] using congrFun hx i

/-- Keep the specified coordinates. -/
def mask {r : Nat} (xs : List (Fin r)) (x : Vec r) : Vec r :=
  fun i => if i ∈ xs then x i else false

theorem mask_cons {r : Nat} {xs : List (Fin r)} {i : Fin r}
    (h : i ∉ xs) (x : Vec r) : mask (i::xs) x =
      plus (if x i then basis i else zeroVec r) (mask xs x) := by
  funext j
  by_cases e : j = i
  · subst j
    cases hx : x i <;> simp [mask, plus, basis, zeroVec, hx, h]
  · cases x i <;> simp [mask, plus, basis, zeroVec, e]

theorem additive_eq_of_basis {r s : Nat} {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h : ∀ i, B (basis i) = B' (basis i)) : B = B' := by
  have agree (xs : List (Fin r)) (hx : xs.Nodup) (x : Vec r) :
      B (mask xs x) = B' (mask xs x) := by
    induction xs with
    | nil =>
      change B (zeroVec r) = B' (zeroVec r)
      rw [zero_of_additive hb, zero_of_additive hb']
    | cons i xs ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hx
      rw [mask_cons hi, hb, hb', ih ht]
      cases x i <;> simp [h, zero_of_additive hb, zero_of_additive hb']
  funext x
  have hm : mask (List.finRange r) x = x := by
    funext i; simp [mask]
  simpa only [hm] using agree (List.finRange r) (List.nodup_finRange r) x

/-- Probe a square map on the diagonal, or polarize it off the diagonal. -/
def probe {d r : Nat} (q : Vec d → Vec r) (i j : Fin d) : Vec r :=
  if i = j then q (basis i)
  else plus (plus (q (plus (basis i) (basis j))) (q (basis i))) (q (basis j))

theorem probe_square {d r : Nat} (c : Fin d → Fin d → Vec r) {i j : Fin d} (h : i ≤ j) :
    probe (squareMap c) i j = c i j := by
  by_cases e : i = j
  · subst j; simpa [probe] using diagonal c i
  · simpa [probe, e] using offDiagonal c i j (by omega)

theorem probe_comp {d r s : Nat} (q : Vec d → Vec r) {B : Vec r → Vec s}
    (h : Additive B) (i j : Fin d) : probe (B ∘ q) i j = B (probe q i j) := by
  by_cases e : i = j
  · simp [probe, e]
  · simp only [probe, if_neg e, Function.comp_apply]
    rw [h, h]

/-- The chosen slots have the fixed, ordered standard-basis coefficients. -/
def Normalized {d r : Nat} (slot : Fin r → Fin d × Fin d)
    (c : Fin d → Fin d → Vec r) : Prop :=
  ∀ z, c (slot z).1 (slot z).2 = basis z

/-- Both maps go FROM their normalized square data TO the same representative.
The common quotient change A identifies the two transported square maps.
No invertibility assumption on A is needed for this uniqueness lemma. -/
theorem target_change_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x)) : B = B' := by
  have heq : B ∘ squareMap c = B' ∘ squareMap c' :=
    funext fun x => (h1 x).trans (h2 x).symm
  apply additive_eq_of_basis hb hb'
  intro z
  have h := congrArg (fun u => probe u (slot z).1 (slot z).2) heq
  simpa only [probe_comp _ hb, probe_comp _ hb', probe_square _ (hs z), hc z, hc' z] using h

/-- Injectivity of either common target change yields equality of all entries
on and above the diagonal. Lower-triangle entries are unused by the form. -/
theorem normalized_coefficients_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x))
    (inj : ∀ x y, B x = B y → x = y) (i j : Fin d) (hij : i ≤ j) :
    c i j = c' i j := by
  have eqB := target_change_unique hs hc hc' A q hb hb' h1 h2
  subst B'
  apply coefficients_of_square _ hij
  exact funext fun x => inj _ _ ((h1 x).trans (h2 x).symm)

end Erdos1160Certificate.SquareRecovery

-- Source module BinaryGroup
namespace Erdos1160

/-- A bilinear map between binary vector spaces in bit-vector coordinates. -/
structure BinaryForm (d r : Nat) where
  eval : BitVec d → BitVec d → BitVec r
  left_add : ∀ x y z, eval (x ^^^ y) z = eval x z ^^^ eval y z
  right_add : ∀ x y z, eval x (y ^^^ z) = eval x y ^^^ eval x z

namespace BinaryForm
variable {d r : Nat} (B : BinaryForm d r)
abbrev Carrier (d r : Nat) := BitVec d × BitVec r

@[simp] theorem left_zero (z : BitVec d) : B.eval (0#d) z = 0 := by
  simpa using B.left_add 0 0 z
@[simp] theorem right_zero (x : BitVec d) : B.eval x (0#d) = 0 := by
  simpa using B.right_add x 0 0

def mul (a b : Carrier d r) : Carrier d r :=
  (a.1 ^^^ b.1, (a.2 ^^^ b.2) ^^^ B.eval a.1 b.1)

def inv (a : Carrier d r) : Carrier d r := (a.1, a.2 ^^^ B.eval a.1 a.1)

theorem mul_assoc (a b c : Carrier d r) :
    B.mul (B.mul a b) c = B.mul a (B.mul b c) := by
  apply Prod.ext
  · exact BitVec.xor_assoc _ _ _
  · simp only [mul, B.left_add, B.right_add]
    ac_rfl

@[simp] theorem one_mul (a : Carrier d r) : B.mul (0,0) a = a := by
  simp [mul]
@[simp] theorem mul_one (a : Carrier d r) : B.mul a (0,0) = a := by
  simp [mul]
@[simp] theorem inv_mul (a : Carrier d r) : B.mul (B.inv a) a = (0,0) := by
  apply Prod.ext
  · exact BitVec.xor_self
  · change ((a.2 ^^^ B.eval a.1 a.1) ^^^ a.2) ^^^ B.eval a.1 a.1 = 0
    calc
      _ = (a.2 ^^^ a.2) ^^^ (B.eval a.1 a.1 ^^^ B.eval a.1 a.1) := by ac_rfl
      _ = 0 := by simp
@[simp] theorem mul_inv (a : Carrier d r) : B.mul a (B.inv a) = (0,0) := by
  simp [inv,mul,← BitVec.xor_assoc]
theorem square (a : Carrier d r) : B.mul a a = (0,B.eval a.1 a.1) := by
  simp [mul]
theorem central (w : BitVec r) (a : Carrier d r) :
    B.mul (0,w) a = B.mul a (0,w) := by simp [mul,BitVec.xor_comm]

/-- Closure of the identity under right multiplication by a square. -/
inductive SquareProduct : Carrier d r → Prop
  | one : SquareProduct (0,0)
  | step {x} (hx : SquareProduct x) (y : Carrier d r) :
      SquareProduct (B.mul x (B.mul y y))

theorem squareProduct_fst {x : Carrier d r} (hx : B.SquareProduct x) : x.1 = 0 := by
  induction hx with
  | one => rfl
  | step hx y ih => simp [mul,ih]

/-- Every multiplicative identity-preserving map transports products of squares. -/
theorem map_squareProduct {d' r' : Nat} (C : BinaryForm d' r')
    (f : Carrier d r → Carrier d' r') (hf1 : f (0,0) = (0,0))
    (hfm : ∀ a b, f (B.mul a b) = C.mul (f a) (f b))
    {x : Carrier d r} (hx : B.SquareProduct x) : C.SquareProduct (f x) := by
  induction hx with
  | one => rw [hf1]; exact .one
  | step hx y ih => rw [hfm,hfm]; exact .step ih (f y)

end BinaryForm
end Erdos1160

-- Source module BinaryIso
namespace Erdos1160.BinaryForm
variable {d r e s : Nat} {B : BinaryForm d r} {C : BinaryForm e s}

structure ProductMap (B : BinaryForm d r) (C : BinaryForm e s) where
  toFun : Carrier d r → Carrier e s
  one : toFun (0,0) = (0,0)
  mul : ∀ a b, toFun (B.mul a b) = C.mul (toFun a) (toFun b)

namespace ProductMap
variable (f : ProductMap B C)
def base (x : BitVec d) : BitVec e := (f.toFun (x,0)).1
def fiber (w : BitVec r) : BitVec s := (f.toFun (0,w)).2

theorem on_fiber (h : ∀ w, B.SquareProduct (0,w)) (w : BitVec r) :
    f.toFun (0,w) = (0,f.fiber w) := by
  apply Prod.ext
  · exact C.squareProduct_fst (B.map_squareProduct C f.toFun f.one f.mul (h w))
  · rfl

theorem first_coord (h : ∀ w, B.SquareProduct (0,w)) (x : BitVec d) (w : BitVec r) :
    (f.toFun (x,w)).1 = f.base x := by
  have split : B.mul (x,0) (0,w) = (x,w) := by simp [BinaryForm.mul]
  rw [← split,f.mul,f.on_fiber h]
  simp [BinaryForm.mul,base]

theorem base_add (h : ∀ w, B.SquareProduct (0,w)) (x y : BitVec d) :
    f.base (x ^^^ y) = f.base x ^^^ f.base y := by
  have eq := congrArg Prod.fst (f.mul (x,0) (y,0))
  simpa only [BinaryForm.mul, BitVec.zero_xor, f.first_coord h] using eq

theorem fiber_add (h : ∀ w, B.SquareProduct (0,w)) (u v : BitVec r) :
    f.fiber (u ^^^ v) = f.fiber u ^^^ f.fiber v := by
  have eq := congrArg Prod.snd (f.mul (0,u) (0,v))
  rw [f.on_fiber h u, f.on_fiber h v] at eq
  simpa [BinaryForm.mul,fiber] using eq

theorem square_relation (x : BitVec d) :
    f.fiber (B.eval x x) = C.eval (f.base x) (f.base x) := by
  have eq := congrArg Prod.snd (f.mul (x,0) (x,0))
  simpa only [B.square,C.square,base,fiber] using eq

theorem base_leftInverse (g : ProductMap C B)
    (hg : ∀ w, C.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (x : BitVec d) : g.base (f.base x) = x := by
  have eq := congrArg Prod.fst (hi (x,0))
  exact (g.first_coord hg (f.toFun (x,0)).1 (f.toFun (x,0)).2).symm.trans eq

theorem fiber_leftInverse (g : ProductMap C B)
    (hb : ∀ w, B.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (w : BitVec r) : g.fiber (f.fiber w) = w := by
  have eq := congrArg Prod.snd (hi (0,w))
  rw [f.on_fiber hb] at eq
  exact eq

end ProductMap
end Erdos1160.BinaryForm

-- Source module TriangularForm
namespace Erdos1160Certificate.TriangularForm

open Erdos1160 SquareRecovery

def unpack {n : Nat} (w : BitVec n) : Vec n := fun i => w.getLsbD i.val

def pack {n : Nat} (v : Vec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn v)).cast List.length_ofFn

@[simp] theorem unpack_pack {n : Nat} (v : Vec n) : unpack (pack v) = v := by
  funext i
  have hi : i.val < (List.ofFn v).length := by simp
  simp only [unpack, pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

@[simp] theorem pack_unpack {n : Nat} (w : BitVec n) : pack (unpack w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact congrFun (unpack_pack (unpack w)) ⟨i,hi⟩

@[simp] theorem unpack_xor {n : Nat} (x y : BitVec n) :
    unpack (x ^^^ y) = plus (unpack x) (unpack y) := by
  funext i; simp [unpack, plus]

@[simp] theorem pack_plus {n : Nat} (v w : Vec n) :
    pack (plus v w) = pack v ^^^ pack w := by
  rw [← pack_unpack (pack v ^^^ pack w)]
  simp only [unpack_xor, unpack_pack]

/-- The coefficient construction realizes the bilinear form used in the
twisted group product, with the triangular convention on i and j. -/
def form {d r : Nat} (c : Fin d → Fin d → Vec r) : BinaryForm d r where
  eval x y := pack (pairing c (unpack x) (unpack y))
  left_add x y z := by simp [pairing_left]
  right_add x y z := by simp [pairing_right]

theorem square_eval {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) :
    (form c).eval (pack x) (pack x) = pack (squareMap c x) := by
  simp [form, squareMap]

theorem recover_coefficient {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d, (form c).eval x x = (form c').eval x x)
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply coefficients_of_square _ hij
  funext x
  have e := congrArg unpack (h (pack x))
  simpa only [square_eval, unpack_pack] using e

theorem recover_from_group_squares {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d,
      (form c).mul (x,0) (x,0) = (form c').mul (x,0) (x,0))
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply recover_coefficient _ hij
  intro x
  simpa only [BinaryForm.square] using congrArg Prod.snd (h x)

end Erdos1160Certificate.TriangularForm

-- Source module BasisTag
namespace Erdos1160Certificate.BasisTag

open SquareRecovery TriangularForm

private theorem posWidth {d e : Nat} (k : Fin (d*e)) : 0 < e := by
  cases e with
  | zero => simpa using k.isLt
  | succ n => omega

def row {d e : Nat} (k : Fin (d*e)) : Fin d :=
  ⟨k.val/e, (Nat.div_lt_iff_lt_mul (posWidth k)).mpr k.isLt⟩

def col {d e : Nat} (k : Fin (d*e)) : Fin e :=
  ⟨k.val%e, Nat.mod_lt _ (posWidth k)⟩

def cell {d e : Nat} (i : Fin d) (j : Fin e) : Fin (d*e) :=
  ⟨i.val*e + j.val, calc
    i.val*e + j.val < i.val*e + e := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*e := (Nat.succ_mul _ _).symm
    _ ≤ d*e := Nat.mul_le_mul_right _ i.isLt⟩

@[simp] theorem row_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    row (cell i j) = i := by
  apply Fin.ext
  change (i.val*e+j.val)/e = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem col_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    col (cell i j) = j := Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

/-- One stored bit for each coordinate of each basis image. -/
def tag {d e : Nat} (f : Vec d → Vec e) : BitVec (d*e) :=
  pack (fun k => f (basis (row k)) (col k))

@[simp] theorem decode_cell {d e : Nat} (f : Vec d → Vec e) (i : Fin d) (j : Fin e) :
    unpack (tag f) (cell i j) = f (basis i) j := by
  simp [tag]

theorem basis_images_of_tag {d e : Nat} {f g : Vec d → Vec e}
    (h : tag f = tag g) (i : Fin d) : f (basis i) = g (basis i) := by
  funext j
  simpa only [decode_cell] using congrArg (fun w => unpack w (cell i j)) h

theorem additive_tag_injective {d e : Nat} {f g : Vec d → Vec e}
    (hf : Additive f) (hg : Additive g) (h : tag f = tag g) : f = g :=
  additive_eq_of_basis hf hg (basis_images_of_tag h)

/-- The bit-vector version consumes the quotient-change function directly. -/
def wordTag {d e : Nat} (f : BitVec d → BitVec e) : BitVec (d*e) :=
  tag (fun x => unpack (f (pack x)))

theorem word_basis_of_tag {d e : Nat} {f g : BitVec d → BitVec e}
    (h : wordTag f = wordTag g) (i : Fin d) :
    f (pack (basis i)) = g (pack (basis i)) := by
  have hi := basis_images_of_tag (f:=fun x => unpack (f (pack x)))
    (g:=fun x => unpack (g (pack x))) h i
  simpa only [pack_unpack] using congrArg pack hi

theorem word_tag_injective {d e : Nat} {f g : BitVec d → BitVec e}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) (h : wordTag f = wordTag g) : f = g := by
  have eq := additive_tag_injective
    (f:=fun x => unpack (f (pack x))) (g:=fun x => unpack (g (pack x)))
    (fun x y => by simp [hf]) (fun x y => by simp [hg]) h
  funext w
  have out := congrArg pack (congrFun eq (unpack w))
  simpa only [pack_unpack] using out

end Erdos1160Certificate.BasisTag

-- Source module SquareSubgroup
namespace Erdos1160.BinaryForm
variable {d r : Nat} (B : BinaryForm d r)

/-- The additive span of all values of the quadratic square map. -/
inductive SquareSpan : BitVec r → Prop
  | zero : SquareSpan 0
  | addValue {w} (hw : SquareSpan w) (x : BitVec d) :
      SquareSpan (w ^^^ B.eval x x)

theorem span_iff_product (w : BitVec r) : B.SquareSpan w ↔ B.SquareProduct (0,w) := by
  constructor
  · intro h
    induction h with
    | zero => exact .one
    | addValue hw x ih =>
      simpa [B.square,BinaryForm.mul] using SquareProduct.step ih (x,0)
  · intro h
    have gen : ∀ z, B.SquareProduct z → B.SquareSpan z.2 := by
      intro z hz
      induction hz with
      | one => exact .zero
      | step hx y ih =>
        rw [B.square]
        simpa [BinaryForm.mul] using SquareSpan.addValue ih y.1
    exact gen _ h

theorem span_add {x y} (hx : B.SquareSpan x) (hy : B.SquareSpan y) :
    B.SquareSpan (x ^^^ y) := by
  induction hy with
  | zero => simpa using hx
  | addValue h z ih => simpa only [BitVec.xor_assoc] using SquareSpan.addValue ih z

theorem span_value (x : BitVec d) : B.SquareSpan (B.eval x x) := by
  simpa using SquareSpan.addValue (B:=B) .zero x

theorem span_polarization (x y : BitVec d) :
    B.SquareSpan ((B.eval (x ^^^ y) (x ^^^ y) ^^^ B.eval x x) ^^^ B.eval y y) :=
  B.span_add (B.span_add (B.span_value _) (B.span_value _)) (B.span_value _)

theorem product_iff_zero_first (hspan : ∀ w, B.SquareSpan w) (z : Carrier d r) :
    B.SquareProduct z ↔ z.1=0 := by
  constructor
  · exact B.squareProduct_fst
  · obtain ⟨x,w⟩ := z
    intro h
    change x=0 at h
    subst x
    exact (B.span_iff_product w).mp (hspan w)

def prefixValue (w : BitVec r) : Nat → BitVec r
  | 0 => 0
  | k+1 => if w.getLsbD k then prefixValue w k ^^^ BitVec.twoPow r k else prefixValue w k

private theorem prefix_bit (w : BitVec r) (k j : Nat) (hk : k ≤ r) :
    (prefixValue w k).getLsbD j = (if j<k then w.getLsbD j else false) := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have h := ih (by omega)
    have hkr : k<r := by omega
    by_cases eq : k=j
    · subst j
      have h0 : (prefixValue w k).getLsbD k = false := by simpa only [Nat.lt_irrefl, if_false] using h
      rw [prefixValue]
      cases hb : w.getLsbD k <;> simp only [Bool.false_eq_true, if_false, if_true,
        BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, h0, hkr, decide_true, Bool.and_self,
        Bool.false_xor, Nat.lt_succ_self]
    · have hlt : (j<k+1) = (j<k) := propext (by omega)
      cases hb : w.getLsbD k <;> simp [prefixValue,h,hb,eq,hlt,BitVec.getLsbD_twoPow]

theorem span_all_of_basis (h : ∀ j : Fin r, B.SquareSpan (BitVec.twoPow r j.val))
    (w : BitVec r) : B.SquareSpan w := by
  have inside (k : Nat) (hk : k ≤ r) : B.SquareSpan (prefixValue w k) := by
    induction k with
    | zero => exact .zero
    | succ k ih =>
      simp only [prefixValue]
      split
      · exact B.span_add (ih (by omega)) (h ⟨k,by omega⟩)
      · exact ih (by omega)
  have he : prefixValue w r = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj] using prefix_bit w r j (Nat.le_refl r)
  exact he ▸ inside r (Nat.le_refl r)

end Erdos1160.BinaryForm

-- Source module NormalizedSquares
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery

theorem pack_basis {r} (j : Fin r) : pack (basis j) = BitVec.twoPow r j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrFun (unpack_pack (basis j)) ⟨i,hi⟩
  change (pack (basis j)).getLsbD i = decide ((⟨i,hi⟩ : Fin r) = j) at e
  rw [e,BitVec.getLsbD_twoPow]
  simp [j.isLt,Fin.ext_iff,eq_comm]

theorem coefficientInSpan {d r} (c : Fin d → Fin d → Vec r) (i j : Fin d)
    (h : i ≤ j) : (form c).SquareSpan (pack (c i j)) := by
  if eq : i=j then
    subst j
    rw [← diagonal c i,←square_eval]
    exact (form c).span_value _
  else
    have hlt : i<j := by omega
    rw [←offDiagonal c i j hlt,pack_plus,pack_plus,←square_eval,←square_eval,←square_eval,pack_plus]
    exact (form c).span_polarization _ _

theorem normalized_squares {d r} {c : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (w : BitVec r) : (form c).SquareProduct (0,w) := by
  apply ((form c).span_iff_product w).mp
  apply (form c).span_all_of_basis
  intro j
  rw [←pack_basis, ← hc j]
  exact coefficientInSpan c _ _ (hs j)

end Erdos1160Certificate.TriangularForm

-- Source module GroupOrbit
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery
variable {d r e s : Nat}

def change {u v : Nat} (f : BitVec u → BitVec v) (x : Vec u) : Vec v :=
  unpack (f (pack x))

theorem change_additive {u v : Nat} (f : BitVec u → BitVec v)
    (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : Additive (change f) := by
  intro x y
  simp [change, h]

/-- For two normalized group codes mapped isomorphically to one reference
group, giving the same base map on the d coordinate vectors is sufficient
to identify all used coefficients. -/
theorem coefficients_of_equal_base_tag {c c' : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (hc' : Normalized slot c')
    {C : BinaryForm e s} (f : (form c).ProductMap C) (g : (form c').ProductMap C)
    (hf : ∀ x y, f.toFun x = f.toFun y → x = y)
    (tag : ∀ i, f.base (pack (basis i)) = g.base (pack (basis i)))
    (i j : Fin d) (hij : i ≤ j) : c i j = c' i j := by
  have hsc := normalized_squares hs hc
  have hsg := normalized_squares hs hc'
  have eqA : change f.base = change g.base := by
    apply additive_eq_of_basis (change_additive _ (f.base_add hsc)) (change_additive _ (g.base_add hsg))
    intro k
    exact congrArg unpack (tag k)
  let q := fun y : Vec e => unpack (C.eval (pack y) (pack y))
  have rel {c₁ : Fin d → Fin d → Vec r} (F : (form c₁).ProductMap C) (x : Vec d) :
      change F.fiber (squareMap c₁ x) = q (change F.base x) := by
    have h := congrArg unpack (F.square_relation (pack x))
    simpa only [square_eval,change,q,pack_unpack] using h
  apply normalized_coefficients_unique hs hc hc' (change f.base) q
      (change_additive _ (f.fiber_add hsc)) (change_additive _ (g.fiber_add hsg))
      (rel f) (fun x => eqA ▸ rel g x) _ i j hij
  intro x y h
  have he : f.fiber (pack x) = f.fiber (pack y) := by
    simpa [change] using congrArg pack h
  have hpair : f.toFun (0,pack x) = f.toFun (0,pack y) := by
    rw [f.on_fiber hsc, f.on_fiber hsc, he]
  have ht := congrArg (fun z : BinaryForm.Carrier d r => unpack z.2) (hf _ _ hpair)
  simpa using ht

end Erdos1160Certificate.TriangularForm

-- Source module CountingBridge
namespace BinaryCounting

/-- Coordinates of a binary r-by-(r+s) matrix with a fixed identity block.
The free columns are packed into the bit vector in column-major order. -/
def entry {r s : Nat} (w : BitVec (s*r)) (row : Fin r) :
    (Fin r ⊕ Fin s) → Bool
  | .inl i => decide (row = i)
  | .inr j => w.getLsbD (j.val*r + row.val)

theorem identity_block {r s : Nat} (w : BitVec (s*r)) (i j : Fin r) :
    entry w i (.inl j) = decide (i = j) := rfl

theorem recover_word {r s : Nat} {u v : BitVec (s*r)}
    (same : ∀ i j, entry u i j = entry v i j) : u = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro t ht
  have hr : 0 < r := by
    cases r with
    | zero => simp at ht
    | succ r => omega
  let i : Fin r := ⟨t % r, Nat.mod_lt _ hr⟩
  let j : Fin s := ⟨t / r, (Nat.div_lt_iff_lt_mul hr).mpr ht⟩
  have hid : j.val * r + i.val = t := by
    simpa [i, j, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div t r)
  simpa [entry, hid] using same i (.inr j)

/-- A finite cover by classes with at most slots possible decodings per
class can contain at most classes*slots different codes. -/
theorem covering_count (codes classes slots : Nat) (decode : Nat → Nat → Nat)
    (cover : ∀ x < codes, ∃ i < classes, ∃ j < slots, decode i j = x) :
    codes ≤ classes*slots := by
  let occupants := fun i => (List.range slots).map (decode i)
  have hlen (xs : List Nat) : (xs.flatMap occupants).length = xs.length*slots := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, occupants, ih, Nat.succ_mul, Nat.add_comm]
  have incl : List.range codes ⊆ (List.range classes).flatMap occupants := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := cover x (List.mem_range.mp hx)
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  simpa [hlen] using (List.nodup_range.length_le_of_subset incl)

/-- If a normal form for a class and a d-by-d change of coordinates
reconstruct every normalized coefficient matrix, then the classes are
numerous enough to support all the free coefficients. -/
theorem normalized_code_orbit_bound (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r) ≤ classes*2^(d*d) := by
  apply covering_count _ _ _ (fun c n => (restore c (BitVec.ofNat (d*d) n)).toNat)
  intro x hx
  obtain ⟨c,hc,change,hchange⟩ := h (BitVec.ofNat (s*r) x)
  refine ⟨c, hc, change.toNat, change.isLt, ?_⟩
  simpa [Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat (recover_word hchange)

theorem class_count_lower (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r - d*d) ≤ classes := by
  by_cases hdim : d*d ≤ s*r
  · apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (d*d))).mp
    rw [← Nat.pow_add, Nat.sub_add_cancel hdim]
    exact normalized_code_orbit_bound r s d classes restore h
  · obtain ⟨c, hc, _⟩ := h 0
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.pow_zero]
    omega

/-- Reconstruction need not be explicit. It suffices to assign each code a class and
a basis word such that two codes with both tags equal agree in every coefficient. -/
theorem class_count_of_unique_tag (r s d classes : Nat)
    (label : BitVec (s*r) → Fin classes)
    (tag : BitVec (s*r) → BitVec (d*d))
    (unique : ∀ u v, label u = label v → tag u = tag v →
      ∀ i j, entry u i j = entry v i j) :
    2^(s*r - d*d) ≤ classes := by
  classical
  let restore := fun (c : Nat) (a : BitVec (d*d)) =>
    if h : ∃ w, (label w).val=c ∧ tag w=a then Classical.choose h else 0
  apply class_count_lower r s d classes restore
  intro w
  refine ⟨(label w).val, (label w).isLt, tag w, ?_⟩
  have existsWord : ∃ x, (label x).val = (label w).val ∧ tag x = tag w := ⟨w, rfl, rfl⟩
  dsimp only [restore]
  rw [dif_pos existsWord]
  obtain ⟨hlabel, htag⟩ := Classical.choose_spec existsWord
  exact unique _ _ (Fin.ext hlabel) htag

end BinaryCounting

-- Source module BinaryMathlib
namespace Erdos1160.BinaryForm

/-- The group carrier remembers which binary form twists its multiplication. -/
def GroupCarrier {d r : Nat} (_ : BinaryForm d r) := Carrier d r

instance groupCarrierGroup {d r : Nat} (B : BinaryForm d r) : Group (GroupCarrier B) where
  mul := B.mul
  mul_assoc := B.mul_assoc
  one := (0, 0)
  one_mul := B.one_mul
  mul_one := B.mul_one
  inv := B.inv
  inv_mul_cancel := B.inv_mul

end Erdos1160.BinaryForm

-- Source module MulEquivBridge
namespace Erdos1160.BinaryForm

variable {d r e s : ℕ} {B : BinaryForm d r} {C : BinaryForm e s}

/-- The coordinate map obtained by forgetting the inverse of a group isomorphism. -/
def productMapOfMulEquiv (f : B.GroupCarrier ≃* C.GroupCarrier) : ProductMap B C where
  toFun := f
  one := f.map_one
  mul := f.map_mul

@[simp] theorem inverse_productMap_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier d r) :
    (productMapOfMulEquiv f.symm).toFun ((productMapOfMulEquiv f).toFun x) = x :=
  f.symm_apply_apply x

@[simp] theorem productMap_inverse_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier e s) :
    (productMapOfMulEquiv f).toFun ((productMapOfMulEquiv f.symm).toFun x) = x :=
  f.apply_symm_apply x

theorem equiv_base_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hC : ∀ w, C.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).base (productMapOfMulEquiv f).base :=
  (productMapOfMulEquiv f).base_leftInverse (productMapOfMulEquiv f.symm) hC
    (inverse_productMap_apply f)

theorem equiv_fiber_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hB : ∀ w, B.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).fiber (productMapOfMulEquiv f).fiber :=
  (productMapOfMulEquiv f).fiber_leftInverse (productMapOfMulEquiv f.symm) hB
    (inverse_productMap_apply f)

end Erdos1160.BinaryForm

-- Source module CodeFamily
namespace Erdos1160Certificate.CodeFamily
open Erdos1160 SquareRecovery TriangularForm

abbrev Positions (d : ℕ) := {u : Fin d × Fin d // u.1 ≤ u.2}
abbrev Layout (d r t : ℕ) := (Fin r ⊕ Fin t) ≃ Positions d

variable {d r t : ℕ} (layout : Layout d r t)

def coefficients (word : BitVec (t*r)) (i j : Fin d) : Vec r :=
  fun k => if h : i ≤ j then BinaryCounting.entry word k (layout.symm ⟨(i,j),h⟩) else false

theorem at_position (w : BitVec (t*r)) (col : Fin r ⊕ Fin t) (k : Fin r) :
    coefficients layout w (layout col).val.1 (layout col).val.2 k = BinaryCounting.entry w k col := by
  unfold coefficients
  rw [dif_pos (layout col).property]
  have h : (⟨((layout col).val.1,(layout col).val.2),(layout col).property⟩ : Positions d) =
      layout col := rfl
  simp only [h,Equiv.symm_apply_apply]

def slot (k : Fin r) := (layout (.inl k)).val

theorem normalized (w : BitVec (t*r)) : Normalized (slot layout) (coefficients layout w) := by
  intro z
  funext k
  exact at_position layout w (.inl z) k

theorem recover_entries {u v : BitVec (t*r)}
    (h : ∀ i j : Fin d, i≤j → coefficients layout u i j = coefficients layout v i j)
    (row : Fin r) (col : Fin r ⊕ Fin t) :
    BinaryCounting.entry u row col = BinaryCounting.entry v row col := by
  rw [← at_position layout u col row,← at_position layout v col row]
  exact congrFun (h _ _ (layout col).property) row

theorem words_of_equivalences {u v : BitVec (t*r)} {C : BinaryForm d r}
    (f : (form (coefficients layout u)).GroupCarrier ≃* C.GroupCarrier)
    (g : (form (coefficients layout v)).GroupCarrier ≃* C.GroupCarrier)
    (hbase : ∀ i, (BinaryForm.productMapOfMulEquiv f).base (pack (basis i)) =
                   (BinaryForm.productMapOfMulEquiv g).base (pack (basis i))) :
    u=v := by
  apply BinaryCounting.recover_word
  apply recover_entries layout
  exact coefficients_of_equal_base_tag (fun z => (layout (.inl z)).property)
    (normalized layout u) (normalized layout v)
    (BinaryForm.productMapOfMulEquiv f) (BinaryForm.productMapOfMulEquiv g) f.injective hbase

/-- Any cover of the normalized family by these isomorphism-class
representatives needs at least the stated number of representatives. -/
theorem representative_count (classes : ℕ) (rep : Fin classes → BinaryForm d r)
    (label : BitVec (t*r) → Fin classes)
    (iso : ∀ w, (form (coefficients layout w)).GroupCarrier ≃* (rep (label w)).GroupCarrier) :
    2^(t*r-d*d) ≤ classes := by
  let tag := fun w => BasisTag.wordTag (BinaryForm.productMapOfMulEquiv (iso w)).base
  apply BinaryCounting.class_count_of_unique_tag r t d classes label tag
  intro u v hl ht
  have compare {k l : Fin classes} (he : k=l)
      (f : (form (coefficients layout u)).GroupCarrier ≃* (rep k).GroupCarrier)
      (g : (form (coefficients layout v)).GroupCarrier ≃* (rep l).GroupCarrier)
      (eqtag : BasisTag.wordTag (BinaryForm.productMapOfMulEquiv f).base =
               BasisTag.wordTag (BinaryForm.productMapOfMulEquiv g).base) : u=v := by
    subst l
    exact words_of_equivalences layout f g (BasisTag.word_basis_of_tag eqtag)
  have hv := compare hl (iso u) (iso v) ht
  subst v
  intro _ _
  rfl

end Erdos1160Certificate.CodeFamily

-- Source module SquareMapLower
namespace Erdos1160Certificate
open Erdos1160 TriangularForm CodeFamily OfficialCount

private def bitsEquivFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private local instance bitsFinite (n : ℕ) : Finite (BitVec n) :=
  Finite.of_equiv (Fin (2^n)) (bitsEquivFin n).symm

private local instance groupFinite {d r : ℕ} (B : BinaryForm d r) :
    Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

private theorem groupCard {d r : ℕ} (B : BinaryForm d r) : Nat.card B.GroupCarrier = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitsEquivFin d), Nat.card_congr (bitsEquivFin r)]
  simp [Nat.pow_add]

/-- The right hand side is the explicit definition of the official finite-group count. -/
theorem normalized_square_lower (d r t : ℕ) (h : r+t=d*(d+1)/2) :
    2^(t*r-d*d) ≤ (classesOfOrder (2^(d+r))).ncard := by
  classical
  let layout := triangularSlotEquiv d r t h
  let family := fun w : BitVec (t*r) => form (coefficients layout w)
  let F := fun w : BitVec (t*r) => FiniteGrp.of (family w).GroupCarrier
  have orbitBound : 2^(t*r-d*d) ≤ (familyClasses F).ncard := by
    apply representative_count layout _ (fun j => family (representative F j)) (label F)
    intro w
    exact toRepresentative F w
  exact orbitBound.trans (family_count_le F _ (fun w => groupCard (family w)))

end Erdos1160Certificate

-- Source module SquareMax
namespace Erdos1160Certificate

open OfficialCount

/-- The range includes invalid square-space ranks. For those the truncated
exponent is zero, and the zero-center construction supplies one group. -/
theorem square_sup_lower (m : ℕ) :
    2 ^ ((Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2) ≤
      (classesOfOrder (2^m)).ncard := by
  let f := fun d : ℕ => (m-d) * (d*(d+1)/2-(m-d)) - d^2
  change 2 ^ (Finset.range (m+1)).sup f ≤ _
  obtain ⟨d, hd, heq⟩ := Finset.exists_mem_eq_sup (Finset.range (m+1))
    ⟨0, Finset.mem_range.mpr (by omega)⟩ f
  rw [heq]
  have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  let r := m-d
  let D := d*(d+1)/2
  change 2^(r*(D-r)-d^2) ≤ _
  by_cases hr : r ≤ D
  · have a := normalized_square_lower d r (D-r) (by change r+(D-r)=D; omega)
    have hdr : d + r = m := by dsimp [r]; omega
    simpa only [hdr, Nat.mul_comm (D-r) r, Nat.pow_two] using a
  · have hzero : D-r=0 := Nat.sub_eq_zero_of_le (by omega)
    simpa only [hzero, Nat.mul_zero, Nat.zero_sub, Nat.pow_zero] using
      (show 1 ≤ (classesOfOrder (2^m)).ncard from by
        simpa using normalized_square_lower m 0 (m*(m+1)/2) (by simp))

/-- Combines the range supremum with any independent rank-based group count
in exactly the form specified by the reduction's H2. -/
theorem square_max_lower (m : ℕ) (hrank : m ≤ (classesOfOrder (2^m)).ncard) :
    (let exponent := (Finset.range (m + 1)).sup fun d =>
      let r := m - d
      r * (d * (d + 1) / 2 - r) - d ^ 2
     max m (2 ^ exponent)) ≤ (classesOfOrder (2^m)).ncard :=
  max_le hrank (square_sup_lower m)

end Erdos1160Certificate


namespace Erdos1160R2H4R1H2

open CategoryTheory Erdos1160
open scoped BigOperators commutatorElement Pointwise

private lemma card_lt_of_lt {G : Type*} [Group G] [Finite G] {H K : Subgroup G} (hlt : H < K) :
    Nat.card H < Nat.card K :=
  lt_of_le_of_ne (Subgroup.card_le_of_le hlt.le) fun heq =>
    hlt.ne (Subgroup.eq_of_le_of_card_ge hlt.le heq.ge)

private lemma mem_sylow_smul_iff {G : Type*} [Group G] {p : ℕ} (g x : G) (R : Sylow p G) :
    x ∈ (g • R).toSubgroup ↔ g⁻¹ * x * g ∈ R.toSubgroup := by
  change x ∈ (↑(g • R) : Subgroup G) ↔ _
  rw [Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]
  simp [MulAut.conj_apply]

private lemma normal_map_subtype_of_characteristic {G : Type*} [Group G]
    (A : Subgroup G) [hA : A.Normal] (K : Subgroup A) (hK : K.Characteristic) :
    (K.map A.subtype).Normal := by
  constructor
  rintro _ ⟨k, hk, rfl⟩ g
  let φ : MulAut A :=
    { toFun := fun a => ⟨g * a.1 * g⁻¹, hA.conj_mem a.1 a.2 g⟩
      invFun := fun a => ⟨g⁻¹ * a.1 * g, by simpa [inv_inv] using hA.conj_mem a.1 a.2 g⁻¹⟩
      left_inv := fun a => Subtype.ext (by group)
      right_inv := fun a => Subtype.ext (by group)
      map_mul' := fun a b => Subtype.ext (by change g * (a.1 * b.1) * g⁻¹ = (g * a.1 * g⁻¹) * (g * b.1 * g⁻¹); group) }
  have hfix : K.comap φ.symm.toMonoidHom = K := hK.fixed φ.symm
  have hmem : φ k ∈ K := by
    rw [← hfix]
    change φ.symm (φ k) ∈ K
    simpa using hk
  exact ⟨φ k, hmem, rfl⟩

/-! ### Part 1: Every finite group of order `2 ^ a * p` (`p` odd prime) is solvable -/

private lemma card_dvd_two_pow_mul_prime {n a p : ℕ} (hp : p.Prime) (hodd : Odd p)
    (hdvd : n ∣ 2 ^ a * p) :
    (∃ b ≤ a, n = 2 ^ b) ∨ (∃ b ≤ a, n = 2 ^ b * p) := by
  have h2p : Nat.Coprime (2 ^ a) p := by
    apply Nat.Coprime.pow_left
    exact (hp.coprime_iff_not_dvd.mpr fun h => by
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
      subst this; exact (Nat.not_odd_iff_even.mpr even_two) hodd).symm
  by_cases hp_n : p ∣ n
  · obtain ⟨k, rfl⟩ := hp_n
    have hk : k ∣ 2 ^ a := by
      rw [mul_comm (2 ^ a) p] at hdvd
      exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
    obtain ⟨b, hba, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hk
    exact Or.inr ⟨b, hba, mul_comm p (2 ^ b)⟩
  · have hn : n ∣ 2 ^ a := (hp.coprime_iff_not_dvd.mpr hp_n).symm.dvd_of_dvd_mul_right hdvd
    obtain ⟨b, hba, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hn
    exact Or.inl ⟨b, hba, rfl⟩

private lemma sylow2_card_eq_two_pow {G : Type*} [Group G] [Finite G] {a p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hcard : Nat.card G = 2 ^ a * p) (P : Sylow 2 G) :
    Nat.card P = 2 ^ a := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (Nat.card G).factorization 2 = a := by
    rw [hcard, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    have hne : p ≠ 2 := by
      intro h; subst h; exact (Nat.not_odd_iff_even.mpr even_two) hodd
    rw [hp.factorization, Finsupp.single_eq_of_ne hne.symm, add_zero]
  rw [P.card_eq_multiplicity, hfac]

private lemma sylowP_card_eq_prime {G : Type*} [Group G] [Finite G] {a p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hcard : Nat.card G = 2 ^ a * p) (S : Sylow p G) :
    Nat.card S = p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hfac : (Nat.card G).factorization p = 1 := by
    rw [hcard, Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply,
      hp.factorization_self]
    have hne : 2 ≠ p := by
      intro h; subst h; exact (Nat.not_odd_iff_even.mpr even_two) hodd
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_of_ne hne.symm, zero_add]
  rw [S.card_eq_multiplicity, hfac, pow_one]

private lemma not_simple_two_pow_mul_prime {G : Type*} [Group G] [Finite G] {a p : ℕ}
    (ha : 1 ≤ a) (hp : p.Prime) (hodd : Odd p) (hcard : Nat.card G = 2 ^ a * p)
    (hsimple : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤) : False := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fintype G := Fintype.ofFinite G
  haveI : Fintype (Sylow 2 G) := Fintype.ofFinite _
  haveI : Fintype (Sylow p G) := Fintype.ofFinite _
  -- Step 1: n_2(G) = p
  have hn2_dvd : Nat.card (Sylow 2 G) ∣ p := by
    obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hidx : P₀.toSubgroup.index = p := by
      have hm := Subgroup.card_mul_index P₀.toSubgroup
      rw [sylow2_card_eq_two_pow hp hodd hcard P₀, hcard] at hm
      exact Nat.eq_of_mul_eq_mul_left (by positivity) hm
    rw [← hidx]
    exact Sylow.card_dvd_index P₀
  have hn2_ne_one : Nat.card (Sylow 2 G) ≠ 1 := by
    intro h1
    haveI : Subsingleton (Sylow 2 G) := (Nat.card_eq_one_iff_unique.mp h1).1
    obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow 2 G))
    have hnorm : P₀.toSubgroup.Normal := Sylow.normal_of_subsingleton P₀
    rcases hsimple P₀.toSubgroup hnorm with hbot | htop
    · have hc := sylow2_card_eq_two_pow hp hodd hcard P₀
      rw [hbot, Subgroup.card_bot] at hc
      have : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
      omega
    · have hc := sylow2_card_eq_two_pow hp hodd hcard P₀
      rw [htop, Subgroup.card_top, hcard] at hc
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith [pow_pos (by decide : 0 < 2) a]
  have hn2_eq : Nat.card (Sylow 2 G) = p :=
    (hp.eq_one_or_self_of_dvd _ hn2_dvd).resolve_left hn2_ne_one
  -- Step 2: pick distinct P₁ ≠ P₂ maximizing |P₁ ⊓ P₂|
  let pairs : Finset (Sylow 2 G × Sylow 2 G) :=
    Finset.univ.filter fun q => q.1 ≠ q.2
  have hpairs_ne : pairs.Nonempty := by
    have hlt : 1 < Nat.card (Sylow 2 G) := by rw [hn2_eq]; exact hp.one_lt
    haveI : Nontrivial (Sylow 2 G) := Finite.one_lt_card_iff_nontrivial.mp hlt
    obtain ⟨P₁, P₂, hne⟩ := exists_pair_ne (Sylow 2 G)
    exact ⟨(P₁, P₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  obtain ⟨⟨P₁, P₂⟩, hmem, hmax⟩ :=
    Finset.exists_max_image pairs (fun q => Nat.card ↥(q.1.toSubgroup ⊓ q.2.toSubgroup)) hpairs_ne
  have hne12 : P₁ ≠ P₂ := (Finset.mem_filter.mp hmem).2
  set D : Subgroup G := P₁.toSubgroup ⊓ P₂.toSubgroup
  have hmax' : ∀ Q₁ Q₂ : Sylow 2 G, Q₁ ≠ Q₂ →
      Nat.card ↥(Q₁.toSubgroup ⊓ Q₂.toSubgroup) ≤ Nat.card D :=
    fun Q₁ Q₂ hne => hmax (Q₁, Q₂) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  -- Step 3: case split D = ⊥ vs D ≠ ⊥
  by_cases hDbot : D = ⊥
  · -- Subcase D = ⊥: all distinct Sylow 2-subgroups intersect trivially
    have htriv : ∀ Q₁ Q₂ : Sylow 2 G, Q₁ ≠ Q₂ → Q₁.toSubgroup ⊓ Q₂.toSubgroup = ⊥ := by
      intro Q₁ Q₂ hne
      have hle := hmax' Q₁ Q₂ hne
      rw [hDbot, Subgroup.card_bot] at hle
      have hpos : 0 < Nat.card ↥(Q₁.toSubgroup ⊓ Q₂.toSubgroup) := Nat.card_pos
      have heq1 : Nat.card ↥(Q₁.toSubgroup ⊓ Q₂.toSubgroup) = 1 := by omega
      exact Subgroup.eq_bot_of_card_eq _ heq1
    -- Count elements of ⋃ Q, (Q \ {1})
    let U : Finset G := Finset.univ.biUnion fun Q : Sylow 2 G =>
      (Finset.univ.filter fun g : G => g ∈ Q.toSubgroup ∧ g ≠ 1)
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sylow 2 G)))
        (fun Q : Sylow 2 G => Finset.univ.filter fun g : G => g ∈ Q.toSubgroup ∧ g ≠ 1) := by
      intro Q₁ _ Q₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg2
      have hin : g ∈ Q₁.toSubgroup ⊓ Q₂.toSubgroup := ⟨hg1.1, hg2.1⟩
      rw [htriv Q₁ Q₂ hne, Subgroup.mem_bot] at hin
      exact hg1.2 hin
    have hUcard : U.card = p * (2 ^ a - 1) := by
      rw [Finset.card_biUnion hdisj]
      have heach : ∀ Q : Sylow 2 G,
          (Finset.univ.filter fun g : G => g ∈ Q.toSubgroup ∧ g ≠ 1).card = 2 ^ a - 1 := by
        intro Q
        have hQ : (Finset.univ.filter fun g : G => g ∈ Q.toSubgroup).card = 2 ^ a := by
          have h1 : (Finset.univ.filter fun g : G => g ∈ Q.toSubgroup).card = Nat.card Q := by
            rw [Nat.card_eq_fintype_card]
            exact (Fintype.card_subtype (fun g : G => g ∈ Q.toSubgroup)).symm
          rw [h1]
          exact sylow2_card_eq_two_pow hp hodd hcard Q
        have h1mem : (1 : G) ∈ Finset.univ.filter fun g : G => g ∈ Q.toSubgroup := by
          simp [Q.toSubgroup.one_mem]
        have hsub : (Finset.univ.filter fun g : G => g ∈ Q.toSubgroup ∧ g ≠ 1) =
            (Finset.univ.filter fun g : G => g ∈ Q.toSubgroup).erase 1 := by
          ext g; simp [and_comm]
        rw [hsub, Finset.card_erase_of_mem h1mem, hQ]
      simp only [heach, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        hn2_eq]
    have h1notU : (1 : G) ∉ U := by
      simp [U]
    let U1 : Finset G := insert 1 U
    have hU1card : U1.card = p * (2 ^ a - 1) + 1 := by
      rw [Finset.card_insert_of_notMem h1notU, hUcard]
    -- Every Sylow p-subgroup's non-identity elements lie in U1ᶜ
    have hSsub : ∀ S : Sylow p G,
        (Finset.univ.filter fun g : G => g ∈ S.toSubgroup ∧ g ≠ 1) = U1ᶜ := by
      intro S
      apply Finset.eq_of_subset_of_card_le
      · intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [Finset.mem_compl]
        intro hgU1
        rcases Finset.mem_insert.mp hgU1 with rfl | hgU
        · exact hg.2 rfl
        · obtain ⟨Q, _, hgQ⟩ := Finset.mem_biUnion.mp hgU
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hgQ
          have hordS : orderOf g ∣ p := by
            have := orderOf_dvd_natCard (⟨g, hg.1⟩ : S.toSubgroup)
            rwa [Subgroup.orderOf_mk, sylowP_card_eq_prime hp hodd hcard S] at this
          have hordQ : orderOf g ∣ 2 ^ a := by
            have := orderOf_dvd_natCard (⟨g, hgQ.1⟩ : Q.toSubgroup)
            rwa [Subgroup.orderOf_mk, sylow2_card_eq_two_pow hp hodd hcard Q] at this
          have hcop : Nat.Coprime (2 ^ a) p := by
            apply Nat.Coprime.pow_left
            exact (hp.coprime_iff_not_dvd.mpr fun h => by
              have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
              subst this; exact (Nat.not_odd_iff_even.mpr even_two) hodd).symm
          have h1 : orderOf g = 1 := Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hordQ hordS)
          exact hg.2 (orderOf_eq_one_iff.mp h1)
      · have hScard : (Finset.univ.filter fun g : G => g ∈ S.toSubgroup ∧ g ≠ 1).card = p - 1 := by
          have hS1 : (Finset.univ.filter fun g : G => g ∈ S.toSubgroup).card = p := by
            have h1 : (Finset.univ.filter fun g : G => g ∈ S.toSubgroup).card = Nat.card S := by
              rw [Nat.card_eq_fintype_card]
              exact (Fintype.card_subtype (fun g : G => g ∈ S.toSubgroup)).symm
            rw [h1]
            exact sylowP_card_eq_prime hp hodd hcard S
          have h1mem : (1 : G) ∈ Finset.univ.filter fun g : G => g ∈ S.toSubgroup := by
            simp [S.toSubgroup.one_mem]
          have hsub : (Finset.univ.filter fun g : G => g ∈ S.toSubgroup ∧ g ≠ 1) =
              (Finset.univ.filter fun g : G => g ∈ S.toSubgroup).erase 1 := by
            ext g; simp [and_comm]
          rw [hsub, Finset.card_erase_of_mem h1mem, hS1]
        rw [Finset.card_compl, Fintype.card_eq_nat_card, hcard, hU1card, hScard]
        have h2pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by decide)
        have hmul : p * (2 ^ a - 1) + p = 2 ^ a * p := by
          rw [mul_comm (2 ^ a) p, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel h2pos]
        have hp1 : 1 ≤ p := hp.one_lt.le
        omega
    -- Hence all Sylow p-subgroups coincide!
    haveI : Subsingleton (Sylow p G) := by
      constructor
      intro S₁ S₂
      apply Sylow.ext
      ext g
      by_cases hg : g = 1
      · subst hg; simp [S₁.toSubgroup.one_mem, S₂.toSubgroup.one_mem]
      · have h := (hSsub S₁).trans (hSsub S₂).symm
        have hmem := Finset.ext_iff.mp h g
        simp [hg] at hmem
        exact hmem
    obtain ⟨S₀⟩ := (inferInstance : Nonempty (Sylow p G))
    have hSnorm : S₀.toSubgroup.Normal := Sylow.normal_of_subsingleton S₀
    rcases hsimple S₀.toSubgroup hSnorm with hbot | htop
    · have hc := sylowP_card_eq_prime hp hodd hcard S₀
      rw [hbot, Subgroup.card_bot] at hc
      exact hp.ne_one hc.symm
    · have hc := sylowP_card_eq_prime hp hodd hcard S₀
      rw [htop, Subgroup.card_top, hcard] at hc
      have : 2 ≤ 2 ^ a := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) ha)
      nlinarith [hp.pos]
  · -- Subcase D ≠ ⊥: M = N_G(D) has p Sylow 2-subgroups, forcing D ≤ core_G(P) ⊴ G!
    set M : Subgroup G := Subgroup.normalizer (D : Set G)
    have hDlt : ∀ Q : Sylow 2 G, D ≤ Q.toSubgroup → D < Q.toSubgroup → D < Q.toSubgroup ⊓ M := by
      intro Q hDQ hlt
      haveI : Group.IsNilpotent Q.toSubgroup := Q.isPGroup'.isNilpotent
      have hnc : NormalizerCondition Q.toSubgroup := Group.normalizerCondition_of_isNilpotent
      let Dq : Subgroup Q.toSubgroup := D.subgroupOf Q.toSubgroup
      have hDq_ne : Dq ≠ ⊤ := by
        intro htop
        apply hlt.ne
        apply le_antisymm hDQ
        intro g hg
        have : (⟨g, hg⟩ : Q.toSubgroup) ∈ Dq := by rw [htop]; trivial
        exact this
      obtain ⟨⟨g, hgQ⟩, hgN, hgnotD⟩ := SetLike.exists_of_lt (hnc Dq (lt_top_iff_ne_top.mpr hDq_ne))
      have hgM : g ∈ M := by
        rw [Subgroup.mem_normalizer_iff]
        intro d
        constructor
        · intro hd
          have hd' : (⟨d, hDQ hd⟩ : Q.toSubgroup) ∈ Dq := hd
          have := (Subgroup.mem_normalizer_iff.mp hgN ⟨d, hDQ hd⟩).mp hd'
          exact this
        · intro hd
          have h1 : g * d * g⁻¹ ∈ Q.toSubgroup := hDQ hd
          have hdQ : d ∈ Q.toSubgroup := by
            have := Q.toSubgroup.mul_mem (Q.toSubgroup.mul_mem (Q.toSubgroup.inv_mem hgQ) h1) hgQ
            simpa [mul_assoc] using this
          have := (Subgroup.mem_normalizer_iff.mp hgN ⟨d, hdQ⟩).mpr hd
          exact this
      refine lt_of_le_of_ne (le_inf hDQ Subgroup.le_normalizer) ?_
      intro heq
      apply hgnotD
      change g ∈ D
      rw [heq]
      exact ⟨hgQ, hgM⟩
    have hDltP1 : D < P₁.toSubgroup := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro heq
      have hle : P₁.toSubgroup ≤ P₂.toSubgroup := heq ▸ inf_le_right
      have hcards : Nat.card P₁ = Nat.card P₂ := by
        rw [sylow2_card_eq_two_pow hp hodd hcard P₁, sylow2_card_eq_two_pow hp hodd hcard P₂]
      exact hne12 (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle hcards.ge))
    have hDltP2 : D < P₂.toSubgroup := by
      refine lt_of_le_of_ne inf_le_right ?_
      intro heq
      have hle : P₂.toSubgroup ≤ P₁.toSubgroup := heq ▸ inf_le_left
      have hcards : Nat.card P₂ = Nat.card P₁ := by
        rw [sylow2_card_eq_two_pow hp hodd hcard P₁, sylow2_card_eq_two_pow hp hodd hcard P₂]
      exact hne12 (Sylow.ext (Subgroup.eq_of_le_of_card_ge hle hcards.ge)).symm
    have hDltM1 : D < P₁.toSubgroup ⊓ M := hDlt P₁ inf_le_left hDltP1
    have hDltM2 : D < P₂.toSubgroup ⊓ M := hDlt P₂ inf_le_right hDltP2
    -- Show Nat.card (Sylow 2 M) = p
    haveI : Fintype (Sylow 2 M) := Fintype.ofFinite _
    have hn2M_dvd : Nat.card (Sylow 2 M) ∣ p := by
      obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 2 M))
      have hMdvd : Nat.card M ∣ 2 ^ a * p := hcard ▸ Subgroup.card_subgroup_dvd_card M
      have hidx_dvd : Q₀.toSubgroup.index ∣ p := by
        have hcop : Nat.Coprime Q₀.toSubgroup.index 2 := by
          rw [Nat.coprime_comm]
          exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (Q₀.not_dvd_index)
        have hQidx : Q₀.toSubgroup.index ∣ Nat.card M := Subgroup.index_dvd_card Q₀.toSubgroup
        have htot : Q₀.toSubgroup.index ∣ 2 ^ a * p := dvd_trans hQidx hMdvd
        exact (hcop.pow_right a).dvd_of_dvd_mul_left htot
      exact dvd_trans (Sylow.card_dvd_index Q₀) hidx_dvd
    have hn2M_ne_one : Nat.card (Sylow 2 M) ≠ 1 := by
      intro h1
      haveI : Subsingleton (Sylow 2 M) := (Nat.card_eq_one_iff_unique.mp h1).1
      obtain ⟨Q₀⟩ := (inferInstance : Nonempty (Sylow 2 M))
      have hp1M : IsPGroup 2 ((P₁.toSubgroup ⊓ M).subgroupOf M) := by
        intro ⟨⟨x, _⟩, hx⟩
        obtain ⟨k, hk⟩ := P₁.isPGroup' ⟨x, hx.1⟩
        exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
      have hp2M : IsPGroup 2 ((P₂.toSubgroup ⊓ M).subgroupOf M) := by
        intro ⟨⟨x, _⟩, hx⟩
        obtain ⟨k, hk⟩ := P₂.isPGroup' ⟨x, hx.1⟩
        exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
      obtain ⟨Q₁, hQ₁⟩ := hp1M.exists_le_sylow
      obtain ⟨Q₂, hQ₂⟩ := hp2M.exists_le_sylow
      have hQ10 : Q₁ = Q₀ := Subsingleton.elim _ _
      have hQ20 : Q₂ = Q₀ := Subsingleton.elim _ _
      rw [hQ10] at hQ₁
      rw [hQ20] at hQ₂
      have hQ0P : IsPGroup 2 (Q₀.toSubgroup.map M.subtype) :=
        Q₀.isPGroup'.map M.subtype
      obtain ⟨R, hR⟩ := hQ0P.exists_le_sylow
      have h1R : P₁.toSubgroup ⊓ M ≤ P₁.toSubgroup ⊓ R.toSubgroup := by
        intro g hg
        refine ⟨hg.1, hR ⟨⟨g, hg.2⟩, hQ₁ hg, rfl⟩⟩
      have h2R : P₂.toSubgroup ⊓ M ≤ P₂.toSubgroup ⊓ R.toSubgroup := by
        intro g hg
        refine ⟨hg.1, hR ⟨⟨g, hg.2⟩, hQ₂ hg, rfl⟩⟩
      have hlt1 : Nat.card D < Nat.card ↥(P₁.toSubgroup ⊓ R.toSubgroup) :=
        lt_of_lt_of_le (card_lt_of_lt hDltM1) (Subgroup.card_le_of_le h1R)
      have hlt2 : Nat.card D < Nat.card ↥(P₂.toSubgroup ⊓ R.toSubgroup) :=
        lt_of_lt_of_le (card_lt_of_lt hDltM2) (Subgroup.card_le_of_le h2R)
      have hR1 : P₁ = R := by
        by_contra hne
        exact not_lt_of_ge (hmax' P₁ R hne) hlt1
      have hR2 : P₂ = R := by
        by_contra hne
        exact not_lt_of_ge (hmax' P₂ R hne) hlt2
      exact hne12 (hR1.trans hR2.symm)
    have hn2M_eq : Nat.card (Sylow 2 M) = p :=
      (hp.eq_one_or_self_of_dvd _ hn2M_dvd).resolve_left hn2M_ne_one
    -- Extend each Sylow 2-subgroup Q of M to a Sylow 2-subgroup f(Q) of G
    let f : Sylow 2 M → Sylow 2 G := fun Q =>
      (Q.isPGroup'.map M.subtype).exists_le_sylow.choose
    have hf_le : ∀ Q : Sylow 2 M, Q.toSubgroup.map M.subtype ≤ (f Q).toSubgroup := fun Q =>
      (Q.isPGroup'.map M.subtype).exists_le_sylow.choose_spec
    have hf_inj : Function.Injective f := by
      intro Q₁ Q₂ heq
      set R := f Q₁
      have h1 : Q₁.toSubgroup ≤ R.toSubgroup.subgroupOf M := fun x hx =>
        hf_le Q₁ ⟨x, hx, rfl⟩
      have h2 : Q₂.toSubgroup ≤ R.toSubgroup.subgroupOf M := fun x hx =>
        heq ▸ hf_le Q₂ ⟨x, hx, rfl⟩
      have hRM_p : IsPGroup 2 (R.toSubgroup.subgroupOf M) := by
        intro ⟨⟨x, _⟩, hx⟩
        obtain ⟨k, hk⟩ := R.isPGroup' ⟨x, hx⟩
        exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
      have heq1 : Q₁.toSubgroup = R.toSubgroup.subgroupOf M :=
        (Q₁.is_maximal' hRM_p h1).symm
      have heq2 : Q₂.toSubgroup = R.toSubgroup.subgroupOf M :=
        (Q₂.is_maximal' hRM_p h2).symm
      exact Sylow.ext (heq1.trans heq2.symm)
    have hf_surj : Function.Surjective f := by
      have hcard_eq : Fintype.card (Sylow 2 M) = Fintype.card (Sylow 2 G) := by
        rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hn2M_eq, hn2_eq]
      exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩ |>.2
    -- D.subgroupOf M is a normal 2-subgroup of M, hence contained in every Q : Sylow 2 M
    have hD_norm_M : (D.subgroupOf M).Normal := by
      constructor
      intro ⟨d, hdM⟩ hd ⟨m, hmM⟩
      change m * d * m⁻¹ ∈ D
      exact (Subgroup.mem_normalizer_iff.mp hmM d).mp hd
    have hD_p_M : IsPGroup 2 (D.subgroupOf M) := by
      intro ⟨⟨x, _⟩, hx⟩
      obtain ⟨k, hk⟩ := P₁.isPGroup' ⟨x, (inf_le_left : D ≤ P₁.toSubgroup) hx⟩
      exact ⟨k, Subtype.ext (Subtype.ext (by simpa using congrArg Subtype.val hk))⟩
    have hD_le_all : ∀ R : Sylow 2 G, D ≤ R.toSubgroup := by
      intro R
      obtain ⟨Q, rfl⟩ := hf_surj R
      obtain ⟨Q', hQ'⟩ := hD_p_M.exists_le_sylow
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq M Q' Q
      have hDQ : D.subgroupOf M ≤ (g • Q').toSubgroup := by
        intro x hx
        have hinv : g⁻¹ * x * g ∈ D.subgroupOf M := by
          have := hD_norm_M.conj_mem x hx g⁻¹
          simpa [inv_inv] using this
        have hmem : g⁻¹ * x * g ∈ Q'.toSubgroup := hQ' hinv
        exact (mem_sylow_smul_iff g x Q').mpr hmem
      intro d hd
      have hdM : d ∈ M := Subgroup.le_normalizer hd
      exact hf_le (g • Q') ⟨⟨d, hdM⟩, hDQ hd, rfl⟩
    -- K = ⨅ R : Sylow 2 G, R is a nontrivial proper normal subgroup of G!
    let K : Subgroup G := ⨅ R : Sylow 2 G, R.toSubgroup
    have hK_norm : K.Normal := by
      constructor
      intro k hk g
      rw [Subgroup.mem_iInf] at hk ⊢
      intro R
      have := (mem_sylow_smul_iff g⁻¹ k R).mp (hk (g⁻¹ • R))
      simpa [inv_inv] using this
    have hDK : D ≤ K := le_iInf hD_le_all
    rcases hsimple K hK_norm with hKbot | hKtop
    · exact hDbot (le_bot_iff.mp (hKbot ▸ hDK))
    · have hKP1 : K ≤ P₁.toSubgroup := iInf_le (fun R : Sylow 2 G => R.toSubgroup) P₁
      rw [hKtop] at hKP1
      have hP1top : P₁.toSubgroup = ⊤ := top_le_iff.mp hKP1
      have hc := sylow2_card_eq_two_pow hp hodd hcard P₁
      rw [hP1top, Subgroup.card_top, hcard] at hc
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith [pow_pos (by decide : 0 < 2) a]

theorem isSolvable_of_card_two_pow_mul_prime :
    ∀ a : ℕ, ∀ {G : Type*} [Group G] [Finite G] {p : ℕ},
      p.Prime → Odd p → Nat.card G = 2 ^ a * p → Group.IsSolvable G := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro G _ _ p hp hodd hcard
    by_cases ha0 : a = 0
    · subst ha0
      simp only [pow_zero, one_mul] at hcard
      haveI : Fact p.Prime := ⟨hp⟩
      haveI : IsCyclic G := isCyclic_of_prime_card hcard
      infer_instance
    · have ha1 : 1 ≤ a := Nat.pos_of_ne_zero ha0
      by_cases hsimp : ∀ N : Subgroup G, N.Normal → N = ⊥ ∨ N = ⊤
      · exact False.elim (not_simple_two_pow_mul_prime ha1 hp hodd hcard hsimp)
      · push_neg at hsimp
        obtain ⟨N, hNnorm, hNbot, hNtop⟩ := hsimp
        haveI : N.Normal := hNnorm
        have hNdvd : Nat.card N ∣ 2 ^ a * p := hcard ▸ Subgroup.card_subgroup_dvd_card N
        have hNmul : Nat.card N * Nat.card (G ⧸ N) = 2 ^ a * p := by
          rw [← hcard, ← Subgroup.card_mul_index N, Subgroup.index_eq_card]
        have hNgt1 : 1 < Nat.card N := by
          by_contra hle
          have hpos : 0 < Nat.card N := Nat.card_pos
          exact hNbot (Subgroup.eq_bot_of_card_eq N (by omega))
        have hQgt1 : 1 < Nat.card (G ⧸ N) := by
          by_contra hle
          have hpos : 0 < Nat.card (G ⧸ N) := Nat.card_pos
          have h1 : Nat.card (G ⧸ N) = 1 := by omega
          rw [h1, mul_one] at hNmul
          exact hNtop (Subgroup.eq_top_of_card_eq N (hNmul.trans hcard.symm))
        rcases card_dvd_two_pow_mul_prime hp hodd hNdvd with ⟨b, hba, hNb⟩ | ⟨b, hba, hNb⟩
        · have hbpos : 1 ≤ b := by
            by_contra hb0
            have : b = 0 := by omega
            subst this; rw [pow_zero] at hNb; omega
          have hQcard : Nat.card (G ⧸ N) = 2 ^ (a - b) * p := by
            have hpow : 2 ^ b * (2 ^ (a - b) * p) = 2 ^ a * p := by
              rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hba]
            rw [hNb] at hNmul
            exact Nat.eq_of_mul_eq_mul_left (by positivity) (hNmul.trans hpow.symm)
          haveI : Group.IsNilpotent N := (IsPGroup.of_card (p := 2) hNb).isNilpotent
          haveI : Group.IsSolvable N := inferInstance
          haveI : Group.IsSolvable (G ⧸ N) := ih (a - b) (by omega) hp hodd hQcard
          exact solvable_of_ker_le_range (Subgroup.subtype N) (QuotientGroup.mk' N)
            (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])
        · have hblt : b < a := by
            by_contra hge
            have hbe : b = a := by omega
            subst hbe
            rw [hNb] at hNmul
            have h1 : Nat.card (G ⧸ N) = 1 := by
              have hpos : 0 < 2 ^ b * p := Nat.mul_pos (by positivity) hp.pos
              nlinarith
            omega
          have hQcard : Nat.card (G ⧸ N) = 2 ^ (a - b) := by
            have hpow : (2 ^ b * p) * 2 ^ (a - b) = 2 ^ a * p := by
              rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hba]
            rw [hNb] at hNmul
            exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hp.pos) (hNmul.trans hpow.symm)
          haveI : Group.IsSolvable N := ih b hblt hp hodd hNb
          haveI : Group.IsNilpotent (G ⧸ N) := (IsPGroup.of_card (p := 2) hQcard).isNilpotent
          haveI : Group.IsSolvable (G ⧸ N) := inferInstance
          exact solvable_of_ker_le_range (Subgroup.subtype N) (QuotientGroup.mk' N)
            (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

/-! ### Part 2: `|MulAut M| ≤ 2 ^ (b ^ 2)` for every `2`-group of order `2 ^ b` -/

private lemma exists_gen_finset_aux {M : Type*} [Group M] [Finite M] {b : ℕ}
    (hM : Nat.card M = 2 ^ b) :
    ∀ n : ℕ, ∀ K : Subgroup M, ∀ k : ℕ, k + n = b → Nat.card K = 2 ^ k →
      ∃ s : Finset M, s.card ≤ n ∧ Subgroup.closure ((K : Set M) ∪ (s : Set M)) = ⊤ := by
  classical
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K k hk hK
    by_cases htop : K = ⊤
    · refine ⟨∅, by simp, ?_⟩
      simp [htop]
    · have hn_pos : 0 < n := by
        by_contra h0
        have : k = b := by omega
        subst this
        exact htop (Subgroup.eq_top_of_card_eq K (hK.trans hM.symm))
      obtain ⟨g, hg⟩ : ∃ g : M, g ∉ K := by
        by_contra hall
        push_neg at hall
        exact htop (eq_top_iff.mpr fun x _ => hall x)
      let K' : Subgroup M := Subgroup.closure (insert g (K : Set M))
      have hKle : K ≤ K' := fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem g hx)
      have hKlt : K < K' := lt_of_le_of_ne hKle fun heq =>
        hg (heq ▸ Subgroup.subset_closure (Set.mem_insert g _))
      have hK'dvd : Nat.card K' ∣ 2 ^ b := hM ▸ Subgroup.card_subgroup_dvd_card K'
      obtain ⟨k', hk'b, hK'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hK'dvd
      have hkl : k < k' := by
        have hclt := card_lt_of_lt hKlt
        rw [hK, hK'] at hclt
        exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hclt
      have hrem_lt : b - k' < n := by omega
      obtain ⟨s', hs'card, hs'gen⟩ := ih (b - k') hrem_lt K' k' (by omega) hK'
      refine ⟨insert g s', (Finset.card_insert_le g s').trans (by omega), ?_⟩
      apply eq_top_iff.mpr
      rw [← hs'gen, Subgroup.closure_le]
      rintro x (hxK' | hxs')
      · have : K' ≤ Subgroup.closure ((K : Set M) ∪ ((insert g s' : Finset M) : Set M)) := by
          rw [Subgroup.closure_le]
          rintro y (hy | hyK)
          · rw [Set.mem_singleton_iff.mp hy]
            exact Subgroup.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_self g s')))
          · exact Subgroup.subset_closure (Or.inl hyK)
        exact this hxK'
      · exact Subgroup.subset_closure (Or.inr (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hxs')))

theorem card_mulAut_le_two_pow_sq {M : Type*} [Group M] [Finite M] {b : ℕ}
    (hM : Nat.card M = 2 ^ b) : Nat.card (MulAut M) ≤ 2 ^ (b ^ 2) := by
  classical
  obtain ⟨s, hscard, hsgen⟩ :=
    exists_gen_finset_aux hM b ⊥ 0 (by omega) (by simp)
  have hsgen' : Subgroup.closure (s : Set M) = ⊤ := by
    rw [← hsgen]
    apply le_antisymm
    · exact Subgroup.closure_mono Set.subset_union_right
    · rw [Subgroup.closure_le]
      rintro x (hx | hx)
      · rw [SetLike.mem_coe, Subgroup.mem_bot] at hx
        subst hx; exact one_mem _
      · exact Subgroup.subset_closure hx
  let eval : MulAut M → (s → M) := fun φ x => φ x.1
  have hinj : Function.Injective eval := by
    intro φ₁ φ₂ heq
    ext x
    have hx : x ∈ MonoidHom.eqLocus φ₁.toMonoidHom φ₂.toMonoidHom := by
      have hle : Subgroup.closure (s : Set M) ≤ MonoidHom.eqLocus φ₁.toMonoidHom φ₂.toMonoidHom := by
        rw [Subgroup.closure_le]
        intro y hy
        exact congrFun heq ⟨y, hy⟩
      rw [hsgen'] at hle
      exact hle trivial
    exact hx
  have h1 : Nat.card (MulAut M) ≤ Nat.card (s → M) := Nat.card_le_card_of_injective eval hinj
  haveI : Fintype M := Fintype.ofFinite M
  have h2 : Nat.card (s → M) = (2 ^ b) ^ s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Fintype.card_eq_nat_card, hM]
  calc Nat.card (MulAut M)
      ≤ (2 ^ b) ^ s.card := h2 ▸ h1
    _ ≤ (2 ^ b) ^ b := Nat.pow_le_pow_right (by positivity) hscard
    _ = 2 ^ (b ^ 2) := by rw [← pow_mul, sq]

/-! ### Part 3: Normal `O_2(G)` and cyclic `2`-quotient structure for `|G| = 2 ^ a * p` -/

private lemma exists_nontrivial_abelian_normal_of_solvable {Q : Type*} [Group Q] [Finite Q]
    [Group.IsSolvable Q] (hnt : Nontrivial Q) :
    ∃ A : Subgroup Q, A.Normal ∧ A ≠ ⊥ ∧ ∀ x y : A, x * y = y * x := by
  classical
  have hex : ∃ n : ℕ, derivedSeries Q n = ⊥ := Group.IsSolvable.solvable
  let m := Nat.find hex
  have hm_eq : derivedSeries Q m = ⊥ := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, derivedSeries_zero] at hm_eq
    haveI : Subsingleton Q := ⟨fun x y => by
      have hx : x = 1 := Subgroup.mem_bot.mp (hm_eq ▸ Subgroup.mem_top x)
      have hy : y = 1 := Subgroup.mem_bot.mp (hm_eq ▸ Subgroup.mem_top y)
      exact hx.trans hy.symm⟩
    exact not_subsingleton Q inferInstance
  let A := derivedSeries Q (m - 1)
  have hAne : A ≠ ⊥ := Nat.find_min hex (by omega : m - 1 < m)
  have hAcomm : ⁅A, A⁆ = ⊥ := by
    have hsucc : derivedSeries Q ((m - 1) + 1) = ⊥ := by
      rwa [Nat.sub_add_cancel hm_pos]
    simpa [A, derivedSeries_succ] using hsucc
  refine ⟨A, derivedSeries_normal Q (m - 1), hAne, ?_⟩
  intro x y
  have hcomm : ⁅x.1, y.1⁆ ∈ ⁅A, A⁆ := Subgroup.commutator_mem_commutator x.2 y.2
  rw [hAcomm, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
  exact Subtype.ext hcomm

/-- Every finite group of order `2 ^ a * p` (`p` odd prime) has a normal `2`-subgroup `M`
    of order `2 ^ b` (`b ≤ a`), a normal subgroup `H ≥ M` of order `2 ^ b * p`, an element
    `y ∈ H` of order `p`, and an element `x ∈ G` with `x ^ (2 ^ (a - b)) ∈ M` such that
    `(m, j, i) ↦ m * y^j * x^i` is bijective on `M × Fin p × Fin (2 ^ (a - b)) → G`. -/
private structure TwoPowPrimeDecomp (G : Type*) [Group G] (a p : ℕ) where
  b : ℕ
  hb : b ≤ a
  M : Subgroup G
  hM_norm : M.Normal
  hM_card : Nat.card M = 2 ^ b
  H : Subgroup G
  hH_norm : H.Normal
  hMH : M ≤ H
  hH_card : Nat.card H = 2 ^ b * p
  y : G
  hyH : y ∈ H
  hy_ord : orderOf y = p
  x : G
  hx_pow : x ^ (2 ^ (a - b)) ∈ M
  hH_bij : Function.Bijective (fun t : M × Fin p => (⟨t.1.1 * y ^ t.2.1,
    H.mul_mem (hMH t.1.2) (H.pow_mem hyH t.2.1)⟩ : H))
  hG_bij : Function.Bijective (fun t : H × Fin (2 ^ (a - b)) => t.1.1 * x ^ t.2.1)

private theorem exists_twoPowPrimeDecomp {G : Type*} [Group G] [Finite G] {a p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hcard : Nat.card G = 2 ^ a * p) :
    Nonempty (TwoPowPrimeDecomp G a p) := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime a hp hodd hcard
  -- M = O_2(G) = ⨅ R : Sylow 2 G, R
  let M : Subgroup G := ⨅ R : Sylow 2 G, R.toSubgroup
  have hM_norm : M.Normal := by
    constructor
    intro k hk g
    rw [Subgroup.mem_iInf] at hk ⊢
    intro R
    have := (mem_sylow_smul_iff g⁻¹ k R).mp (hk (g⁻¹ • R))
    simpa [inv_inv] using this
  haveI : M.Normal := hM_norm
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hMP0 : M ≤ P₀.toSubgroup := iInf_le (fun R : Sylow 2 G => R.toSubgroup) P₀
  have hMdvd : Nat.card M ∣ 2 ^ a := by
    have h1 : Nat.card M ∣ Nat.card P₀ := Subgroup.card_dvd_of_le hMP0
    rwa [sylow2_card_eq_two_pow hp hodd hcard P₀] at h1
  obtain ⟨b, hba, hMb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hMdvd
  let c := a - b
  -- Q = G ⧸ M has order 2^c * p and no nontrivial normal 2-subgroup
  let πM := QuotientGroup.mk' M
  have hQcard : Nat.card (G ⧸ M) = 2 ^ c * p := by
    have hmul : Nat.card M * Nat.card (G ⧸ M) = 2 ^ a * p := by
      rw [← hcard, ← Subgroup.card_mul_index M, Subgroup.index_eq_card]
    have hpow : 2 ^ b * (2 ^ c * p) = 2 ^ a * p := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hba]
    rw [hMb] at hmul
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (hmul.trans hpow.symm)
  have hQ_no_norm2 : ∀ L : Subgroup (G ⧸ M), L.Normal → IsPGroup 2 L → L = ⊥ := by
    intro L hLn hLp
    let K : Subgroup G := L.comap πM
    have hKnorm : K.Normal := hLn.comap πM
    have hMK : M ≤ K := by
      intro m hm
      change πM m ∈ L
      have : πM m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
      rw [this]; exact L.one_mem
    have hKcard : Nat.card K = Nat.card M * Nat.card L := by
      have hker : (πM.comp K.subtype).ker = M.subgroupOf K := by
        ext ⟨g, hg⟩
        change πM g = 1 ↔ g ∈ M
        exact QuotientGroup.eq_one_iff g
      have h1 := Subgroup.card_mul_index (πM.comp K.subtype).ker
      rw [Subgroup.index_eq_card] at h1
      have h2 : Nat.card ((K : Type _) ⧸ (πM.comp K.subtype).ker) = Nat.card L := by
        let φ : K →* L := MonoidHom.codRestrict (πM.comp K.subtype) L (fun x => x.2)
        have hφ_surj : Function.Surjective φ := by
          intro y
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y.1
          exact ⟨⟨g, by change πM g ∈ L; rw [hg]; exact y.2⟩, Subtype.ext hg⟩
        have hφ_ker : φ.ker = (πM.comp K.subtype).ker := by
          ext x
          change (⟨πM x.1, x.2⟩ : L) = 1 ↔ πM x.1 = 1
          exact Subtype.ext_iff
        rw [← hφ_ker]
        exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
      have h3 : Nat.card (M.subgroupOf K) = Nat.card M := by
        refine Nat.card_congr
          { toFun := fun x => ⟨x.1.1, x.2⟩
            invFun := fun x => ⟨⟨x.1, hMK x.2⟩, x.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h2, hker, h3] at h1
      exact h1.symm
    obtain ⟨t, hLt⟩ := hLp.exists_card_eq
    have hKp : IsPGroup 2 K := IsPGroup.of_card (n := b + t) (by rw [hKcard, hMb, hLt, pow_add])
    have hK_le_M : K ≤ M := by
      rw [le_iInf_iff]
      intro R
      obtain ⟨R', hR'⟩ := hKp.exists_le_sylow
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G R' R
      intro k hk
      have hinv : g⁻¹ * k * g ∈ K := by
        have := hKnorm.conj_mem k hk g⁻¹; simpa [inv_inv] using this
      exact (mem_sylow_smul_iff g k R').mpr (hR' hinv)
    ext q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective M q
    simp only [Subgroup.mem_bot]
    constructor
    · intro hgL
      exact (QuotientGroup.eq_one_iff g).mpr (hK_le_M hgL)
    · intro h1; rw [h1]; exact L.one_mem
  -- Find nontrivial abelian normal subgroup A ⊴ Q; show |A| = p
  haveI : Nontrivial (G ⧸ M) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [hQcard]
    have : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by decide)
    nlinarith [hp.one_lt]
  obtain ⟨A, hAnorm, hAne, hAcomm⟩ := exists_nontrivial_abelian_normal_of_solvable (Q := G ⧸ M) inferInstance
  haveI : A.Normal := hAnorm
  have hAdvd : Nat.card A ∣ 2 ^ c * p := hQcard ▸ Subgroup.card_subgroup_dvd_card A
  have hAcard : Nat.card A = p := by
    haveI : CommGroup A := { (inferInstance : Group A) with mul_comm := hAcomm }
    obtain ⟨S2⟩ := (inferInstance : Nonempty (Sylow 2 A))
    haveI : Unique (Sylow 2 A) := ⟨⟨S2⟩, fun T => by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq A S2 T
      apply Sylow.ext; ext x
      change x ∈ (g • S2).toSubgroup ↔ x ∈ S2.toSubgroup
      rw [mem_sylow_smul_iff]
      have : g⁻¹ * x * g = x := by rw [hAcomm g⁻¹ x, mul_assoc, inv_mul_cancel, mul_one]
      rw [this]⟩
    have hS2char : S2.toSubgroup.Characteristic := S2.characteristic_of_normal (Sylow.normal_of_subsingleton S2)
    have hS2normQ : (S2.toSubgroup.map A.subtype).Normal := normal_map_subtype_of_characteristic A S2.toSubgroup hS2char
    have hS2bot : S2.toSubgroup.map A.subtype = ⊥ :=
      hQ_no_norm2 _ hS2normQ (S2.isPGroup'.map A.subtype)
    have hS2_1 : Nat.card S2 = 1 := by
      let f : S2.toSubgroup → S2.toSubgroup.map A.subtype :=
        fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      have h1 : Nat.card (S2.toSubgroup.map A.subtype) = Nat.card S2 :=
        Nat.card_congr (Equiv.ofBijective f
          ⟨fun u v huv => Subtype.ext (Subtype.ext (by simpa [f] using congrArg Subtype.val huv)),
           fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).symm
      rw [← h1, hS2bot, Subgroup.card_bot]
    have hA_odd : ¬ 2 ∣ Nat.card A := by
      intro h2
      have hne0 : (Nat.card A).factorization 2 ≠ 0 := by
        have hpos : Nat.card A ≠ 0 := Nat.card_pos.ne'
        exact (Nat.prime_two.dvd_iff_one_le_factorization hpos).mp h2 |> Nat.pos_iff_ne_zero.mp
      have hcardS2 := S2.card_eq_multiplicity
      rw [hS2_1] at hcardS2
      have : 2 ^ (Nat.card A).factorization 2 ≠ 1 :=
        (Nat.one_lt_pow hne0 (by decide : 1 < 2)).ne'
      exact this hcardS2.symm
    rcases card_dvd_two_pow_mul_prime hp hodd hAdvd with ⟨t, _, hAt⟩ | ⟨t, _, hAt⟩
    · have ht0 : t = 0 := by
        by_contra h
        exact hA_odd (hAt ▸ dvd_pow_self 2 h)
      subst ht0; rw [pow_zero] at hAt
      exact False.elim (hAne (Subgroup.eq_bot_of_card_eq A hAt))
    · have ht0 : t = 0 := by
        by_contra h
        exact hA_odd (hAt ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 h) p)
      subst ht0; simpa using hAt
  -- Centralizer of A in Q equals A, so Q ⧸ A embeds in MulAut A ≅ (ZMod p)ˣ, hence is cyclic!
  let conjA : (G ⧸ M) →* MulAut A :=
    { toFun := fun q =>
        { toFun := fun a => ⟨q * a.1 * q⁻¹, hAnorm.conj_mem a.1 a.2 q⟩
          invFun := fun a => ⟨q⁻¹ * a.1 * q, by simpa [inv_inv] using hAnorm.conj_mem a.1 a.2 q⁻¹⟩
          left_inv := fun a => Subtype.ext (by group)
          right_inv := fun a => Subtype.ext (by group)
          map_mul' := fun a b => Subtype.ext (by change q * (a.1 * b.1) * q⁻¹ = (q * a.1 * q⁻¹) * (q * b.1 * q⁻¹); group) }
      map_one' := by ext a; simp
      map_mul' := fun q₁ q₂ => by ext a; simp [mul_assoc] }
  have hker_eq_A : conjA.ker = A := by
    let C := conjA.ker
    have hAC : A ≤ C := by
      intro a ha
      rw [MonoidHom.mem_ker]
      ext ⟨x, hx⟩
      change a * x * a⁻¹ = x
      have hcm := hAcomm ⟨a, ha⟩ ⟨x, hx⟩
      have : a * x = x * a := congrArg Subtype.val hcm
      rw [this]; group
    have hCnorm : C.Normal := conjA.normal_ker
    haveI : C.Normal := hCnorm
    -- Any Sylow 2-subgroup R of C is normal in C, hence normal in Q, hence ⊥!
    obtain ⟨R⟩ := (inferInstance : Nonempty (Sylow 2 C))
    have hRnormC : R.toSubgroup.Normal := by
      have hC_dvd : Nat.card C ∣ 2 ^ c * p := hQcard ▸ Subgroup.card_subgroup_dvd_card C
      have hAp_dvd : p ∣ Nat.card C := hAcard ▸ Subgroup.card_dvd_of_le hAC
      rcases card_dvd_two_pow_mul_prime hp hodd hC_dvd with ⟨t, _, hCt⟩ | ⟨t, _, hCt⟩
      · have hcop : Nat.Coprime (2 ^ t) p := by
          apply Nat.Coprime.pow_left
          exact (hp.coprime_iff_not_dvd.mpr fun h => by
            have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
            subst this; exact (Nat.not_odd_iff_even.mpr even_two) hodd).symm
        exact False.elim (hp.ne_one (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd (hCt ▸ hAp_dvd) (dvd_refl p))))
      · have hRcard : Nat.card R = 2 ^ t := sylow2_card_eq_two_pow hp hodd hCt R
        -- R is centralized by A.subgroupOf C (since C = ker conjA), so N_C(R) contains both A.subgroupOf C and R!
        have hA_le_norm : A.subgroupOf C ≤ Subgroup.normalizer (R.toSubgroup : Set C) := by
          intro ⟨a, haC⟩ haA
          rw [Subgroup.mem_normalizer_iff]
          intro ⟨r, hrC⟩
          have har : a * r = r * a := by
            have h1 := congrArg (fun f : MulAut A => (f ⟨a, haA⟩).1) (MonoidHom.mem_ker.mp hrC)
            change r * a * r⁻¹ = a at h1
            calc a * r = (r * a * r⁻¹) * r := by rw [h1]
              _ = r * a := by group
          have hconj : (⟨a, haC⟩ : C) * ⟨r, hrC⟩ * (⟨a, haC⟩ : C)⁻¹ = ⟨r, hrC⟩ := by
            apply Subtype.ext; change a * r * a⁻¹ = r; rw [har]; group
          rw [hconj]
        have hR_le_norm : R.toSubgroup ≤ Subgroup.normalizer (R.toSubgroup : Set C) := Subgroup.le_normalizer
        have hA_card_C : Nat.card (A.subgroupOf C) = p := by
          rw [← hAcard]
          exact Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun x => ⟨⟨x.1, hAC x.2⟩, x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hnorm_dvd_p : p ∣ Nat.card (Subgroup.normalizer (R.toSubgroup : Set C)) :=
          hA_card_C ▸ Subgroup.card_dvd_of_le hA_le_norm
        have hnorm_dvd_2t : 2 ^ t ∣ Nat.card (Subgroup.normalizer (R.toSubgroup : Set C)) :=
          hRcard ▸ Subgroup.card_dvd_of_le hR_le_norm
        have hcop : Nat.Coprime (2 ^ t) p := by
          apply Nat.Coprime.pow_left
          exact (hp.coprime_iff_not_dvd.mpr fun h => by
            have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
            subst this; exact (Nat.not_odd_iff_even.mpr even_two) hodd).symm
        have hmul_dvd : 2 ^ t * p ∣ Nat.card (Subgroup.normalizer (R.toSubgroup : Set C)) :=
          hcop.mul_dvd_of_dvd_of_dvd hnorm_dvd_2t hnorm_dvd_p
        have hnorm_le : Nat.card (Subgroup.normalizer (R.toSubgroup : Set C)) ≤ 2 ^ t * p :=
          hCt ▸ (Subgroup.normalizer (R.toSubgroup : Set C)).card_le_card_group
        have hnorm_top : Subgroup.normalizer (R.toSubgroup : Set C) = ⊤ :=
          Subgroup.eq_top_of_card_eq _ (le_antisymm hnorm_le (Nat.le_of_dvd Nat.card_pos hmul_dvd) |>.trans hCt.symm)
        exact Subgroup.normalizer_eq_top_iff.mp hnorm_top
    have hRchar : R.toSubgroup.Characteristic := R.characteristic_of_normal hRnormC
    have hRnormQ : (R.toSubgroup.map C.subtype).Normal := normal_map_subtype_of_characteristic C R.toSubgroup hRchar
    have hRbot : R.toSubgroup.map C.subtype = ⊥ :=
      hQ_no_norm2 _ hRnormQ (R.isPGroup'.map C.subtype)
    have hR1 : Nat.card R = 1 := by
      let f : R.toSubgroup → R.toSubgroup.map C.subtype :=
        fun x => ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      have h1 : Nat.card (R.toSubgroup.map C.subtype) = Nat.card R :=
        Nat.card_congr (Equiv.ofBijective f
          ⟨fun u v huv => Subtype.ext (Subtype.ext (by simpa [f] using congrArg Subtype.val huv)),
           fun ⟨y, x, hx, hxy⟩ => ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩).symm
      rw [← h1, hRbot, Subgroup.card_bot]
    have hC_odd : ¬ 2 ∣ Nat.card C := by
      intro h2
      have hne0 : (Nat.card C).factorization 2 ≠ 0 :=
        Nat.pos_iff_ne_zero.mp ((Nat.prime_two.dvd_iff_one_le_factorization Nat.card_pos.ne').mp h2)
      have hcR := R.card_eq_multiplicity
      rw [hR1] at hcR
      exact (Nat.one_lt_pow hne0 (by decide : 1 < 2)).ne' hcR.symm
    have hCdvd : Nat.card C ∣ 2 ^ c * p := hQcard ▸ Subgroup.card_subgroup_dvd_card C
    have hCcard : Nat.card C = p := by
      rcases card_dvd_two_pow_mul_prime hp hodd hCdvd with ⟨t, _, hCt⟩ | ⟨t, _, hCt⟩
      · have ht0 : t = 0 := by by_contra h; exact hC_odd (hCt ▸ dvd_pow_self 2 h)
        subst ht0; rw [pow_zero] at hCt
        have hle := Subgroup.card_le_of_le hAC
        rw [hAcard, hCt] at hle
        exact False.elim (not_lt_of_ge hle hp.one_lt)
      · have ht0 : t = 0 := by by_contra h; exact hC_odd (hCt ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 h) p)
        subst ht0; simpa using hCt
    exact (Subgroup.eq_of_le_of_card_ge hAC (by rw [hAcard, hCcard])).symm
  haveI : IsCyclic A := isCyclic_of_prime_card hAcard
  haveI : IsCyclic (MulAut A) := by
    have hcyc : IsCyclic (ZMod (Nat.card A))ˣ := by rw [hAcard]; infer_instance
    exact isCyclic_of_injective (IsCyclic.mulAutMulEquiv A).toMonoidHom
      (IsCyclic.mulAutMulEquiv A).injective
  haveI : IsCyclic ((G ⧸ M) ⧸ A) := by
    let φ : ((G ⧸ M) ⧸ A) →* MulAut A :=
      QuotientGroup.lift A conjA (fun q hq => by rw [← hker_eq_A] at hq; exact MonoidHom.mem_ker.mp hq)
    have hφ_inj : Function.Injective φ := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro z hz
      obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective z
      rw [Subgroup.mem_bot, QuotientGroup.eq_one_iff]
      rw [← hker_eq_A]
      exact MonoidHom.mem_ker.mpr hz
    exact isCyclic_of_injective φ hφ_inj
  -- Lift A to H = A.comap πM ⊴ G
  let H : Subgroup G := A.comap πM
  have hH_norm : H.Normal := hAnorm.comap πM
  haveI : H.Normal := hH_norm
  have hMH : M ≤ H := fun m hm => by
    change πM m ∈ A
    have : πM m = 1 := (QuotientGroup.eq_one_iff m).mpr hm
    rw [this]; exact A.one_mem
  have hH_card : Nat.card H = 2 ^ b * p := by
    let φ : H →* A := MonoidHom.codRestrict (πM.comp H.subtype) A (fun x => x.2)
    have hφ_surj : Function.Surjective φ := by
      intro y
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective M y.1
      exact ⟨⟨g, by change πM g ∈ A; rw [hg]; exact y.2⟩, Subtype.ext hg⟩
    have hφ_ker : φ.ker = M.subgroupOf H := by
      ext ⟨g, hg⟩
      change (⟨πM g, hg⟩ : A) = 1 ↔ g ∈ M
      rw [Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff g
    have h1 := Subgroup.card_mul_index φ.ker
    rw [Subgroup.index_eq_card] at h1
    have h2 : Nat.card (H ⧸ φ.ker) = Nat.card A :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv
    have h3 : Nat.card (M.subgroupOf H) = Nat.card M :=
      Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hMH x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [h2, hφ_ker, h3] at h1
    rw [← h1, hMb, hAcard]
  have hGH_card : Nat.card (G ⧸ H) = 2 ^ c := by
    have hmul : Nat.card H * Nat.card (G ⧸ H) = 2 ^ a * p := by
      rw [← hcard, ← Subgroup.card_mul_index H, Subgroup.index_eq_card]
    have hpow : (2 ^ b * p) * 2 ^ c = 2 ^ a * p := by
      rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' hba]
    rw [hH_card] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity) hp.pos) (hmul.trans hpow.symm)
  -- G ⧸ H ≃* (G ⧸ M) ⧸ A is cyclic of order 2^c
  let qMap : G →* (G ⧸ M) ⧸ A := (QuotientGroup.mk' A).comp πM
  have hqMap_surj : Function.Surjective qMap :=
    (QuotientGroup.mk'_surjective A).comp (QuotientGroup.mk'_surjective M)
  have hqMap_ker : qMap.ker = H := by
    ext g; simp [qMap, H, MonoidHom.mem_ker, QuotientGroup.eq_one_iff]
  haveI : IsCyclic (G ⧸ H) := by
    let e : (G ⧸ H) ≃* ((G ⧸ M) ⧸ A) :=
      (QuotientGroup.quotientMulEquivOfEq hqMap_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective qMap hqMap_surj)
    exact isCyclic_of_surjective e.symm.toMonoidHom e.symm.surjective
  -- Pick y ∈ H of order p
  have hp_dvd_H : p ∣ Nat.card H := by rw [hH_card]; exact dvd_mul_left p (2 ^ b)
  obtain ⟨⟨y, hyH⟩, hy_ord_sub⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_H
  have hy_ord : orderOf y = p := by simpa [Subgroup.orderOf_mk] using hy_ord_sub
  -- Show (m, j) ↦ m * y^j is bijective M × Fin p → H
  have hH_bij : Function.Bijective (fun t : M × Fin p => (⟨t.1.1 * y ^ t.2.1,
      H.mul_mem (hMH t.1.2) (H.pow_mem hyH t.2.1)⟩ : H)) := by
    haveI : Fintype H := Fintype.ofFinite H
    haveI : Fintype M := Fintype.ofFinite M
    have hinj : Function.Injective (fun t : M × Fin p => (⟨t.1.1 * y ^ t.2.1,
        H.mul_mem (hMH t.1.2) (H.pow_mem hyH t.2.1)⟩ : H)) := by
      intro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq
      have h1 : m₁.1 * y ^ j₁.1 = m₂.1 * y ^ j₂.1 := congrArg Subtype.val heq
      have h2 : y ^ j₁.1 * (y ^ j₂.1)⁻¹ = m₁.1⁻¹ * m₂.1 := by
        calc y ^ j₁.1 * (y ^ j₂.1)⁻¹ = m₁.1⁻¹ * (m₁.1 * y ^ j₁.1) * (y ^ j₂.1)⁻¹ := by group
          _ = m₁.1⁻¹ * (m₂.1 * y ^ j₂.1) * (y ^ j₂.1)⁻¹ := by rw [h1]
          _ = m₁.1⁻¹ * m₂.1 := by group
      have hmemM : y ^ j₁.1 * (y ^ j₂.1)⁻¹ ∈ M := by
        rw [h2]; exact M.mul_mem (M.inv_mem m₁.2) m₂.2
      have hord_dvd_M : orderOf (y ^ j₁.1 * (y ^ j₂.1)⁻¹) ∣ 2 ^ b := by
        have := orderOf_dvd_natCard (⟨_, hmemM⟩ : M)
        rwa [Subgroup.orderOf_mk, hMb] at this
      have hord_dvd_p : orderOf (y ^ j₁.1 * (y ^ j₂.1)⁻¹) ∣ p := by
        apply orderOf_dvd_of_pow_eq_one
        have hyp : y ^ p = 1 := hy_ord ▸ pow_orderOf_eq_one y
        rw [← zpow_natCast y j₁.1, ← zpow_natCast y j₂.1, ← zpow_sub, ← zpow_natCast _ p, ← zpow_mul,
          mul_comm, zpow_mul, zpow_natCast, hyp, one_zpow]
      have hcop : Nat.Coprime (2 ^ b) p := by
        apply Nat.Coprime.pow_left
        exact (hp.coprime_iff_not_dvd.mpr fun h => by
          have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
          subst this; exact (Nat.not_odd_iff_even.mpr even_two) hodd).symm
      have h1_eq : y ^ j₁.1 * (y ^ j₂.1)⁻¹ = 1 :=
        orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hord_dvd_M hord_dvd_p))
      have hy_eq : y ^ j₁.1 = y ^ j₂.1 := mul_inv_eq_one.mp h1_eq
      have hj : j₁ = j₂ := Fin.ext (pow_injOn_Iio_orderOf (hy_ord.symm ▸ j₁.2) (hy_ord.symm ▸ j₂.2) hy_eq)
      subst hj
      have hm : m₁ = m₂ := Subtype.ext (mul_right_cancel h1)
      exact Prod.ext hm rfl
    have hcards : Fintype.card (M × Fin p) = Fintype.card H := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hMb, hH_card]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcards⟩
  -- Pick x ∈ P₀ mapping to a generator of G ⧸ H, so x^(2^c) ∈ P₀ ⊓ H = M
  have hP0H : P₀.toSubgroup ⊓ H = M := by
    apply le_antisymm
    · have hdvd1 : Nat.card ↥(P₀.toSubgroup ⊓ H) ∣ 2 ^ a := by
        have := Subgroup.card_dvd_of_le (inf_le_left : P₀.toSubgroup ⊓ H ≤ P₀.toSubgroup)
        rwa [sylow2_card_eq_two_pow hp hodd hcard P₀] at this
      have hdvd2 : Nat.card ↥(P₀.toSubgroup ⊓ H) ∣ 2 ^ b * p := by
        have := Subgroup.card_dvd_of_le (inf_le_right : P₀.toSubgroup ⊓ H ≤ H)
        rwa [hH_card] at this
      have hcop : Nat.Coprime (2 ^ a) p := by
        apply Nat.Coprime.pow_left
        exact (hp.coprime_iff_not_dvd.mpr fun h => by
          have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h
          subst this; exact (Nat.not_odd_iff_even.mpr even_two) hodd).symm
      have hdvd3 : Nat.card ↥(P₀.toSubgroup ⊓ H) ∣ 2 ^ b :=
        (hcop.coprime_dvd_left hdvd1).dvd_of_dvd_mul_right hdvd2
      have hle : M ≤ P₀.toSubgroup ⊓ H := le_inf hMP0 hMH
      exact (Subgroup.eq_of_le_of_card_ge hle (hMb ▸ Nat.le_of_dvd (by positivity) hdvd3)).symm.le
    · exact le_inf hMP0 hMH
  let πH := QuotientGroup.mk' H
  let πP0 : P₀.toSubgroup →* (G ⧸ H) := πH.comp P₀.toSubgroup.subtype
  have hπP0_surj : Function.Surjective πP0 := by
    haveI : Fintype (G ⧸ H) := Fintype.ofFinite _
    haveI : Fintype P₀ := Fintype.ofFinite _
    have hker : πP0.ker = M.subgroupOf P₀.toSubgroup := by
      ext ⟨g, hgP0⟩
      change (g : G ⧸ H) = 1 ↔ g ∈ M
      rw [QuotientGroup.eq_one_iff g]
      constructor
      · intro hgH; exact hP0H ▸ ⟨hgP0, hgH⟩
      · intro hgM; exact hMH hgM
    have h1 := Subgroup.card_mul_index πP0.ker
    rw [Subgroup.index_eq_card] at h1
    have h3 : Nat.card (M.subgroupOf P₀.toSubgroup) = 2 ^ b := by
      rw [← hMb]
      exact Nat.card_congr
        { toFun := fun x => ⟨x.1.1, x.2⟩
          invFun := fun x => ⟨⟨x.1, hMP0 x.2⟩, x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have h2 : Nat.card (P₀.toSubgroup ⧸ πP0.ker) = Nat.card πP0.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange πP0).toEquiv
    rw [h2, hker, h3, sylow2_card_eq_two_pow hp hodd hcard P₀] at h1
    have hpow : 2 ^ b * 2 ^ c = 2 ^ a := by rw [← pow_add, Nat.add_sub_cancel' hba]
    have hrc : Nat.card πP0.range = 2 ^ c :=
      Nat.eq_of_mul_eq_mul_left (by positivity) (h1.trans hpow.symm)
    have hrtop : πP0.range = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hrc.trans hGH_card.symm)
    intro q
    have : q ∈ πP0.range := by rw [hrtop]; trivial
    exact this
  obtain ⟨g₀, hg₀⟩ := IsCyclic.exists_generator (α := G ⧸ H)
  have hg₀_ord : orderOf g₀ = 2 ^ c := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg₀, hGH_card]
  obtain ⟨⟨x, hxP0⟩, hx_map⟩ := hπP0_surj g₀
  have hx_pow_H : x ^ (2 ^ c) ∈ H := by
    rw [← QuotientGroup.eq_one_iff]
    change πH (x ^ (2 ^ c)) = 1
    rw [map_pow]
    change (πP0 ⟨x, hxP0⟩) ^ (2 ^ c) = 1
    rw [hx_map, ← hg₀_ord, pow_orderOf_eq_one]
  have hx_pow_M : x ^ (2 ^ c) ∈ M := hP0H ▸ ⟨P₀.toSubgroup.pow_mem hxP0 _, hx_pow_H⟩
  have hG_bij : Function.Bijective (fun t : H × Fin (2 ^ c) => t.1.1 * x ^ t.2.1) := by
    haveI : Fintype G := Fintype.ofFinite G
    haveI : Fintype H := Fintype.ofFinite H
    have hinj : Function.Injective (fun t : H × Fin (2 ^ c) => t.1.1 * x ^ t.2.1) := by
      intro ⟨h₁, i₁⟩ ⟨h₂, i₂⟩ heq
      have hπ : πH (h₁.1 * x ^ i₁.1) = πH (h₂.1 * x ^ i₂.1) := congrArg πH heq
      have hh₁ : πH h₁.1 = 1 := (QuotientGroup.eq_one_iff h₁.1).mpr h₁.2
      have hh₂ : πH h₂.1 = 1 := (QuotientGroup.eq_one_iff h₂.1).mpr h₂.2
      have hxπ : πH x = g₀ := hx_map
      simp only [map_mul, map_pow, hh₁, hh₂, hxπ, one_mul] at hπ
      have hπ' : g₀ ^ i₁.1 = g₀ ^ i₂.1 := hπ
      have hi : i₁ = i₂ := Fin.ext (pow_injOn_Iio_orderOf (hg₀_ord.symm ▸ i₁.2) (hg₀_ord.symm ▸ i₂.2) hπ')
      subst hi
      exact Prod.ext (Subtype.ext (mul_right_cancel heq)) rfl
    have hcards : Fintype.card (H × Fin (2 ^ c)) = Fintype.card G := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card,
        hH_card, hcard, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hba]
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcards⟩
  exact ⟨⟨b, hba, M, hM_norm, hMb, H, hH_norm, hMH, hH_card, y, hyH, hy_ord, x, hx_pow_M, hH_bij, hG_bij⟩⟩

private noncomputable def buildDecomp {G : Type*} [Group G] [Finite G] {a p : ℕ}
    (hp : p.Prime) (hodd : Odd p) (hcard : Nat.card G = 2 ^ a * p) :
    TwoPowPrimeDecomp G a p :=
  Classical.choice (exists_twoPowPrimeDecomp hp hodd hcard)

/-! ### Part 4: Two-step `MulEquiv` reconstruction and upper bound on `g (2 ^ a * p)` -/

/-- Two groups with the same `TwoPowPrimeDecomp` parameters (up to `e : M₁ ≃* M₂`) are isomorphic. -/
private noncomputable def iso_of_same_params {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {a p : ℕ} (hp : p.Prime)
    (D₁ : TwoPowPrimeDecomp G₁ a p) (D₂ : TwoPowPrimeDecomp G₂ a p)
    (hb : D₁.b = D₂.b)
    (eM : D₁.M ≃* D₂.M)
    (hαy : ∀ m : D₁.M, (eM ⟨D₁.y * m.1 * D₁.y⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.y⟩).1 =
      D₂.y * (eM m).1 * D₂.y⁻¹)
    (hαx : ∀ m : D₁.M, (eM ⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.x⟩).1 =
      D₂.x * (eM m).1 * D₂.x⁻¹)
    (hxy_m : D₁.M) (hxy_r : Fin p)
    (hxy1 : D₁.x * D₁.y * D₁.x⁻¹ = hxy_m.1 * D₁.y ^ hxy_r.1)
    (hxy2 : D₂.x * D₂.y * D₂.x⁻¹ = (eM hxy_m).1 * D₂.y ^ hxy_r.1)
    (hpow : (eM ⟨D₁.x ^ (2 ^ (a - D₁.b)), D₁.hx_pow⟩).1 = D₂.x ^ (2 ^ (a - D₂.b))) :
    G₁ ≃* G₂ := by
  classical
  -- Step 1: Build eH : D₁.H ≃* D₂.H via M × Fin p
  let eqH₁ : D₁.M × Fin p ≃ D₁.H := Equiv.ofBijective _ D₁.hH_bij
  let eqH₂ : D₂.M × Fin p ≃ D₂.H := Equiv.ofBijective _ D₂.hH_bij
  have hαy_pow : ∀ k : ℕ, ∀ m : D₁.M,
      (eM ⟨D₁.y ^ k * m.1 * (D₁.y ^ k)⁻¹, D₁.hM_norm.conj_mem m.1 m.2 (D₁.y ^ k)⟩).1 =
      D₂.y ^ k * (eM m).1 * (D₂.y ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro m; simp
    | succ k ih =>
      intro m
      let m' : D₁.M := ⟨D₁.y ^ k * m.1 * (D₁.y ^ k)⁻¹, D₁.hM_norm.conj_mem m.1 m.2 (D₁.y ^ k)⟩
      have heq : (⟨D₁.y ^ (k + 1) * m.1 * (D₁.y ^ (k + 1))⁻¹,
          D₁.hM_norm.conj_mem m.1 m.2 (D₁.y ^ (k + 1))⟩ : D₁.M) =
          ⟨D₁.y * m'.1 * D₁.y⁻¹, D₁.hM_norm.conj_mem m'.1 m'.2 D₁.y⟩ := by
        apply Subtype.ext
        change D₁.y ^ (k + 1) * m.1 * (D₁.y ^ (k + 1))⁻¹ = D₁.y * (D₁.y ^ k * m.1 * (D₁.y ^ k)⁻¹) * D₁.y⁻¹
        rw [pow_succ', mul_inv_rev]; group
      rw [heq, hαy m', ih m, pow_succ', mul_inv_rev]; group
  have hmulH : ∀ (m₁ m₂ : D₁.M) (j₁ j₂ : Fin p),
      (eqH₂ (eM m₁, j₁)).1 * (eqH₂ (eM m₂, j₂)).1 =
      (eqH₂ (eM (eqH₁.symm (eqH₁ (m₁, j₁) * eqH₁ (m₂, j₂))).1,
             (eqH₁.symm (eqH₁ (m₁, j₁) * eqH₁ (m₂, j₂))).2)).1 := by
    intro m₁ m₂ j₁ j₂
    let m' : D₁.M := ⟨D₁.y ^ j₁.1 * m₂.1 * (D₁.y ^ j₁.1)⁻¹, D₁.hM_norm.conj_mem m₂.1 m₂.2 (D₁.y ^ j₁.1)⟩
    let j₃ : Fin p := ⟨(j₁.1 + j₂.1) % p, Nat.mod_lt _ hp.pos⟩
    have hpow_mod1 : D₁.y ^ (j₁.1 + j₂.1) = D₁.y ^ j₃.1 := by
      calc D₁.y ^ (j₁.1 + j₂.1) = D₁.y ^ ((j₁.1 + j₂.1) % orderOf D₁.y) := (pow_mod_orderOf _ _).symm
        _ = D₁.y ^ j₃.1 := by rw [D₁.hy_ord]
    have hpow_mod2 : D₂.y ^ (j₁.1 + j₂.1) = D₂.y ^ j₃.1 := by
      calc D₂.y ^ (j₁.1 + j₂.1) = D₂.y ^ ((j₁.1 + j₂.1) % orderOf D₂.y) := (pow_mod_orderOf _ _).symm
        _ = D₂.y ^ j₃.1 := by rw [D₂.hy_ord]
    have hprod1 : eqH₁ (m₁, j₁) * eqH₁ (m₂, j₂) = eqH₁ (m₁ * m', j₃) := by
      apply Subtype.ext
      change (m₁.1 * D₁.y ^ j₁.1) * (m₂.1 * D₁.y ^ j₂.1) = (m₁.1 * m'.1) * D₁.y ^ j₃.1
      rw [← hpow_mod1, pow_add]
      change (m₁.1 * D₁.y ^ j₁.1) * (m₂.1 * D₁.y ^ j₂.1) =
        (m₁.1 * (D₁.y ^ j₁.1 * m₂.1 * (D₁.y ^ j₁.1)⁻¹)) * (D₁.y ^ j₁.1 * D₁.y ^ j₂.1)
      group
    rw [hprod1, Equiv.symm_apply_apply]
    change ((eM m₁).1 * D₂.y ^ j₁.1) * ((eM m₂).1 * D₂.y ^ j₂.1) = (eM (m₁ * m')).1 * D₂.y ^ j₃.1
    rw [map_mul, Subgroup.coe_mul, hαy_pow j₁.1 m₂, ← hpow_mod2, pow_add]
    group
  let eH : D₁.H ≃* D₂.H :=
    { toEquiv := eqH₁.symm.trans ((eM.toEquiv.prodCongr (Equiv.refl (Fin p))).trans eqH₂)
      map_mul' := fun h₁ h₂ => by
        obtain ⟨⟨m₁, j₁⟩, rfl⟩ := eqH₁.surjective h₁
        obtain ⟨⟨m₂, j₂⟩, rfl⟩ := eqH₁.surjective h₂
        apply Subtype.ext
        simp only [Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.symm_apply_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map, MulEquiv.coe_toEquiv, Subgroup.coe_mul]
        exact (hmulH m₁ m₂ j₁ j₂).symm }
  have heH_M : ∀ m : D₁.M, (eH ⟨m.1, D₁.hMH m.2⟩).1 = (eM m).1 := by
    intro m
    have h0 : (⟨m.1, D₁.hMH m.2⟩ : D₁.H) = eqH₁ (m, ⟨0, hp.pos⟩) := by
      apply Subtype.ext; change m.1 = m.1 * D₁.y ^ 0; simp
    change (eqH₂ (eM (eqH₁.symm ⟨m.1, D₁.hMH m.2⟩).1, (eqH₁.symm ⟨m.1, D₁.hMH m.2⟩).2)).1 = (eM m).1
    rw [h0, Equiv.symm_apply_apply]
    change (eM m).1 * D₂.y ^ 0 = (eM m).1; simp
  have heH_y : (eH ⟨D₁.y, D₁.hyH⟩).1 = D₂.y := by
    have h1 : (⟨D₁.y, D₁.hyH⟩ : D₁.H) = eqH₁ (1, ⟨1, hp.one_lt⟩) := by
      apply Subtype.ext; change D₁.y = (1 : G₁) * D₁.y ^ 1; simp
    change (eqH₂ (eM (eqH₁.symm ⟨D₁.y, D₁.hyH⟩).1, (eqH₁.symm ⟨D₁.y, D₁.hyH⟩).2)).1 = D₂.y
    rw [h1, Equiv.symm_apply_apply, map_one]
    change (1 : G₂) * D₂.y ^ 1 = D₂.y; simp
  -- eH intertwines conjugation by x₁ and x₂ on H!
  have heH_conj : ∀ h : D₁.H,
      (eH ⟨D₁.x * h.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem h.1 h.2 D₁.x⟩).1 =
      D₂.x * (eH h).1 * D₂.x⁻¹ := by
    intro h
    obtain ⟨⟨m, j⟩, rfl⟩ := eqH₁.surjective h
    have hsplit : eqH₁ (m, j) = ⟨m.1, D₁.hMH m.2⟩ * (⟨D₁.y, D₁.hyH⟩ : D₁.H) ^ j.1 := by
      apply Subtype.ext; simp [eqH₁]
    have hconj_m : (eH ⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem m.1 (D₁.hMH m.2) D₁.x⟩).1 =
        D₂.x * (eM m).1 * D₂.x⁻¹ := by
      have : (⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem m.1 (D₁.hMH m.2) D₁.x⟩ : D₁.H) =
          ⟨(⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.x⟩ : D₁.M).1,
            D₁.hMH (D₁.hM_norm.conj_mem m.1 m.2 D₁.x)⟩ := rfl
      rw [this, heH_M, hαx m]
    have hconj_y : (eH ⟨D₁.x * D₁.y * D₁.x⁻¹, D₁.hH_norm.conj_mem D₁.y D₁.hyH D₁.x⟩).1 =
        D₂.x * D₂.y * D₂.x⁻¹ := by
      have h1 : (⟨D₁.x * D₁.y * D₁.x⁻¹, D₁.hH_norm.conj_mem D₁.y D₁.hyH D₁.x⟩ : D₁.H) =
          ⟨hxy_m.1, D₁.hMH hxy_m.2⟩ * (⟨D₁.y, D₁.hyH⟩ : D₁.H) ^ hxy_r.1 := by
        apply Subtype.ext; simpa using hxy1
      rw [h1, map_mul, map_pow, Subgroup.coe_mul, Subgroup.coe_pow, heH_M, heH_y, ← hxy2]
    have hconj_ypow : (eH ⟨D₁.x * D₁.y ^ j.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem _ (D₁.H.pow_mem D₁.hyH j.1) D₁.x⟩).1 =
        D₂.x * D₂.y ^ j.1 * D₂.x⁻¹ := by
      have h1 : (⟨D₁.x * D₁.y ^ j.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem _ (D₁.H.pow_mem D₁.hyH j.1) D₁.x⟩ : D₁.H) =
          (⟨D₁.x * D₁.y * D₁.x⁻¹, D₁.hH_norm.conj_mem D₁.y D₁.hyH D₁.x⟩ : D₁.H) ^ j.1 := by
        apply Subtype.ext; simp [conj_pow]
      rw [h1, map_pow, Subgroup.coe_pow, hconj_y, ← conj_pow]
    have hconj_prod : (⟨D₁.x * (eqH₁ (m, j)).1 * D₁.x⁻¹, D₁.hH_norm.conj_mem _ (eqH₁ (m, j)).2 D₁.x⟩ : D₁.H) =
        ⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem m.1 (D₁.hMH m.2) D₁.x⟩ *
        ⟨D₁.x * D₁.y ^ j.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem _ (D₁.H.pow_mem D₁.hyH j.1) D₁.x⟩ := by
      apply Subtype.ext; rw [Subgroup.coe_mul]
      change D₁.x * (m.1 * D₁.y ^ j.1) * D₁.x⁻¹ = (D₁.x * m.1 * D₁.x⁻¹) * (D₁.x * D₁.y ^ j.1 * D₁.x⁻¹)
      group
    rw [hconj_prod, map_mul, Subgroup.coe_mul, hconj_m, hconj_ypow, hsplit, map_mul, map_pow,
      Subgroup.coe_mul, Subgroup.coe_pow, heH_M, heH_y]
    group
  have heH_conj_pow : ∀ k : ℕ, ∀ h : D₁.H,
      (eH ⟨D₁.x ^ k * h.1 * (D₁.x ^ k)⁻¹, D₁.hH_norm.conj_mem h.1 h.2 (D₁.x ^ k)⟩).1 =
      D₂.x ^ k * (eH h).1 * (D₂.x ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro h; simp
    | succ k ih =>
      intro h
      let h' : D₁.H := ⟨D₁.x ^ k * h.1 * (D₁.x ^ k)⁻¹, D₁.hH_norm.conj_mem h.1 h.2 (D₁.x ^ k)⟩
      have heq : (⟨D₁.x ^ (k + 1) * h.1 * (D₁.x ^ (k + 1))⁻¹,
          D₁.hH_norm.conj_mem h.1 h.2 (D₁.x ^ (k + 1))⟩ : D₁.H) =
          ⟨D₁.x * h'.1 * D₁.x⁻¹, D₁.hH_norm.conj_mem h'.1 h'.2 D₁.x⟩ := by
        apply Subtype.ext
        change D₁.x ^ (k + 1) * h.1 * (D₁.x ^ (k + 1))⁻¹ = D₁.x * (D₁.x ^ k * h.1 * (D₁.x ^ k)⁻¹) * D₁.x⁻¹
        rw [pow_succ', mul_inv_rev]; group
      rw [heq, heH_conj h', ih h, pow_succ', mul_inv_rev]; group
  -- Step 2: Build G₁ ≃* G₂ via H × Fin (2 ^ (a - b))
  have hc_eq : 2 ^ (a - D₁.b) = 2 ^ (a - D₂.b) := by rw [hb]
  let eqG₁ : D₁.H × Fin (2 ^ (a - D₁.b)) ≃ G₁ := Equiv.ofBijective _ D₁.hG_bij
  let eqG₂ : D₂.H × Fin (2 ^ (a - D₂.b)) ≃ G₂ := Equiv.ofBijective _ D₂.hG_bij
  let finC : Fin (2 ^ (a - D₁.b)) ≃ Fin (2 ^ (a - D₂.b)) := finCongr hc_eq
  let eG_eq : G₁ ≃ G₂ := eqG₁.symm.trans ((eH.toEquiv.prodCongr finC).trans eqG₂)
  have heH_pow : (eH ⟨D₁.x ^ (2 ^ (a - D₁.b)), D₁.hMH D₁.hx_pow⟩).1 = D₂.x ^ (2 ^ (a - D₂.b)) := by
    rw [heH_M ⟨D₁.x ^ (2 ^ (a - D₁.b)), D₁.hx_pow⟩, hpow]
  refine { toEquiv := eG_eq, map_mul' := ?_ }
  intro g₁ g₂
  obtain ⟨⟨h₁, i₁⟩, rfl⟩ := eqG₁.surjective g₁
  obtain ⟨⟨h₂, i₂⟩, rfl⟩ := eqG₁.surjective g₂
  let h₂' : D₁.H := ⟨D₁.x ^ i₁.1 * h₂.1 * (D₁.x ^ i₁.1)⁻¹, D₁.hH_norm.conj_mem h₂.1 h₂.2 (D₁.x ^ i₁.1)⟩
  by_cases hlt : i₁.1 + i₂.1 < 2 ^ (a - D₁.b)
  · let i₃ : Fin (2 ^ (a - D₁.b)) := ⟨i₁.1 + i₂.1, hlt⟩
    have hprod : eqG₁ (h₁, i₁) * eqG₁ (h₂, i₂) = eqG₁ (h₁ * h₂', i₃) := by
      change (h₁.1 * D₁.x ^ i₁.1) * (h₂.1 * D₁.x ^ i₂.1) =
        (h₁.1 * (D₁.x ^ i₁.1 * h₂.1 * (D₁.x ^ i₁.1)⁻¹)) * D₁.x ^ (i₁.1 + i₂.1)
      rw [pow_add]; group
    rw [hprod]
    simp only [eG_eq, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodCongr_apply, Prod.map, MulEquiv.coe_toEquiv]
    change (eH (h₁ * h₂')).1 * D₂.x ^ (finC i₃).1 =
      ((eH h₁).1 * D₂.x ^ (finC i₁).1) * ((eH h₂).1 * D₂.x ^ (finC i₂).1)
    simp only [finC, finCongr_apply, Fin.val_cast, i₃]
    rw [map_mul, Subgroup.coe_mul, heH_conj_pow i₁.1 h₂, pow_add]; group
  · let q := 2 ^ (a - D₁.b)
    let rem := i₁.1 + i₂.1 - q
    have hrem : rem < q := by have := i₁.2; have := i₂.2; dsimp [q, rem] at *; omega
    have hsum : i₁.1 + i₂.1 = q + rem := by dsimp [q, rem] at *; omega
    let hpow1 : D₁.H := ⟨D₁.x ^ q, D₁.hMH D₁.hx_pow⟩
    have hprod : eqG₁ (h₁, i₁) * eqG₁ (h₂, i₂) = eqG₁ (h₁ * h₂' * hpow1, ⟨rem, hrem⟩) := by
      change (h₁.1 * D₁.x ^ i₁.1) * (h₂.1 * D₁.x ^ i₂.1) =
        (h₁.1 * (D₁.x ^ i₁.1 * h₂.1 * (D₁.x ^ i₁.1)⁻¹) * D₁.x ^ q) * D₁.x ^ rem
      rw [mul_assoc _ (D₁.x ^ q), ← pow_add, ← hsum, pow_add]; group
    rw [hprod]
    simp only [eG_eq, Equiv.toFun_as_coe, Equiv.trans_apply, Equiv.symm_apply_apply,
      Equiv.prodCongr_apply, Prod.map, MulEquiv.coe_toEquiv]
    change (eH (h₁ * h₂' * hpow1)).1 * D₂.x ^ (finC ⟨rem, hrem⟩).1 =
      ((eH h₁).1 * D₂.x ^ (finC i₁).1) * ((eH h₂).1 * D₂.x ^ (finC i₂).1)
    simp only [finC, finCongr_apply, Fin.val_cast]
    have hsum2 : i₁.1 + i₂.1 = 2 ^ (a - D₂.b) + rem := by rw [← hc_eq]; exact hsum
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul, heH_conj_pow i₁.1 h₂, heH_pow]
    calc (eH h₁).1 * (D₂.x ^ i₁.1 * (eH h₂).1 * (D₂.x ^ i₁.1)⁻¹) * D₂.x ^ (2 ^ (a - D₂.b)) * D₂.x ^ rem
        = (eH h₁).1 * (D₂.x ^ i₁.1 * (eH h₂).1 * (D₂.x ^ i₁.1)⁻¹) * (D₂.x ^ (2 ^ (a - D₂.b)) * D₂.x ^ rem) := by group
      _ = (eH h₁).1 * (D₂.x ^ i₁.1 * (eH h₂).1 * (D₂.x ^ i₁.1)⁻¹) * (D₂.x ^ i₁.1 * D₂.x ^ i₂.1) := by
          rw [← pow_add, ← hsum2, pow_add]
      _ = ((eH h₁).1 * D₂.x ^ i₁.1) * ((eH h₂).1 * D₂.x ^ i₂.1) := by group

theorem g_two_pow_mul_prime_sum_le (a p : ℕ) (hp : p.Prime) (hodd : Odd p) :
    Erdos1160.g (2 ^ a * p) ≤ ∑ b ∈ Finset.range (a + 1), Erdos1160.g (2 ^ b) * 2 ^ (2 * b ^ 2 + 2 * b) * p := by
  classical
  -- Map each isomorphism class of order 2^a * p to (b, cls(M), (αy, αx, hxy_m, hxy_r, hpow))
  let S : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ a * p}
  let Sb (b : ℕ) : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {M : FiniteGrp.{0} | Nat.card M = 2 ^ b}
  have hSfin : S.Finite := Erdos1160Certificate.OfficialCount.finite_groups_of_order (2 ^ a * p)
  have hSbfin : ∀ b, (Sb b).Finite := fun b =>
    Erdos1160Certificate.OfficialCount.finite_groups_of_order (2 ^ b)
  -- Representative M₀ for each class c ∈ Sb b
  let repM (b : ℕ) (c : Sb b) : FiniteGrp.{0} := c.2.choose
  have hrepM_card : ∀ b (c : Sb b), Nat.card (repM b c) = 2 ^ b := fun b c => c.2.choose_spec.1
  have hrepM_mk : ∀ b (c : Sb b), Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (repM b c) = c.1 :=
    fun b c => c.2.choose_spec.2
  -- Parameter type
  let Param := (b : Fin (a + 1)) × (c : Sb b.1) ×
    (MulAut (repM b.1 c) × MulAut (repM b.1 c) × repM b.1 c × Fin p × repM b.1 c)
  haveI : ∀ b : Fin (a + 1), Finite (Sb b.1) := fun b => (hSbfin b.1).to_subtype
  haveI : Finite Param := inferInstance
  -- Encode each s : S into Param
  let encode : S → Param := fun s =>
    let G : FiniteGrp.{0} := s.2.choose
    have hG : Nat.card G = 2 ^ a * p := s.2.choose_spec.1
    let D := buildDecomp hp hodd hG
    let Mgrp : FiniteGrp.{0} := FiniteGrp.of D.M
    have hMgrp : Nat.card Mgrp = 2 ^ D.b := D.hM_card
    let cM : Sb D.b := ⟨Quotient.mk _ Mgrp, Mgrp, hMgrp, rfl⟩
    have hiso : Nonempty (Mgrp ≅ repM D.b cM) :=
      Quotient.exact (hrepM_mk D.b cM).symm
    let eM : D.M ≃* repM D.b cM :=
      ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice hiso)).groupIsoToMulEquiv
    let αy_raw : MulAut D.M :=
      { toFun := fun m => ⟨D.y * m.1 * D.y⁻¹, D.hM_norm.conj_mem m.1 m.2 D.y⟩
        invFun := fun m => ⟨D.y⁻¹ * m.1 * D.y, by simpa [inv_inv] using D.hM_norm.conj_mem m.1 m.2 D.y⁻¹⟩
        left_inv := fun m => Subtype.ext (by group)
        right_inv := fun m => Subtype.ext (by group)
        map_mul' := fun u v => Subtype.ext (by change D.y * (u.1 * v.1) * D.y⁻¹ = (D.y * u.1 * D.y⁻¹) * (D.y * v.1 * D.y⁻¹); group) }
    let αx_raw : MulAut D.M :=
      { toFun := fun m => ⟨D.x * m.1 * D.x⁻¹, D.hM_norm.conj_mem m.1 m.2 D.x⟩
        invFun := fun m => ⟨D.x⁻¹ * m.1 * D.x, by simpa [inv_inv] using D.hM_norm.conj_mem m.1 m.2 D.x⁻¹⟩
        left_inv := fun m => Subtype.ext (by group)
        right_inv := fun m => Subtype.ext (by group)
        map_mul' := fun u v => Subtype.ext (by change D.x * (u.1 * v.1) * D.x⁻¹ = (D.x * u.1 * D.x⁻¹) * (D.x * v.1 * D.x⁻¹); group) }
    let αy : MulAut (repM D.b cM) := (eM.symm.trans αy_raw).trans eM
    let αx : MulAut (repM D.b cM) := (eM.symm.trans αx_raw).trans eM
    let xy_pair : D.M × Fin p :=
      (Equiv.ofBijective _ D.hH_bij).symm ⟨D.x * D.y * D.x⁻¹, D.hH_norm.conj_mem D.y D.hyH D.x⟩
    let mpow : repM D.b cM := eM ⟨D.x ^ (2 ^ (a - D.b)), D.hx_pow⟩
    ⟨⟨D.b, Nat.lt_succ_of_le D.hb⟩, cM, (αy, αx, eM xy_pair.1, xy_pair.2, mpow)⟩
  have hinj : Function.Injective encode := by
    intro s₁ s₂ heq
    -- Unpack both sides
    let G₁ : FiniteGrp.{0} := s₁.2.choose
    let G₂ : FiniteGrp.{0} := s₂.2.choose
    have hG₁ : Nat.card G₁ = 2 ^ a * p := s₁.2.choose_spec.1
    have hG₂ : Nat.card G₂ = 2 ^ a * p := s₂.2.choose_spec.1
    let D₁ := buildDecomp hp hodd hG₁
    let D₂ := buildDecomp hp hodd hG₂
    have hb : D₁.b = D₂.b := congrArg (fun u : Param => u.1.1) heq
    -- Extract equality of cM and tuple after subst
    have hGiso : Nonempty (G₁ ≃* G₂) := by
      -- Transport through a general helper on equal encoded tuples
      have haux : ∀ (b₁ b₂ : Fin (a + 1)) (c₁ : Sb b₁.1) (c₂ : Sb b₂.1)
          (t₁ : MulAut (repM b₁.1 c₁) × MulAut (repM b₁.1 c₁) × repM b₁.1 c₁ × Fin p × repM b₁.1 c₁)
          (t₂ : MulAut (repM b₂.1 c₂) × MulAut (repM b₂.1 c₂) × repM b₂.1 c₂ × Fin p × repM b₂.1 c₂),
          (⟨b₁, c₁, t₁⟩ : Param) = ⟨b₂, c₂, t₂⟩ →
          ∀ (e₁ : D₁.M ≃* repM b₁.1 c₁) (e₂ : D₂.M ≃* repM b₂.1 c₂),
          b₁.1 = D₁.b → b₂.1 = D₂.b →
          (∀ m : D₁.M, e₁ ⟨D₁.y * m.1 * D₁.y⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.y⟩ = t₁.1 (e₁ m)) →
          (∀ m : D₂.M, e₂ ⟨D₂.y * m.1 * D₂.y⁻¹, D₂.hM_norm.conj_mem m.1 m.2 D₂.y⟩ = t₂.1 (e₂ m)) →
          (∀ m : D₁.M, e₁ ⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.x⟩ = t₁.2.1 (e₁ m)) →
          (∀ m : D₂.M, e₂ ⟨D₂.x * m.1 * D₂.x⁻¹, D₂.hM_norm.conj_mem m.1 m.2 D₂.x⟩ = t₂.2.1 (e₂ m)) →
          (∃ m₁ : D₁.M, e₁ m₁ = t₁.2.2.1 ∧ D₁.x * D₁.y * D₁.x⁻¹ = m₁.1 * D₁.y ^ t₁.2.2.2.1.1) →
          (∃ m₂ : D₂.M, e₂ m₂ = t₂.2.2.1 ∧ D₂.x * D₂.y * D₂.x⁻¹ = m₂.1 * D₂.y ^ t₂.2.2.2.1.1) →
          e₁ ⟨D₁.x ^ (2 ^ (a - D₁.b)), D₁.hx_pow⟩ = t₁.2.2.2.2 →
          e₂ ⟨D₂.x ^ (2 ^ (a - D₂.b)), D₂.hx_pow⟩ = t₂.2.2.2.2 →
          Nonempty (G₁ ≃* G₂) := by
        rintro b₁ b₂ c₁ c₂ t₁ t₂ heq e₁ e₂ hb1 hb2 hy1 hy2 hx1 hx2 ⟨m₁, hm1, hxy1⟩ ⟨m₂, hm2, hxy2⟩ hp1 hp2
        cases heq
        let eM : D₁.M ≃* D₂.M := e₁.trans e₂.symm
        have hm12 : eM m₁ = m₂ := by
          change e₂.symm (e₁ m₁) = m₂
          rw [hm1, ← hm2, e₂.symm_apply_apply]
        refine ⟨iso_of_same_params hp D₁ D₂ (hb1.symm.trans hb2) eM ?_ ?_ m₁ t₁.2.2.2.1 hxy1 ?_ ?_⟩
        · intro m
          have h1 := hy1 m
          have h2 := hy2 (eM m)
          have h3 : e₂ (eM m) = e₁ m := e₂.apply_symm_apply (e₁ m)
          have h4 : eM ⟨D₁.y * m.1 * D₁.y⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.y⟩ =
              ⟨D₂.y * (eM m).1 * D₂.y⁻¹, D₂.hM_norm.conj_mem (eM m).1 (eM m).2 D₂.y⟩ := by
            apply e₂.injective
            calc e₂ (eM ⟨D₁.y * m.1 * D₁.y⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.y⟩)
                = e₁ ⟨D₁.y * m.1 * D₁.y⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.y⟩ := e₂.apply_symm_apply _
              _ = t₁.1 (e₁ m) := h1
              _ = t₁.1 (e₂ (eM m)) := by rw [h3]
              _ = e₂ ⟨D₂.y * (eM m).1 * D₂.y⁻¹, D₂.hM_norm.conj_mem (eM m).1 (eM m).2 D₂.y⟩ := h2.symm
          exact congrArg Subtype.val h4
        · intro m
          have h1 := hx1 m
          have h2 := hx2 (eM m)
          have h3 : e₂ (eM m) = e₁ m := e₂.apply_symm_apply (e₁ m)
          have h4 : eM ⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.x⟩ =
              ⟨D₂.x * (eM m).1 * D₂.x⁻¹, D₂.hM_norm.conj_mem (eM m).1 (eM m).2 D₂.x⟩ := by
            apply e₂.injective
            calc e₂ (eM ⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.x⟩)
                = e₁ ⟨D₁.x * m.1 * D₁.x⁻¹, D₁.hM_norm.conj_mem m.1 m.2 D₁.x⟩ := e₂.apply_symm_apply _
              _ = t₁.2.1 (e₁ m) := h1
              _ = t₁.2.1 (e₂ (eM m)) := by rw [h3]
              _ = e₂ ⟨D₂.x * (eM m).1 * D₂.x⁻¹, D₂.hM_norm.conj_mem (eM m).1 (eM m).2 D₂.x⟩ := h2.symm
          exact congrArg Subtype.val h4
        · rw [hm12]; exact hxy2
        · have h4 : eM ⟨D₁.x ^ (2 ^ (a - D₁.b)), D₁.hx_pow⟩ = ⟨D₂.x ^ (2 ^ (a - D₂.b)), D₂.hx_pow⟩ := by
            apply e₂.injective
            calc e₂ (eM ⟨D₁.x ^ (2 ^ (a - D₁.b)), D₁.hx_pow⟩)
                = e₁ ⟨D₁.x ^ (2 ^ (a - D₁.b)), D₁.hx_pow⟩ := e₂.apply_symm_apply _
              _ = t₁.2.2.2.2 := hp1
              _ = e₂ ⟨D₂.x ^ (2 ^ (a - D₂.b)), D₂.hx_pow⟩ := hp2.symm
          exact congrArg Subtype.val h4
      -- Apply haux to encode s₁ = encode s₂
      let Mgrp₁ : FiniteGrp.{0} := FiniteGrp.of D₁.M
      let Mgrp₂ : FiniteGrp.{0} := FiniteGrp.of D₂.M
      let cM₁ : Sb D₁.b := ⟨Quotient.mk _ Mgrp₁, Mgrp₁, D₁.hM_card, rfl⟩
      let cM₂ : Sb D₂.b := ⟨Quotient.mk _ Mgrp₂, Mgrp₂, D₂.hM_card, rfl⟩
      let e₁ : D₁.M ≃* repM D₁.b cM₁ :=
        ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice (Quotient.exact (hrepM_mk D₁.b cM₁).symm))).groupIsoToMulEquiv
      let e₂ : D₂.M ≃* repM D₂.b cM₂ :=
        ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice (Quotient.exact (hrepM_mk D₂.b cM₂).symm))).groupIsoToMulEquiv
      let xy₁ := (Equiv.ofBijective _ D₁.hH_bij).symm ⟨D₁.x * D₁.y * D₁.x⁻¹, D₁.hH_norm.conj_mem D₁.y D₁.hyH D₁.x⟩
      let xy₂ := (Equiv.ofBijective _ D₂.hH_bij).symm ⟨D₂.x * D₂.y * D₂.x⁻¹, D₂.hH_norm.conj_mem D₂.y D₂.hyH D₂.x⟩
      apply haux _ _ _ _ _ _ heq e₁ e₂ rfl rfl
      · intro m; change e₁ _ = e₁ ⟨D₁.y * (e₁.symm (e₁ m)).1 * D₁.y⁻¹, _⟩; simp
      · intro m; change e₂ _ = e₂ ⟨D₂.y * (e₂.symm (e₂ m)).1 * D₂.y⁻¹, _⟩; simp
      · intro m; change e₁ _ = e₁ ⟨D₁.x * (e₁.symm (e₁ m)).1 * D₁.x⁻¹, _⟩; simp
      · intro m; change e₂ _ = e₂ ⟨D₂.x * (e₂.symm (e₂ m)).1 * D₂.x⁻¹, _⟩; simp
      · refine ⟨xy₁.1, rfl, ?_⟩
        have h := congrArg Subtype.val ((Equiv.ofBijective _ D₁.hH_bij).apply_symm_apply
          ⟨D₁.x * D₁.y * D₁.x⁻¹, D₁.hH_norm.conj_mem D₁.y D₁.hyH D₁.x⟩)
        exact h.symm
      · refine ⟨xy₂.1, rfl, ?_⟩
        have h := congrArg Subtype.val ((Equiv.ofBijective _ D₂.hH_bij).apply_symm_apply
          ⟨D₂.x * D₂.y * D₂.x⁻¹, D₂.hH_norm.conj_mem D₂.y D₂.hyH D₂.x⟩)
        exact h.symm
      · rfl
      · rfl
    obtain ⟨eG⟩ := hGiso
    apply Subtype.ext
    rw [← s₁.2.choose_spec.2, ← s₂.2.choose_spec.2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) eG.toGrpIso⟩
  -- Bound Nat.card Param
  have hS_le : Nat.card S ≤ Nat.card Param := Nat.card_le_card_of_injective encode hinj
  have hS_eq : Erdos1160.g (2 ^ a * p) = Nat.card S := (Nat.card_coe_set_eq S).symm
  rw [hS_eq]
  refine hS_le.trans ?_
  haveI : ∀ b : ℕ, Fintype (Sb b) := fun b => (hSbfin b).fintype
  haveI : ∀ (b : ℕ) (c : Sb b), Fintype (MulAut (repM b c)) := fun _ _ => Fintype.ofFinite _
  haveI : ∀ (b : ℕ) (c : Sb b), Fintype (repM b c) := fun _ _ => Fintype.ofFinite _
  letI : Fintype Param := inferInstanceAs (Fintype ((b : Fin (a + 1)) × (c : Sb b.1) ×
    (MulAut (repM b.1 c) × MulAut (repM b.1 c) × repM b.1 c × Fin p × repM b.1 c)))
  rw [Nat.card_eq_fintype_card]
  have hParamCard : Fintype.card Param =
      ∑ b : Fin (a + 1), ∑ c : Sb b.1,
        Fintype.card (MulAut (repM b.1 c) × MulAut (repM b.1 c) × repM b.1 c × Fin p × repM b.1 c) := by
    change Fintype.card ((b : Fin (a + 1)) × (c : Sb b.1) ×
      (MulAut (repM b.1 c) × MulAut (repM b.1 c) × repM b.1 c × Fin p × repM b.1 c)) = _
    simp_rw [Fintype.card_sigma]
  rw [hParamCard, Fin.sum_univ_eq_sum_range
    (fun b => ∑ c : Sb b, Fintype.card (MulAut (repM b c) × MulAut (repM b c) × repM b c × Fin p × repM b c))]
  apply Finset.sum_le_sum
  intro b _
  have hinner : ∀ c : Sb b,
      Fintype.card (MulAut (repM b c) × MulAut (repM b c) × repM b c × Fin p × repM b c) ≤
      2 ^ (2 * b ^ 2 + 2 * b) * p := by
    intro c
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    simp only [Fintype.card_eq_nat_card]
    have hA := card_mulAut_le_two_pow_sq (hrepM_card b c)
    have hM := hrepM_card b c
    rw [hM]
    calc Nat.card (MulAut (repM b c)) * (Nat.card (MulAut (repM b c)) * (2 ^ b * (p * 2 ^ b)))
        ≤ 2 ^ (b ^ 2) * (2 ^ (b ^ 2) * (2 ^ b * (p * 2 ^ b))) :=
          Nat.mul_le_mul hA (Nat.mul_le_mul_right _ hA)
      _ = 2 ^ (2 * b ^ 2 + 2 * b) * p := by
          have : 2 ^ (b ^ 2) * (2 ^ (b ^ 2) * (2 ^ b * (p * 2 ^ b))) =
              (2 ^ (b ^ 2) * 2 ^ (b ^ 2) * (2 ^ b * 2 ^ b)) * p := by ring
          rw [this, ← pow_add, ← pow_add, ← pow_add]
          congr 2; ring
  calc ∑ c : Sb b, Fintype.card (MulAut (repM b c) × MulAut (repM b c) × repM b c × Fin p × repM b c)
      ≤ ∑ _c : Sb b, 2 ^ (2 * b ^ 2 + 2 * b) * p := Finset.sum_le_sum (fun c _ => hinner c)
    _ = Fintype.card (Sb b) * (2 ^ (2 * b ^ 2 + 2 * b) * p) := by simp
    _ = Erdos1160.g (2 ^ b) * 2 ^ (2 * b ^ 2 + 2 * b) * p := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq, mul_assoc]; rfl

/-! ### Part 5: Combining with `fixed_rank_prime_power_upper` and Higman's lower bound -/

private lemma g_one_le : Erdos1160.g 1 ≤ 1 := by
  classical
  let U : FiniteGrp.{0} := FiniteGrp.of PUnit
  have hsub : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 1} ⊆
      {Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) U} := by
    rintro _ ⟨G, hG, rfl⟩
    simp only [Set.mem_singleton_iff]
    haveI : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hG).1
    let e : G ≃* U :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => (1 : G)
        left_inv := fun x => Subsingleton.elim _ _
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

private lemma g_two_le : Erdos1160.g 2 ≤ 1 := by
  classical
  let Z2 : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod 2))
  have hZ2 : Nat.card Z2 = 2 := by
    change Nat.card (Multiplicative (ZMod 2)) = 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hsub : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2} ⊆
      {Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) Z2} := by
    rintro _ ⟨G, hG, rfl⟩
    simp only [Set.mem_singleton_iff]
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    haveI : IsCyclic G := isCyclic_of_prime_card hG
    haveI : IsCyclic Z2 := isCyclic_of_prime_card hZ2
    let e : G ≃* Z2 := mulEquivOfCyclicCardEq (hG.trans hZ2.symm)
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

theorem g_two_pow_le_fixed (b : ℕ) : Erdos1160.g (2 ^ b) ≤ (b + 1) * 2 ^ (b ^ 3 / 8) := by
  rcases b with _ | _ | b'
  · simpa using g_one_le
  · simpa using g_two_le.trans (by decide : 1 ≤ 2)
  · set b := b' + 2
    have hb : 2 ≤ b := by omega
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hup := Erdos1160Certificate.Upper.fixed_rank_prime_power_upper (p := 2) (a := b) hb
    have heach : ∀ d ∈ Finset.Ico 2 b, 2 ^ (b * d * (b - d) / 2) ≤ 2 ^ (b ^ 3 / 8) := by
      intro d hd
      have hdb : d ≤ b := (Finset.mem_Ico.mp hd).2.le
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      rw [Nat.le_div_iff_mul_le (by decide : 0 < 8)]
      have h1 : 2 * (b * d * (b - d) / 2) ≤ b * d * (b - d) := Nat.mul_div_le _ _
      have h2 : 4 * (d * (b - d)) ≤ b ^ 2 := by
        zify [hdb]
        nlinarith [sq_nonneg ((b : ℤ) - 2 * d)]
      have h3 : 4 * (b * d * (b - d)) ≤ b ^ 3 := by
        calc 4 * (b * d * (b - d)) = b * (4 * (d * (b - d))) := by ring
          _ ≤ b * b ^ 2 := Nat.mul_le_mul_left b h2
          _ = b ^ 3 := by ring
      omega
    have hsum : ∑ d ∈ Finset.Ico 2 b, 2 ^ (b * d * (b - d) / 2) ≤ (b - 2) * 2 ^ (b ^ 3 / 8) := by
      calc ∑ d ∈ Finset.Ico 2 b, 2 ^ (b * d * (b - d) / 2)
          ≤ ∑ _d ∈ Finset.Ico 2 b, 2 ^ (b ^ 3 / 8) := Finset.sum_le_sum heach
        _ = (b - 2) * 2 ^ (b ^ 3 / 8) := by simp
    have hpos : 1 ≤ 2 ^ (b ^ 3 / 8) := Nat.one_le_pow _ 2 (by decide)
    change (Erdos1160Certificate.OfficialCount.classesOfOrder (2 ^ b)).ncard ≤ _
    calc (Erdos1160Certificate.OfficialCount.classesOfOrder (2 ^ b)).ncard
        ≤ 2 + (b - 2) * 2 ^ (b ^ 3 / 8) := hup.trans (Nat.add_le_add_left hsum 2)
      _ ≤ 2 * 2 ^ (b ^ 3 / 8) + (b - 2) * 2 ^ (b ^ 3 / 8) := by omega
      _ = b * 2 ^ (b ^ 3 / 8) := by rw [← Nat.add_mul, Nat.add_sub_cancel' hb]
      _ ≤ (b + 1) * 2 ^ (b ^ 3 / 8) := Nat.mul_le_mul_right _ (by omega)

private lemma sq_add_one_le_two_pow : ∀ a : ℕ, 7 ≤ a → (a + 1) ^ 2 ≤ 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hlin : (k + 2) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
    calc (k + 1 + 1) ^ 2 = (k + 2) ^ 2 := by ring
      _ ≤ 2 * (k + 1) ^ 2 := hlin
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (k + 1) := by rw [pow_succ']

theorem g_two_pow_mul_prime_exp_le {a p : ℕ} (ha : 7 ≤ a) (hp : p.Prime) (hodd : Odd p) (hle : p ≤ 2 ^ a) :
    Erdos1160.g (2 ^ a * p) ≤ 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 4 * a) := by
  have hsum := g_two_pow_mul_prime_sum_le a p hp hodd
  have heach : ∀ b ∈ Finset.range (a + 1),
      Erdos1160.g (2 ^ b) * 2 ^ (2 * b ^ 2 + 2 * b) * p ≤
      (a + 1) * 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 2 * a) * p := by
    intro b hb
    have hba : b ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hg := g_two_pow_le_fixed b
    have h1 : (b + 1) * 2 ^ (b ^ 3 / 8) ≤ (a + 1) * 2 ^ (a ^ 3 / 8) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide)
        (Nat.div_le_div_right (Nat.pow_le_pow_left hba 3)))
    have h2 : 2 ^ (2 * b ^ 2 + 2 * b) ≤ 2 ^ (2 * a ^ 2 + 2 * a) :=
      Nat.pow_le_pow_right (by decide) (by nlinarith)
    calc Erdos1160.g (2 ^ b) * 2 ^ (2 * b ^ 2 + 2 * b) * p
        ≤ ((a + 1) * 2 ^ (a ^ 3 / 8)) * 2 ^ (2 * a ^ 2 + 2 * a) * p :=
          Nat.mul_le_mul_right p (Nat.mul_le_mul (hg.trans h1) h2)
      _ = (a + 1) * 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 2 * a) * p := by rw [pow_add, pow_add]; ring
  have h1 : Erdos1160.g (2 ^ a * p) ≤ (a + 1) ^ 2 * 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 2 * a) * p := by
    calc Erdos1160.g (2 ^ a * p)
        ≤ ∑ _b ∈ Finset.range (a + 1), (a + 1) * 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 2 * a) * p :=
          hsum.trans (Finset.sum_le_sum heach)
      _ = (a + 1) ^ 2 * 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 2 * a) * p := by simp [sq, mul_assoc]
  calc Erdos1160.g (2 ^ a * p)
      ≤ 2 ^ a * 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 2 * a) * 2 ^ a :=
        h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ (sq_add_one_le_two_pow a ha)) hle)
    _ = 2 ^ (a ^ 3 / 8 + 2 * a ^ 2 + 4 * a) := by
        rw [← pow_add, ← pow_add]; congr 1; ring

theorem sq_exp_poly_lower {m : ℕ} (hm : 20 ≤ m) :
    2 * m ^ 3 ≤ 27 * ((Finset.range (m + 1)).sup fun d =>
      let r := m - d; r * (d * (d + 1) / 2 - r) - d ^ 2) + 14 * m ^ 2 := by
  let d := 2 * m / 3
  let r := m - d
  have hd : d ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by dsimp [d]; omega)
  have hsup : r * (d * (d + 1) / 2 - r) - d ^ 2 ≤
      (Finset.range (m + 1)).sup (fun k => let s := m - k; s * (k * (k + 1) / 2 - s) - k ^ 2) :=
    Finset.le_sup (f := fun k => let s := m - k; s * (k * (k + 1) / 2 - s) - k ^ 2) hd
  suffices h : 2 * m ^ 3 ≤ 27 * (r * (d * (d + 1) / 2 - r) - d ^ 2) + 14 * m ^ 2 by omega
  let q := m / 3
  have hmod : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  have hdiv : m = 3 * q + m % 3 := by omega
  have hq : 6 ≤ q := by omega
  rcases hmod with h0 | h1 | h2
  · have hm3 : m = 3 * q := by omega
    have hdq : d = 2 * q := by dsimp [d]; omega
    have hrq : r = q := by dsimp [r]; omega
    have htri : d * (d + 1) / 2 = q * (2 * q + 1) := by
      rw [hdq]
      have : 2 * q * (2 * q + 1) = 2 * (q * (2 * q + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [htri, hrq, hdq, hm3]
    have hsub1 : q ≤ q * (2 * q + 1) := by nlinarith
    have hsub2 : (2 * q) ^ 2 ≤ q * (q * (2 * q + 1) - q) := by zify [hsub1]; nlinarith
    zify [hsub1, hsub2]; nlinarith
  · have hm3 : m = 3 * q + 1 := by omega
    have hdq : d = 2 * q := by dsimp [d]; omega
    have hrq : r = q + 1 := by dsimp [r]; omega
    have htri : d * (d + 1) / 2 = q * (2 * q + 1) := by
      rw [hdq]
      have : 2 * q * (2 * q + 1) = 2 * (q * (2 * q + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [htri, hrq, hdq, hm3]
    have hsub1 : q + 1 ≤ q * (2 * q + 1) := by nlinarith
    have hsub2 : (2 * q) ^ 2 ≤ (q + 1) * (q * (2 * q + 1) - (q + 1)) := by zify [hsub1]; nlinarith
    zify [hsub1, hsub2]; nlinarith
  · have hm3 : m = 3 * q + 2 := by omega
    have hdq : d = 2 * q + 1 := by dsimp [d]; omega
    have hrq : r = q + 1 := by dsimp [r]; omega
    have htri : d * (d + 1) / 2 = (2 * q + 1) * (q + 1) := by
      rw [hdq]
      have : (2 * q + 1) * (2 * q + 1 + 1) = 2 * ((2 * q + 1) * (q + 1)) := by ring
      rw [this, Nat.mul_div_right _ (by decide : 0 < 2)]
    rw [htri, hrq, hdq, hm3]
    have hsub1 : q + 1 ≤ (2 * q + 1) * (q + 1) := by nlinarith
    have hsub2 : (2 * q + 1) ^ 2 ≤ (q + 1) * ((2 * q + 1) * (q + 1) - (q + 1)) := by zify [hsub1]; nlinarith
    zify [hsub1, hsub2]; nlinarith

theorem g_two_pow_mul_prime_of_poly {a p m : ℕ}
    (ha : 7 ≤ a) (hm : 20 ≤ m) (hp : p.Prime) (hodd : Odd p) (hle : p ≤ 2 ^ a)
    (hpoly : 27 * a ^ 3 + 432 * a ^ 2 + 864 * a + 112 * m ^ 2 ≤ 16 * m ^ 3) :
    Erdos1160.g (2 ^ a * p) ≤ Erdos1160.g (2 ^ m) := by
  have hup := g_two_pow_mul_prime_exp_le ha hp hodd hle
  have hlo : 2 ^ ((Finset.range (m + 1)).sup fun d =>
      let r := m - d; r * (d * (d + 1) / 2 - r) - d ^ 2) ≤ Erdos1160.g (2 ^ m) :=
    Erdos1160Certificate.square_sup_lower m
  have hexp : a ^ 3 / 8 + 2 * a ^ 2 + 4 * a ≤
      (Finset.range (m + 1)).sup (fun d => let r := m - d; r * (d * (d + 1) / 2 - r) - d ^ 2) := by
    have hsq := sq_exp_poly_lower hm
    have hdiv : 8 * (a ^ 3 / 8) ≤ a ^ 3 := Nat.mul_div_le (a ^ 3) 8
    omega
  exact hup.trans ((Nat.pow_le_pow_right (by decide : 0 < 2) hexp).trans hlo)

lemma root_bound_to_m {a p m e : ℕ} (he : 1 ≤ e) (hpe : 2 ^ a ≤ p ^ e) (hhi : 2 ^ a * p < 2 ^ m) :
    (e + 1) * a + 1 ≤ e * m := by
  have h1 : 2 ^ ((e + 1) * a) < 2 ^ (e * m) := by
    have hpow1 : (2 ^ a) ^ e * 2 ^ a ≤ (2 ^ a) ^ e * p ^ e :=
      Nat.mul_le_mul_left _ hpe
    have hpow2 : (2 ^ a * p) ^ e < (2 ^ m) ^ e :=
      Nat.pow_lt_pow_left hhi (by omega)
    calc 2 ^ ((e + 1) * a)
        = (2 ^ a) ^ e * 2 ^ a := by rw [← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ (2 ^ a) ^ e * p ^ e := hpow1
      _ = (2 ^ a * p) ^ e := (mul_pow (2 ^ a) p e).symm
      _ < (2 ^ m) ^ e := hpow2
      _ = 2 ^ (e * m) := by rw [← pow_mul, mul_comm]
  have h2 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
  omega

end Erdos1160R2H4R1H2



theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1_H2_R2.H3 := by
  intro a p m hcase hp hodd hle _hm _hlo hhi
  rcases hcase with ⟨ha57, _ha140, hp3⟩ | ⟨ha25, _ha57, hp2⟩
  · have hm_rel : 4 * a + 1 ≤ 3 * m := Erdos1160R2H4R1H2.root_bound_to_m (by decide) hp3 hhi
    have hm20 : 20 ≤ m := by omega
    have hpoly : 27 * a ^ 3 + 432 * a ^ 2 + 864 * a + 112 * m ^ 2 ≤ 16 * m ^ 3 := by
      have hmul : 27 * (27 * a ^ 3 + 432 * a ^ 2 + 864 * a) + 336 * (3 * m) ^ 2 ≤ 16 * (3 * m) ^ 3 := by
        have h1 : (4 * a + 1) ^ 2 * (16 * (4 * a + 1) - 336) ≥ 27 * (27 * a ^ 3 + 432 * a ^ 2 + 864 * a) := by
          zify [show 336 ≤ 16 * (4 * a + 1) by omega]
          nlinarith [sq_nonneg (a : ℤ), show (57 : ℤ) ≤ a by omega]
        have h2 : (4 * a + 1) ^ 2 * (16 * (4 * a + 1) - 336) ≤ (3 * m) ^ 2 * (16 * (3 * m) - 336) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hm_rel 2) (by omega)
        have h3 : (3 * m) ^ 2 * (16 * (3 * m) - 336) = 16 * (3 * m) ^ 3 - 336 * (3 * m) ^ 2 := by
          zify [show 336 ≤ 16 * (3 * m) by omega, show 336 * (3 * m) ^ 2 ≤ 16 * (3 * m) ^ 3 by nlinarith]
          ring
        have h4 : 336 * (3 * m) ^ 2 ≤ 16 * (3 * m) ^ 3 := by nlinarith
        omega
      have heq1 : 16 * (3 * m) ^ 3 = 27 * (16 * m ^ 3) := by ring
      have heq2 : 336 * (3 * m) ^ 2 = 27 * (112 * m ^ 2) := by ring
      omega
    exact Erdos1160R2H4R1H2.g_two_pow_mul_prime_of_poly (by omega) hm20 hp hodd hle hpoly
  · have hm_rel : 3 * a + 1 ≤ 2 * m := Erdos1160R2H4R1H2.root_bound_to_m (by decide) hp2 hhi
    have hm20 : 20 ≤ m := by omega
    have hpoly : 27 * a ^ 3 + 432 * a ^ 2 + 864 * a + 112 * m ^ 2 ≤ 16 * m ^ 3 := by
      have hmul : 8 * (27 * a ^ 3 + 432 * a ^ 2 + 864 * a) + 224 * (2 * m) ^ 2 ≤ 16 * (2 * m) ^ 3 := by
        have h1 : (3 * a + 1) ^ 2 * (16 * (3 * a + 1) - 224) ≥ 8 * (27 * a ^ 3 + 432 * a ^ 2 + 864 * a) := by
          zify [show 224 ≤ 16 * (3 * a + 1) by omega]
          nlinarith [sq_nonneg (a : ℤ), show (25 : ℤ) ≤ a by omega]
        have h2 : (3 * a + 1) ^ 2 * (16 * (3 * a + 1) - 224) ≤ (2 * m) ^ 2 * (16 * (2 * m) - 224) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hm_rel 2) (by omega)
        have h3 : (2 * m) ^ 2 * (16 * (2 * m) - 224) = 16 * (2 * m) ^ 3 - 224 * (2 * m) ^ 2 := by
          zify [show 224 ≤ 16 * (2 * m) by omega, show 224 * (2 * m) ^ 2 ≤ 16 * (2 * m) ^ 3 by nlinarith]
          ring
        have h4 : 224 * (2 * m) ^ 2 ≤ 16 * (2 * m) ^ 3 := by nlinarith
        omega
      have heq1 : 16 * (2 * m) ^ 3 = 8 * (16 * m ^ 3) := by ring
      have heq2 : 224 * (2 * m) ^ 2 = 8 * (112 * m ^ 2) := by ring
      omega
    exact Erdos1160R2H4R1H2.g_two_pow_mul_prime_of_poly (by omega) hm20 hp hodd hle hpoly
