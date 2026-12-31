import OMAReductions.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
# Encode the entire projective graph in a plane function field

Use all homogeneous presentations simultaneously, then extract a finite
set of equations by Noetherianity. A primitive element and denominator
clearing let one additional parameter suffice for every coefficient.
Transport back by the inverse automorphism, including the nonzero tests.

Projector and minor lemmas adapted from @William7743, with earlier credits below.
Source: https://github.com/lefttosolve2/open-math-agents/blob/d11f6c932b5c4f74afaa9f8139415bfbba9adb87/proofs/wp-hodge-conjecture.R2.H3.R2.H1.lean
-/
namespace ImageSupport

open OMA.S_wp_hodge_conjecture Set
open scoped BigOperators


-- Projector calculations adapted from @AnilAlapati and @matthewalbert-tech.
namespace ConeChart
open OMA.S_wp_hodge_conjecture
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076d4e34604bfb386f38f62706b7ad88852ce350/proofs/wp-hodge-conjecture.R2.H2.lean (via LTS Wiki)
-- Cone/height tools adapted from @tharunekam. Projector identities from
-- @AnilAlapati. The growth argument adapts my earlier simultaneous-height proof.
open MvPolynomial
lemma projPt_eq_iff {n : ℕ} {z w : Fin (n + 1) → ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    projPt z = projPt w ↔ ∃ α : ℂ, α ≠ 0 ∧ ∀ i, z i = α * w i := by
  constructor
  · intro h
    have hex : ∃ j₀ : Fin (n + 1), w j₀ ≠ 0 := by
      by_contra h0; push Not at h0; exact hw (funext h0)
    obtain ⟨j₀, hwj⟩ := hex
    have hNz : (∑ j, z j * star (z j)) ≠ 0 := normSum_ne_zero' hz
    have hNw : (∑ j, w j * star (w j)) ≠ 0 := normSum_ne_zero' hw
    have hdiag : z j₀ * star (z j₀) / (∑ j, z j * star (z j)) =
        w j₀ * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (j₀, j₀)
    have hzj : z j₀ ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_div] at hdiag
      exact (div_ne_zero (mul_ne_zero hwj (star_ne_zero.mpr hwj)) hNw) hdiag.symm
    have hsz : star (z j₀) ≠ 0 := star_ne_zero.mpr hzj
    have hsw : star (w j₀) ≠ 0 := star_ne_zero.mpr hwj
    refine ⟨(star (w j₀) * ∑ j, z j * star (z j)) / (star (z j₀) * ∑ j, w j * star (w j)),
      div_ne_zero (mul_ne_zero hsw hNz) (mul_ne_zero hsz hNw), fun i => ?_⟩
    have hij : z i * star (z j₀) / (∑ j, z j * star (z j)) =
        w i * star (w j₀) / (∑ j, w j * star (w j)) := congr_fun h (i, j₀)
    field_simp [hNz, hNw, hsz] at hij ⊢
    linear_combination hij
  · rintro ⟨α, hα, hzw⟩
    ext ⟨i, j⟩
    simp only [projPt]
    have hαs : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
    have hnum : z i * star (z j) = (α * star α) * (w i * star (w j)) := by
      rw [hzw i, hzw j, star_mul]; ring
    have hden : (∑ k, z k * star (z k)) = (α * star α) * ∑ k, w k * star (w k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hzw k, star_mul]; ring
    rw [hnum, hden, mul_div_mul_left _ _ hαs]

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

variable {n m k d : ℕ}
abbrev Vec (s : ℕ) := Fin (s+1) → ℂ
abbrev Poly (s : ℕ) := MvPolynomial (Fin (s+1)) ℂ
abbrev Tuple (m n : ℕ) := Fin (n+1) → Poly m

noncomputable def values (P : Tuple m n) (z : Vec m) : Vec n := fun i => eval z (P i)

def charts (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Set (Tuple m n) :=
  {P | (∃ e : ℕ, ∀ i, (P i).IsHomogeneous e) ∧
    ∀ z : Vec m, z ≠ 0 → projPt z ∈ A →
      values P z ≠ 0 → projPt (values P z) = F (projPt z)}

def Covered (A : Set (HSpace m)) (F : C(HSpace m, HSpace n)) : Prop :=
  ∀ z : Vec m, z ≠ 0 → projPt z ∈ A → ∃ P ∈ charts A F, values P z ≠ 0

lemma proportional_of_minors {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (cross : ∀ i j, y j * v i - y i * v j = 0) : projPt v = projPt y := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ny
  change y j ≠ 0 at hj
  have h : v j ≠ 0 := by
    intro bad
    apply nv
    funext i
    have e := sub_eq_zero.mp (cross i j)
    rw [bad,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left hj
  apply (projPt_eq_iff nv ny).mpr
  refine ⟨v j / y j,div_ne_zero h hj,fun i => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hj]
  simpa only [mul_comm] using sub_eq_zero.mp (cross i j)

lemma minors_of_proportional {v y : Vec n} (nv : v ≠ 0) (ny : y ≠ 0)
    (eq : projPt v = projPt y) (i j : Fin (n+1)) : y j * v i - y i * v j = 0 := by
  obtain ⟨a,_,ha⟩ := (projPt_eq_iff nv ny).mp eq
  rw [ha i,ha j]
  ring

end ConeChart
end ImageSupport

open Set MvPolynomial
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}
noncomputable def pt (L : Type) [CommRing L] [Algebra L ℂ] (t a : ℂ) :
    MvPolynomial Bool L →+* ℂ := eval₂Hom (algebraMap L ℂ) (fun i : Bool => if i then t else a)

/-- Every finite tuple of complex coefficients lives in a single plane function field over L. -/
theorem primitive (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set ℂ) (fin : S.Finite) :
    ∃ a : ℂ, S ⊆ (Subfield.closure ((pt L t a).range : Set ℂ) : Set ℂ) := by
  classical
  let A := Algebra.adjoin L ({t} : Set ℂ)
  let K := Subfield.closure (A : Set ℂ)
  have hle : A.toSubring ≤ K.toSubring := Subfield.subset_closure
  let i : A →+* K := Subring.inclusion hle
  let : Algebra A K := i.toAlgebra
  let : IsScalarTower A K ℂ := .of_algebraMap_eq fun _ => rfl
  let : Algebra.IsAlgebraic A ℂ := ha
  have inj : Function.Injective i := fun x y e => Subtype.ext (congrArg (fun z : K => z.val) e)
  let : Algebra.IsAlgebraic K ℂ := Algebra.IsAlgebraic.extendScalars inj
  let B := IntermediateField.adjoin K S
  let : Finite S := fin
  let : FiniteDimensional K B := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) x).isIntegral)
  obtain ⟨a,gen⟩ := Field.exists_primitive_element K B
  refine ⟨a.val,?_⟩
  let P := pt L t a.val
  let T := Subfield.closure (P.range : Set ℂ)
  have KT : K ≤ T := by
    apply Subfield.closure_le.mpr
    intro x hx
    apply Subfield.subset_closure
    change x ∈ Algebra.adjoin L ({t} : Set ℂ) at hx
    change x ∈ P.range
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain rfl : x = t := hx
      exact ⟨X true,by simp [P,pt]⟩
    | algebraMap x => exact ⟨C x,by simp [P,pt]⟩
    | add x y _ _ h k => exact P.range.add_mem h k
    | mul x y _ _ h k => exact P.range.mul_mem h k
  let J : IntermediateField K B :=
    { T.comap B.toSubfield.subtype with
      algebraMap_mem' := fun x => KT x.property }
  have le : IntermediateField.adjoin K ({a} : Set B) ≤ J := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro b (rfl : b = a)
    change b.val ∈ T
    exact Subfield.subset_closure (show b.val ∈ P.range from ⟨X false,by simp [P,pt]⟩)
  rw [gen] at le
  intro x hx
  let b : B := ⟨x,IntermediateField.subset_adjoin K S hx⟩
  exact le (show b ∈ (⊤ : IntermediateField K B) from trivial)
end Orbit

open Set MvPolynomial
namespace Orbit
variable {ι R : Type} [CommRing R]

/-- Lift a polynomial over a field of fractions to one with coefficients in the ring.
The common denominator remains nonzero at the original specialization. -/
lemma clear_coeff (φ : R →+* ℂ) (p : MvPolynomial ι ℂ)
    (mem : ∀ i ∈ p.support, coeff i p ∈ Subfield.closure (φ.range : Set ℂ)) :
    ∃ q : MvPolynomial ι R, ∀ x,
      eval₂Hom φ x q = 0 ↔ eval x p = 0 := by
  classical
  have lift : ∀ s : Finset (ι →₀ ℕ), s ⊆ p.support →
      ∃ (q : MvPolynomial ι R) (d : R), φ d ≠ 0 ∧
      MvPolynomial.map φ q = C (φ d) * ∑ i ∈ s, monomial i (coeff i p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun _ => ⟨0,1,by simp,by simp⟩
    | @insert i s ni ih =>
      intro sub
      have h := mem i (sub (Finset.mem_insert_self _ _))
      rw [Subfield.mem_closure_iff, Subring.closure_eq] at h
      obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,he⟩ := h
      have nb : φ b ≠ 0 := by
        intro e
        have hn := mem_support_iff.mp (sub (Finset.mem_insert_self i s))
        exact hn (he.symm.trans (by rw [e,div_zero]))
      obtain ⟨q,d,nd,eq⟩ := ih (fun j hj => sub (Finset.mem_insert_of_mem hj))
      refine ⟨C d * monomial i a + C b * q,b*d,by rw [map_mul]; exact mul_ne_zero nb nd,?_⟩
      rw [map_add,map_mul,map_mul,map_C,map_C,map_monomial,eq,map_mul,
        Finset.sum_insert ni,monomial_eq,monomial_eq,(div_eq_iff nb).mp he,map_mul,map_mul]
      ring
  obtain ⟨q,d,nd,eq⟩ := lift p.support (by rfl)
  rw [← p.as_sum] at eq
  refine ⟨q,fun x => ?_⟩
  change eval₂ φ x q = 0 ↔ _
  rw [← eval_map,eq,map_mul,eval_C,mul_eq_zero]
  simp only [nd,false_or]
end Orbit

open Set MvPolynomial
namespace Orbit
variable {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ} {ι : Type} [Finite ι]

theorem encode (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ)
    (S : Set (MvPolynomial ι ℂ)) :
    ∃ (a : ℂ) (E : Finset (MvPolynomial ι (MvPolynomial Bool L))),
      ∀ x, (∀ P ∈ E, eval₂Hom (pt L t a) x P = 0) ↔ ∀ p ∈ S, eval x p = 0 := by
  classical
  obtain ⟨s,sub,eq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := MvPolynomial ι ℂ) S).mp (Ideal.fg_of_isNoetherianRing (Ideal.span S))
  let A := ⋃ p ∈ s, (fun i => coeff i p) '' (p.support : Set (ι →₀ ℕ))
  have fin : A.Finite :=
    s.finite_toSet.biUnion fun p _ => p.support.finite_toSet.image _
  obtain ⟨a,mem⟩ := primitive ha A fin
  choose! f hf using fun p (hp : p ∈ s) => clear_coeff (pt L t a) p fun i hi =>
    mem (mem_iUnion₂.mpr ⟨p,hp,⟨i,hi,rfl⟩⟩)
  refine ⟨a,s.image f,fun x => ⟨?_,?_⟩⟩
  · intro he p hp
    have le : Ideal.span S ≤ RingHom.ker (eval x) := by
      change Ideal.span S = Ideal.span (s : Set (MvPolynomial ι ℂ)) at eq
      rw [eq,Ideal.span_le]
      intro q hq
      exact (hf q hq x).mp (he _ (Finset.mem_image_of_mem f hq))
    exact le (Ideal.subset_span hp)
  · intro h p hp
    obtain ⟨p,hq,rfl⟩ := Finset.mem_image.mp hp
    exact (hf p hq x).mpr (h p (sub hq))

omit [Finite ι] in
lemma equiv {τ : ℂ ≃+* ℂ} (fix : ∀ z : L, τ (algebraMap L ℂ z) = algebraMap L ℂ z)
    (u b : ℂ) (x : ι → ℂ) (P : MvPolynomial ι (MvPolynomial Bool L)) :
    τ (eval₂Hom (pt L u b) x P) = eval₂Hom (pt L (τ u) (τ b)) (τ ∘ x) P := by
  have h : τ.toRingHom.comp (pt L u b) = pt L (τ u) (τ b) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,pt,pt,eval₂Hom_C,eval₂Hom_C]
      exact fix c
    · intro i
      cases i <;> simp [pt]
  exact (map_eval₂Hom _ _ τ.toRingHom P).trans (eval₂Hom_congr h rfl rfl)
end Orbit

open Set MvPolynomial OMA.S_wp_hodge_conjecture ImageSupport.ConeChart
namespace Orbit
abbrev Idx (s n : ℕ) := Fin (s+1) ⊕ Fin (n+1)
abbrev Equations (s n : ℕ) (L : Type) [CommRing L] :=
  Finset (MvPolynomial (Idx s n) (MvPolynomial Bool L))
variable {s n : ℕ} {L : Type} [CommRing L] [Algebra L ℂ] {t : ℂ}

def holds (E : Equations s n L) (t a : ℂ) (z : Vec s) (w : Vec n) : Prop :=
  ∀ P ∈ E, eval₂Hom (pt L t a) (Sum.elim z w) P = 0

def presents (E : Equations s n L) (t a : ℂ) (Z : Set (HSpace s))
    (G : C(HSpace s,HSpace n)) : Prop :=
  ∀ z : Vec s, z ≠ 0 → ∀ w : Vec n, w ≠ 0 →
    (holds E t a z w ↔ projPt z ∈ Z ∧ projPt w = G (projPt z))

theorem graph_plane {Z : Set (HSpace s)} {G : C(HSpace s,HSpace n)}
    (hZ : ProjAlg s Z) (reg : Covered Z G)
    (ha : Algebra.IsAlgebraic (Algebra.adjoin L {t}) ℂ) :
    ∃ (a : ℂ) (E : Equations s n L), presents E t a Z G := by
  classical
  obtain ⟨T,hom,descr⟩ := hZ
  let H := rename (Sum.inl : Fin (s+1) → Idx s n) (R := ℂ)
  let W (P : Tuple s n) (i j : Fin (n+1)) :=
    MvPolynomial.X (Sum.inr j) * H (P i) - MvPolynomial.X (Sum.inr i) * H (P j)
  let S := H '' T ∪ {f | ∃ P ∈ charts Z G, ∃ i j, W P i j = f}
  obtain ⟨a,E,he⟩ := encode ha S
  refine ⟨a,E,?_⟩
  intro z nz w nw
  have copy (f : Poly s) : eval (Sum.elim z w) (H f) = eval z f := eval_rename _ _ _
  have cross (P : Tuple s n) (i j) :
      eval (Sum.elim z w) (W P i j) = w j * values P z i - w i * values P z j := by
    simp only [W,map_sub,map_mul,eval_X,Sum.elim_inr,copy,values]
  rw [holds,he]
  constructor
  · intro h
    have hz : projPt z ∈ Z := (descr _).mpr ⟨z,nz,rfl,
      fun f hf => (copy f).symm.trans (h _ (.inl (mem_image_of_mem _ hf)))⟩
    obtain ⟨P,hP,v⟩ := reg z nz hz
    refine ⟨hz,Eq.trans (Eq.symm ?_) (hP.2 z nz hz v)⟩
    apply proportional_of_minors v nw
    intro i j
    rw [← cross]
    exact h _ (.inr ⟨P,hP,i,j,rfl⟩)
  · rintro ⟨hz,eq⟩ _ (⟨f,hf,rfl⟩ | ⟨P,hP,i,j,rfl⟩)
    · rw [copy]
      obtain ⟨u,nu,e,van⟩ := (descr _).mp hz
      obtain ⟨c,_,h⟩ := (projPt_eq_iff nz nu).mp e.symm
      have hu : z = c • u := funext h
      obtain ⟨d,hd⟩ := hom f hf
      rw [hu,eval_smul hd,van _ hf,mul_zero]
    · rw [cross]
      by_cases zero : values P z = 0
      · rw [zero,Pi.zero_apply,Pi.zero_apply,mul_zero,mul_zero,sub_zero]
      exact minors_of_proportional zero nw ((hP.2 z nz hz zero).trans eq.symm) i j
end Orbit

open Set MvPolynomial OMA.S_wp_hodge_conjecture ImageSupport.ConeChart
namespace Orbit
variable {s n : ℕ} {K : IntermediateField ℚ ℂ} {L : Subalgebra K ℂ} {t a : ℂ}
  {E : Equations s n L} {Z : Set (HSpace s)} {G : C(HSpace s,HSpace n)}

lemma nonzero {ι : Type} {z : ι → ℂ} (τ : ℂ ≃+* ℂ) (nz : z ≠ 0) : τ ∘ z ≠ 0 := by
  intro e
  apply nz
  funext i
  exact τ.injective ((congrFun e i).trans (map_zero τ).symm)

lemma curve_conj {τ : ℂ ≃+* ℂ} (fix : ∀ z : L, τ z = z.val) :
    ∀ Q : MvPolynomial Bool L, pt L t a Q = 0 → pt L (τ t) (τ a) Q = 0 := by
  have h : τ.toRingHom.comp (pt L t a) = pt L (τ t) (τ a) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [RingHom.comp_apply,pt,pt,eval₂Hom_C,eval₂Hom_C]
      exact fix c
    · intro i
      cases i <;> simp [pt]
  intro Q hQ
  rw [← h,RingHom.comp_apply,hQ,map_zero]

theorem transport (he : presents E t a Z G) {τ : ℂ ≃+* ℂ} (fix : ∀ z : L, τ z = z.val)
    {z : Vec s} {w : Vec n} (nz : z ≠ 0) (nw : w ≠ 0) (h : holds E (τ t) (τ a) z w) :
    ∃ u, u ≠ 0 ∧ projPt u ∈ G '' Z ∧ projPt w = projPt (τ ∘ u) := by
  have eq : τ ∘ Sum.elim (τ.symm ∘ z) (τ.symm ∘ w) = Sum.elim z w := by
    funext i
    cases i <;> simp
  have rel : holds E t a (τ.symm ∘ z) (τ.symm ∘ w) := by
    intro P hp
    apply τ.injective
    rw [equiv (L := L) (τ := τ) fix, eq, h P hp, map_zero]
  obtain ⟨hz,hw⟩ := (he _ (nonzero _ nz) _ (nonzero _ nw)).mp rel
  exact ⟨_,nonzero τ.symm nw,⟨_,hz,hw.symm⟩,congrArg projPt (funext fun i =>
    (τ.apply_symm_apply (w i)).symm)⟩
end Orbit

open ImageSupport.ConeChart Orbit
theorem OMA.solution :
    OMA.R_wp_hodge_conjecture_R2_H3_R2_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro s n t K L alg Z G az reg
  have loc : Covered Z G := by
    intro z nz hz
    obtain ⟨e,P,hom,non,eq⟩ := reg z nz hz
    exact ⟨P,⟨⟨e,hom⟩,eq⟩,non⟩
  obtain ⟨a,E,he⟩ := graph_plane az loc alg
  exact ⟨a,E,he,fun τ fix => ⟨curve_conj (t := t) (a := a) (L := L) (τ := τ) fix,
    fun _ _ nz nw h => transport he (τ := τ) fix nz nw h⟩⟩
