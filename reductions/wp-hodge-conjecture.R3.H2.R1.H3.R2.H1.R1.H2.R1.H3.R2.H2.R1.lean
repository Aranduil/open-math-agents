import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2
import Mathlib

-- Reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2.R1 of step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H2.R1.H3.R2.H2
-- Credit: @Zihanbubu

/-!
# From one generic section to a dense open set
H2 of #407860. Original problem #36594.

Separate detection at a single algebraically independent tuple,
invariance of supported images modulo boundaries under automorphisms
over a countable field of definition, and a closed presentation of
the nonzero-test locus. The action in H2 is on the parameters only.
There is no claim that a field automorphism is continuous or even
acts on our chains.

For transitivity we adapt the construction in Mathlib's
FieldTheory.IsAlgClosed.Classification to prescribe the images of
finitely many elements. For category compare the analytic frontier
argument of #407568. The test locus here need not be analytic.
-/
open OMA.S_wp_hodge_conjecture Set Module Submodule Filter Topology
noncomputable section
private lemma matchPerm {ι A : Type} (f g : ι → A)
    (hf : Function.Injective f) (hg : Function.Injective g) (s : Finset ι) :
    ∃ e : Equiv.Perm A, ∀ i ∈ s, e (f i) = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e.trans (Equiv.swap (e (f i)) (g i)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | h
    · simp
    · have ne : j ≠ i := by rintro rfl; exact hi h
      rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne, he j h]
      · exact fun eq => ne (hf (e.injective eq))
      · rw [he j h]; exact hg.ne ne

private lemma matchBasis {ι A B : Type} [Fintype ι]
    (f : ι → A) (g : ι → B) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : Cardinal.mk A = Cardinal.mk B) : ∃ e : A ≃ B, ∀ i, e (f i) = g i := by
  obtain ⟨r⟩ := Cardinal.eq.mp h
  obtain ⟨s,hs⟩ := matchPerm (r ∘ f) g (r.injective.comp hf) hg Finset.univ
  exact ⟨r.trans s, fun i => hs i (Finset.mem_univ i)⟩

open MvPolynomial in
private lemma conjugate {ι : Type} [Fintype ι] (K : Subfield ℂ) {v w : ι → ℂ}
    (hv : AlgebraicIndependent K v) (hw : AlgebraicIndependent K w) :
    ∃ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) ∧ σ ∘ v = w := by
  classical
  obtain ⟨A,va,ba⟩ := exists_isTranscendenceBasis_superset
    ((algebraicIndependent_subtype_range hv.injective).mpr hv)
  obtain ⟨B,wb,bb⟩ := exists_isTranscendenceBasis_superset
    ((algebraicIndependent_subtype_range hw.injective).mpr hw)
  let f : ι → A := fun i => ⟨v i, va (mem_range_self i)⟩
  let g : ι → B := fun i => ⟨w i, wb (mem_range_self i)⟩
  have hf : Function.Injective f := fun _ _ h => hv.injective (congrArg Subtype.val h)
  have hg : Function.Injective g := fun _ _ h => hw.injective (congrArg Subtype.val h)
  obtain ⟨e,he⟩ := matchBasis f g hf hg (ba.cardinalMk_eq bb)
  let u : A → ℂ := Subtype.val
  let r : B → ℂ := Subtype.val
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis u ba
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis r bb
  let perm : MvPolynomial A K ≃ₐ[K] MvPolynomial B K :=
    AlgEquiv.ofAlgHom (rename e) (rename e.symm) (by ext; simp) (by ext; simp)
  let corr := ba.1.aevalEquiv.symm.trans (perm.trans bb.1.aevalEquiv)
  let σ := IsAlgClosure.equivOfEquiv ℂ ℂ corr.toRingEquiv
  have claim (P : MvPolynomial A K) : σ (aeval u P) = aeval r (rename e P) := by
    rw [show aeval u P = _ from (ba.1.algebraMap_aevalEquiv P).symm]
    unfold σ
    rw [IsAlgClosure.equivOfEquiv_algebraMap]
    change algebraMap _ ℂ (bb.1.aevalEquiv (perm
      (ba.1.aevalEquiv.symm (ba.1.aevalEquiv P)))) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨σ,?_,?_⟩
  · intro z hz
    have q := claim (C (⟨z,hz⟩ : K))
    rw [aeval_C, rename_C, aeval_C] at q
    exact q
  · funext i
    simpa [he, u, r] using claim (X (f i))


open MvPolynomial in
private lemma analyticEval {ι : Type} [Fintype ι] {K : Subfield ℂ} (p : MvPolynomial ι K) :
    AnalyticOnNhd ℂ (fun x : ι → ℂ => aeval x p) univ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact analyticOnNhd_const
  | add u v hu hv => simp only [map_add]; exact hu.add hv
  | mul_X p i hp =>
    simp only [map_mul, aeval_X]
    let f : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    exact hp.mul (f.analyticOnNhd _)

open MvPolynomial in
private lemma largeOrbit {ι : Type} [Fintype ι] (K : Subfield ℂ) [Countable K]
    (v : ι → ℂ) (hv : AlgebraicIndependent K v)
    (S : Set (ι → ℂ)) (F : ℕ → Set (ι → ℂ)) (hc : ∀ k, IsClosed (F k))
    (hF : ∀ x, x ∈ S ↔ ∃ j, x ∈ F j)
    (ho : ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → σ ∘ v ∈ S) :
    Dense (interior S) := by
  let P := MvPolynomial ι K
  haveI ct : Countable P := (MvPolynomial.basisMonomials ι K).repr.injective.countable
  let Z : (P × P) ⊕ ℕ → Set (ι → ℂ) :=
    Sum.elim (fun t => {x | aeval x t.1 = aeval x t.2}) F
  have hz (i) : IsClosed (Z i) := by
    cases i with
    | inl t =>
      exact isClosed_eq (continuousOn_univ.mp (analyticEval t.1).continuousOn)
        (continuousOn_univ.mp (analyticEval t.2).continuousOn)
    | inr j => exact hc j
  have dense : Dense (⋂ i, (frontier (Z i))ᶜ) := by
    apply dense_iInter_of_isOpen (fun _ => isClosed_frontier.isOpen_compl)
    intro i
    rw [dense_iff_closure_eq, closure_compl, interior_frontier (hz i), compl_empty]
  apply dense.mono
  intro x hx
  have good (i) (hi : x ∈ Z i) : x ∈ interior (Z i) := by
    by_contra ne
    exact (mem_iInter.mp hx i) ⟨subset_closure hi,ne⟩
  have ind : AlgebraicIndependent K x := by
    intro p q eq
    have h := good (Sum.inl (p,q)) eq
    have he : (fun z : ι → ℂ => aeval z p) = fun z : ι → ℂ => aeval z q :=
      (analyticEval p).eq_of_eventuallyEq (analyticEval q)
        (show (fun z : ι → ℂ => aeval z p) =ᶠ[𝓝 x] fun z => aeval z q from
          mem_interior_iff_mem_nhds.mp h)
    exact hv (congrFun he v)
  obtain ⟨σ,fix,eq⟩ := conjugate K hv ind
  obtain ⟨j,hj⟩ := (hF x).mp (eq ▸ ho σ fix)
  have sub : F j ⊆ S := fun y hy => (hF y).mpr ⟨j,hy⟩
  exact interior_mono sub (good (Sum.inr j) hj)



namespace OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1

def H1 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
      span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
    let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
      ∑ i, l i * z i=0}
    let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
      span ℚ {c : Chain (2*p) (HSpace n) |
        ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
    ∀ n p T, SmoothProj n (2*p+1) T → ∀ Z ⊆ T, SmallSupport n p Z →
      ∀ c : Chain (2*p) (HSpace n), ChainIn Z c → IsCycle c →
        ∀ φ : Chain (2*p) (HSpace n) →ₗ[ℚ] ℚ, B n p T ≤ φ.ker → φ c ≠ 0 →
        ∀ K : Subfield ℂ, Countable K →
          ∃ l : Fin (n+1) → ℂ, AlgebraicIndependent K l ∧ ∃ b ∈ G n p T l, φ b ≠ 0

def H2 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
      span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
    let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
      ∑ i, l i * z i=0}
    let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
      span ℚ {c : Chain (2*p) (HSpace n) |
        ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
    ∀ n p T, SmoothProj n (2*p+1) T → ∃ K : Subfield ℂ, Countable K ∧
      ∀ l : Fin (n+1) → ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) →
        G n p T l ≤ B n p T ⊔ G n p T (σ ∘ l)

def H3 : Prop :=
  let B := fun n k (T : Set (HSpace n)) =>
      span ℚ {c : Chain (2*k) (HSpace n) | ∃ b, ChainIn T b ∧ boundary (2*k) b=c}
    let H := fun n (l : Fin (n+1) → ℂ) => {x : HSpace n | ∃ z, z≠0 ∧ projPt z=x ∧
      ∑ i, l i * z i=0}
    let G := fun n p (T : Set (HSpace n)) (l : Fin (n+1) → ℂ) =>
      span ℚ {c : Chain (2*p) (HSpace n) |
        ∃ Z ⊆ T ∩ H n l, SmallSupport n p Z ∧ ChainIn Z c ∧ IsCycle c}
    ∀ n p T, SmoothProj n (2*p+1) T → ∀ φ : Chain (2*p) (HSpace n) →ₗ[ℚ] ℚ, B n p T ≤ φ.ker →
      ∃ F : ℕ → Set (Fin (n+1) → ℂ), (∀ j, IsClosed (F j)) ∧
        ∀ l, (∃ b ∈ G n p T l, φ b ≠ 0) ↔ ∃ j, l ∈ F j

theorem main : H1 → H2 → H3 → OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2.H2 := by
  intro test stable strata
  intro n p T ht Z sub small c hc cy φ hb hp
  obtain ⟨K,hK,act⟩ := stable n p T ht
  obtain ⟨v,hv,b,mem,nz⟩ := test n p T ht Z sub small c hc cy φ hb hp K hK
  obtain ⟨F,cl,eq⟩ := strata n p T ht φ hb
  let S := ⋃ j, F j
  have fs (x) : x ∈ S ↔ ∃ j, x ∈ F j := mem_iUnion
  refine ⟨interior S, isOpen_interior, largeOrbit K v hv S F cl fs ?_, ?_⟩
  · intro σ fix
    obtain ⟨y,yb,z,zm,rfl⟩ := Submodule.mem_sup.mp (act v σ fix mem)
    have zero : φ y = 0 := hb yb
    rw [map_add,zero,zero_add] at nz
    exact (fs _).mpr ((eq _).mp ⟨z,zm,nz⟩)
  · intro l hl
    exact (eq _).mpr ((fs _).mp (interior_subset hl))


end OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H2_R1_H3_R2_H2_R1
