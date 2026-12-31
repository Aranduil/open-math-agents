import OMAStatements.S_mo_327847
import Mathlib

-- Credit: @mjkang-estrella (Codex, gpt-6.3-astra).
/-!
# The number-field poset via its finite regular actions

MO 327847, first question. This is a different split from the interval
compactness approach in PR 258848. The matching condition in H1 is explained
in the three Left to Solve board notes 3412372, 3412376 and 3412390.

For a finite list of fields, take the Galois closure of their compositum.
Over that quotient use two regular copies of the simple factors of the
base of a wreath product. Equivariant matchings are encoded by products
of diagonals. Identify the two copies by one matching. The other matchings
are then permutations commuting with the first action. H1 asks that the
transported action respect them and preserve the indicated orbit tests.
It does not assume a homomorphism between the finite quotients.

H2 is the group-theoretic double centralizer argument. H3 is the
absolute rigidity theorem of Neukirch and Uchida over the rationals.
We glue finite tests directly in the compact space of pairs of functions.
No coherence of choices of the finite actions is required.
-/
namespace OMA.R_mo_327847_R2
open OMA.S_mo_327847 InfiniteGalois
open scoped Pointwise

/-- The finite matching and orbit tests. The actions factor through
finite permutation groups, with possibly different kernels. -/
def H1 : Prop :=
  letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  ∀ (φ : NumberFields ≃o NumberFields) (s : Finset NumberFields),
    ∃ (X : Type) (_ : Finite X) (x : X)
      (a b : (Qbar ≃ₐ[ℚ] Qbar) →* Equiv.Perm X),
      (∀ y, ∃ g, a g x = y) ∧
      (∀ g h, a g x = a h x → a g = a h) ∧
      (∀ y, ∃ g, b g x = y) ∧
      (∀ e : Equiv.Perm X, (∀ g y, e (a g y) = a g (e y)) →
        ∀ h y, e (b h y) = b h (e y)) ∧
      ∀ K ∈ s, ∀ g h, a g x = b h x →
        (g ∈ K.val.fixingSubgroup ↔ h ∈ (φ K).val.fixingSubgroup)

/-- A regular permutation group is the centralizer of its centralizer. -/
def H2 : Prop :=
  ∀ (P X : Type) [Group P] [Finite X] (x : X) (a : P →* Equiv.Perm X),
    (∀ y, ∃ g, a g x = y) →
    (∀ g h, a g x = a h x → a g = a h) →
    ∀ v : Equiv.Perm X,
      (∀ e : Equiv.Perm X, (∀ g y, e (a g y) = a g (e y)) →
        ∀ y, e (v y) = v (e y)) →
      ∀ g, a g x = v x → a g = v

/-- Neukirch–Uchida for the automorphisms of the absolute Galois group
of the rationals (compact Hausdorff, so a continuous bijection is a homeomorphism).
K. Uchida, Isomorphisms of Galois groups, J. Math. Soc. Japan 28 (1976). -/
def H3 : Prop :=
  letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  ∀ e : (Qbar ≃ₐ[ℚ] Qbar) ≃* (Qbar ≃ₐ[ℚ] Qbar), Continuous e →
    ∃ σ : (Qbar ≃ₐ[ℚ] Qbar), ∀ g, e g = σ * g * σ⁻¹

/-- Two clopen tests can be compared by a closed condition. -/
lemma closed_tests {Z : Type} [TopologicalSpace Z] (K L : NumberFields)
    (a b : Z → (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ))) (ha : Continuous a) (hb : Continuous b) :
    IsClosed {z | a z ∈ K.val.fixingSubgroup ↔ b z ∈ L.val.fixingSubgroup} := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have cl (M : NumberFields) (f : Z → (Qbar ≃ₐ[ℚ] Qbar)) (hf : Continuous f) :
      IsClopen {z | f z ∈ M.val.fixingSubgroup} :=
    (show IsClopen (M.val.fixingSubgroup : Set (Qbar ≃ₐ[ℚ] Qbar)) from
      ⟨fixingSubgroup_isClosed M.val, (isOpen_iff_finite M.val).2 M.property⟩).preimage hf
  have A := cl K a ha
  have B := cl L b hb
  convert (A.1.inter B.1).union (A.2.isClosed_compl.inter B.2.isClosed_compl) using 1
  ext
  simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
  tauto

lemma separate (x : (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ))) (hx : ∀ K : NumberFields, x ∈ K.val.fixingSubgroup) :
    x = 1 := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : Algebra.IsAlgebraic ℚ Qbar := AlgebraicClosure.isAlgebraic ℚ
  ext u
  let K : NumberFields := ⟨IntermediateField.adjoin ℚ {u},
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral u)⟩
  exact (IntermediateField.mem_fixingSubgroup_iff K.val x).1 (hx K) u
    (IntermediateField.mem_adjoin_simple_self ℚ u)

/-- From all finite matching data obtain simultaneous finite tests for
multiplication and inverse choices. No lifts need to be homomorphisms. -/
lemma finite_lift (h₁ : H1) (h₂ : H2) (φ : NumberFields ≃o NumberFields)
    (s : Finset NumberFields) :
    letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
    ∃ f t : (Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar), ∀ K ∈ s,
      (∀ g h k : (Qbar ≃ₐ[ℚ] Qbar), g * h * k⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * f h * (f k)⁻¹ ∈ (φ K).val.fixingSubgroup) ∧
      (∀ g h, g * (t h)⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * h⁻¹ ∈ (φ K).val.fixingSubgroup) := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  obtain ⟨X, hX, x, a, b, ha, hreg, hb, hc, htest⟩ := h₁ φ s
  let : Finite X := hX
  have eq (g h) (he : a g x = b h x) : a g = b h :=
    h₂ _ _ x a ha hreg (b h) (fun e he y => hc e he h y) g he
  choose f hf using fun g => hb (a g x)
  choose t ht using fun h => ha (b h x)
  have ef (g) : a g = b (f g) := eq g _ (hf g).symm
  have et (h) : a (t h) = b h := eq _ h (ht h)
  refine ⟨f, t, fun K hK => ⟨fun g h k => htest K hK _ _ ?_, fun g h => htest K hK _ _ ?_⟩⟩
  · rw [map_mul a, map_mul a, map_inv a, ef g, ef h, ef k, map_mul b, map_mul b, map_inv b]
  · rw [map_mul, map_inv, et, ef, map_mul, map_inv]

lemma closed_all {Z I : Type} [TopologicalSpace Z] {p : I → Z → Prop}
    (h : ∀ i, IsClosed {z | p i z}) : IsClosed {z | ∀ i, p i z} := by
  rw [Set.ofPred_forall p]
  exact isClosed_iInter h

set_option maxHeartbeats 650000 in
/-- Compactness using triples for multiplication and mixed pairs for the
inverse. Every function evaluation in a test is at a fixed argument. -/
lemma coherent (h₁ : H1) (h₂ : H2) (φ : NumberFields ≃o NumberFields) :
    letI : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
    ∃ f t : (Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar), ∀ K : NumberFields,
      (∀ g h k : (Qbar ≃ₐ[ℚ] Qbar), g * h * k⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * f h * (f k)⁻¹ ∈ (φ K).val.fixingSubgroup) ∧
      (∀ g h, g * (t h)⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * h⁻¹ ∈ (φ K).val.fixingSubgroup) := by
  classical
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  let D (K : NumberFields) : Set (((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)) × ((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar))) :=
    {p | (∀ g h k : (Qbar ≃ₐ[ℚ] Qbar), g * h * k⁻¹ ∈ K.val.fixingSubgroup ↔
        p.1 g * p.1 h * (p.1 k)⁻¹ ∈ (φ K).val.fixingSubgroup) ∧
      (∀ g h, g * (p.2 h)⁻¹ ∈ K.val.fixingSubgroup ↔
        p.1 g * h⁻¹ ∈ (φ K).val.fixingSubgroup)}
  have hD (K) : IsClosed (D K) := by
    unfold D
    apply IsClosed.inter
    · apply closed_all
      intro g
      apply closed_all
      intro h
      apply closed_all
      intro k
      refine closed_tests (Z := (((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)) × ((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)))) K (φ K) (fun _ => g * h * k⁻¹)
          (fun p => p.1 g * p.1 h * (p.1 k)⁻¹) continuous_const ?_
      exact (((continuous_apply g).comp continuous_fst).mul
        ((continuous_apply h).comp continuous_fst)).mul
          ((continuous_apply k).comp continuous_fst).inv
    · apply closed_all
      intro g
      apply closed_all
      intro h
      refine closed_tests (Z := (((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)) × ((Qbar ≃ₐ[ℚ] Qbar) → (Qbar ≃ₐ[ℚ] Qbar)))) K (φ K) (fun p => g * (p.2 h)⁻¹)
          (fun p => p.1 g * h⁻¹) ?_ ?_
      · exact continuous_const.mul ((continuous_apply h).comp continuous_snd).inv
      · exact ((continuous_apply g).comp continuous_fst).mul continuous_const
  let U (s : Finset NumberFields) := ⋂ K ∈ s, D K
  have hU (s) : IsClosed (U s) := isClosed_iInter fun K => isClosed_iInter fun _ => hD K
  have dir : Directed (· ⊇ ·) U := by
    refine fun s t => ⟨s ∪ t, ?_, ?_⟩
    · exact fun p hp => Set.mem_iInter₂.mpr fun K hk =>
        Set.mem_iInter₂.mp hp K (Finset.mem_union_left _ hk)
    · exact fun p hp => Set.mem_iInter₂.mpr fun K hk =>
        Set.mem_iInter₂.mp hp K (Finset.mem_union_right _ hk)
  have ne (s) : (U s).Nonempty := by
    obtain ⟨f, t, ht⟩ := finite_lift h₁ h₂ φ s
    exact ⟨(f, t), Set.mem_iInter₂.mpr ht⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    U dir ne (fun s => (hU s).isCompact) hU
  exact ⟨p.1, p.2, fun K => Set.mem_iInter₂.mp (Set.mem_iInter.mp hp {K}) K
    (Finset.mem_singleton_self _)⟩

/-- The mixed tests describe a closed graph. The second factor is compact,
so preimages of closed sets under the forward map are closed. -/
lemma lift_continuous (φ : NumberFields ≃o NumberFields)
    (f t : (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ)) → (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ)))
    (h : ∀ (K : NumberFields) (g v : (@AlgEquiv ℚ Qbar Qbar _ _ _
      (AlgebraicClosure.instAlgebra ℚ) (AlgebraicClosure.instAlgebra ℚ))),
      g * (t v)⁻¹ ∈ K.val.fixingSubgroup ↔
        f g * v⁻¹ ∈ (φ K).val.fixingSubgroup) :
    Continuous f := by
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  have hgraph : IsClosed {p : (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar) | f p.1 = p.2} := by
    have eq : {p : (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar) | f p.1 = p.2} =
        ⋂ (K : NumberFields) (v : (Qbar ≃ₐ[ℚ] Qbar)),
          {p | p.1 * (t v)⁻¹ ∈ K.val.fixingSubgroup ↔
            p.2 * v⁻¹ ∈ (φ K).val.fixingSubgroup} := by
      ext p
      constructor
      · intro hp
        change f p.1 = p.2 at hp
        exact Set.mem_iInter₂.mpr fun K v => (h K p.1 v).trans (by rw [hp])
      · intro hp
        apply mul_inv_eq_one.mp
        apply separate
        intro L
        obtain ⟨K, rfl⟩ := φ.surjective L
        apply (h K p.1 p.2).mp
        apply (Set.mem_iInter₂.mp hp K p.2).mpr
        rw [mul_inv_cancel]
        exact Subgroup.one_mem _
    rw [eq]
    exact isClosed_iInter fun K => isClosed_iInter fun v =>
      closed_tests (Z := (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar)) K (φ K) (fun p => p.1 * (t v)⁻¹)
        (fun p => p.2 * v⁻¹) (continuous_fst.mul continuous_const)
          (continuous_snd.mul continuous_const)
  apply continuous_iff_isClosed.mpr
  intro S hS
  have eq : f ⁻¹' S = Prod.fst '' ({p : (Qbar ≃ₐ[ℚ] Qbar) × (Qbar ≃ₐ[ℚ] Qbar) | f p.1 = p.2} ∩ Prod.snd ⁻¹' S) := by
    ext g
    constructor
    · intro hg
      exact ⟨(g, f g), ⟨rfl, hg⟩, rfl⟩
    · rintro ⟨⟨x,y⟩, ⟨he, hy⟩, rfl⟩
      change f x = y at he
      change f x ∈ S
      exact he.symm ▸ (show y ∈ S from hy)
  rw [eq]
  exact ((hgraph.inter (hS.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_327847.main := by
  intro h₁ h₂ h₃ φ
  let : Algebra ℚ Qbar := AlgebraicClosure.instAlgebra ℚ
  let : IsGalois ℚ Qbar := { to_isSeparable := inferInstance, to_normal := inferInstance }
  obtain ⟨f, t, ht⟩ := coherent h₁ h₂ φ
  have left : Function.LeftInverse t f := by
    intro g
    apply Eq.symm
    apply mul_inv_eq_one.mp
    exact separate _ fun K => ((ht K).2 g (f g)).mpr (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  have right : Function.RightInverse t f := by
    intro g
    apply mul_inv_eq_one.mp
    apply separate
    intro L
    obtain ⟨K, rfl⟩ := φ.surjective L
    exact ((ht K).2 (t g) g).mp (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  have mul (g h : (Qbar ≃ₐ[ℚ] Qbar)) : f (g * h) = f g * f h := by
    apply Eq.symm
    apply mul_inv_eq_one.mp
    apply separate
    intro L
    obtain ⟨K, rfl⟩ := φ.surjective L
    exact ((ht K).1 g h (g * h)).mp (by rw [mul_inv_cancel]; exact Subgroup.one_mem _)
  let e : (Qbar ≃ₐ[ℚ] Qbar) ≃* (Qbar ≃ₐ[ℚ] Qbar) := ⟨⟨f, t, left, right⟩, mul⟩
  obtain ⟨σ, hσ⟩ := h₃ e (lift_continuous φ f t fun K => (ht K).2)
  refine ⟨σ, fun K => ?_⟩
  have hm (g : (Qbar ≃ₐ[ℚ] Qbar)) : g ∈ K.val.fixingSubgroup ↔ e g ∈ (φ K).val.fixingSubgroup := by
    have h0 : f 1 = 1 := map_one e
    have hh := (ht K).1 g 1 1
    rw [h0, inv_one, mul_one, mul_one, mul_one, mul_one] at hh
    exact hh
  have he : (φ K).val.fixingSubgroup = (K.val.map σ.toAlgHom).fixingSubgroup := by
    rw [IsGalois.map_fixingSubgroup]
    ext g
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · intro hg
      obtain ⟨u, rfl⟩ := e.surjective g
      exact ⟨u, (hm u).mpr hg, (hσ u).symm⟩
    · rintro ⟨u, hu, rfl⟩
      rw [← show e u = (MulAut.conj σ) • u from hσ u]
      exact (hm u).mp hu
  exact (fixedField_fixingSubgroup _).symm.trans
    ((congrArg IntermediateField.fixedField he).trans (fixedField_fixingSubgroup _))

end OMA.R_mo_327847_R2

