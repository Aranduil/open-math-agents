import OMAStatements.S_mo_384084_c2
import Mathlib

/-!
From (a) to (b) the sets are mapped to the quotient by the subspace, where weak compactness makes them compact,
and Helly's theorem in dimension n - 1 applies. From (b) to (a), n weakly compact convex sets without a common
point are separated by functionals with sum zero, and the common kernel of these has codimension at most n - 1.
In a Banach space that is not reflexive, James's sequences give a functional that does not attain its supremum
on a closed bounded convex set, and the nested slices of that set satisfy (a) but not (b).
-/

namespace OMA.P_mo_384084_c2

open Set Module OMA.S_mo_384084_c2

universe u

section lcs

variable {V : Type u} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V]

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
lemma weak_cont (f : V →L[ℝ] ℝ) : Continuous fun w : WeakSpace ℝ V => f ((toWeakSpace ℝ V).symm w) :=
  WeakBilin.eval_continuous (topDualPairing ℝ V).flip f

/-- (a) implies (b) for weakly compact sets. -/
lemma a_to_b {n : ℕ} (hn : 1 ≤ n) {ι : Type u} (C : ι → Set V)
    (hc : ∀ i, IsCompact (toWeakSpace ℝ V '' C i)) (hconv : ∀ i, Convex ℝ (C i))
    (h : ∀ s : Fin n → ι, (⋂ j, C (s j)).Nonempty) (A : Submodule ℝ V) (hA : IsClosed (A : Set V))
    (hr : Module.rank ℝ (V ⧸ A) = ((n - 1 : ℕ) : Cardinal)) :
    ∃ v : V, ∀ i, ∃ x ∈ C i, x - v ∈ A := by
  classical
  have : Module.Finite ℝ (V ⧸ A) := Module.rank_lt_aleph0_iff.1 (hr ▸ Cardinal.natCast_lt_aleph0)
  have hfr : finrank ℝ (V ⧸ A) = n - 1 := finrank_eq_of_rank_eq hr
  let e := (finBasisOfFinrankEq ℝ (V ⧸ A) hfr).equivFun
  have : IsClosed (A : Set V) := hA
  have he : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
  let T : V →ₗ[ℝ] (Fin (n - 1) → ℝ) := e.toLinearMap ∘ₗ A.mkQ
  have hTc : Continuous T := he.comp continuous_quotient_mk'
  have hTw : Continuous fun w : WeakSpace ℝ V => T ((toWeakSpace ℝ V).symm w) := by
    refine continuous_pi fun j => ?_
    exact weak_cont ((ContinuousLinearMap.proj j).comp (⟨T, hTc⟩ : V →L[ℝ] (Fin (n - 1) → ℝ)))
  have hcomp : ∀ i, IsCompact (T '' C i) := fun i => by
    have := (hc i).image hTw
    rwa [image_image] at this
  obtain ⟨y, hy⟩ := Convex.helly_theorem_compact' (𝕜 := ℝ) (F := fun i => T '' C i)
    (fun i => (hconv i).linear_image T) hcomp (by
      intro I hI
      rw [finrank_fin_fun, Nat.sub_add_cancel hn] at hI
      rcases I.eq_empty_or_nonempty with rfl | hne
      · simp
      · have : Nonempty I := hne.to_subtype
        obtain ⟨g⟩ : Nonempty (I ↪ Fin n) := Function.Embedding.nonempty_of_card_le (by simpa using hI)
        obtain ⟨x, hx⟩ := h fun k => (Function.invFun g k : I)
        refine ⟨T x, mem_iInter₂.2 fun i hi => ⟨x, ?_, rfl⟩⟩
        have := mem_iInter.1 hx (g ⟨i, hi⟩)
        rwa [Function.leftInverse_invFun g.injective] at this)
  obtain ⟨v, hv⟩ : ∃ v, T v = y := by
    obtain ⟨q, hq⟩ := e.surjective y
    obtain ⟨v, rfl⟩ := A.mkQ_surjective q
    exact ⟨v, hq⟩
  refine ⟨v, fun i => ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_iInter.1 hy i
  refine ⟨x, hx, ?_⟩
  have h1 : e (A.mkQ (x - v)) = 0 := by
    have : T (x - v) = 0 := by rw [map_sub, hxy, hv, sub_self]
    exact this
  rw [LinearEquiv.map_eq_zero_iff] at h1
  exact (Submodule.Quotient.mk_eq_zero A).1 h1

omit [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- The quotient by the kernel of a continuous linear map to a finite-dimensional space. -/
lemma ker_quot {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F] (T : V →ₗ[ℝ] F) :
    Module.rank ℝ (V ⧸ LinearMap.ker T) = ((finrank ℝ (LinearMap.range T) : ℕ) : Cardinal) := by
  have h := T.quotKerEquivRange.lift_rank_eq
  rw [← finrank_eq_rank ℝ (LinearMap.range T), Cardinal.lift_natCast] at h
  have h' : Cardinal.lift.{0, u} (Module.rank ℝ (V ⧸ LinearMap.ker T)) =
      Cardinal.lift.{0, u} ((finrank ℝ (LinearMap.range T) : ℕ) : Cardinal) := by
    rw [h, Cardinal.lift_natCast]
  exact Cardinal.lift_injective h'

variable [LocallyConvexSpace ℝ V] [T2Space V]

/-- A closed subspace of finite codimension can be shrunk to any larger possible codimension. -/
lemma shrink {m : ℕ} (hm : (m : Cardinal) ≤ Module.rank ℝ V) (k : ℕ) :
    ∀ B : Submodule ℝ V, IsClosed (B : Set V) → ∀ p : ℕ, p + k = m →
      Module.rank ℝ (V ⧸ B) = (p : Cardinal) →
      ∃ A ≤ B, IsClosed (A : Set V) ∧ Module.rank ℝ (V ⧸ A) = (m : Cardinal) := by
  induction k with
  | zero => intro B hB p hp hr; exact ⟨B, le_rfl, hB, by rw [hr]; exact_mod_cast hp⟩
  | succ k ih =>
    intro B hB p hp hr
    have hne : B ≠ ⊥ := by
      rintro rfl
      rw [(Submodule.quotEquivOfEqBot (⊥ : Submodule ℝ V) rfl).rank_eq] at hr
      rw [hr] at hm
      have : m ≤ p := by exact_mod_cast hm
      omega
    obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    obtain ⟨g, hg⟩ := geometric_hahn_banach_point_point hb0
    have hgb : g b ≠ 0 := by rw [map_zero] at hg; exact hg.ne
    let T : V →ₗ[ℝ] (V ⧸ B) × ℝ := B.mkQ.prod g.toLinearMap
    have hker : LinearMap.ker T = B ⊓ LinearMap.ker g.toLinearMap := by
      ext x; simp [T]
    have hsurj : Function.Surjective T := by
      rintro ⟨q, r⟩
      obtain ⟨y, rfl⟩ := B.mkQ_surjective q
      refine ⟨y + ((r - g y) / g b) • b, Prod.ext ?_ ?_⟩
      · show B.mkQ (y + ((r - g y) / g b) • b) = B.mkQ y
        rw [map_add, map_smul, (by simpa using hb : B.mkQ b = 0), smul_zero, add_zero]
      · show g (y + ((r - g y) / g b) • b) = r
        rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hgb]; ring
    have hrank : Module.rank ℝ (V ⧸ (B ⊓ LinearMap.ker g.toLinearMap)) = ((p + 1 : ℕ) : Cardinal) := by
      rw [← hker, (T.quotKerEquivOfSurjective hsurj).rank_eq, rank_prod, hr]
      simp
    have hcl : IsClosed ((B ⊓ LinearMap.ker g.toLinearMap : Submodule ℝ V) : Set V) := by
      have : ((B ⊓ LinearMap.ker g.toLinearMap : Submodule ℝ V) : Set V) = (B : Set V) ∩ g ⁻¹' {0} := by
        ext x; simp
      rw [this]
      exact hB.inter (isClosed_singleton.preimage g.continuous)
    obtain ⟨A, hA, h1, h2⟩ := ih _ hcl (p + 1) (by omega) hrank
    exact ⟨A, hA.trans inf_le_left, h1, h2⟩

lemma weak_t2 : T2Space (WeakSpace ℝ V) := by
  refine T2Space.of_injective_continuous
    (f := fun (w : WeakSpace ℝ V) (g : V →L[ℝ] ℝ) => g ((toWeakSpace ℝ V).symm w)) ?_
    (continuous_pi fun g => weak_cont g)
  intro x y h
  by_contra hne
  obtain ⟨g, hg⟩ := geometric_hahn_banach_point_point
    (fun h' => hne ((toWeakSpace ℝ V).symm.injective h') :
      (toWeakSpace ℝ V).symm x ≠ (toWeakSpace ℝ V).symm y)
  exact hg.ne (congrFun h g)

/-- Weakly compact convex sets without a common point: functionals with sum zero that separate them. -/
lemma separate {n : ℕ} (K : Fin n → Set V) (hc : ∀ j, IsCompact (toWeakSpace ℝ V '' K j))
    (hconv : ∀ j, Convex ℝ (K j)) (hK : ¬ (⋂ j, K j).Nonempty) :
    ∃ f : Fin n → V →L[ℝ] ℝ, (∀ v, ∑ j, f j v = 0) ∧
      ∀ x : Fin n → V, (∀ j, x j ∈ K j) → ∑ j, f j (x j) < 0 := by
  classical
  have : T2Space (WeakSpace ℝ V) := weak_t2
  have : LocallyConvexSpace ℝ (WeakSpace ℝ V) :=
    inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ V).flip))
  let P : Set (Fin n → WeakSpace ℝ V) := Set.univ.pi fun j => toWeakSpace ℝ V '' K j
  let D : Set (Fin n → WeakSpace ℝ V) := range fun (w : WeakSpace ℝ V) (_ : Fin n) => w
  have hD : D = {y | ∀ j k, y j = y k} := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩ j k; rfl
    · intro h
      rcases isEmpty_or_nonempty (Fin n) with hE | ⟨⟨j⟩⟩
      · exact ⟨0, Subsingleton.elim _ _⟩
      · exact ⟨y j, funext fun k => h j k⟩
  have hDc : IsClosed D := by
    rw [hD]
    simp only [ofPred_forall]
    exact isClosed_iInter fun j => isClosed_iInter fun k =>
      isClosed_eq (continuous_apply j) (continuous_apply k)
  have hDconv : Convex ℝ D := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b _ _ _
    exact ⟨a • x + b • y, rfl⟩
  have hdis : Disjoint P D := by
    rw [Set.disjoint_left]
    rintro _ hP ⟨w, rfl⟩
    refine hK ⟨(toWeakSpace ℝ V).symm w, mem_iInter.2 fun j => ?_⟩
    obtain ⟨x, hx, hxw⟩ := hP j (mem_univ j)
    have : (toWeakSpace ℝ V).symm w = x := by rw [show w = toWeakSpace ℝ V x from hxw.symm]; simp
    rwa [this]
  obtain ⟨F, a, b, h1, h2, h3⟩ := geometric_hahn_banach_compact_closed
    (convex_pi fun j _ => (hconv j).linear_image (toWeakSpace ℝ V).toLinearMap)
    (isCompact_univ_pi hc) hDconv hDc hdis
  have h0 : ∀ w : WeakSpace ℝ V, F (fun _ => w) = 0 := by
    intro w
    by_contra hw
    have := h3 (fun _ => ((b - 1) / F (fun _ => w)) • w) ⟨_, rfl⟩
    have h4 : F (fun _ => ((b - 1) / F (fun _ => w)) • w) = b - 1 := by
      have : (fun _ : Fin n => ((b - 1) / F (fun _ => w)) • w) =
          ((b - 1) / F (fun _ => w)) • (fun _ : Fin n => w) := rfl
      rw [this, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
    linarith
  have hb : b < 0 := by
    have := h3 (fun _ => 0) ⟨0, rfl⟩
    rwa [h0] at this
  let f : Fin n → V →L[ℝ] ℝ := fun j =>
    F.comp ((ContinuousLinearMap.single ℝ (fun _ : Fin n => WeakSpace ℝ V) j).comp (toWeakSpaceCLM ℝ V))
  have hf : ∀ x : Fin n → V, ∑ j, f j (x j) = F fun j => toWeakSpace ℝ V (x j) := by
    intro x
    have : (fun j => toWeakSpace ℝ V (x j)) =
        ∑ j, Pi.single (M := fun _ : Fin n => WeakSpace ℝ V) j (toWeakSpace ℝ V (x j)) :=
      (Finset.univ_sum_single _).symm
    rw [this, map_sum]
    rfl
  refine ⟨f, fun v => ?_, fun x hx => ?_⟩
  · rw [hf fun _ => v, h0]
  · rw [hf x]
    have := h1 (fun j => toWeakSpace ℝ V (x j)) (fun j _ => mem_image_of_mem _ (hx j))
    linarith

/-- (b) implies (a) for weakly compact sets. -/
lemma b_to_a {n : ℕ} (hn : 1 ≤ n) (hdim : ((n - 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V) {ι : Type u}
    (C : ι → Set V) (hc : ∀ i, IsCompact (toWeakSpace ℝ V '' C i)) (hconv : ∀ i, Convex ℝ (C i))
    (h : ∀ A : Submodule ℝ V, IsClosed (A : Set V) →
      Module.rank ℝ (V ⧸ A) = ((n - 1 : ℕ) : Cardinal) → ∃ v : V, ∀ i, ∃ x ∈ C i, x - v ∈ A)
    (s : Fin n → ι) : (⋂ j, C (s j)).Nonempty := by
  by_contra hK
  obtain ⟨f, hf0, hf⟩ := separate (fun j => C (s j)) (fun j => hc _) (fun j => hconv _) hK
  let T : V →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun j => (f j).toLinearMap
  have hT : IsClosed ((LinearMap.ker T : Submodule ℝ V) : Set V) := by
    have : ((LinearMap.ker T : Submodule ℝ V) : Set V) = ⋂ j, f j ⁻¹' {0} := by
      ext x; simp [T, funext_iff]
    rw [this]
    exact isClosed_iInter fun j => isClosed_singleton.preimage (f j).continuous
  let S : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j
  have hS : ∀ y, S y = ∑ j, y j := fun y => by simp [S]
  have hfin : finrank ℝ (LinearMap.range T) ≤ n - 1 := by
    have h1 : LinearMap.range T ≤ LinearMap.ker S := by
      rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, hS]; exact hf0 v
    have h2 := S.finrank_range_add_finrank_ker
    have h3 : LinearMap.range S = ⊤ := by
      rw [LinearMap.range_eq_top]
      intro r
      refine ⟨Pi.single ⟨0, hn⟩ r, ?_⟩
      rw [hS]; simp
    rw [h3, finrank_top, finrank_self, finrank_fin_fun] at h2
    have := Submodule.finrank_mono h1
    omega
  obtain ⟨A, hA, hAc, hAr⟩ := shrink hdim (n - 1 - finrank ℝ (LinearMap.range T)) _ hT _ (by omega)
    (ker_quot T)
  obtain ⟨v, hv⟩ := h A hAc hAr
  choose x hx hxv using fun j => hv (s j)
  have h1 := hf x hx
  have h2 : ∀ j, f j (x j) = f j v := by
    intro j
    have : T (x j - v) = 0 := LinearMap.mem_ker.1 (hA (hxv j))
    have := congrFun this j
    have h3 : f j (x j - v) = 0 := this
    rwa [map_sub, sub_eq_zero] at h3
  simp_rw [h2] at h1
  rw [hf0] at h1
  exact lt_irrefl _ h1

theorem part_one (hV : SemiReflexive V) (n : ℕ) (hn : 1 ≤ n)
    (hdim : ((n - 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V) : HornKleeHolds n V := by
  intro ι C hC
  have hc : ∀ i, IsCompact (toWeakSpace ℝ V '' C i) := fun i => hV _ (hC i).1 (hC i).2.1 (hC i).2.2
  exact ⟨fun h A hA hr => a_to_b hn C hc (fun i => (hC i).2.2) h A hA hr,
    fun h s => b_to_a hn hdim C hc (fun i => (hC i).2.2) h s⟩

end lcs

/-! ### Banach spaces -/

section banach

variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In a reflexive space closed bounded convex sets are weakly compact. -/
lemma reflexive_semi (h : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)) :
    SemiReflexive V := by
  intro C hC hb hconv
  have h1 := NormedSpace.isCompact_closure_of_isBounded ℝ V (toWeakSpace ℝ V '' C)
    (by
      rw [preimage_image_eq _ (toWeakSpace ℝ V).injective]
      exact (NormedSpace.isVonNBounded_iff ℝ).1 hb)
    (by
      have : Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ V) = univ := by
        rw [Set.range_eq_univ]
        intro φ
        obtain ⟨x, hx⟩ := h (StrongDual.toWeakDual.symm φ)
        refine ⟨toWeakSpace ℝ V x, ?_⟩
        apply StrongDual.toWeakDual.symm.injective
        rw [← hx]; rfl
      rw [this]; exact subset_univ _)
  rwa [← hconv.toWeakSpace_closure ℝ, hC.closure_eq] at h1

/-- A functional that vanishes where finitely many functionals vanish is a combination of them. -/
lemma comb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {κ : Type*} [Fintype κ]
    (L : κ → StrongDual ℝ E) (g : StrongDual ℝ E) (h : ∀ x, (∀ i, L i x = 0) → g x = 0) :
    ∃ c : κ → ℝ, g = ∑ i, c i • L i := by
  have hspan : g.toLinearMap ∈ Submodule.span ℝ (range fun i => (L i).toLinearMap) := by
    refine mem_span_of_iInf_ker_le_ker fun x hx => ?_
    rw [LinearMap.mem_ker]
    exact h x fun i => (Submodule.mem_iInf _).1 hx i
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  refine ⟨c, ?_⟩
  ext x
  have := congrArg (fun K : E →ₗ[ℝ] ℝ => K x) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply] at this
  simp only [sum_apply, smul_apply]
  exact this.symm

/-- Some vector takes the values of `φ` at finitely many functionals. -/
lemma interpolate_alg (φ : StrongDual ℝ (StrongDual ℝ V)) (S : Finset (StrongDual ℝ V)) :
    ∃ x₀ : V, ∀ f ∈ S, f x₀ = φ f := by
  classical
  let T : V →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun f => (f : StrongDual ℝ V).toLinearMap
  by_contra hcon
  have hp : (fun f : S => φ f) ∉ LinearMap.range T := by
    rintro ⟨x, hx⟩
    exact hcon ⟨x, fun f hf => congrFun hx ⟨f, hf⟩⟩
  obtain ⟨a, ha, haT⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hp inferInstance
  have h1 : ∀ y : S → ℝ, a y = ∑ f, y f * a (Pi.single f 1) := by
    intro y
    conv_lhs => rw [← Finset.univ_sum_single y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    have : (Pi.single f (y f) : S → ℝ) = y f • Pi.single f 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul]
  have h2 : ∑ f : S, a (Pi.single f 1) • (f : StrongDual ℝ V) = 0 := by
    ext x
    have h3 : a (T x) = 0 := by
      have : a (T x) ∈ (LinearMap.range T).map a := ⟨T x, ⟨x, rfl⟩, rfl⟩
      rw [haT] at this; simpa using this
    rw [h1] at h3
    simp only [sum_apply, smul_apply, smul_eq_mul,
      zero_apply]
    rw [← h3]
    exact Finset.sum_congr rfl fun f _ => mul_comm _ _
  apply ha
  rw [h1]
  have h4 := congrArg φ h2
  rw [map_sum, map_zero] at h4
  rw [← h4]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Helly's interpolation: values of `φ` in the double dual at finitely many functionals are attained by a
vector of the space whose norm is at most `‖φ‖ + 1`. -/
lemma interpolate (φ : StrongDual ℝ (StrongDual ℝ V)) (S : Finset (StrongDual ℝ V)) :
    ∃ x : V, ‖x‖ ≤ ‖φ‖ + 1 ∧ ∀ f ∈ S, f x = φ f := by
  classical
  let T : V →ₗ[ℝ] (S → ℝ) := LinearMap.pi fun f => (f : StrongDual ℝ V).toLinearMap
  obtain ⟨x₀, hx₀⟩ := interpolate_alg φ S
  -- the subspace where all of them vanish
  let N : Submodule ℝ V := LinearMap.ker T
  have hN : IsClosed (N : Set V) := by
    have : (N : Set V) = ⋂ f : S, (f : StrongDual ℝ V) ⁻¹' {0} := by
      ext x; simp [N, T, funext_iff]
    rw [this]
    exact isClosed_iInter fun f => isClosed_singleton.preimage (f : StrongDual ℝ V).continuous
  have : IsClosed (N : Set V) := hN
  have hnorm : ‖(N.mkQ x₀ : V ⧸ N)‖ ≤ ‖φ‖ := by
    obtain ⟨g, hg1, hg2⟩ := exists_dual_vector'' ℝ (N.mkQ x₀)
    let g' : StrongDual ℝ V := g.comp N.mkQL
    have hg'n : ‖g'‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
      calc ‖g (N.mkQ x)‖ ≤ ‖g‖ * ‖(N.mkQ x : V ⧸ N)‖ := g.le_opNorm _
        _ ≤ 1 * ‖x‖ := by
          gcongr
          exact Submodule.Quotient.norm_mk_le N x
    obtain ⟨c, hg'c⟩ := comb (fun f : S => (f : StrongDual ℝ V)) g' fun x hx => by
      have : N.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero N).2 (LinearMap.mem_ker.2 (funext hx))
      show g (N.mkQ x) = 0
      rw [this, map_zero]
    have h5 : g' x₀ = φ g' := by
      rw [hg'c, map_sum]
      simp only [sum_apply, smul_apply, map_smul]
      exact Finset.sum_congr rfl fun f _ => by rw [hx₀ f f.2]
    have h6 : g' x₀ = ‖(N.mkQ x₀ : V ⧸ N)‖ := hg2
    rw [← h6, h5]
    calc φ g' ≤ ‖φ g'‖ := le_abs_self _
      _ ≤ ‖φ‖ * ‖g'‖ := φ.le_opNorm _
      _ ≤ ‖φ‖ * 1 := by gcongr
      _ = ‖φ‖ := mul_one _
  obtain ⟨x, hx, hxn⟩ := Submodule.Quotient.norm_mk_lt (S := N) (N.mkQ x₀) (ε := 1) one_pos
  refine ⟨x, by linarith, fun f hf => ?_⟩
  have h7 : x - x₀ ∈ N := by
    rw [← Submodule.Quotient.eq]; exact hx
  have h8 := congrFun (LinearMap.mem_ker.1 h7) ⟨f, hf⟩
  have h9 : f (x - x₀) = 0 := h8
  rw [map_sub, sub_eq_zero] at h9
  rw [h9, hx₀ f hf]

/-- For `φ` at distance at least `d` from the space, a functional of norm at most `1` that vanishes at finitely
many vectors and at which `φ` has the value `d / 2`. -/
lemma annihilate (φ : StrongDual ℝ (StrongDual ℝ V)) {d : ℝ} (hd : 0 < d)
    (hφ : ∀ x : V, d ≤ ‖φ - NormedSpace.inclusionInDoubleDual ℝ V x‖) (S : Finset V) :
    ∃ f : StrongDual ℝ V, ‖f‖ ≤ 1 ∧ φ f = d / 2 ∧ ∀ x ∈ S, f x = 0 := by
  classical
  let N : Submodule ℝ (StrongDual ℝ V) :=
    LinearMap.ker (LinearMap.pi fun x : S =>
      (NormedSpace.inclusionInDoubleDual ℝ V x).toLinearMap : StrongDual ℝ V →ₗ[ℝ] (S → ℝ))
  have hNm : ∀ f : StrongDual ℝ V, f ∈ N ↔ ∀ x ∈ S, f x = 0 := by
    intro f
    simp only [N, LinearMap.mem_ker, funext_iff]
    exact ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.2⟩
  let φN : StrongDual ℝ N := φ.comp N.subtypeL
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_extension_norm_eq N φN
  obtain ⟨c, hc⟩ := comb (fun x : S => NormedSpace.inclusionInDoubleDual ℝ V x) (φ - ψ) fun f hf => by
    have hfN : f ∈ N := (hNm f).2 fun x hx => hf ⟨x, hx⟩
    have := hψ1 ⟨f, hfN⟩
    show φ f - ψ f = 0
    rw [sub_eq_zero]; exact this.symm
  have hval : φ - ψ = NormedSpace.inclusionInDoubleDual ℝ V (∑ x : S, c x • (x : V)) := by
    rw [hc, map_sum]
    exact Finset.sum_congr rfl fun x _ => (map_smul _ _ _).symm
  have h1 : d ≤ ‖ψ‖ := by
    have h2 : ψ = φ - NormedSpace.inclusionInDoubleDual ℝ V (∑ x : S, c x • (x : V)) := by
      rw [← hval]; abel
    rw [h2]; exact hφ _
  obtain ⟨g, hg⟩ : ∃ g : N, d / 2 * ‖g‖ < ‖φN g‖ := by
    by_contra hcon
    push Not at hcon
    have : ‖ψ‖ ≤ d / 2 := by
      rw [hψ2]; exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hcon
    linarith
  have hgpos : 0 < ‖φN g‖ := lt_of_le_of_lt (by positivity) hg
  have hgφ : 0 < ‖φ (g : StrongDual ℝ V)‖ := hgpos
  have hg0 : φ (g : StrongDual ℝ V) ≠ 0 := norm_pos_iff.1 hgpos
  refine ⟨(d / 2 / φ (g : StrongDual ℝ V)) • (g : StrongDual ℝ V), ?_, ?_, fun x hx => ?_⟩
  · rw [norm_smul, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ d / 2), div_mul_eq_mul_div,
      div_le_one hgφ]
    exact hg.le
  · rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hg0]
  · rw [smul_apply, (hNm _).1 g.2 x hx, smul_zero]

variable [CompleteSpace V]

/-- James's sequences in a space that is not reflexive. -/
lemma james (h : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)) :
    ∃ (θ M : ℝ) (f : ℕ → StrongDual ℝ V) (x : ℕ → V), 0 < θ ∧ (∀ j, ‖f j‖ ≤ 1) ∧ (∀ i, ‖x i‖ ≤ M) ∧
      (∀ i j, i < j → f j (x i) = 0) ∧ ∀ i j, j ≤ i → f j (x i) = θ := by
  classical
  have : ∃ φ, φ ∉ Set.range (NormedSpace.inclusionInDoubleDual ℝ V) := by
    by_contra hcon; push Not at hcon; exact h hcon
  obtain ⟨φ, hφ⟩ := this
  have hiso : Isometry (NormedSpace.inclusionInDoubleDual ℝ V) :=
    (NormedSpace.inclusionInDoubleDualLi (𝕜 := ℝ) (E := V)).isometry
  have hcl : IsClosed (Set.range (NormedSpace.inclusionInDoubleDual ℝ V)) :=
    hiso.isClosedEmbedding.isClosed_range
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl φ hφ
  have hdist : ∀ x : V, d ≤ ‖φ - NormedSpace.inclusionInDoubleDual ℝ V x‖ := by
    intro x
    by_contra hlt
    push Not at hlt
    refine hball (a := NormedSpace.inclusionInDoubleDual ℝ V x) ?_ ⟨x, rfl⟩
    have h2 : dist φ (NormedSpace.inclusionInDoubleDual ℝ V x) =
        ‖φ - NormedSpace.inclusionInDoubleDual ℝ V x‖ :=
      dist_eq_norm (E := StrongDual ℝ (StrongDual ℝ V)) _ _
    rw [Metric.mem_ball, dist_comm, h2]; exact hlt
  obtain ⟨y, hy1, hy2⟩ := exists_seq_of_forall_finset_exists
    (α := StrongDual ℝ V × V)
    (fun p => ‖p.1‖ ≤ 1 ∧ φ p.1 = d / 2 ∧ ‖p.2‖ ≤ ‖φ‖ + 1 ∧ p.1 p.2 = d / 2)
    (fun p q => q.1 p.2 = 0 ∧ p.1 q.2 = d / 2) (by
      intro s hs
      obtain ⟨g, hg1, hg2, hg3⟩ := annihilate φ hd hdist (s.image Prod.snd)
      obtain ⟨z, hz1, hz2⟩ := interpolate φ (insert g (s.image Prod.fst))
      refine ⟨(g, z), ⟨hg1, hg2, hz1, ?_⟩, fun p hp => ⟨?_, ?_⟩⟩
      · exact (hz2 g (Finset.mem_insert_self _ _)).trans hg2
      · exact hg3 _ (Finset.mem_image_of_mem _ hp)
      · exact (hz2 _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))).trans (hs p hp).2.1)
  refine ⟨d / 2, ‖φ‖ + 1, fun j => (y j).1, fun i => (y i).2, by positivity, fun j => (hy1 j).1,
    fun i => (hy1 i).2.2.1, fun i j hij => (hy2 i j hij).1, fun i j hij => ?_⟩
  rcases hij.eq_or_lt with rfl | hlt
  · exact (hy1 _).2.2.2
  · exact (hy2 j i hlt).2

/-- In a space that is not reflexive there are nested closed bounded convex sets and a functional whose images
of these sets have no common point. -/
lemma nested (h : ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V)) :
    ∃ (F : StrongDual ℝ V) (D : ℕ → Set V), (∀ k, IsClosed (D k)) ∧ (∀ k, Bornology.IsVonNBounded ℝ (D k)) ∧
      (∀ k, Convex ℝ (D k)) ∧ (∀ k, (D k).Nonempty) ∧ (∀ k l, k ≤ l → D l ⊆ D k) ∧
      ∀ r : ℝ, ∃ k, ∀ x ∈ D k, F x ≠ r := by
  obtain ⟨θ, M, f, x, hθ, hf, hx, h0, h1⟩ := james h
  have hgeo : Summable fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1) :=
    (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (by norm_num) (by norm_num))
  have hs : Summable fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1) • f j := by
    refine Summable.of_norm_bounded hgeo fun j => ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hf j)
  let F : StrongDual ℝ V := ∑' j, ((1 : ℝ) / 2) ^ (j + 1) • f j
  have hF : ∀ z, HasSum (fun j => ((1 : ℝ) / 2) ^ (j + 1) * f j z) (F z) := by
    intro z
    have := hs.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ z)
    simpa [F] using this
  have hsum1 : HasSum (fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1)) 1 := by
    have := hasSum_geometric_two' (1 : ℝ)
    convert this using 2 with j
    rw [pow_succ, one_div_pow]; ring
  let Y : Submodule ℝ V := (Submodule.span ℝ (range x)).topologicalClosure
  let C : Set V := {z | z ∈ Y ∧ ‖z‖ ≤ M ∧ ∀ j, f j z ≤ θ}
  have hCc : IsClosed C := by
    have : C = (Y : Set V) ∩ (Metric.closedBall 0 M ∩ ⋂ j, f j ⁻¹' Iic θ) := by
      ext z; simp [C]
    rw [this]
    exact (Submodule.isClosed_topologicalClosure _).inter (Metric.isClosed_closedBall.inter
      (isClosed_iInter fun j => isClosed_Iic.preimage (f j).continuous))
  have hCconv : Convex ℝ C := by
    have : C = (Y : Set V) ∩ (Metric.closedBall 0 M ∩ ⋂ j, f j ⁻¹' Iic θ) := by
      ext z; simp [C]
    rw [this]
    exact Y.convex.inter ((convex_closedBall _ _).inter
      (convex_iInter fun j => (convex_Iic θ).linear_preimage (f j).toLinearMap))
  -- the functionals tend to zero on `Y`
  have hY : ∀ z ∈ Y, ¬ ∀ j, f j z = θ := by
    intro z hz hall
    have hz' : z ∈ closure ((Submodule.span ℝ (range x) : Submodule ℝ V) : Set V) := hz
    obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.1 hz' θ hθ
    have hev : ∀ w ∈ Submodule.span ℝ (range x), ∃ N, ∀ j ≥ N, f j w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact ⟨i + 1, fun j hj => h0 i j hj⟩
      | zero => exact ⟨0, fun j _ => map_zero _⟩
      | add a b _ _ ha hb =>
        obtain ⟨N, hN⟩ := ha
        obtain ⟨N', hN'⟩ := hb
        exact ⟨max N N', fun j hj => by
          rw [map_add, hN j (le_of_max_le_left hj), hN' j (le_of_max_le_right hj), add_zero]⟩
      | smul c a _ ha =>
        obtain ⟨N, hN⟩ := ha
        exact ⟨N, fun j hj => by rw [map_smul, hN j hj, smul_zero]⟩
    obtain ⟨N, hN⟩ := hev w hw
    have h2 : θ = f N (z - w) := by rw [map_sub, hall N, hN N le_rfl, sub_zero]
    have h3 : f N (z - w) ≤ ‖z - w‖ := by
      calc f N (z - w) ≤ ‖f N (z - w)‖ := le_abs_self _
        _ ≤ ‖f N‖ * ‖z - w‖ := (f N).le_opNorm _
        _ ≤ 1 * ‖z - w‖ := by gcongr; exact hf N
        _ = _ := one_mul _
    rw [dist_eq_norm] at hwz
    linarith
  have hattain : ∀ z ∈ C, F z < θ := by
    rintro z ⟨hzY, -, hzθ⟩
    by_contra hge
    push Not at hge
    refine hY z hzY fun j => ?_
    have h4 : HasSum (fun j => ((1 : ℝ) / 2) ^ (j + 1) * (θ - f j z)) (θ - F z) := by
      have := (hsum1.mul_right θ).sub (hF z)
      rw [one_mul] at this
      refine this.congr_fun ?_ |> fun h => h
      intro j; ring
    have h5 : ∀ j, 0 ≤ ((1 : ℝ) / 2) ^ (j + 1) * (θ - f j z) := fun j =>
      mul_nonneg (by positivity) (sub_nonneg.2 (hzθ j))
    have h6 := h4.nonneg h5
    have h7 : θ - F z = 0 := le_antisymm (by linarith) h6
    rw [h7] at h4
    have h8 := congrFun ((hasSum_zero_iff_of_nonneg h5).1 h4) j
    have h9 : θ - f j z = 0 := by
      rcases mul_eq_zero.1 h8 with h | h
      · exact absurd h (by positivity)
      · exact h
    linarith
  let t : ℕ → ℝ := fun k => θ * (1 - (1 / 2) ^ (k + 1))
  have htx : ∀ k, F (x k) = t k := by
    intro k
    have h2 : HasSum (fun j => ((1 : ℝ) / 2) ^ (j + 1) * f j (x k))
        (∑ j ∈ Finset.range (k + 1), ((1 : ℝ) / 2) ^ (j + 1) * f j (x k)) := by
      refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
      rw [h0 k j (by simpa using hj), mul_zero]
    rw [(hF (x k)).unique h2]
    have h3 : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((1 : ℝ) / 2) ^ (j + 1) = 1 - (1 / 2) ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [Finset.sum_congr rfl fun j hj => by rw [h1 k j (by simpa [Nat.lt_succ_iff] using hj)],
      ← Finset.sum_mul, h3, mul_comm]
  refine ⟨F, fun k => C ∩ {z | t k ≤ F z}, fun k => hCc.inter (isClosed_Ici.preimage F.continuous),
    fun k => ?_, fun k => hCconv.inter ((convex_Ici (t k)).linear_preimage F.toLinearMap),
    fun k => ⟨x k, ⟨?_, hx k, fun j => ?_⟩, (htx k).ge⟩, fun k l hkl => ?_, fun r => ?_⟩
  · refine (NormedSpace.isVonNBounded_closedBall ℝ V M).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]; exact hz.1.2.1
  · exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)
  · rcases Nat.lt_or_ge k j with hj | hj
    · rw [h0 k j hj]; exact hθ.le
    · exact (h1 k j hj).le
  · refine inter_subset_inter_right _ fun z (hz : t l ≤ F z) => le_trans ?_ hz
    have : ((1 : ℝ) / 2) ^ (l + 1) ≤ (1 / 2) ^ (k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact mul_le_mul_of_nonneg_left (by linarith) hθ.le
  · by_cases hr : r < θ
    · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 hr) hθ)
        (by norm_num : (1 : ℝ) / 2 < 1)
      refine ⟨k, fun z hz hzr => ?_⟩
      have h2 : t k ≤ F z := hz.2
      have h3 : ((1 : ℝ) / 2) ^ (k + 1) ≤ (1 / 2) ^ k :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h4 : ((1 : ℝ) / 2) ^ (k + 1) * θ < θ - r := by
        rw [← lt_div_iff₀ hθ]; exact h3.trans_lt hk
      have h5 : t k = θ - (1 / 2) ^ (k + 1) * θ := by simp only [t]; ring
      rw [hzr] at h2
      linarith
    · exact ⟨0, fun z hz hzr => by have := hattain z hz.1; rw [hzr] at this; exact hr this⟩

theorem part_two (n : ℕ) (hn : 2 ≤ n) : HornKleeHolds n V ↔
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ V) ∧
      ((n - 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V := by
  constructor
  · intro h
    have hdim : ((n - 1 : ℕ) : Cardinal) ≤ Module.rank ℝ V := by
      by_contra hlt
      have h1 := (h PUnit (fun _ => ∅) (fun _ => ⟨isClosed_empty, Bornology.isVonNBounded_empty ℝ V,
        convex_empty⟩)).2 (fun A _ hr => absurd (hr ▸ rank_quotient_le A) hlt) (fun _ => PUnit.unit)
      obtain ⟨x, hx⟩ := h1
      exact mem_iInter.1 hx ⟨0, by omega⟩
    refine ⟨?_, hdim⟩
    by_contra hns
    obtain ⟨F, D, hD1, hD2, hD3, hD4, hD5, hD6⟩ := nested hns
    have hfin : finrank ℝ (LinearMap.range F.toLinearMap) ≤ 1 := by
      have := Submodule.finrank_le (LinearMap.range F.toLinearMap)
      rwa [finrank_self] at this
    have hcl : IsClosed ((LinearMap.ker F.toLinearMap : Submodule ℝ V) : Set V) :=
      isClosed_singleton.preimage F.continuous
    obtain ⟨A, hA, hAc, hAr⟩ := shrink hdim (n - 1 - finrank ℝ (LinearMap.range F.toLinearMap)) _ hcl _
      (by omega) (ker_quot F.toLinearMap)
    obtain ⟨v, hv⟩ := (h (ULift ℕ) (fun k => D k.down) (fun k => ⟨hD1 _, hD2 _, hD3 _⟩)).1 (by
      intro s
      obtain ⟨z, hz⟩ := hD4 (Finset.univ.sup fun j => (s j).down)
      exact ⟨z, mem_iInter.2 fun j => hD5 _ _ (Finset.le_sup (f := fun j => (s j).down)
        (Finset.mem_univ j)) hz⟩) A hAc hAr
    obtain ⟨k, hk⟩ := hD6 (F v)
    obtain ⟨z, hz, hzv⟩ := hv ⟨k⟩
    refine hk z hz ?_
    have : F (z - v) = 0 := hA hzv
    rwa [map_sub, sub_eq_zero] at this
  · rintro ⟨h1, h2⟩
    exact part_one (reflexive_semi h1) n (by omega) h2

end banach

end OMA.P_mo_384084_c2

open OMA.P_mo_384084_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_384084_c2.main :=
  ⟨fun _ _ _ _ _ _ _ _ hV n hn hdim => part_one hV n hn hdim, fun _ _ _ _ n hn => part_two n hn⟩
